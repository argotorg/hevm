{-# LANGUAGE CPP #-}
{-# LANGUAGE MagicHash #-}
{-# LANGUAGE TemplateHaskell #-}
{-# LANGUAGE TypeFamilyDependencies #-}
{-# LANGUAGE UndecidableInstances #-}
{-# LANGUAGE StandaloneDeriving #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE ConstraintKinds #-}
{-# LANGUAGE KindSignatures #-}

{-# OPTIONS_GHC -Wno-inline-rule-shadowing #-}

module EVM.Types where

import Prelude hiding (Foldable(..))

import GHC.Stack (HasCallStack, prettyCallStack, callStack)
import GHC.Exts (reallyUnsafePtrEquality#, isTrue#, dataToTag#, Int(I#))
import GHC.ByteOrder (targetByteOrder, ByteOrder(..))
import Control.Arrow ((>>>))
import Control.Monad (mzero)
import Control.Monad.ST (ST, RealWorld)
import Control.Monad.State.Strict (StateT)
import Crypto.Hash (hash, Keccak_256, Digest)
import Data.Aeson qualified as JSON
import Data.Aeson.Types qualified as JSON
import Data.Bifunctor (first)
import Data.Bits (Bits, FiniteBits, shiftR, shift, shiftL, (.&.), (.|.), toIntegralSized)
import Data.Binary qualified as Binary
import Data.ByteArray qualified as BA
import Data.Char
import Data.ByteString (ByteString)
import Data.ByteString qualified as BS
import Data.ByteString.Base16 qualified as BS16
import Data.ByteString.Builder (byteStringHex, toLazyByteString)
import Data.ByteString.Char8 qualified as Char8
import Data.ByteString.Internal (unsafeCreate)
import Data.ByteString.Unsafe qualified as BSUnsafe
import Data.ByteString.Lazy (toStrict)
import Data.Data
import Data.Int (Int64)
import Data.Word (Word8, Word32, Word64, byteSwap32, byteSwap64)
import Data.DoubleWord
import Data.DoubleWord.TH
import Data.Foldable (Foldable(..))
import Data.Map (Map)
import Data.Map qualified as Map
import Data.Maybe (fromMaybe)
import Data.Set (Set)
import Data.Sequence (Seq)
import Data.Sequence qualified as Seq
import Data.Serialize qualified as Cereal
import Data.Text qualified as T
import Data.Text.Encoding qualified as T
import Data.Tree (Forest)
import Data.Tree.Zipper qualified as Zipper
import Data.Vector qualified as V
import Data.Vector.Storable qualified as VS
import Data.Vector.Storable.Mutable (STVector)
import Foreign.Ptr (castPtr, plusPtr)
import Foreign.Storable (poke)
import Numeric (readHex, showHex)
import Options.Generic
import Optics.TH
import EVM.Keccak.Digest qualified as Digest
import EVM.FeeSchedule (FeeSchedule (..))
import EVM.StateGas qualified as StateGas
import EVM.Types.TH (shortcutEq, shortcutCompare)
import Data.Kind (Type)

import Text.Regex.TDFA qualified as Regex
import Text.Read qualified
import Witch


-- Template Haskell --------------------------------------------------------------------------


-- We need a 512-bit word for doing ADDMOD and MULMOD with full precision.
mkUnpackedDoubleWord "Word512" ''Word256 "Int512" ''Int256 ''Word256
  [''Data, ''Generic]



-- Conversions -------------------------------------------------------------------------------------


-- We ignore hlint to suppress the warnings about `fromIntegral` and friends here
#ifndef __HLINT__

instance From Addr Integer where from = fromIntegral
instance From Addr W256 where from = fromIntegral
instance From Int256 Integer where from = fromIntegral
instance From Nibble Int where from = fromIntegral
instance From W256 Integer where from = fromIntegral
instance From W256 Word512 where from = fromIntegral
instance From Word8 W256 where from = fromIntegral
instance From Word8 Word256 where from = fromIntegral
instance From Word32 W256 where from = fromIntegral
instance From Word32 Word256 where from = fromIntegral
instance From Word32 ByteString where from = toStrict . Binary.encode
instance From Word64 W256 where from = fromIntegral
instance From W64 W256 where from = fromIntegral
instance From Word256 Integer where from = fromIntegral
instance From Word256 W256 where from = fromIntegral

instance TryFrom Int W256 where tryFrom = maybeTryFrom toIntegralSized
instance TryFrom Int Word256 where tryFrom = maybeTryFrom toIntegralSized
instance TryFrom Int256 W256 where tryFrom = maybeTryFrom toIntegralSized
instance TryFrom Integer W256 where tryFrom = maybeTryFrom toIntegralSized
instance TryFrom Integer Addr where tryFrom = maybeTryFrom toIntegralSized
-- TODO: hevm relies on this behavior
instance TryFrom W256 Addr where tryFrom = Right . fromIntegral
instance TryFrom W256 FunctionSelector where tryFrom = maybeTryFrom toIntegralSized
instance TryFrom W256 Int where tryFrom = maybeTryFrom toIntegralSized
instance TryFrom W256 Int64 where tryFrom = maybeTryFrom toIntegralSized
instance TryFrom W256 Int256 where tryFrom = maybeTryFrom toIntegralSized
instance TryFrom W256 Word8 where tryFrom = maybeTryFrom toIntegralSized
instance TryFrom W256 Word32 where tryFrom = maybeTryFrom toIntegralSized
-- TODO: hevm relies on this behavior
instance TryFrom W256 Word64 where tryFrom = Right . fromIntegral
instance TryFrom W256 W64 where tryFrom = Right . fromIntegral
instance TryFrom Word160 Word8 where tryFrom = maybeTryFrom toIntegralSized
instance TryFrom Word256 Int where tryFrom = maybeTryFrom toIntegralSized
instance TryFrom Word256 Int256 where tryFrom = maybeTryFrom toIntegralSized
instance TryFrom Word256 Word8 where tryFrom = maybeTryFrom toIntegralSized
instance TryFrom Word256 Word32 where tryFrom = maybeTryFrom toIntegralSized
instance TryFrom Word512 W256 where tryFrom = maybeTryFrom toIntegralSized

truncateToAddr :: W256 -> Addr
truncateToAddr = fromIntegral

#endif


-- Symbolic IR -------------------------------------------------------------------------------------


-- phantom type tags for AST construction
data EType
  = Buf
  | Storage
  | Log
  | EWord
  | EAddr
  | EContract
  | Byte
  | End

-- Variables referring to a global environment
data GVar (a :: EType) where
  BufVar :: Int -> GVar Buf
  StoreVar :: Int -> GVar Storage

deriving instance Show (GVar a)
deriving instance Eq (GVar a)
deriving instance Ord (GVar a)

{- |
  Expr implements an abstract representation of an EVM program

  This type can give insight into the provenance of a term which is useful,
  both for the aesthetic purpose of printing terms in a richer way, but also to
  allow optimizations on the AST instead of letting the SMT solver do all the
  heavy lifting.

  Memory, calldata, and returndata are all represented as a Buf. Semantically
  speaking a Buf is a byte array with of size 2^256.

  Bufs have two base constructors:
    - AbstractBuf:    all elements are fully abstract values
    - ConcreteBuf bs: all elements past (length bs) are zero

  Bufs can be read from with:
    - ReadByte idx buf: read the byte at idx from buf
    - ReadWord idx buf: read the byte at idx from buf

  Bufs can be written to with:
    - WriteByte idx val buf: write val to idx in buf
    - WriteWord idx val buf: write val to idx in buf
    - CopySlice srcOffset dstOffset size src dst:
        overwrite dstOffset -> dstOffset + size in dst with srcOffset -> srcOffset + size from src

  Note that the shared usage of `Buf` does allow for the construction of some
  badly typed Expr instances (e.g. an MSTORE on top of the contents of calldata
  instead of some previous instance of memory), we accept this for the
  sake of simplifying pattern matches against a Buf expression.

  Storage expressions are similar, but instead of writing regions of bytes, we
  write a word to a particular key in a given addresses storage. Note that as
  with a Buf, writes can be sequenced on top of concrete, empty and fully
  abstract starting states.

  One important principle is that of local context: e.g. each term representing
  a write to a Buf / Storage / Logs will always contain a copy of the state
  that is being added to, this ensures that all context relevant to a given
  operation is contained within the term that represents that operation.

  When dealing with Expr instances we assume that concrete expressions have
  been reduced to their smallest possible representation (i.e. a `Lit`,
  `ConcreteBuf`, or `ConcreteStore`). Failure to adhere to this invariant will
  result in your concrete term being treated as symbolic, and may produce
  unexpected errors. In the future we may wish to consider encoding the
  concreteness of a given term directly in the type of that term, since such
  type level shenanigans tends to complicate implementation, we skip this for
  now.
-}
data Expr (a :: EType) where

  -- identifiers

  -- | Literal words
  Lit            :: {-# UNPACK #-} !W256 -> Expr EWord
  -- | Variables
  Var            :: Text -> Expr EWord
  -- | variables introduced during the CSE pass
  GVar           :: GVar a -> Expr a

  -- bytes

  LitByte        :: {-# UNPACK #-} !Word8 -> Expr Byte
  IndexWord      :: Expr EWord -> Expr EWord -> Expr Byte
  EqByte         :: Expr Byte  -> Expr Byte  -> Expr EWord

  JoinBytes      :: Expr Byte -> Expr Byte -> Expr Byte -> Expr Byte
                 -> Expr Byte -> Expr Byte -> Expr Byte -> Expr Byte
                 -> Expr Byte -> Expr Byte -> Expr Byte -> Expr Byte
                 -> Expr Byte -> Expr Byte -> Expr Byte -> Expr Byte
                 -> Expr Byte -> Expr Byte -> Expr Byte -> Expr Byte
                 -> Expr Byte -> Expr Byte -> Expr Byte -> Expr Byte
                 -> Expr Byte -> Expr Byte -> Expr Byte -> Expr Byte
                 -> Expr Byte -> Expr Byte -> Expr Byte -> Expr Byte
                 -> Expr EWord

  -- control flow

  Partial        :: [Prop] -> TraceContext -> PartialExec -> Expr End
  Failure        :: [Prop] -> TraceContext -> EvmError -> Expr End
  Success        :: [Prop] -> TraceContext -> Expr Buf -> Map (Expr EAddr) (Expr EContract) -> Expr End

  -- integers

  Add            :: Expr EWord -> Expr EWord -> Expr EWord
  Sub            :: Expr EWord -> Expr EWord -> Expr EWord
  Mul            :: Expr EWord -> Expr EWord -> Expr EWord
  Div            :: Expr EWord -> Expr EWord -> Expr EWord
  SDiv           :: Expr EWord -> Expr EWord -> Expr EWord
  Mod            :: Expr EWord -> Expr EWord -> Expr EWord
  SMod           :: Expr EWord -> Expr EWord -> Expr EWord
  AddMod         :: Expr EWord -> Expr EWord -> Expr EWord -> Expr EWord
  MulMod         :: Expr EWord -> Expr EWord -> Expr EWord -> Expr EWord
  Exp            :: Expr EWord -> Expr EWord -> Expr EWord
  SEx            :: Expr EWord -> Expr EWord -> Expr EWord
  Min            :: Expr EWord -> Expr EWord -> Expr EWord
  Max            :: Expr EWord -> Expr EWord -> Expr EWord

  -- booleans

  LT             :: Expr EWord -> Expr EWord -> Expr EWord
  GT             :: Expr EWord -> Expr EWord -> Expr EWord
  LEq            :: Expr EWord -> Expr EWord -> Expr EWord
  GEq            :: Expr EWord -> Expr EWord -> Expr EWord
  SLT            :: Expr EWord -> Expr EWord -> Expr EWord
  SGT            :: Expr EWord -> Expr EWord -> Expr EWord
  Eq             :: Expr EWord -> Expr EWord -> Expr EWord
  IsZero         :: Expr EWord -> Expr EWord

  -- conditional (if-then-else for path merging)
  ITE            :: Expr EWord -> Expr EWord -> Expr EWord -> Expr EWord

  -- bits

  And            :: Expr EWord -> Expr EWord -> Expr EWord
  Or             :: Expr EWord -> Expr EWord -> Expr EWord
  Xor            :: Expr EWord -> Expr EWord -> Expr EWord
  Not            :: Expr EWord -> Expr EWord
  SHL            :: Expr EWord -> Expr EWord -> Expr EWord
  SHR            :: Expr EWord -> Expr EWord -> Expr EWord
  SAR            :: Expr EWord -> Expr EWord -> Expr EWord
  CLZ            :: Expr EWord -> Expr EWord

  -- Hashes

  Keccak         :: Expr Buf -> Expr EWord

  -- block context

  Origin         :: Expr EWord
  BlockHash      :: Expr EWord -> Expr EWord
  Coinbase       :: Expr EWord
  Timestamp      :: Expr EWord
  BlockNumber    :: Expr EWord
  SlotNumber     :: Expr EWord
  PrevRandao     :: Expr EWord
  GasLimit       :: Expr EWord
  ChainId        :: Expr EWord
  BaseFee        :: Expr EWord
  BlobBaseFee    :: Expr EWord

  -- tx context

  TxValue        :: Expr EWord
  BlobCount      :: Expr EWord
  BlobHash       :: Int -> Expr EWord

  -- frame context

  Balance        :: Expr EAddr -> Expr EWord

  Gas            :: Text               -- prefix needed to distinguish during equivalence checking
                 -> Int                -- fresh gas variable
                 -> Expr EWord

  -- code

  CodeSize       :: Expr EAddr         -- address
                 -> Expr EWord         -- size

  CodeHash       :: Expr EAddr         -- address
                 -> Expr EWord         -- size

  -- logs

  -- A conditional ETH log, pending substitution of symbolic inputs.
  -- Concrete execution produces only ordinary LogEntry values.
  TransferLog    :: Expr EAddr -> Expr EAddr -> Expr EWord -> Expr Log
  LogEntry       :: Expr EWord         -- address
                 -> Expr Buf           -- data
                 -> [Expr EWord]       -- topics
                 -> Expr Log


  -- Contract

  -- A restricted view of a contract that does not include extraneous metadata
  -- from the full constructor defined in the VM state
  C ::
    { code     :: ContractCode
    , storage  :: Expr Storage
    , tStorage :: Expr Storage
    , balance  :: Expr EWord
    , nonce    :: Maybe W64
    } -> Expr EContract

  -- addresses

  -- Symbolic addresses are identified with an int. It is important that
  -- semantic equality is the same as syntactic equality here. Additionally all
  -- SAddr's in a given expression should be constrained to differ from any LitAddr's
  SymAddr        :: Text -> Expr EAddr
  LitAddr        :: Addr -> Expr EAddr
  WAddr          :: Expr EAddr -> Expr EWord

  -- storage

  ConcreteStore  :: (Map W256 W256) -> Expr Storage
  AbstractStore  :: Expr EAddr -- which contract is this store for?
                 -> Maybe W256 -- which logical store does this refer to? (e.g. solidity mappings / arrays)
                 -> Expr Storage

  SLoad          :: Expr EWord         -- key
                 -> Expr Storage       -- storage
                 -> Expr EWord         -- result

  SStore         :: Expr EWord         -- key
                 -> Expr EWord         -- value
                 -> Expr Storage       -- old storage
                 -> Expr Storage       -- new storae

  -- buffers

  ConcreteBuf    :: ByteString -> Expr Buf
  AbstractBuf    :: Text -> Expr Buf

  ReadWord       :: Expr EWord         -- index
                 -> Expr Buf           -- src
                 -> Expr EWord

  ReadByte       :: Expr EWord         -- index
                 -> Expr Buf           -- src
                 -> Expr Byte

  WriteWord      :: Expr EWord         -- dst offset
                 -> Expr EWord         -- value
                 -> Expr Buf           -- prev
                 -> Expr Buf

  WriteByte      :: Expr EWord         -- dst offset
                 -> Expr Byte          -- value
                 -> Expr Buf           -- prev
                 -> Expr Buf

  CopySlice      :: Expr EWord         -- src offset
                 -> Expr EWord         -- dst offset
                 -> Expr EWord         -- size
                 -> Expr Buf           -- src
                 -> Expr Buf           -- dst
                 -> Expr Buf

  BufLength      :: Expr Buf -> Expr EWord

deriving instance Show (Expr a)

-- | Position of the constructor in the declaration, which is how the derived Ord orders
-- different constructors
exprRank :: Expr a -> Int
exprRank !e = I# (dataToTag# e)

-- | Which 'EType' an expression has, for traversals that visit nodes of every type
data ETypeRep (a :: EType) where
  BufRep      :: ETypeRep Buf
  StorageRep  :: ETypeRep Storage
  LogRep      :: ETypeRep Log
  WordRep     :: ETypeRep EWord
  AddrRep     :: ETypeRep EAddr
  ContractRep :: ETypeRep EContract
  ByteRep     :: ETypeRep Byte
  EndRep      :: ETypeRep End

exprType :: Expr a -> ETypeRep a
exprType = \case
  GVar (BufVar _) -> BufRep
  GVar (StoreVar _) -> StorageRep
  Lit {} -> WordRep
  Var {} -> WordRep
  LitByte {} -> ByteRep
  IndexWord {} -> ByteRep
  EqByte {} -> WordRep
  JoinBytes {} -> WordRep
  Partial {} -> EndRep
  Failure {} -> EndRep
  Success {} -> EndRep
  Add {} -> WordRep
  Sub {} -> WordRep
  Mul {} -> WordRep
  Div {} -> WordRep
  SDiv {} -> WordRep
  Mod {} -> WordRep
  SMod {} -> WordRep
  AddMod {} -> WordRep
  MulMod {} -> WordRep
  Exp {} -> WordRep
  SEx {} -> WordRep
  Min {} -> WordRep
  Max {} -> WordRep
  PrevRandao {} -> WordRep
  EVM.Types.LT {} -> WordRep
  EVM.Types.GT {} -> WordRep
  LEq {} -> WordRep
  GEq {} -> WordRep
  SLT {} -> WordRep
  SGT {} -> WordRep
  Eq {} -> WordRep
  IsZero {} -> WordRep
  ITE {} -> WordRep
  And {} -> WordRep
  Or {} -> WordRep
  Xor {} -> WordRep
  Not {} -> WordRep
  SHL {} -> WordRep
  SHR {} -> WordRep
  SAR {} -> WordRep
  CLZ {} -> WordRep
  Keccak {} -> WordRep
  Origin {} -> WordRep
  BlockHash {} -> WordRep
  Coinbase {} -> WordRep
  Timestamp {} -> WordRep
  BlockNumber {} -> WordRep
  SlotNumber {} -> WordRep
  GasLimit {} -> WordRep
  ChainId {} -> WordRep
  BaseFee {} -> WordRep
  BlobBaseFee {} -> WordRep
  BlobCount {} -> WordRep
  BlobHash {} -> WordRep
  TxValue {} -> WordRep
  Balance {} -> WordRep
  Gas {} -> WordRep
  CodeSize {} -> WordRep
  CodeHash {} -> WordRep
  TransferLog {} -> LogRep
  LogEntry {} -> LogRep
  C {} -> ContractRep
  SymAddr {} -> AddrRep
  LitAddr {} -> AddrRep
  WAddr {} -> WordRep
  ConcreteStore {} -> StorageRep
  AbstractStore {} -> StorageRep
  SLoad {} -> WordRep
  SStore {} -> StorageRep
  ConcreteBuf {} -> BufRep
  AbstractBuf {} -> BufRep
  ReadWord {} -> WordRep
  ReadByte {} -> ByteRep
  WriteWord {} -> BufRep
  WriteByte {} -> BufRep
  CopySlice {} -> BufRep
  BufLength {} -> WordRep

-- Existential Wrapper -----------------------------------------------------------------------------


data SomeExpr = forall a . Typeable a => SomeExpr (Expr a)

deriving instance Show SomeExpr



toNum :: (Typeable a) => Expr a -> Int
toNum (_ :: Expr a) =
  case eqT @a @Buf of
    Just Refl -> 1
    Nothing -> case eqT @a @Storage of
      Just Refl -> 2
      Nothing -> case eqT @a @Log of
        Just Refl -> 3
        Nothing -> case eqT @a @EWord of
          Just Refl -> 4
          Nothing -> case eqT @a @Byte of
            Just Refl -> 5
            Nothing -> 6


-- Propostions -------------------------------------------------------------------------------------


-- The language of assertable expressions.
-- This is useful when generating SMT queries based on Expr instances, since
-- the translation of Eq and other boolean operators from Expr to SMT is an
-- (ite (eq a b) 1 0). We can use the boolean operators here to remove some
-- unescessary `ite` statements from our SMT encoding.
data Prop where
  PEq :: forall a . Typeable a => Expr a -> Expr a -> Prop
  PLT :: Expr EWord -> Expr EWord -> Prop
  PGT :: Expr EWord -> Expr EWord -> Prop
  PGEq :: Expr EWord -> Expr EWord -> Prop
  PLEq :: Expr EWord -> Expr EWord -> Prop
  PNeg :: Prop -> Prop
  PAnd :: Prop -> Prop -> Prop
  POr :: Prop -> Prop -> Prop
  PImpl :: Prop -> Prop -> Prop
  PBool :: Bool -> Prop
  -- | The fresh success flag and return data of a call to unknown code, and if
  -- it can change state, the world after it and the ether it sends the caller,
  -- are what uninterpreted functions of the call's inputs give, so that calls
  -- with equal inputs get equal results
  PCall :: CallInputs -> Expr EWord -> Expr Buf -> Maybe (Expr EWord, Expr EWord) -> Prop
deriving instance (Show Prop)

-- | Everything the callee of a call to unknown code can observe
data CallInputs = CallInputs
  { world :: Expr EWord -- ^ the state of all other contracts, which only calls change
  , callKind :: Expr EWord
  , target :: Expr EWord
  , callValue :: Expr EWord
  , callData :: Expr Buf
  , callDataLen :: Expr EWord
  , caller :: Expr EAddr
  , callerStorage :: Expr Storage
  , callerTStorage :: Expr Storage
  , callerBalance :: Expr EWord
  , callGas :: Expr EWord -- ^ unknown, as hevm does not model gas
  }
deriving instance Show CallInputs

infixr 3 .&&
(.&&) :: Prop -> Prop -> Prop
x .&& y = PAnd x y

infixr 2 .||
(.||) :: Prop -> Prop -> Prop
x .|| y = POr x y

infix 4 .<, .<=, .>, .>=
(.<) :: Expr EWord -> Expr EWord -> Prop
x .< y = PLT x y
(.<=) :: Expr EWord -> Expr EWord -> Prop
x .<= y = PLEq x y
(.>) :: Expr EWord -> Expr EWord -> Prop
x .> y = PGT x y
(.>=) :: Expr EWord -> Expr EWord -> Prop
x .>= y = PGEq x y

infix 4 .==, ./=
(.==) :: (Typeable a) => Expr a -> Expr a -> Prop
x .== y = PEq x y
(./=) :: (Typeable a) => Expr a -> Expr a -> Prop
x ./= y = PNeg (PEq x y)

pand :: [Prop] -> Prop
pand = foldl' PAnd (PBool True)

por :: [Prop] -> Prop
por = foldl' POr (PBool False)




isPBool :: Prop -> Bool
isPBool (PBool _) = True
isPBool _ = False


-- Errors ------------------------------------------------------------------------------------------

-- General error helper
type Err a = Either String a
getError :: Err a -> String
getError (Left a) = a
getError _ = internalError "getLeft on a Right"
getNonError :: Err a -> a
getNonError (Right a) = a
getNonError _ = internalError "getRight on a Left"

-- | Core EVM Error Types
data EvmError
  = BalanceTooLow (Expr EWord) (Expr EWord)
  | UnrecognizedOpcode Word8
  | SelfDestruction
  | StackUnderrun
  | BadJumpDestination
  | Revert (Expr Buf)
  | OutOfGas Word64 Word64
  | StackLimitExceeded
  | IllegalOverflow
  | StateChangeWhileStatic
  | InvalidMemoryAccess
  | CallDepthLimitReached
  | MaxCodeSizeExceeded W256 W256
  | MaxInitCodeSizeExceeded W256 (Expr EWord)
  | InvalidFormat
  | AddressCollision
  | PrecompileFailure
  | NonexistentPrecompile Addr
  | ReturnDataOutOfBounds
  | NonceOverflow
  | BadCheatCode String FunctionSelector
  | NonexistentFork Int -- ^ Retained for callers; selectFork now reverts.
  | AssumeCheatFailed
  deriving (Show)

evmErrToString :: EvmError -> String
evmErrToString = \case
  -- NOTE: error text made to closely match go-ethereum's errors.go file
  OutOfGas {}             -> "Out of gas"
  -- TODO "contract creation code storage out of gas" not handled
  CallDepthLimitReached   -> "Max call depth exceeded"
  BalanceTooLow {}        -> "Insufficient balance for transfer"
  -- TODO "contract address collision" not handled
  Revert {}               -> "Execution reverted"
  -- TODO "max initcode size exceeded" not handled
  MaxCodeSizeExceeded {}  -> "Max code size exceeded"
  BadJumpDestination      -> "Invalid jump destination"
  StateChangeWhileStatic  -> "Attempting to modify state while in static context"
  ReturnDataOutOfBounds   -> "Return data out of bounds"
  IllegalOverflow         -> "Gas uint64 overflow"
  UnrecognizedOpcode op   -> "Invalid opcode: 0x" <> showHex op ""
  NonceOverflow           -> "Nonce uint64 overflow"
  StackUnderrun           -> "Stack underflow"
  StackLimitExceeded      -> "Stack limit reached"
  InvalidMemoryAccess     -> "Write protection"
  (BadCheatCode err fun)  -> err <> " Cheatcode function selector: " <> show fun
  NonexistentFork fork    -> "Nonexistent fork: " <> show fork
  AddressCollision        -> "Contract address collision"
  PrecompileFailure       -> "Precompile failure"
  err                     -> "hevm error: " <> show err


-- | Sometimes we can only partially execute a given program
data PartialExec
  = UnexpectedSymbolicArg { pc :: Int, addr :: Expr EAddr, opcode :: String, msg  :: String, args  :: [SomeExpr] }
  | MaxIterationsReached  { pc :: Int, addr :: Expr EAddr }
  | JumpIntoSymbolicCode  { pc :: Int, addr :: Expr EAddr, jumpDst :: Int }
  | PrecompileMissing     { pc :: Int, addr :: Expr EAddr, preAddr :: Addr }
  | CheatCodeMissing      { pc :: Int, addr :: Expr EAddr, selector :: FunctionSelector }
  | CheatCodeFailed       { pc :: Int, addr :: Expr EAddr, selector :: FunctionSelector, msg :: String }
  | BranchTooDeep         { pc :: Int, addr :: Expr EAddr}
  -- | stopped because another path had a counterexample, see 'earlyAbort'
  | Aborted               { pc :: Int, addr :: Expr EAddr }
  deriving (Show)

-- | A program-wide soundness caveat. Unlike a 'PartialExec', a caveat does not
-- mark an execution path that we failed to explore: every reachable path was
-- explored fully. It records that the *space of inputs* was restricted, so the
-- result is only valid within that restriction. It is therefore attached to the
-- verification result as a whole, not to an individual 'Expr End' leaf.
data Caveat
  -- | dynamic calldata args were bounded to this many bytes (bytes, string) or elements (arrays)
  = DynArgBounded { maxSize :: Int, boundedBytes :: Bool, boundedArrays :: Bool }
  deriving (Show, Eq, Ord)

-- | Effect types used by the vm implementation for side effects & control flow
data Effect t where
  Query :: Query t -> Effect t
  Branch :: BranchContext -> Effect Symbolic
deriving instance Show (Effect t)

-- | Queries halt execution until resolved through RPC calls or SMT queries
data Query t where
  PleaseFetchContract :: Addr -> BaseState -> (Contract -> EVM t ()) -> Query t
  PleaseFetchSlot     :: Addr -> W256 -> (W256 -> EVM t ()) -> Query t
  PleaseAskSMT        :: Expr EWord -> [Prop] -> (BranchCondition -> EVM Symbolic ()) -> Query Symbolic
  PleaseGetSols       :: Expr EWord -> Int -> [Prop] -> (Maybe [W256] -> EVM Symbolic ()) -> Query Symbolic
  PleaseDoFFI         :: [String] -> Map String String -> (ByteString -> EVM t ()) -> Query t
  PleaseReadEnv       :: String -> (String -> EVM t ()) -> Query t
  -- | Just True: satisfiable, Just False: unsatisfiable, Nothing: unknown
  PleaseCheckSat      :: [Prop] -> (Maybe Bool -> EVM Symbolic ()) -> Query Symbolic

data BranchContext where
  PleaseRunBoth :: (Bool -> EVM Symbolic ()) -> BranchContext
  PleaseRunAll  :: [Expr EWord] -> (Expr EWord -> EVM Symbolic ()) -> BranchContext

-- | The possible return values of a SMT query. Infeasible: neither direction can be taken
data BranchCondition = Case Bool | UnknownBranch | Infeasible
  deriving Show

instance Show (Query t) where
  showsPrec _ = \case
    PleaseFetchContract addr base _ ->
      (("<EVM.Query: fetch contract " ++ show addr ++ show base ++ ">") ++)
    PleaseFetchSlot addr slot _ ->
      (("<EVM.Query: fetch slot "
        ++ show slot ++ " for "
        ++ show addr ++ ">") ++)
    PleaseAskSMT condition constraints _ ->
      (("<EVM.Query: ask SMT about "
        ++ show condition ++ " in context "
        ++ show constraints ++ ">") ++)
    PleaseGetSols expr numBytes constraints _ ->
      (("<EVM.Query: ask SMT "
        ++ "for " ++ show numBytes ++ " bytes "
        ++ "of W256 for expression "
        ++ show expr ++ " in context "
        ++ show constraints ++ ">") ++)
    PleaseDoFFI cmd env _ ->
      (("<EVM.Query: do ffi: " ++ (show cmd) ++ " env: " ++ (show env)) ++)
    PleaseReadEnv variable _ ->
      (("<EVM.Query: read env: " ++ variable) ++)
    PleaseCheckSat props _ ->
      (("<EVM.Query: check satisfiability of " ++ show props ++ ">") ++)

instance Show (BranchContext) where
  showsPrec _ = \case
    PleaseRunBoth _ ->
      (("<EVM.RunBoth: system running both paths") ++)

    PleaseRunAll _ _ ->
      (("<EVM.RunAll: system running all paths for Expr EWord-s") ++)

-- | The possible result states of a VM
data VMResult (t :: VMType) where
  Unfinished :: PartialExec -> VMResult Symbolic -- ^ Execution could not continue further
  VMFailure :: EvmError -> VMResult t            -- ^ An operation failed
  VMSuccess :: (Expr Buf) -> VMResult t          -- ^ Reached STOP, RETURN, or end-of-code
  HandleEffect :: (Effect t) -> VMResult t     -- ^ An effect must be handled for execution to continue

deriving instance Show (VMResult t)


-- VM State ----------------------------------------------------------------------------------------

-- | State tracking for speculative merge execution
data MergeState = MergeState
  { msActive :: Bool   -- ^ Inside speculative execution
  , msAssume :: [Prop] -- ^ What the branch being speculated assumes
  } deriving (Show, Generic)

defaultMergeState :: MergeState
defaultMergeState = MergeState False []

-- | An active vm.expectRevert / vm.expectPartialRevert expectation set by a
-- cheat call. Consumed when the matching frame returns/reverts.
data ExpectedRevert = ExpectedRevert
  { reason         :: Maybe (Expr Buf)
  -- ^ Nothing matches any revert data; Just expected matches concrete bytes.
  , depth          :: Int
  -- ^ length of vm.frames at the cheat call. The matching boundary is the
  -- frame popping back down to this depth (i.e. the next outer subcall).
  , partialMatch   :: Bool
  -- ^ True for expectPartialRevert (compares only first 4 bytes of actual).
  , reverter       :: Maybe (Expr EAddr)
  -- ^ Nothing matches any reverter; Just want enforces actualReverter equals
  -- this address.
  , actualReverter :: Maybe (Expr EAddr)
  -- ^ The first contract observed reverting in a non-CREATE frame after the
  -- expectation was set. Captured on the first FrameReverted that arrives in a
  -- CALL frame; subsequent reverts (bubble-ups) do not overwrite it. Used at
  -- the matching boundary to compare against the expected reverter.
  }
  deriving (Show, Generic)

data VMType = Symbolic | Concrete

-- | The stack holds native words throughout a concrete frame.
type family Operand (t :: VMType) = w | w -> t where
  Operand Concrete = W256
  Operand Symbolic = Expr EWord

type family Gas (t :: VMType) = r | r -> t where
  Gas Symbolic = ()
  Gas Concrete = Word64

-- | The state of a stepwise EVM execution
data VM (t :: VMType) = VM
  { result         :: Maybe (VMResult t)
  , state          :: FrameState t
  , frames         :: [Frame t]
  , env            :: Env
  , block          :: Block
  , tx             :: TxState
  , logs           :: [Expr Log]
  , traces         :: Zipper.TreePos Zipper.Empty Trace
  , burned         :: !(Gas t)
  -- ^ Execution gas consumed across all frames, including outstanding
  -- state spill, before transaction refunds.
  , exploration    :: ExplorationState
  , constraints    :: [Prop]
  , config         :: RuntimeConfig
  , cheats         :: CheatState
  , srcLookup      :: Maybe SrcLookup
  , labels         :: Map Addr Text
  , keccakPreImgs  :: Set (ByteString, W256)
  }
  deriving (Generic)

-- | State maintained by Foundry cheatcodes across calls.
data CheatState = CheatState
  { forks          :: Seq ForkState
  , currentFork    :: Int
  , osEnv          :: Map String String
  , expectedRevert :: Maybe ExpectedRevert
  -- ^ Active expectRevert/expectPartialRevert expectation, if any.
  , randomCalls    :: Int -- ^ Call index shared by symbolic execution and concrete replay
  , arbitraryAccounts :: Set Addr -- ^ Abstract store names already used on this path
  }
  deriving (Generic, Show)

-- | The number of visits to a branch and the stack and fork depth on its last visit.
data BranchVisit = BranchVisit
  { visits :: !Int
  , stack :: [Expr EWord]
  , depth :: !Int
  } deriving (Show)

-- | Bookkeeping for exploring symbolic paths. Ordinary concrete steps share
-- this record as they update the running frame and gas counters.
data ExplorationState = ExplorationState
  { pathsVisited   :: PathsVisited
  , iterations     :: Map CodeLocation BranchVisit
  , simpConstraints :: ([Prop], [Prop])
  -- ^ earlier constraints, and them simplified, so a branch only simplifies what was added since
  , freshVar       :: Int
  -- ^ used to generate fresh symbolic variable names for overapproximations
  --   during symbolic execution. See e.g. OpStaticcall
  , exploreDepth   :: Int
  , mergeState     :: MergeState
  }
  deriving (Generic, Show)

emptyExploration :: ExplorationState
emptyExploration = ExplorationState
  { pathsVisited = Map.empty
  , iterations = Map.empty
  , simpConstraints = ([], [])
  , freshVar = 0
  , exploreDepth = 0
  , mergeState = defaultMergeState
  }

-- | Resume a suspended symbolic VM on one of its successor paths.
enterBranch :: VM Symbolic -> VM Symbolic
enterBranch vm = vm
  { result = Nothing
  , exploration = vm.exploration { exploreDepth = vm.exploration.exploreDepth + 1 }
  }

data ForkState = ForkState
  { env :: Env
  , block :: Block
  , pathsVisited :: PathsVisited
  , urlOrAlias :: String
  }
  deriving (Show, Generic)

deriving instance Show (VM Symbolic)
deriving instance Show (VM Concrete)

-- | Alias for the type of e.g. @exec1@.
type EVM (t :: VMType) a = StateT (VM t) (ST RealWorld) a

-- | The VM base state (i.e. should new contracts be created with abstract balance / storage?)
data BaseState
  = EmptyBase
  | AbstractBase
  deriving (Show)

-- | A callback for looking up source location info given the contracts map,
-- an address, and a PC
newtype SrcLookup = SrcLookup (Map (Expr EAddr) Contract -> Expr EAddr -> Int -> String)

instance Show SrcLookup where
  show _ = "<SrcLookup Info>"

-- | Run a SrcLookup to get source location info, with a fallback for when
-- no SrcLookup is available.
runSrcLookup :: Maybe SrcLookup -> Map (Expr EAddr) Contract -> Expr EAddr -> Int -> String
runSrcLookup Nothing _ addr pc = " at addr: " <> show addr <> " at pc: " <> show pc
runSrcLookup (Just (SrcLookup f)) contracts addr pc = f contracts addr pc

-- | Configuration options that need to be consulted at runtime
data RuntimeConfig = RuntimeConfig
  { allowFFI :: Bool
  , allowCheatCodes :: Bool -- ^ Test-only synthetic accounts, never in block execution
  , allowInternalExpectRevert :: Bool -- ^ Match a revert in the test's own frame
  , baseState :: BaseState
  , recordKeccakPreImgs :: Bool
  , arbitraryStorage :: Map Addr (Map W256 W256) -- ^ Concrete replay of arbitrary account storage
  , randomValues :: Map (Expr EWord) W256 -- ^ Concrete replay of randomUint variables
  }
  deriving (Show)

-- | An entry in the VM's "call/create stack"
data Frame (t :: VMType) = Frame
  { context :: FrameContext
  , accountCharge :: !Word64 -- ^ Parent's state charge, returned if the child fails
  , state   :: FrameState t
  , logs    :: [Expr Log] -- ^ the logs when the frame was entered, restored if it fails
  , iterations :: Map CodeLocation BranchVisit
    -- ^ the caller's loop counts, restored on return: each call counts its own, else
    -- repeated calls into a contract look like iterations of a loop
  }

deriving instance Show (Frame Symbolic)
deriving instance Show (Frame Concrete)

-- | Call/create info
data FrameContext
  = CreationContext
    { address         :: Expr EAddr
    , codehash        :: Expr EWord
    , createreversion :: Map (Expr EAddr) Contract
    , subState        :: SubState
    }
  | CallContext
    { target        :: Expr EAddr
    , context       :: Expr EAddr
    , offset        :: Expr EWord
    , size          :: Expr EWord
    , codehash      :: Expr EWord
    , abi           :: Maybe W256
    , calldata      :: Expr Buf
    , callreversion :: Map (Expr EAddr) Contract
    , subState      :: SubState
    }
  deriving (Show, Generic)

-- | The "accrued substate" across a transaction
data SubState = SubState
  { selfdestructs       :: [Expr EAddr]
  , touchedAccounts     :: [Expr EAddr]
  , accessedAddresses   :: Set (Expr EAddr)
  , accessedStorageKeys :: Set (Expr EAddr, W256)
  , refunds             :: [(Expr EAddr, Word64)]
  , createdContracts    :: Set (Expr EAddr)
  -- in principle we should include logs here, but do not for now
  }
  deriving (Show)

-- | The "registers" of the VM along with memory and data stack
data FrameState (t :: VMType) = FrameState
  { callEnv      :: CallEnvironment
  , code         :: ContractCode
  , pc           :: {-# UNPACK #-} !Int -- program counter in BYTES (not ops). PUSH ops will increment pc by more than 1
  , stack        :: [Operand t]
  , memory       :: Memory t
  , memorySize   :: Word64
  , symMemorySize :: Maybe (Expr EWord) -- ^ the memory size, once an access had a symbolic offset or size
  , gas          :: !(Gas t)
  , reservoir    :: !StateGas.Meter
  , returndata   :: Expr Buf
  , prank        :: PrankState
  , lastGasReading :: Maybe (Expr EWord) -- ^ previous symbolic GAS reading in this frame
  , mayRefill :: !Bool -- ^ A symbolic state credit could repay an ancestor's spill
  }
  deriving (Generic)

-- | Caller override for an outgoing call, and whether to clear it after use.
data PrankState = PrankState
  { overrideCaller :: Maybe (Expr EAddr)
  , resetCaller    :: Bool
  }
  deriving (Generic, Show)

noPrank :: PrankState
noPrank = PrankState Nothing False

-- | Inputs and execution context of a message call. Most opcodes retain
-- the same environment for the lifetime of the frame.
data CallEnvironment = CallEnvironment
  { contract     :: Expr EAddr
  , codeContract :: Expr EAddr
  , calldata     :: Expr Buf
  , callvalue    :: Expr EWord
  , caller       :: Expr EAddr
  , static       :: Bool
  }
  deriving (Generic, Show)

deriving instance Show (FrameState Symbolic)
deriving instance Show (FrameState Concrete)

-- Symbolic execution starts with concrete bytes and can promote the buffer
-- to an expression. Concrete execution always owns a mutable byte vector.
data Memory (t :: VMType) where
  ConcreteMemory :: MutableMemory -> Memory t
  SymbolicMemory :: !(Expr Buf) -> Memory Symbolic

instance Show (Memory t) where
  show (ConcreteMemory _) = "<can't show mutable memory>"
  show (SymbolicMemory m) = show m

type MutableMemory = STVector RealWorld Word8

-- | The state that spans a whole transaction
data TxState = TxState
  { gasprice    :: W256
  , gaslimit    :: Word64
  , priorityFee :: W256
  , origin      :: Expr EAddr
  , toAddr      :: Expr EAddr
  , value       :: Expr EWord
  , subState    :: SubState
  , isCreate    :: Bool
  , isSystem    :: Bool -- ^ No gas deposit or fee transfer for system calls
  , accountReads :: Set (Expr EAddr) -- ^ Actual reads survive rollback, unlike warmth
  , slotReads :: Set (Expr EAddr, W256)
  , txBlobHashes :: Maybe [W256]
  , txReversion :: Map (Expr EAddr) Contract
  , txdataFloorGas :: Word64
  }
  deriving (Show)

-- | Various environmental data
data Env = Env
  { contracts      :: Map (Expr EAddr) Contract
  , chainId        :: W256
  , blockHashes    :: Maybe (Map W256 W256) -- ^ Ancestors for concrete block execution
  , freshAddresses :: Int
  , freshGasVals :: Int
  , callWorld :: Expr EWord -- ^ token for the state calls to unknown code have left behind, see 'PCall'
  , callCounts :: Map W256 Int -- ^ how many calls to unknown code with the same inputs this path made, by their hash
  }
  deriving (Show, Generic)

-- | RPC may omit the slot. Resolve the default at the input boundary;
-- every executing frame has a slot, concrete or symbolic.
type Block = BlockData (Expr EWord)
type RpcBlock = BlockData (Maybe (Expr EWord))

data BlockData slot = Block
  { coinbase    :: Expr EAddr
  , timestamp   :: Expr EWord
  , number      :: Expr EWord
  , slotNumber  :: slot
  , prevRandao  :: Expr EWord
  , gaslimit    :: Word64
  , baseFee     :: Expr EWord
  , blobBaseFee :: Expr EWord
  , maxCodeSize :: W256
  , schedule    :: FeeSchedule Word64
  } deriving (Show, Generic)

-- | The logical sub-store a storage slot belongs to under storage
-- decomposition: the small slots, or the array or mapping at the given slot
data LogicalStore = SmallSlots | ArrayStore W256 | MapStore W256
  deriving (Show, Eq, Ord)

-- | Full contract state
data Contract = Contract
  { code        :: ContractCode
  , storage     :: Expr Storage
  , tStorage    :: Expr Storage
  , origStorage :: Expr Storage
  , balance     :: Expr EWord
  , nonce       :: Maybe W64
  , codehash    :: Expr EWord
  , opIxMap     :: VS.Vector Int -- ^ map from byte index to op index
  , external    :: Bool
  -- | Fetched via RPC with a non-empty storage root, whose slots may not be fetched yet
  , chainStorage :: Bool
  }
  deriving (Show)

-- | EIP-7702 designations are exactly the marker and one address.
-- Initcode is never an account's externally visible code.
delegationTarget :: Contract -> Maybe Addr
delegationTarget c = case c.code of
  RuntimeCode (ConcreteRuntimeCode bs) -> decode bs
  RuntimeCode (SymbolicRuntimeCode bytes) | V.length bytes == 23 ->
    traverse literal (V.toList bytes) >>= decode . BS.pack
  _ -> Nothing
  where
    decode bs
      | BS.length bs == 23, "\xef\x01\x00" `BS.isPrefixOf` bs =
          Just (truncateToAddr (word (BS.drop 3 bs)))
      | otherwise = Nothing
    literal :: Expr Byte -> Maybe Word8
    literal (LitByte b) = Just b
    literal _ = Nothing

-- Expression evaluation builds a node for symbolic inputs. The concrete
-- stack instantiates these same opcode definitions directly at W256.
class StackWord w where
  asExprWord :: w -> Expr EWord
  fromExprWord :: Expr EWord -> w
  literalWord :: W256 -> w
  finishWord :: w -> w
  unaryWord :: (Expr EWord -> Expr EWord) -> (W256 -> W256) -> w -> w
  binaryWord :: (Expr EWord -> Expr EWord -> Expr EWord) -> (W256 -> W256 -> W256) -> w -> w -> w
  commutativeWord :: (Expr EWord -> Expr EWord -> Expr EWord) -> (W256 -> W256 -> W256) -> w -> w -> w
  ternaryWord :: (Expr EWord -> Expr EWord -> Expr EWord -> Expr EWord) -> (W256 -> W256 -> W256 -> W256) -> w -> w -> w -> w

class StackWord (Operand t) => VMOps (t :: VMType) where
  burn' :: Gas t -> EVM t () -> EVM t ()
  burnExp :: Operand t -> EVM t () -> EVM t ()
  burnSha3 :: Expr EWord -> EVM t () -> EVM t ()
  burnCalldatacopy :: Expr EWord -> EVM t () -> EVM t ()
  burnCodecopy :: Expr EWord -> EVM t () -> EVM t ()
  burnExtcodecopy :: Expr EAddr -> Expr EWord -> EVM t () -> EVM t ()
  burnReturndatacopy :: Expr EWord -> EVM t () -> EVM t ()
  burnLog :: Expr EWord -> Word8 -> EVM t () -> EVM t ()

  accessStackMemory :: Operand t -> Word64 -> EVM t () -> EVM t ()
  -- Word accesses are called after gas and EVM memory expansion checks.
  loadMemoryWord :: Operand t -> EVM t (Operand t)
  storeMemoryWord :: Operand t -> Operand t -> EVM t ()
  storeMemoryByte :: Operand t -> Operand t -> EVM t ()
  setMemoryExpression :: Expr Buf -> EVM t ()

  defaultSlotNumber :: Operand t
  initialGas :: Gas t
  ensureGas :: Word64 -> EVM t () -> EVM t ()
  -- TODO: change to EvmWord t
  gasTryFrom :: Expr EWord -> Either () (Gas t)

  -- Charge the call, then pass the refundable account cost and child grant.
  grantCall
    :: FeeSchedule Word64 -> Bool -> Expr EWord -> Gas t
    -> (Word64 -> Gas t -> EVM t ()) -> EVM t ()

  capCallGas :: Gas t -> Gas t -> Gas t
  -- Forwarding and reclaiming unused allowances do not change burned.
  forwardGas :: Gas t -> EVM t () -> EVM t ()
  reclaimGas :: Gas t -> EVM t ()
  creditGas :: Word64 -> EVM t ()
  payRefunds :: EVM t ()
  pushGas :: EVM t ()
  enoughGas :: Word64 -> Gas t -> Bool
  subGas :: Gas t -> Word64 -> Gas t
  toGas :: Word64 -> Gas t
  -- | Nothing when gas is not tracked
  gasWord :: Gas t -> Maybe Word64

  whenSymbolicElse :: EVM t a -> EVM t a -> EVM t a

  partial :: PartialExec -> EVM t ()
  branch :: Maybe Int -> Expr EWord -> (Bool -> EVM t ()) -> EVM t ()
  manySolutions :: Maybe Int -> Int -> Expr EWord -> Int -> (Maybe W256 -> EVM t ()) -> EVM t ()

-- Bytecode Representations ------------------------------------------------------------------------


-- | A unique id for a given pc
type CodeLocation = (Expr EAddr, Int)
type PathsVisited = Map (CodeLocation, Int) Bool


-- Bytecode Representations ------------------------------------------------------------------------


{- |
  A contract is either in creation (running its "constructor") or
  post-creation, and code in these two modes is treated differently
  by instructions like @EXTCODEHASH@, so we distinguish these two
  code types.

  The definition follows the structure of code output by solc. We need to use
  some heuristics here to deal with symbolic data regions that may be present
  in the bytecode since the fully abstract case is impractical:

  - initcode has concrete code, followed by an abstract data "section"
  - runtimecode has a fixed length, but may contain fixed size symbolic regions (due to immutable)

  hopefully we do not have to deal with dynamic immutable before we get a real data section...
-}
data ContractCode
  = UnknownCode (Expr EAddr)       -- ^ Fully abstract code, keyed on an address to give consistent results for e.g. extcodehash
  | InitCode ByteString (Expr Buf) -- ^ "Constructor" code, during contract creation
  | RuntimeCode RuntimeCode        -- ^ "Instance" code, after contract creation
  deriving (Show)

-- | We have two variants here to optimize the fully concrete case.
-- ConcreteRuntimeCode just wraps a ByteString
-- SymbolicRuntimeCode is a fixed length vector of potentially symbolic bytes, which lets us handle symbolic pushdata (e.g. from immutable variables in solidity).
data RuntimeCode
  = ConcreteRuntimeCode ByteString
  | SymbolicRuntimeCode (V.Vector (Expr Byte))
instance Show RuntimeCode
  where
    show = \case
      ConcreteRuntimeCode e -> "ConcreteRuntimeCode 0x" <> bsToHex e
      SymbolicRuntimeCode e -> show e

-- Execution Traces --------------------------------------------------------------------------------


data Trace = Trace
  { opIx      :: Int
  , contract  :: Contract
  , tracedata :: TraceData
  }
  deriving (Show, Generic)

data TraceData
  = EventTrace (Expr EWord) (Expr Buf) [Expr EWord]
  | FrameTrace FrameContext
  | ErrorTrace EvmError
  | EntryTrace Text
  | ReturnTrace (Expr Buf) FrameContext
  | ConsoleLog (Expr Buf)
  deriving (Show, Generic)

-- | Wrapper type containing vm traces and the context needed to pretty print them properly
data TraceContext = TraceContext
  { traces :: Forest Trace
  , contracts :: Map (Expr EAddr) Contract
  , labels :: Map Addr Text
  }
  deriving (Show, Generic)



-- VM Initialization -------------------------------------------------------------------------------


-- | A specification for an initial VM state
data VMOpts (t :: VMType) = VMOpts
  { contract :: Contract
  , otherContracts :: [(Expr EAddr, Contract)]
  , calldata :: (Expr Buf, [Prop])
  , baseState :: BaseState
  , value :: Expr EWord
  , priorityFee :: W256
  , address :: Expr EAddr
  , caller :: Expr EAddr
  , origin :: Expr EAddr
  , gas :: Gas t
  , stateGas :: Word64 -- ^ Additional reservoir, never visible to GAS
  , gaslimit :: Word64
  , number :: Expr EWord
  , slotNumber :: Expr EWord -- ^ uint64 consensus slot
  , timestamp :: Expr EWord
  , coinbase :: Expr EAddr
  , prevRandao :: Expr EWord
  , maxCodeSize :: W256
  , blockGaslimit :: Word64
  , gasprice :: W256
  , baseFee :: Expr EWord
  , blobBaseFee :: Expr EWord
  , txBlobHashes :: Maybe [W256] -- ^ Nothing for an unknown symbolic transaction; Just [] for no blobs
  , schedule :: FeeSchedule Word64
  , chainId :: W256
  , create :: Bool
  , txAccessList :: Map (Expr EAddr) [W256]
  , allowFFI :: Bool
  , freshAddresses :: Int
  , beaconRoot :: W256
  , parentHash :: W256      -- EIP-2935 parent block hash
  , txdataFloorGas :: Word64
  }

deriving instance Show (VMOpts Symbolic)
deriving instance Show (VMOpts Concrete)


-- Opcodes -----------------------------------------------------------------------------------------


type Op = GenericOp (Expr EWord)

data GenericOp a
  = OpStop
  | OpAdd
  | OpMul
  | OpSub
  | OpDiv
  | OpSdiv
  | OpMod
  | OpSmod
  | OpAddmod
  | OpMulmod
  | OpExp
  | OpSignextend
  | OpLt
  | OpGt
  | OpSlt
  | OpSgt
  | OpEq
  | OpIszero
  | OpAnd
  | OpOr
  | OpXor
  | OpNot
  | OpByte
  | OpShl
  | OpShr
  | OpSar
  | OpClz
  | OpSha3
  | OpAddress
  | OpBalance
  | OpOrigin
  | OpCaller
  | OpCallvalue
  | OpCalldataload
  | OpCalldatasize
  | OpCalldatacopy
  | OpCodesize
  | OpCodecopy
  | OpGasprice
  | OpExtcodesize
  | OpExtcodecopy
  | OpReturndatasize
  | OpReturndatacopy
  | OpExtcodehash
  | OpBlockhash
  | OpCoinbase
  | OpTimestamp
  | OpNumber
  | OpPrevRandao
  | OpGaslimit
  | OpChainid
  | OpSelfbalance
  | OpBaseFee
  | OpBlobhash
  | OpBlobBaseFee
  | OpSlotnum
  | OpPop
  | OpMcopy
  | OpMload
  | OpMstore
  | OpMstore8
  | OpSload
  | OpSstore
  | OpTload
  | OpTstore
  | OpJump
  | OpJumpi
  | OpPc
  | OpMsize
  | OpGas
  | OpJumpdest
  | OpCreate
  | OpCall
  | OpStaticcall
  | OpCallcode
  | OpReturn
  | OpDelegatecall
  | OpCreate2
  | OpRevert
  | OpSelfdestruct
  | OpDup !Word8
  | OpSwap !Word8
  | OpDupN !Word8
  | OpSwapN !Word8
  | OpExchange !Word8 !Word8
  | OpLog !Word8
  | OpPush0
  | OpPush a
  | OpInvalid
  | OpUnknown Word8
  deriving (Show, Eq, Ord, Functor)


-- | A model for a buffer, either in it's compressed form (for storing parsed
-- models from a solver), or as a bytestring (for presentation to users)
data BufModel
  = Comp CompressedBuf
  | Flat ByteString
  deriving (Eq)
instance Show BufModel where
  show (Comp c) = "Comp " <> show c
  show (Flat b) = "Flat 0x" <> bsToHex b

-- | This representation lets us store buffers of arbitrary length without
-- exhausting the available memory, it closely matches the format used by
-- smt-lib when returning models for arrays
data CompressedBuf
  = Base { byte :: Word8, length :: W256}
  | Write { byte :: Word8, idx :: W256, next :: CompressedBuf }
  deriving (Eq, Show)

-- | a final post shrinking cex, buffers here are all represented as concrete bytestrings
data SMTCex = SMTCex
  { vars :: Map (Expr EWord) W256
  , addrs :: Map (Expr EAddr) Addr
  , buffers :: Map (Expr Buf) BufModel
  , store :: Map (Expr EAddr) (Map W256 W256)
  , blockContext :: Map (Expr EWord) W256
  , txContext :: Map (Expr EWord) W256
  , unknownCalls :: [Either Text UnknownCall] -- ^ calls to unknown code, or why one has no concrete model
  }
  deriving (Show)

-- | A call to unknown code, with the values a model gives its calldata, success flag and returndata
data UnknownCall = UnknownCall
  { callee :: Addr
  , calldata :: ByteString
  , success :: Bool
  , returndata :: ByteString -- ^ up to its last nonzero byte, the rest of 'returndataLength' is zero
  , returndataLength :: Int
  }
  deriving (Show, Eq)



data ReproducibleCex = ReproducibleCex
  { testName :: Text
  , callData :: ByteString
  }
  deriving (Eq)
instance Show ReproducibleCex where
  show (ReproducibleCex name data') =
    "ReproducibleCex { testName = " <> show name <>
    ", callData = 0x" <> bsToHex data' <> " }"

class GetUnknownStr a where
    getUnknownStr :: a -> String

instance GetUnknownStr String where
    getUnknownStr = id

instance GetUnknownStr (String, Expr End) where
    getUnknownStr (s, _) = s

data ProofResult a (b :: Type) where
    Qed :: ProofResult a b
    Cex :: a -> ProofResult a b
    Unknown :: GetUnknownStr b => b -> ProofResult a b
    Error :: String -> ProofResult a b

instance (Show a, Show b) => Show (ProofResult a b) where
  show Qed = "Qed"
  show (Cex c) = "Cex " <> show c
  show (Unknown u) = "Unknown " <> show u
  show (Error e) = "Error: " <> e

instance (Eq a, Eq b) => Eq (ProofResult a b) where
  x == y = case (x, y) of
    (Unknown u1, Unknown u2) -> u1 == u2
    (Error a, Error b)       -> a == b
    (Cex a, Cex b)           -> a == b
    (Qed, Qed)               -> True
    _                        -> False

type VerifyResult = ProofResult (Expr End, SMTCex) (String, Expr End)
type EquivResult = ProofResult SMTCex String
type SMTResult = ProofResult SMTCex String

getUnknown :: ProofResult a b -> Maybe b
getUnknown (Unknown a) = Just a
getUnknown _ = Nothing

isUnknown :: ProofResult a b -> Bool
isUnknown (Unknown _) = True
isUnknown _ = False

isError :: ProofResult a b -> Bool
isError (Error _) = True
isError _ = False

getResError :: ProofResult a b -> Maybe String
getResError (Error e) = Just e
getResError _ = Nothing

isCex :: ProofResult a b -> Bool
isCex (Cex _) = True
isCex _ = False

isQed :: ProofResult a b -> Bool
isQed Qed = True
isQed _ = False


-- Function Selectors ------------------------------------------------------------------------------

-- | https://docs.soliditylang.org/en/v0.8.19/abi-spec.html#function-selector
newtype FunctionSelector = FunctionSelector { unFunctionSelector :: Word32 }
  deriving (Bits, Num, Eq, Ord, Real, Enum, Integral)
instance Show FunctionSelector where show s = "0x" <> showHex s ""
instance Read FunctionSelector where
  readsPrec _ ('0':'x':s) = first FunctionSelector <$> readHex s
  readsPrec _ s = first FunctionSelector <$> readHex s


-- ByteString wrapper ------------------------------------------------------------------------------


-- Newtype wrapper for ByteString to allow custom instances
newtype ByteStringS = ByteStringS ByteString deriving (Eq, Generic)

instance Show ByteStringS where
  show (ByteStringS x) = ("0x" ++) . T.unpack . fromBinary $ x
    where
      fromBinary =
        T.decodeUtf8 . toStrict . toLazyByteString . byteStringHex

instance JSON.FromJSON ByteStringS where
  parseJSON (JSON.String x) =
    let x' = if "0x" `T.isPrefixOf` x then T.drop 2 x else x in
    case BS16.decodeBase16Untyped (T.encodeUtf8 x') of
                                Left _ -> mzero
                                Right bs -> pure (ByteStringS bs)
  parseJSON _ = mzero

instance JSON.ToJSON ByteStringS where
  toJSON (ByteStringS x) = JSON.String (T.pack $ "0x" ++ (concatMap (paddedShowHex 2) . BS.unpack $ x))


-- Word256 wrapper ---------------------------------------------------------------------------------


-- Newtype wrapper around Word256 to allow custom instances
newtype W256 = W256 Word256
  deriving
    ( Num, Integral, Real, Ord, Bits
    , Generic, FiniteBits, Enum, Eq , Bounded
    )

instance Read W256 where
  readsPrec _ "0x" = [(0, "")]
  readsPrec n s = first W256 <$> readsPrec n s

instance Show W256 where
  showsPrec _ s = ("0x" ++) . showHex s

instance JSON.ToJSON W256 where
  toJSON x = JSON.String  $ T.pack ("0x" ++ pad ++ cutshow)
    where
      cutshow = drop 2 $ show x
      pad = replicate (64 - length (cutshow)) '0'

instance JSON.ToJSONKey W256 where
  toJSONKey = JSON.toJSONKeyText $ \x ->
    let cutshow = drop 2 $ show x
        pad = replicate (64 - length cutshow) '0'
    in T.pack ("0x" ++ pad ++ cutshow)

instance JSON.FromJSON W256 where
  parseJSON v = do
    s <- T.unpack <$> JSON.parseJSON v
    case reads s of
      -- forced, or the word holds on to its string, which can add up to GBs in a large trace
      [(x, "")]  -> x `seq` pure x
      _          -> fail $ "invalid hex word (" ++ s ++ ")"

instance JSON.FromJSONKey W256 where
  fromJSONKey = JSON.FromJSONKeyTextParser $ \s ->
    case reads (T.unpack s) of
      [(x, "")]  -> x `seq` pure x
      _          -> fail $ "invalid word (" ++ T.unpack s ++ ")"

wordField :: JSON.Object -> JSON.Key -> JSON.Parser W256
wordField x f = ((readNull 0) . T.unpack)
                  <$> (x JSON..: f)

instance ParseField W256
instance ParseFields W256
instance ParseRecord W256 where
  parseRecord = fmap getOnly parseRecord


-- Word64 wrapper ----------------------------------------------------------------------------------


newtype W64 = W64 Data.Word.Word64
  deriving
    ( Num, Integral, Real, Ord, Generic
    , Bits , FiniteBits, Enum, Eq , Bounded
    )

instance Read W64 where
  readsPrec _ "0x" = [(0, "")]
  readsPrec n s = first W64 <$> readsPrec n s

instance Show W64 where
  showsPrec _ s = ("0x" ++) . showHex s

instance JSON.ToJSON W64 where
  toJSON x = JSON.String  $ T.pack $ show x

instance JSON.FromJSON W64 where
  parseJSON v = do
    s <- T.unpack <$> JSON.parseJSON v
    case reads s of
      [(x, "")]  -> x `seq` pure x
      _          -> fail $ "invalid hex word (" ++ s ++ ")"


word64Field :: JSON.Object -> JSON.Key -> JSON.Parser Word64
word64Field x f = ((readNull 0) . T.unpack)
                  <$> (x JSON..: f)


-- Addresses ---------------------------------------------------------------------------------------


newtype Addr = Addr { addressWord160 :: Word160 }
  deriving
    ( Integral, Real, Enum
    , Eq, Generic, Bits, FiniteBits
    )

instance Num Addr where
  Addr a + Addr b = Addr (a + b)
  Addr a - Addr b = Addr (a - b)
  Addr a * Addr b = Addr (a * b)
  negate (Addr a) = Addr (negate a)
  abs = id
  signum (Addr a) = Addr (signum a)

  -- Expose the zero upper limbs of small address literals to GHC.
  {-# INLINE fromInteger #-}
  fromInteger n
    | 0 <= n && n <= toInteger (maxBound :: Word64) = Addr (Word160 0 (Word128 0 (fromInteger n)))
    | otherwise = Addr (fromInteger n)

instance Ord Addr where
  compare (Addr a) (Addr b) = compare a b

  {-# INLINE (<=) #-}
  Addr (Word160 hiA (Word128 midA loA)) <= Addr (Word160 hiB (Word128 midB loB))
    | hiA == hiB = if midA == midB then loA <= loB else midA < midB
    | otherwise = hiA < hiB

instance Read Addr where
  readsPrec _ ('0':'x':s) = readHex s
  readsPrec _ s = readHex s

instance Show Addr where
  showsPrec _ addr next =
    let hex = showHex addr ""
        str = replicate (40 - length hex) '0' ++ hex
    in "0x" ++ toChecksumAddress str ++ next

-- https://eips.ethereum.org/EIPS/eip-55
toChecksumAddress :: String -> String
toChecksumAddress addr = zipWith transform nibbles addr
  where
    nibbles = unpackNibbles . BS.take 20 $ keccakBytes (Char8.pack addr)
    transform nibble = if nibble >= 8 then toUpper else id

instance JSON.ToJSON Addr where
  toJSON = JSON.String . T.pack . show

instance JSON.FromJSON Addr where
  parseJSON v = do
    s <- T.unpack <$> JSON.parseJSON v
    case reads s of
      [(x, "")] -> pure x
      _         -> fail $ "invalid address (" ++ s ++ ")"

instance JSON.ToJSONKey Addr where
  toJSONKey = JSON.toJSONKeyText (addrKey)
    where
      addrKey :: Addr -> Text
      addrKey addr = T.pack $ replicate (40 - length hex) '0' ++ hex
        where
          hex = show addr

instance JSON.FromJSONKey Addr where
  fromJSONKey = JSON.FromJSONKeyTextParser $ \s ->
    case reads (T.unpack s) of
      [(x, "")] -> pure x
      _         -> fail $ "invalid word (" ++ T.unpack s ++ ")"

addrField :: JSON.Object -> JSON.Key -> JSON.Parser Addr
addrField x f = (read . T.unpack) <$> (x JSON..: f)

addrFieldMaybe :: JSON.Object -> JSON.Key -> JSON.Parser (Maybe Addr)
addrFieldMaybe x f = (Text.Read.readMaybe . T.unpack) <$> (x JSON..: f)

instance ParseField Addr
instance ParseFields Addr
instance ParseRecord Addr where
  parseRecord = fmap getOnly parseRecord


-- Nibbles -----------------------------------------------------------------------------------------


-- | A four bit value
newtype Nibble = Nibble Word8
  deriving (Num, Integral, Real, Ord, Enum, Eq, Bounded, Generic)

instance Show Nibble where
  show = (:[]) . intToDigit . into

-- Conversions -------------------------------------------------------------------------------------

word256 :: ByteString -> Word256
word256 xs | BS.length xs == 1 =
  -- optimize one byte pushes
  Word256 (Word128 0 0) (Word128 0 (into $ BS.head xs))
word256 xs = Word256 (Word128 (limb 0) (limb 1)) (Word128 (limb 2) (limb 3))
  where
    !pad = 32 - min 32 (BS.length xs)
    byteAt :: Int -> Word64
    byteAt i = let j = i - pad
               in if j < 0 then 0 else fromIntegral (BSUnsafe.unsafeIndex xs j)
    limb :: Int -> Word64
    limb k =
      let o = 8 * k in
          byteAt o       `shiftL` 56 .|. byteAt (o + 1) `shiftL` 48
      .|. byteAt (o + 2) `shiftL` 40 .|. byteAt (o + 3) `shiftL` 32
      .|. byteAt (o + 4) `shiftL` 24 .|. byteAt (o + 5) `shiftL` 16
      .|. byteAt (o + 6) `shiftL` 8  .|. byteAt (o + 7)

-- old, slower word256 implementation, kept for differential fuzzing
slow_word256 :: ByteString -> Word256
slow_word256 xs =
  case Cereal.runGet m (padLeft 32 xs) of
    Left _ -> internalError "should not happen"
    Right x -> x
  where
    m = do a <- Cereal.getWord64be
           b <- Cereal.getWord64be
           c <- Cereal.getWord64be
           d <- Cereal.getWord64be
           pure $ Word256 (Word128 a b) (Word128 c d)

word :: ByteString -> W256
word = W256 . word256

fromBE :: (Integral a) => ByteString -> a
fromBE xs = if xs == mempty then 0
  else 256 * fromBE (BS.init xs)
       + (fromIntegral $ BS.last xs)

asBE :: (Integral a) => a -> ByteString
asBE 0 = mempty
asBE x = asBE (x `div` 256)
  <> BS.pack [fromIntegral $ x `mod` 256]

word256Bytes :: W256 -> ByteString
word256Bytes (W256 (Word256 (Word128 a b) (Word128 c d))) =
  unsafeCreate 32 $ \ptr -> do
    let ptr' = castPtr ptr
    poke (ptr' `plusPtr`  0) $ hton64 a
    poke (ptr' `plusPtr`  8) $ hton64 b
    poke (ptr' `plusPtr` 16) $ hton64 c
    poke (ptr' `plusPtr` 24) $ hton64 d

-- old, slower word256Bytes implementation, kept for differential fuzzing
slow_word256Bytes :: W256 -> ByteString
slow_word256Bytes (W256 (Word256 (Word128 a b) (Word128 c d))) =
  Cereal.encode (a, b, c, d)

word160Bytes :: Addr -> ByteString
word160Bytes (Addr (Word160 a (Word128 b c))) =
  unsafeCreate 20 $ \ptr -> do
    let ptr' = castPtr ptr
    poke (ptr' `plusPtr`  0) $ hton32 a
    poke (ptr' `plusPtr`  4) $ hton64 b
    poke (ptr' `plusPtr` 12) $ hton64 c

-- old, slower word160Bytes implementation, kept for differential fuzzing
slow_word160Bytes :: Addr -> ByteString
slow_word160Bytes (Addr (Word160 a (Word128 b c))) =
  Cereal.encode (a, b, c)

hton32 :: Word32 -> Word32
hton32 | targetByteOrder == LittleEndian = byteSwap32
       | otherwise = id
{-# INLINE hton32 #-}

hton64 :: Word64 -> Word64
hton64 | targetByteOrder == LittleEndian = byteSwap64
       | otherwise = id
{-# INLINE hton64 #-}

-- Get first and second Nibble from byte
hi, lo :: Word8 -> Nibble
hi b = Nibble $ b `shiftR` 4
lo b = Nibble $ b .&. 0x0f

toByte :: Nibble -> Nibble -> Word8
toByte  (Nibble high) (Nibble low) = high `shift` 4 .|. low

unpackNibbles :: ByteString -> [Nibble]
unpackNibbles bs = BS.unpack bs >>= unpackByte
  where unpackByte b = [hi b, lo b]

-- Well-defined for even length lists only (plz dependent types)
packNibbles :: [Nibble] -> ByteString
packNibbles [] = mempty
packNibbles (n1:n2:ns) = BS.singleton (toByte n1 n2) <> packNibbles ns
packNibbles _ = internalError "can't pack odd number of nibbles"

-- | Memory offsets and sizes from here on fail: no transaction has the gas for them, and
-- materializing them would exhaust hevm's own memory
memoryAccessLimit :: Word64
memoryAccessLimit = 0x0fffffff

toWord64 :: W256 -> Maybe Word64
toWord64 (W256 (Word256 (Word128 a b) (Word128 c d))) =
  if a .|. b .|. c == 0 then Just d else Nothing

bssToBs :: ByteStringS -> ByteString
bssToBs (ByteStringS bs) = bs


-- Function to construct a W256 from a list of 32 Word8 values
constructWord256 :: [Word8] -> W256
constructWord256 bytes
    | length bytes == 32 = W256 (Word256 (Word128 w256hi w256m1) (Word128 w256m0 w256lo))
    | otherwise = internalError "List must contain exactly 32 Word8 values"
  where
    w256hi = word8sToWord64 (take 8 bytes)
    w256m1 = word8sToWord64 (take 8 (drop 8 bytes))
    w256m0 = word8sToWord64 (take 8 (drop 16 bytes))
    w256lo = word8sToWord64 (take 8 (drop 24 bytes))
    word8sToWord64 :: [Word8] -> Word64
    word8sToWord64 = foldl' (\acc byte -> (acc `shiftL` 8) .|. fromIntegral byte) 0


-- Keccak hashing ----------------------------------------------------------------------------------


keccakBytes :: ByteString -> ByteString
keccakBytes =
  (hash :: ByteString -> Digest Keccak_256)
    >>> BA.convert

word32 :: [Word8] -> Word32
word32 xs = sum [ into x `shiftL` (8*n)
                | (n, x) <- zip [0..] (reverse xs) ]

keccak :: Expr Buf -> Expr EWord
keccak (ConcreteBuf bs) = Lit $ keccak' bs
keccak buf = Keccak buf

keccak' :: ByteString -> W256
keccak' bs
  | targetByteOrder == LittleEndian && BS.length bs < 136, Just w <- Digest.singleBlockWord bs = W256 w
  | otherwise = word (keccakBytes bs)

abiKeccak :: ByteString -> FunctionSelector
abiKeccak =
  keccakBytes
    >>> BS.take 4
    >>> BS.unpack
    >>> word32
    >>> FunctionSelector


-- Utils -------------------------------------------------------------------------------------------

{- HLINT ignore internalError -}
internalError :: HasCallStack => [Char] -> a
internalError m = error $ "Internal Error: " ++ m ++ " -- " ++ (prettyCallStack callStack)

concatMapM :: Monad m => (a -> m [b]) -> [a] -> m [b]
concatMapM f xs = fmap concat (mapM f xs)

regexMatches :: Text -> Text -> Bool
regexMatches regexSource =
  let
    compOpts =
      Regex.defaultCompOpt { Regex.lastStarGreedy = True }
    execOpts =
      Regex.defaultExecOpt { Regex.captureGroups = False }
    regex = Regex.makeRegexOpts compOpts execOpts (T.unpack regexSource)
  in
    Regex.matchTest regex . Seq.fromList . T.unpack

readNull :: Read a => a -> String -> a
readNull x = fromMaybe x . Text.Read.readMaybe

padLeft :: Int -> ByteString -> ByteString
padLeft n xs = BS.replicate (n - BS.length xs) 0 <> xs

padLeft' :: Int -> V.Vector (Expr Byte) -> V.Vector (Expr Byte)
padLeft' n xs = V.replicate (n - length xs) (LitByte 0) <> xs

padRight :: Int -> ByteString -> ByteString
padRight n xs = xs <> BS.replicate (n - BS.length xs) 0

padRight' :: Int -> String -> String
padRight' n xs = xs <> replicate (n - length xs) '0'

-- We need this here instead of Format for cyclic import reasons...
formatString :: ByteString -> String
formatString bs =
  case T.decodeUtf8' (fst (BS.spanEnd (== 0) bs)) of
    Right s -> "\"" <> T.unpack s <> "\""
    Left _ -> "❮utf8 decode failed❯: " <> (show $ ByteStringS bs)

-- |'paddedShowHex' displays a number in hexadecimal and pads the number
-- with 0 so that it has a minimum length of @w@.
paddedShowHex :: (Show a, Integral a) => Int -> a -> String
paddedShowHex w n = pad ++ str
    where
     str = showHex n ""
     pad = replicate (w - length str) '0'


-- | True only if both are one heap object; False says nothing
ptrEq :: a -> a -> Bool
ptrEq x y = isTrue# (reallyUnsafePtrEquality# x y)

untilFixpoint :: Eq a => (a -> a) -> a -> a
untilFixpoint f a0 = go a0
  where
    -- a' must be forced: a thunk is never ptrEq to the object it evaluates to
    go a =
      let !a' = f a
      in if ptrEq a' a || a' == a then a else go a'

bsToHex :: ByteString -> String
bsToHex bs = concatMap (paddedShowHex 2) (BS.unpack bs)

-- Used during forceAddr to deal with symbolic addresses
forceEAddrToEWord :: Expr EAddr -> Expr EWord
forceEAddrToEWord = \case
  LitAddr a -> Lit (into a)
  SymAddr a ->  WAddr (SymAddr a)
  _ -> internalError "Unexpected address type forced to EWord"

forceEWordToEAddr :: Expr 'EWord -> Expr 'EAddr
forceEWordToEAddr = \case
  Lit a -> LitAddr (truncateToAddr a)
  WAddr (SymAddr a) -> SymAddr a
  _ -> internalError "Unexpected EWord type forced to address"

forceLit :: Expr EWord -> W256
forceLit (Lit x) = x
forceLit x = internalError $ "concrete vm, shouldn't ever happen: " <> show x

-- Optics ------------------------------------------------------------------------------------------


makeFieldLabelsNoPrefix ''VM
makeFieldLabelsNoPrefix ''CheatState
makeFieldLabelsNoPrefix ''ExplorationState
makeFieldLabelsNoPrefix ''PrankState
makeFieldLabelsNoPrefix ''FrameState
makeFieldLabelsNoPrefix ''CallEnvironment
makeFieldLabelsNoPrefix ''TxState
makeFieldLabelsNoPrefix ''SubState
makeFieldLabelsNoPrefix ''Trace
makeFieldLabelsNoPrefix ''VMOpts
makeFieldLabelsNoPrefix ''Frame
makeFieldLabelsNoPrefix ''FrameContext
makeFieldLabelsNoPrefix ''Contract
makeFieldLabelsNoPrefix ''Env
makeFieldLabelsNoPrefix ''BlockData
makeFieldLabelsNoPrefix ''RuntimeConfig

-- Eq and Ord as derived, plus a ptrEq check before every comparison. The splices can only see
-- Expr once every type it mentions is declared, so they, and every instance that compares
-- Exprs, sit down here.

instance Eq (Expr a) where
  (==) = $(shortcutEq ''Expr)

instance Ord (Expr a) where
  compare = $(shortcutCompare ''Expr)

deriving instance Eq EvmError
deriving instance Ord EvmError
deriving instance Eq CallInputs
deriving instance Ord CallInputs
deriving instance Eq PartialExec
deriving instance Ord PartialExec
deriving instance Eq FrameContext
deriving instance Ord FrameContext
deriving instance Eq SubState
deriving instance Ord SubState
deriving instance Eq Contract
deriving instance Ord Contract
deriving instance Eq ContractCode
deriving instance Ord ContractCode
deriving instance Eq RuntimeCode
deriving instance Ord RuntimeCode
deriving instance Eq TraceData
deriving instance Ord TraceData
deriving instance Eq TraceContext
deriving instance Ord TraceContext
deriving instance Eq SMTCex
deriving instance Eq Trace
deriving instance Ord Trace

instance Eq SomeExpr where
  SomeExpr (a :: Expr b) == SomeExpr (c :: Expr d) =
    case eqT @b @d of
      Just Refl -> a == c
      Nothing -> False

instance Ord SomeExpr where
  compare (SomeExpr (a :: Expr b)) (SomeExpr (c :: Expr d)) =
    case eqT @b @d of
      Just Refl -> compare a c
      Nothing -> compare (toNum a) (toNum c)

instance Eq Prop where
  PBool a == PBool b = a == b
  PEq (a :: Expr x) (b :: Expr x) == PEq (c :: Expr y) (d :: Expr y)
    = case eqT @x @y of
       Just Refl -> a == c && b == d
       Nothing -> False
  PLT a b == PLT c d = a == c && b == d
  PGT a b == PGT c d = a == c && b == d
  PGEq a b == PGEq c d = a == c && b == d
  PLEq a b == PLEq c d = a == c && b == d
  PNeg a == PNeg b = a == b
  PAnd a b == PAnd c d = a == c && b == d
  POr a b == POr c d = a == c && b == d
  PImpl a b == PImpl c d = a == c && b == d
  PCall a b c d == PCall e f g h = (a, b, c, d) == (e, f, g, h)
  _ == _ = False

instance Ord Prop where
  compare (PBool a) (PBool b) = compare a b
  compare (PEq (a :: Expr x) (b :: Expr x)) (PEq (c :: Expr y) (d :: Expr y)) =
    case eqT @x @y of
      Just Refl -> compare (a, b) (c, d)
      Nothing   -> compare (typeRep a) (typeRep c)
  compare (PNeg a) (PNeg b) = compare a b
  compare (PLT a1 b1) (PLT a2 b2) = compare (a1, b1) (a2, b2)
  compare (PGT a1 b1) (PGT a2 b2) = compare (a1, b1) (a2, b2)
  compare (PGEq a1 b1) (PGEq a2 b2) = compare (a1, b1) (a2, b2)
  compare (PLEq a1 b1) (PLEq a2 b2) = compare (a1, b1) (a2, b2)
  compare (PAnd a1 b1) (PAnd a2 b2) = compare (a1, b1) (a2, b2)
  compare (POr a1 b1) (POr a2 b2) = compare (a1, b1) (a2, b2)
  compare (PImpl a1 b1) (PImpl a2 b2) = compare (a1, b1) (a2, b2)
  compare (PCall a1 b1 c1 d1) (PCall a2 b2 c2 d2) = compare (a1, b1, c1, d1) (a2, b2, c2, d2)
  compare a b = compare (tag a) (tag b)

    where
      tag :: Prop -> Int
      tag PBool{} = 0
      tag PEq{}   = 1
      tag PLT{}   = 2
      tag PGT{}   = 3
      tag PGEq{}  = 4
      tag PLEq{}  = 5
      tag PNeg{}  = 6
      tag PAnd{}  = 7
      tag POr{}   = 8
      tag PImpl{} = 9
      tag PCall{} = 10

instance Semigroup TraceContext where
  (TraceContext a b c) <> (TraceContext d e f) = TraceContext (a <> d) (b <> e) (c <> f)

instance Monoid TraceContext where
  mempty = TraceContext mempty mempty mempty

instance Semigroup SMTCex where
  a <> b = SMTCex
    { vars = a.vars <> b.vars
    , addrs = a.addrs <> b.addrs
    , buffers = a.buffers <> b.buffers
    , store = a.store <> b.store
    , blockContext = a.blockContext <> b.blockContext
    , txContext = a.txContext <> b.txContext
    , unknownCalls = a.unknownCalls <> b.unknownCalls
    }

instance Monoid SMTCex where
  mempty = SMTCex
    { vars = mempty
    , addrs = mempty
    , buffers = mempty
    , store = mempty
    , blockContext = mempty
    , txContext = mempty
    , unknownCalls = mempty
    }
