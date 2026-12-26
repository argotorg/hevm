module EVM.Expr.Generator where

import Prelude hiding (LT, GT)

import Control.Monad (foldM, replicateM)
import Data.ByteString (ByteString)
import Data.ByteString qualified as BS
import Data.Map.Strict qualified as Map
import Data.DoubleWord (Word128, Word256, Word160, fromHiAndLo)
import Data.Proxy
import Data.Text (Text)
import Data.Text qualified as T (pack)
import Data.Vector qualified as V
import Data.Word (Word8, Word64)
import GHC.TypeLits
import Witch (into)

import Test.QuickCheck.Arbitrary
import Test.QuickCheck.Gen
import Test.QuickCheck.Instances.ByteString()

import EVM.Types (Expr(..), EType(..), W256(..), W64(..), internalError, Addr(..), Prop(..), ContractCode(..), RuntimeCode(..), EvmError(..), keccak', word256Bytes)
import EVM.Expr qualified as Expr
import EVM.Traversals (mapExpr)

-- GenWriteStorageLoad
newtype GenWriteStorageLoad = GenWriteStorageLoad (Expr EWord)
  deriving (Show, Eq)

instance Arbitrary GenWriteStorageLoad where
  arbitrary = do
    load <- genStorageLoad 10
    pure $ GenWriteStorageLoad load

    where
      genStorageLoad :: Int -> Gen (Expr EWord)
      genStorageLoad sz = SLoad <$> genStorageKey <*> genStorage (sz `div` 10)

genStorage :: Int -> Gen (Expr Storage)
genStorage 0 = oneof
  [ AbstractStore <$> arbitrary <*> (pure Nothing)
  , ConcreteStore <$> resize 5 arbitrary
  ]
genStorage sz = SStore <$> genStorageKey <*> val <*> subStore
  where
    subStore = genStorage (sz `div` 10)
    val = defaultWord (sz `div` 5)

genStorageKey :: Gen (Expr EWord)
genStorageKey = frequency
     -- array slot
    [ (4, Expr.ArraySlotWithOffs <$> (genByteStringKey 32) <*> (genLit 5))
    , (4, Expr.ArraySlotZero <$> (genByteStringKey 32))
     -- mapping slot
    , (8, Expr.MappingSlot <$> (genByteStringKey 64) <*> (genLit 5))
    , (4, Lit . (\(key, slot) -> keccak' (word256Bytes key <> word256Bytes slot)) <$> genMappingEntry)
     -- small slot
    , (4, genLit 20)
    -- unrecognized slot type
    , (1, genLit 5)
    ]

genMappingEntry :: Gen (W256, W256)
genMappingEntry = (,) <$> small <*> small
  where small = fromIntegral <$> chooseInt (0, 255)

-- A folded write and its expected symbolic read, without a concrete keccak term.
genFoldedMappingLoad :: Gen (Expr EWord, Expr EWord)
genFoldedMappingLoad = do
  (key, slot) <- genMappingEntry
  offset <- elements [0, 1, 5, 255]
  same <- arbitrary
  value <- fromIntegral <$> chooseInt (1, 255)
  let folded = keccak' (word256Bytes key <> word256Bytes slot) + offset
      readSlot = if same then slot else (slot + 1) `mod` 256
      readKey = Add (Expr.MappingSlot (word256Bytes 0 <> word256Bytes readSlot) (Var "k")) (Lit offset)
      expected = if same then ITE (Eq (Var "k") (Lit key)) (Lit value) (Lit 0) else Lit 0
  store <- elements [ConcreteStore (Map.singleton folded value), SStore (Lit folded) (Lit value) (ConcreteStore mempty)]
  pure (SLoad readKey store, expected)

-- GenDecomposableLoad
-- Loads over chains of writes that storage decomposition must handle: small slots, arrays and
-- mappings mixed, over a concrete or abstract base. Written values can themselves be loads.
-- The array index and any additional field offset must fit in the 256-slot window.
newtype GenDecomposableLoad = GenDecomposableLoad (Expr EWord)
  deriving (Show, Eq)

instance Arbitrary GenDecomposableLoad where
  arbitrary = GenDecomposableLoad <$> frequency
    [ (3, genDecomposableLoad 1)
    , (1, Add <$> genDecomposableLoad 1 <*> genDecomposableLoad 0)
    ]

genDecomposableLoad :: Int -> Gen (Expr EWord)
genDecomposableLoad = genLoadOver genDecomposableKey

genLoadOver :: Gen (Expr EWord) -> Int -> Gen (Expr EWord)
genLoadOver genKey depth = do
  n <- chooseInt (1, 6)
  keys <- vectorOf n genKey
  vals <- vectorOf n $ frequency $
    [ (3, Lit . fromIntegral <$> chooseInt (1, 9))
    , (3, Var <$> elements ["v0", "v1"])
    ] <> [(1, genLoadOver genKey (depth - 1)) | depth > 0]
  baseSlots <- Map.fromList <$> listOf1 ((,) <$> (fromIntegral <$> chooseInt (0, 3)) <*> (fromIntegral <$> chooseInt (1, 9)))
  base <- frequency
    [ (1, pure $ ConcreteStore mempty)
    , (2, pure $ ConcreteStore baseSlots)
    , (2, (`AbstractStore` Nothing) <$> elements [SymAddr "a0", SymAddr "a1"])
    ]
  -- reading a written key, or a slot of the base, makes it likely that the read reaches deep
  key <- oneof $ [genKey, elements keys] <> [elements (Lit <$> Map.keys m) | ConcreteStore m <- [base], not (Map.null m)]
  pure $ SLoad key (foldr (uncurry SStore) base (zip keys vals))

genDecomposableKey :: Gen (Expr EWord)
genDecomposableKey = oneof
  [ Lit . fromIntegral <$> chooseInt (0, 3)
  , Expr.ArraySlotZero <$> slotId 32 (1, 3)
  , Expr.ArraySlotWithOffs <$> slotId 32 (1, 3) <*> oneof [smallLit (1, 3), index]
  , Expr.ArraySlotWithOffs2 <$> slotId 32 (1, 3) <*> elements [1, 2, 3] <*> index
  -- decomposition identifies a store by its slot alone, so an array and a mapping must not share one
  , Expr.MappingSlot <$> slotId 64 (4, 5) <*> oneof [smallLit (0, 3), Var <$> elements ["k0", "k1"]]
  -- a mapping access with a concrete key, as it looks once the preimage is folded: key || slot
  , (\key slot -> Keccak (ConcreteBuf (key <> slot))) <$> slotId 32 (0, 3) <*> slotId 32 (4, 5)
  ]
  where
    smallLit range = Lit . fromIntegral <$> chooseInt range
    index = And (Lit 127) . Var <$> elements ["i0", "i1"]

-- GenDecomposableProps
-- Props over decomposable loads. Some contain what decomposition must back off from: a key of an
-- unrecognized shape, an array and a mapping on the same slot, or an equality of whole stores.
newtype GenDecomposableProps = GenDecomposableProps [Prop]
  deriving (Show, Eq)

instance Arbitrary GenDecomposableProps where
  arbitrary = do
    (genKey, genOddProp) <- frequency
      [ (5, pure (genDecomposableKey, pure []))
      , (2, pure (frequency [(10, genDecomposableKey), (1, genOddKey)], frequency [(2, pure []), (1, pure <$> genUndecomposableProp)]))
      , (3, pure (frequency [(4, genDecomposableKey), (1, genClashKey)], pure []))
      , (3, pure (frequency [(4, genDecomposableKey), (2, genIndexedKey)], pure [PLT (Var i) (Lit 100) | i <- ["i0", "i1"]]))
      ]
    let load = genLoadOver genKey 1
    n <- chooseInt (1, 3)
    props <- vectorOf n $ PEq <$> oneof [Lit . fromIntegral <$> chooseInt (0, 9), Var <$> elements ["r0", "r1"], load] <*> load
    oddProp <- genOddProp
    GenDecomposableProps <$> shuffle (props <> oddProp)

-- an array element whose index only the props can bound
genIndexedKey :: Gen (Expr EWord)
genIndexedKey = do
  i <- Var <$> elements ["i0", "i1"]
  arr <- slotId 32 (1, 3)
  elements [ Expr.ArraySlotWithOffs arr i, Expr.ArraySlotWithOffs arr (Mul (Lit 2) i)
           , Expr.ArraySlotWithOffs2 arr 1 (Mul (Lit 2) i) ]

-- GenPathBoundedLoad
-- A load over array writes at indices that props bound, or not, and the keccak distance to assume
newtype GenPathBoundedLoad = GenPathBoundedLoad (W256, [Prop], Expr EWord, Expr Storage)
  deriving (Show, Eq)

instance Arbitrary GenPathBoundedLoad where
  arbitrary = do
    props <- concat <$> mapM bound ["i0", "i1"]
    distance <- elements [256, 1024]
    genLoadOver (frequency [(1, genDecomposableKey), (1, genIndexedKey)]) 0 >>= \case
      SLoad key store -> pure $ GenPathBoundedLoad (distance, props, key, store)
      _ -> internalError "genLoadOver makes loads"
    where
      bound i = frequency [(1, pure []), (4, (\n -> [PLT (Var i) (Lit n)]) <$> elements [5, 127, 128, 129, 256, 257, 511, 512, 1024, 1025])]

genOddKey :: Gen (Expr EWord)
genOddKey = elements
  [ Var "x"
  , Lit 1000
  , Expr.ArraySlotWithOffs (word256Bytes 1) (Var "i0")
  -- a mapping at a symbolic slot
  , Keccak (WriteWord (Lit 32) (Var "s") (WriteWord (Lit 0) (Var "k0") (ConcreteBuf (BS.replicate 64 0))))
  -- ids of the wrong length
  , Expr.MappingSlot (BS.replicate 33 0) (Var "k0")
  , Expr.ArraySlotWithOffs (BS.replicate 64 0) (Var "i0")
  ]

-- an array on a slot that the mappings use
genClashKey :: Gen (Expr EWord)
genClashKey = oneof
  [ Expr.ArraySlotZero <$> slotId 32 (4, 5)
  , Expr.ArraySlotWithOffs <$> slotId 32 (4, 5) <*> oneof [Lit . fromIntegral <$> chooseInt (1, 3), Var <$> elements ["i0", "i1", "k0", "k1"]]
  ]

genUndecomposableProp :: Gen Prop
genUndecomposableProp = oneof
  [ pure $ PEq (SStore (Lit 0) (Var "v0") base) base
  -- a concrete base with a slot that is not a small one
  , pure $ PEq (Lit 1) (SLoad (Expr.MappingSlot (slot 64 4) (Var "k0")) (ConcreteStore (Map.singleton 1000 1)))
  ]
  where
    base = AbstractStore (SymAddr "a0") Nothing
    slot len n = BS.pack (replicate (len - 1) 0 ++ [n])

slotId :: Int -> (Int, Int) -> Gen ByteString
slotId len range = do
  slot <- chooseInt range
  pure $ BS.pack (replicate (len - 1) 0 ++ [fromIntegral slot])

genByteStringKey :: W256 -> Gen (ByteString)
genByteStringKey len = do
  b :: Word8 <- arbitrary
  pure $ BS.pack ([ 0 | _ <- [0..(len-2)]] ++ [b `mod` 5])

genLit :: W256 -> Gen (Expr EWord)
genLit bound = do
  w <- arbitrary
  pure $ Lit (w `mod` bound)

defaultWord :: Int -> Gen (Expr EWord)
defaultWord = genWord 10

genWord :: Int -> Int -> Gen (Expr EWord)
genWord litFreq 0 = frequency
  [ (litFreq, do
      val <- frequency
       [ (10, fmap (`mod` 100) arbitrary)
       , (1, pure 0)
       , (1, pure Expr.maxLit)
       , (1, arbitrary)
       ]
      pure $ Lit val
    )
  , (1, oneof
      [ pure Origin
      , pure Coinbase
      , pure Timestamp
      , pure BlockNumber
      , pure PrevRandao
      , pure GasLimit
      , pure ChainId
      , pure BaseFee
      --, liftM2 SelfBalance arbitrary arbitrary
      --, liftM2 Gas arbitrary arbitrary
      , fmap Lit arbitrary
      , fmap joinBytesFromList $ replicateM 32 arbitrary
      , fmap Var (genName "word")
      ]
    )
  ]
genWord litFreq sz = frequency
  [ (litFreq, do
      val <- frequency
       [ (10, fmap (`mod` 100) arbitrary)
       , (1, arbitrary)
       ]
      pure $ Lit val
    )
  , (1, oneof
    [ Add <$> subWord <*> subWord
    , Sub <$> subWord <*> subWord
    , Mul <$> subWord <*> subWord
    , Div <$> subWord <*> subWord
    , SDiv <$> subWord <*> subWord
    , Mod <$> subWord <*> subWord
    , SMod <$> subWord <*> subWord
    -- We skip AddMod, MulMod and Exp intentionally
    , SEx <$> subWord <*> subWord
    , Min <$> subWord <*> subWord
    , LT <$> subWord <*> subWord
    , GT <$> subWord <*> subWord
    , LEq <$> subWord <*> subWord
    , GEq <$> subWord <*> subWord
    , SLT <$> subWord <*> subWord
    , SGT <$> subWord <*> subWord
    , Eq <$> subWord <*> subWord
    , IsZero <$> subWord
    , And <$> subWord <*> subWord
    , Or <$> subWord <*> subWord
    , Xor <$> subWord <*> subWord
    , Not <$> subWord
    , SHL <$> subWord <*> subWord
    , SHR <$> subWord <*> subWord
    , SAR <$> subWord <*> subWord
    , BlockHash <$> subWord
    --, liftM3 Balance arbitrary arbitrary subWord
    --, fmap CodeSize subWord
    --, fmap ExtCodeHash subWord
    , Keccak <$> subBuf
    , SLoad <$> subWord <*> subStore
    , ReadWord <$> genReadIndex <*> subBuf
    , BufLength <$> subBuf
    , do
      one <- subByte
      two <- subByte
      three <- subByte
      four <- subByte
      five <- subByte
      six <- subByte
      seven <- subByte
      eight <- subByte
      nine <- subByte
      ten <- subByte
      eleven <- subByte
      twelve <- subByte
      thirteen <- subByte
      fourteen <- subByte
      fifteen <- subByte
      sixteen <- subByte
      seventeen <- subByte
      eighteen <- subByte
      nineteen <- subByte
      twenty <- subByte
      twentyone <- subByte
      twentytwo <- subByte
      twentythree <- subByte
      twentyfour <- subByte
      twentyfive <- subByte
      twentysix <- subByte
      twentyseven <- subByte
      twentyeight <- subByte
      twentynine <- subByte
      thirty <- subByte
      thirtyone <- subByte
      thirtytwo <- subByte
      pure $ JoinBytes
        one two three four five six seven eight nine ten
        eleven twelve thirteen fourteen fifteen sixteen
        seventeen eighteen nineteen twenty twentyone
        twentytwo twentythree twentyfour twentyfive
        twentysix twentyseven twentyeight twentynine
        thirty thirtyone thirtytwo
    ])
  ]
 where
   subWord = genWord litFreq (sz `div` 5)
   subBuf = defaultBuf (sz `div` 10)
   subStore = genStorage (sz `div` 10)
   subByte = genByte (sz `div` 10)
   genReadIndex = do
    o :: (Expr EWord) <- subWord
    pure $ case o of
      Lit w -> Lit $ w `mod` into (maxBound :: Word64)
      _ -> o

genName :: String -> Gen Text
-- In order not to generate SMT reserved words, we prepend with "esc_"
genName ty = fmap (T.pack . (("esc_" <> ty <> "_") <> )) $ listOf1 (oneof . (fmap pure) $ ['a'..'z'] <> ['A'..'Z'])


genByte :: Int -> Gen (Expr Byte)
genByte 0 = fmap LitByte arbitrary
genByte sz = oneof
  [ IndexWord <$> subWord <*> subWord
  , ReadByte <$> subWord <*> subBuf
  ]
  where
    subWord = defaultWord (sz `div` 10)
    subBuf = defaultBuf (sz `div` 10)

defaultBuf :: Int -> Gen (Expr Buf)
defaultBuf = genBuf (4_000_000)

genBuf :: W256 -> Int -> Gen (Expr Buf)
genBuf _ 0 = oneof
  [ fmap AbstractBuf (genName "buf")
  , fmap ConcreteBuf arbitrary
  ]
genBuf bound sz = oneof
  [ WriteWord <$> (maybeBoundedLit bound) <*> subWord <*> subBuf
  , WriteByte <$> (maybeBoundedLit bound) <*> subByte <*> subBuf
  -- we don't generate copyslice instances where:
  --   - size is abstract
  --   - size > 100 (due to unrolling in SMT.hs)
  --   - literal dstOffsets are > 4,000,000 (due to unrolling in SMT.hs)
  -- n.b. that 4,000,000 is the theoretical maximum memory size given a 30,000,000 block gas limit
  , CopySlice <$> genReadIndex <*> (maybeBoundedLit bound) <*> smolLitWord <*> subBuf <*> subBuf
  ]
  where
    -- copySlice gets unrolled in the generated SMT so we can't go too crazy here
    smolLitWord = do
      w <- arbitrary
      pure $ Lit (w `mod` 100)
    subWord = defaultWord (sz `div` 5)
    subByte = genByte (sz `div` 10)
    subBuf = genBuf bound (sz `div` 10)
    genReadIndex = do
      o :: (Expr EWord) <- subWord
      pure $ case o of
        Lit w -> Lit $ w `mod` into (maxBound :: Word64)
        _ -> o

maybeBoundedLit :: W256 -> Gen (Expr EWord)
maybeBoundedLit bound = do
    o <- (arbitrary :: Gen (Expr EWord))
    pure $ case o of
            Lit w -> Lit $ w `mod` bound
            _ -> o

joinBytesFromList :: [Expr Byte] -> Expr EWord
joinBytesFromList [a0, a1, a2, a3, a4, a5, a6, a7,
                   a8, a9, a10, a11, a12, a13, a14, a15,
                   a16, a17, a18, a19, a20, a21, a22, a23,
                   a24, a25, a26, a27, a28, a29, a30, a31] =
  JoinBytes a0 a1 a2 a3 a4 a5 a6 a7
            a8 a9 a10 a11 a12 a13 a14 a15
            a16 a17 a18 a19 a20 a21 a22 a23
            a24 a25 a26 a27 a28 a29 a30 a31
joinBytesFromList _ = internalError "List must contain exactly 32 elements"

instance Arbitrary W256 where
  arbitrary = fmap W256 arbitrary

instance Arbitrary Word128 where
  arbitrary = fromHiAndLo <$> arbitrary <*> arbitrary

instance Arbitrary Word160 where
  arbitrary = fromHiAndLo <$> arbitrary <*> arbitrary

instance Arbitrary Word256 where
  arbitrary = fromHiAndLo <$> arbitrary <*> arbitrary

instance Arbitrary W64 where
  arbitrary = fmap W64 arbitrary

instance Arbitrary Addr where
  arbitrary = fmap Addr arbitrary

instance Arbitrary (Expr EAddr) where
  arbitrary = oneof
    [ fmap LitAddr arbitrary
    , fmap SymAddr (genName "addr")
    ]

instance Arbitrary (Expr Storage) where
  arbitrary = sized genStorage

instance Arbitrary (Expr EWord) where
  arbitrary = sized defaultWord

instance Arbitrary (Expr Byte) where
  arbitrary = sized genByte

newtype SymbolicJoinBytes = SymbolicJoinBytes [Expr Byte]
  deriving (Eq, Show)

instance Arbitrary SymbolicJoinBytes where
  arbitrary = SymbolicJoinBytes <$> replicateM 32 arbitrary

instance Arbitrary (Expr Buf) where
  arbitrary = sized defaultBuf

instance Arbitrary (Expr EContract) where
  arbitrary = sized genEContract

genEContract :: Int -> Gen (Expr EContract)
genEContract sz = do
  c <- arbitrary
  b <- defaultWord sz
  n <- arbitrary
  s <- genStorage sz
  ts <- genStorage sz
  pure $ C {code=c, storage=s, tStorage=ts, balance=b, nonce=n}

instance Arbitrary (Expr End) where
  arbitrary = sized genEnd

instance Arbitrary (ContractCode) where
  arbitrary = oneof
    [ fmap UnknownCode arbitrary
    , InitCode <$> arbitrary <*> arbitrary
    , fmap RuntimeCode arbitrary
    ]

instance Arbitrary (RuntimeCode) where
  arbitrary = oneof
    [ fmap ConcreteRuntimeCode arbitrary
    , fmap SymbolicRuntimeCode arbitrary
    ]

instance Arbitrary (V.Vector (Expr Byte)) where
  arbitrary = fmap V.fromList (listOf1 arbitrary)

-- ZeroDepthWord
newtype ZeroDepthWord = ZeroDepthWord (Expr EWord)
  deriving (Show, Eq)

instance Arbitrary ZeroDepthWord where
  arbitrary = do
    fmap ZeroDepthWord . sized $ genWord 0


-- GenWriteStorageExpr
newtype GenWriteStorageExpr = GenWriteStorageExpr (Expr EWord, Expr Storage)
  deriving (Show, Eq)

instance Arbitrary GenWriteStorageExpr where
  arbitrary = do
    slot <- arbitrary
    let mkStore = oneof
          [ pure $ ConcreteStore mempty
          , fmap ConcreteStore arbitrary
          , do
              -- generate some write chains where we know that at least one
              -- write matches either the input addr, or both the input
              -- addr and slot
              let addWrites :: Expr Storage -> Int -> Gen (Expr Storage)
                  addWrites b 0 = pure b
                  addWrites b n = SStore <$> arbitrary <*> arbitrary <*> (addWrites b (n - 1))
              s <- arbitrary
              addMatch <- fmap (SStore slot) arbitrary
              let withMatch = addMatch s
              newWrites <- oneof [ pure 0, pure 1, fmap (`mod` 5) arbitrary ]
              addWrites withMatch newWrites
          , arbitrary
          ]
    store <- mkStore
    pure $ GenWriteStorageExpr (slot, store)

-- | A read and a write chain whose keys come from one small pool of literal and symbolic
-- slots, so that symbolic writes block the read above writes that cannot alias it or are
-- overwritten higher up
newtype GenAliasingLoad = GenAliasingLoad (Expr EWord, Expr Storage)
  deriving (Show, Eq)

instance Arbitrary GenAliasingLoad where
  arbitrary = do
    let key = elements
          [ Lit 1, Lit 2, Lit 3, Var "a", Var "b", Add (Lit 1) (Var "a")
          , Expr.MappingSlot (BS.replicate 64 0) (Var "a"), Expr.MappingSlot (BS.replicate 64 0) (Lit 1) ]
        val = oneof [genLit 4, elements [Var "c", Var "d"]]
    base <- oneof
      [ pure $ AbstractStore (SymAddr "") Nothing
      , ConcreteStore . Map.fromList <$> listOf ((,) <$> elements [1, 2, 3] <*> (fromIntegral <$> choose (0, 3 :: Int)))
      ]
    n <- choose (1, 8 :: Int)
    writes <- vectorOf n ((,) <$> key <*> val)
    slot <- key
    pure $ GenAliasingLoad (slot, foldr (\(k, v) s -> SStore k v s) base writes)
  shrink (GenAliasingLoad (slot, s)) = [GenAliasingLoad (slot, s') | s' <- dropOne s]
    where
      dropOne :: Expr Storage -> [Expr Storage]
      dropOne (SStore k v prev) = prev : [SStore k v p | p <- dropOne prev]
      dropOne _ = []

-- WriteWordBuf
newtype WriteWordBuf = WriteWordBuf (Expr Buf)
  deriving (Show, Eq)

instance Arbitrary WriteWordBuf where
  arbitrary = do
    let mkBuf = oneof
          [ pure $ ConcreteBuf ""       -- empty
          , fmap ConcreteBuf arbitrary  -- concrete
          , sized (genBuf 100)          -- overlapping writes
          , arbitrary                   -- sparse writes
          ]
    fmap WriteWordBuf mkBuf

-- GenCopySliceBuf
newtype GenCopySliceBuf = GenCopySliceBuf (Expr Buf)
  deriving (Show, Eq)

instance Arbitrary GenCopySliceBuf where
  arbitrary = do
    let mkBuf = oneof
          [ pure $ ConcreteBuf ""
          , fmap ConcreteBuf arbitrary
          , arbitrary
          , wordWrites
          ]
        -- literal word writes near a small window, as memory looks before a copy out of it
        wordWrites = do
          n <- choose (1, 5 :: Int)
          writes <- vectorOf n $ WriteWord <$> (Lit . fromIntegral <$> choose (0, 160 :: Int)) <*> arbitrary
          base <- ConcreteBuf <$> arbitrary
          pure $ foldr ($) base writes
    fmap GenCopySliceBuf mkBuf

-- GenCopySliceOff
newtype GenCopySliceOff = GenCopySliceOff (Expr EWord)
  deriving (Show, Eq)

instance Arbitrary GenCopySliceOff where
  arbitrary = GenCopySliceOff <$> oneof [arbitrary, Lit . fromIntegral <$> choose (0, 160 :: Int)]

-- GenWriteByteIdx
newtype GenWriteByteIdx = GenWriteByteIdx (Expr EWord)
  deriving (Show, Eq)

instance Arbitrary GenWriteByteIdx where
  arbitrary = do
    -- 1st: can never overflow an Int
    -- 2nd: can overflow an Int
    let mkIdx = frequency [ (10, genLit 1_000_000) , (1, fmap Lit arbitrary) ]
    fmap GenWriteByteIdx mkIdx

newtype LitOnly a = LitOnly a
  deriving (Show, Eq)

newtype LitWord (sz :: Nat) = LitWord (Expr EWord)
  deriving (Show)

instance (KnownNat sz) => Arbitrary (LitWord sz) where
  arbitrary = LitWord <$> genLit (fromInteger v)
    where
      v = natVal (Proxy @sz)

instance Arbitrary (LitOnly (Expr Byte)) where
  arbitrary = LitOnly . LitByte <$> arbitrary

instance Arbitrary (LitOnly (Expr EWord)) where
  arbitrary = LitOnly . Lit <$> arbitrary

instance Arbitrary (LitOnly (Expr Buf)) where
  arbitrary = LitOnly . ConcreteBuf <$> arbitrary

newtype LitProp = LitProp Prop
  deriving (Show, Eq)

instance Arbitrary LitProp where
  arbitrary = LitProp <$> sized (genProp True)

instance Arbitrary Prop where
  arbitrary = sized (genProp False)

genProps :: Bool -> Int -> Gen [Prop]
genProps onlyLits sz2 = listOf $ genProp onlyLits sz2

genProp :: Bool -> Int -> Gen (Prop)
genProp _ 0 = PBool <$> arbitrary
genProp onlyLits sz = oneof
  [ PEq <$> subWord <*> subWord
  , PLT <$> subWord <*> subWord
  , PGT <$> subWord <*> subWord
  , PLEq <$> subWord <*> subWord
  , PGEq <$> subWord <*> subWord
  , PNeg <$> subProp
  , PAnd <$> subProp <*> subProp
  , POr <$> subProp <*> subProp
  , PImpl <$> subProp <*> subProp
  ]
  where
    subWord = if onlyLits then frequency [(2, Lit <$> arbitrary)
                                         ,(1, pure $ Lit 0)
                                         ,(1, pure $ Lit Expr.maxLit)
                                         ]
                          else genWord 1 (sz `div` 2)
    subProp = genProp onlyLits (sz `div` 2)


newtype StorageExp = StorageExp (Expr EWord)
  deriving (Show, Eq)

instance Arbitrary StorageExp where
  arbitrary = StorageExp <$> (genStorageExp)


genStorageExp :: Gen (Expr EWord)
genStorageExp = do
  fromPos <- genSlot
  storage <- genStorageWrites
  pure $ SLoad fromPos storage

genSlot :: Gen (Expr EWord)
genSlot = frequency [ (1, do
                        buf <- genConcreteBufSlot 64
                        case buf of
                          (ConcreteBuf b) -> do
                            key <- genLit 10
                            pure $ Expr.MappingSlot b key
                          _ -> internalError "impossible"
                        )
                     -- map element
                     ,(2, do
                        l <- genLit 10
                        buf <- genConcreteBufSlot 64
                        pure $ Add (Keccak buf) l)
                    -- Array element
                     ,(2, do
                        l <- genLit 10
                        buf <- genConcreteBufSlot 32
                        pure $ Add (Keccak buf) l)
                     -- member of the Contract
                     ,(2, pure $ Lit 20)
                     -- array element
                     ,(2, do
                        arrayNum :: Int <- arbitrary
                        offs :: W256 <- arbitrary
                        pure $ Lit $ keccak' (word256Bytes (fromIntegral (arrayNum `mod` 3))) + (offs `mod` 3))
                     -- random stuff
                     ,(1, pure $ Lit (maxBound :: W256))
                     ]

-- Generates an N-long buffer, all with the same value, at most 8 different ones
genConcreteBufSlot :: Int -> Gen (Expr Buf)
genConcreteBufSlot len = do
  b :: Word8 <- arbitrary
  pure $ ConcreteBuf $ BS.pack ([ 0 | _ <- [0..(len-2)]] ++ [b])

genStorageWrites :: Gen (Expr Storage)
genStorageWrites = do
  toSlot <- genSlot
  val <- genLit (maxBound :: W256)
  store <- frequency [ (3, pure $ AbstractStore (SymAddr "") Nothing)
                     , (2, genStorageWrites)
                     ]
  pure $ SStore toSlot val store

genWordArith :: Int -> Int -> Gen (Expr EWord)
genWordArith litFreq 0 = frequency
  [ (litFreq, fmap Lit arbitrary)
  , (1, oneof [ fmap Lit arbitrary ])
  ]
genWordArith litFreq sz = frequency
  [ (litFreq, fmap Lit arbitrary)
  , (20, frequency
    [ (20, Add <$> subWord <*> subWord)
    , (20, Sub <$> subWord <*> subWord)
    , (20, Mul <$> subWord <*> subWord)
    , (20, SEx <$> subWord <*> subWord)
    , (20, Xor <$> subWord <*> subWord)
    -- these reduce variability
    , (3 , Min  <$> subWord <*> subWord)
    , (3 , Div  <$> subWord <*> subWord)
    , (3 , SDiv <$> subWord <*> subWord)
    , (3 , Mod  <$> subWord <*> subWord)
    , (3 , SMod <$> subWord <*> subWord)
    , (3 , SHL  <$> subWord <*> subWord)
    , (3 , SHR  <$> subWord <*> subWord)
    , (3 , SAR  <$> subWord <*> subWord)
    , (3 , Or   <$> subWord <*> subWord)
    -- comparisons, reducing variability greatly
    , (1 , LEq  <$> subWord <*> subWord)
    , (1 , GEq  <$> subWord <*> subWord)
    , (1 , SLT  <$> subWord <*> subWord)
    , (1 , SGT  <$> subWord <*> subWord)
    , (1 , Eq   <$> subWord <*> subWord)
    , (1 , And  <$> subWord <*> subWord)
    , (1 , IsZero <$> subWord)
    -- Expensive below
    --(1,  liftM3 AddMod subWord subWord subWord
    --(1,  liftM3 MulMod subWord subWord subWord
    --(1,  liftM2 Exp subWord litWord
    ])
  ]
 where
   subWord = genWordArith (litFreq `div` 2) (sz `div` 2)

-- | An arithmetic expression shaped to trigger the abstraction lemmas and the
-- div/mod encoding, together with concrete values for all of its symbolic
-- variables. The generic expression generator almost never produces these
-- related terms. @kind@ is the shape family (or "combined"/"nested"), @parts@
-- the base shapes it was built from, @components@ their expressions.
data AbstractArithCase = AbstractArithCase
  { kind       :: String
  , parts      :: [String]
  , expr       :: Expr EWord
  , components :: [Expr EWord]
  , bindings   :: [(Text, W256)]
  }
  deriving Show

instance Arbitrary AbstractArithCase where
  arbitrary = genAbstractArithCase

genAbstractArithCase :: Gen AbstractArithCase
genAbstractArithCase = do
  AbstractArithCase kind parts e comps bs <- frequency
    [ (6, genBaseArithCase)
    , (2, combinedCase)
    , (2, nestedCase)
    ]
  -- the smart constructors put a literal factor first; the encoder also has to
  -- cope with the other order, which unsimplified input can have
  reorder <- frequency [(3, pure id), (1, pure swapMulOperands)]
  pure $ AbstractArithCase kind parts (reorder e) (fmap reorder comps) bs
  where
    swapMulOperands :: Expr a -> Expr a
    swapMulOperands = mapExpr $ \case
      Mul a b -> Mul b a
      e -> e

    -- sums/differences of several shapes over the same variables, so their
    -- lemmas and saturated terms meet in one query
    combinedCase = do
      first <- genBaseArithCase
      rest <- chooseInt (1, 2) >>= flip vectorOf genBaseArithCase
      combined <- foldM combine first.expr (fmap (.expr) rest)
      bs <- elements (fmap (.bindings) (first : rest))
      pure $ AbstractArithCase "combined" (concatMap (.parts) (first : rest)) combined
        (concatMap (.components) (first : rest)) bs
    combine x y = elements [Expr.add x y, Expr.sub x y, Sub x y]

    -- one shape substituted for a variable of another, e.g. a telescope whose
    -- factor is itself a division
    nestedCase = do
      outer <- genBaseArithCase
      inner <- genBaseArithCase
      name <- elements [arithAName, arithBName, arithCName]
      bs <- elements [outer.bindings, inner.bindings]
      let nested = substVar name inner.expr outer.expr
      pure $ AbstractArithCase "nested" (outer.parts <> inner.parts) nested [inner.expr, nested] bs

genBaseArithCase :: Gen AbstractArithCase
genBaseArithCase = oneof
  [ withBindings "commutativity" (Expr.mul arithA arithB) []
  , identityCase
  , let q = Div arithA arithB
    in withBindings "division-multiplication link" (Expr.add q (Expr.mul q arithB)) []
  , withBindings "multiplication monotonicity"
      (Expr.add (Expr.mul arithA arithC) (Expr.mul arithB arithC)) [nearVar arithBName arithAName]
  , withBindings "dividend monotonicity"
      (Expr.add (Div arithA arithC) (Div arithB arithC)) [nearVar arithBName arithAName]
  , withBindings "divisor monotonicity"
      (Expr.add (Div arithA arithB) (Div arithA arithC)) [nearVar arithCName arithBName]
  , withBindings "product division bound" (Div (Expr.mul arithA arithB) arithC)
      [nearVar arithBName arithCName, nearVar arithAName arithCName]
  , withBindings "divisor reused as factor"
      (Expr.add (Div arithA arithB) (Div (Expr.mul arithB arithC) (Lit 7))) []
  , constMulMonoCase
  , constCancelCase
  , nestedDivCase
  , fracReduceCase
  , ceilDivCase
  , telescopeCase
  , divStepCase
  , remCancelCase
  , withBindings "signed division and modulo"
      (Expr.add (SDiv arithA arithB) (SMod arithA arithB)) signedEdges
  , do
      divide <- elements [Div, SDiv]
      withBindings "shared dividend" (Add (divide arithA arithB) (divide arithA arithC)) signedEdges
  , do
      a <- genSmallFactor
      b <- genSmallFactor
      k <- chooseInteger (1, 2 * toInteger (min a b))
      let n = Mul (SEx (Lit 0) arithA) (SEx (Lit 0) arithB)
          d = And (Lit 127) arithC
          weighted = Add (Mul (Lit a) d) (Mul (Lit b) (Div n d))
      withBindings "weighted divisor range" (Div n (Div weighted (Lit (fromInteger k)))) signedEdges
  , do
      divide <- elements [Div, SDiv]
      k <- genSmallFactor
      l <- genSmallFactor
      let x = And (Lit 65535) arithA
          y = And (Lit 255) arithB
      withBindings "ratio comparison"
        (Add (divide (Mul (Lit k) x) y) (Add (divide (Mul y (Lit l)) x) (divide (Lit (k*l)) arithC))) signedEdges
  , do
      byte <- chooseInteger (0, 30)
      let cast = SEx (Lit (fromInteger byte))
          x = cast arithA
          y = cast arithB
          z = SEx (Lit (fromInteger (30 - byte))) arithC
      withBindings "signed multiplication order" (Add (SLT x y) (SLT (Mul x z) (Mul y z))) signedEdges
  , do
      cast <- optionalCast
      let q = cast (SDiv arithA arithB)
      withBindings "signed remainder bound" (Sub arithA (Mul q arithB)) signedEdges
  , do
      cast <- optionalCast
      let neg = cast . Sub (Lit 0)
      b <- elements [arithB, neg arithB]
      withBindings "multiplication by a negation" (Add (Mul arithA arithB) (Mul (neg arithA) b)) signedEdges
  , do
      op <- elements [Add, Sub]
      cast <- optionalCast
      let p = Mul arithA
      withBindings "multiplication linearity"
        (Add (p (cast (op arithB arithC))) (op (p arithB) (p arithC))) signedEdges
  , do
      k <- genSmallFactor
      d <- genSmallFactor
      let x = SEx (Lit 3) arithA
          q = SEx (Lit 7) (SDiv x (Lit d))
      e <- elements [ Sub (SDiv (Mul (Lit k) x) (Lit d)) (Mul (Lit k) q)
                    , Sub (SDiv (Lit k) q) (SDiv (Lit (k*d)) x) ]
      withBindings "roundoff bound" e signedEdges
  , do
      n <- Lit . fromInteger <$> chooseInteger (1, 255)
      d <- Lit <$> genSmallFactor
      q <- elements [Div arithB d, SAR n arithB, SHR n arithB]
      cast <- optionalCast
      withBindings "product of a quotient" (Sub (Mul arithA arithB) (Mul arithA (cast q))) signedEdges
  , withBindings "unsigned modulo" (Mod (Expr.mul arithA arithB) arithC) []
  , withBindings "mulmod" (MulMod arithA arithB arithC) [zeroModulus]
  , withBindings "mulmod max modulus" (MulMod arithA arithB (Lit maxBound)) []
  , do
      y <- elements [arithB, Lit 3, Lit 100]
      f <- if y == arithB then pure y else elements [y, arithB]
      q <- elements [Div arithA y, Sub (Div arithA y) arithC]
      (a, b) <- elements [(q, f), (f, q)]
      withBindings "quotient mulmod collapse" (MulMod a b (Lit maxBound)) [atModulus]
  , withBindings "div-mod identity"
      (Expr.add (Expr.mul (Div arithA arithB) arithB) (Mod arithA arithB)) []
  , withBindings "round-trip conditional"
      (Div (Expr.mul (ITE (Eq arithA (Lit 1)) (Div (Expr.mul arithA arithB) arithC) (Lit 100)) arithC) arithB) []
  , do
      coeff <- genArithConst
      withBindings "constant-factor round-trip"
        (Div (Expr.mul (Div (Expr.mul (Lit coeff) arithA) arithB) arithB) (Lit coeff))
        [nearOverflow arithAName coeff]
  , shiftDividendCase
  , pow2DividendCase
  , congruenceCase "signed division congruence" SDiv
  , congruenceCase "signed modulo congruence" SMod
  , congruenceCase "unsigned modulo congruence" Mod
  , divisorCongruenceCase "signed division divisor congruence" SDiv
  , divisorCongruenceCase "signed modulo divisor congruence" SMod
  ]
  where
    optionalCast = do
      byte <- chooseInteger (0, 31)
      elements [id, SEx (Lit (fromInteger byte))]

    withBindings shape e adjust = do
      bs <- genArithBindings
      bs' <- foldr (=<<) (pure bs) adjust
      pure $ AbstractArithCase shape [shape] e [e] bs'

    -- A divisor of 2^256-1 makes the quotient product reach the modulus.
    atModulus bs = frequency
      [ (2, pure bs)
      , (1, do
          d <- elements [1, 3, 5, 15, 17, 255, 257, 65537]
          pure $ replaceBinding arithAName maxBound $ replaceBinding arithBName d
               $ replaceBinding arithCName 0 bs)
      ]

    zeroModulus bs = frequency
      [ (3, pure bs)
      , (1, pure $ replaceBinding arithCName 0 bs)
      ]

    identityCase = do
      identity <- elements [0, 1]
      withBindings "zero/one identity" (Expr.mul arithA arithB)
        [pure . replaceBinding arithBName identity]

    constMulMonoCase = do
      coeff <- genArithConst
      withBindings "constant multiplication monotonicity"
        (Expr.add (Expr.mul (Lit coeff) arithA) (Expr.mul (Lit coeff) arithB))
        [nearOverflow arithAName coeff, nearVar arithBName arithAName]

    constCancelCase = do
      divisor <- genArithConst
      factor <- genSmallFactor
      let coeff = divisor * factor
      withBindings "constant cancellation" (Div (Expr.mul (Lit coeff) arithA) (Lit divisor))
        [nearOverflow arithAName coeff]

    nestedDivCase = do
      divisor1 <- genArithConst
      divisor2 <- genArithConst
      withBindings "nested division"
        (Div (Div (Expr.mul arithA arithB) (Lit divisor1)) (Lit divisor2)) []

    fracReduceCase = do
      coeff <- genArithConst
      factor <- genSmallFactor
      let divisor = coeff * factor
      withBindings "fraction reduction" (Div (Expr.mul (Lit coeff) arithA) (Lit divisor))
        [nearOverflow arithAName coeff]

    ceilDivCase = do
      base <- genArithConst
      factor <- genSmallFactor
      (shape, coeff, divisor) <- elements
        [ ("ceil-div cancellation", base * factor, base)
        , ("ceil-div fraction reduction", base, base * factor) ]
      withBindings shape
        (Expr.add (Lit 1) (Div (Sub (Expr.mul (Lit coeff) arithA) (Lit 1)) (Lit divisor)))
        [nearOverflow arithAName coeff, nearValue arithAName 1]

    telescopeCase = do
      divisor <- genArithConst
      factor <- genSmallFactor
      let step = divisor * factor
          full = Div (Expr.mul arithA arithB) (Lit divisor)
          stepped = Div (Expr.mul arithA (Sub arithB (Lit step))) (Lit divisor)
      withBindings "scaled-product telescope" (Sub full stepped) [nearValue arithBName step]

    -- ceilDiv's (a - k)/c next to a/c, with a around k and c around zero
    divStepCase = do
      step <- frequency [(3, pure 1), (1, genSmallNonZero)]
      let lower = Div (Sub arithA (Lit step)) arithC
          upper = Div arithA arithC
      e <- elements [Sub upper lower, Expr.add (Lit 1) lower, Sub (Expr.add (Lit 1) lower) upper]
      withBindings "dividend step" (Expr.add e upper)
        [nearValue arithAName step, nearValue arithCName 1]

    -- a multiple of a literal plus less than it, divided by the literal, near where it overflows
    remCancelCase = do
      divisor <- frequency [(3, genArithConst), (1, (10 ^) <$> chooseInteger (1, 27))]
      r <- elements [0, 1, divisor - 1, divisor, divisor + 1]
      withBindings "remainder cancellation"
        (Div (Add (Lit r) (Expr.mul (Lit divisor) arithA)) (Lit divisor))
        [nearValue arithAName ((maxBound - r) `div` divisor)]

    -- dividend a left shift, divisor around 2^k: the div/mod shift bounds
    shiftDividendCase = do
      -- a shift of 256 or more empties the dividend, and 2^k wraps to zero
      k <- frequency [(6, chooseInteger (0, 16)), (2, chooseInteger (0, 255)), (1, chooseInteger (256, 300))]
      op <- elements [Div, SDiv]
      withBindings "shift-dividend division" (op (SHL (Lit (fromInteger k)) arithA) arithB)
        [nearValue arithBName (2 ^ k)]

    pow2DividendCase = do
      k <- chooseInteger (1, 255)
      m <- genSmallNonZero
      withBindings "power-of-two dividend" (Div (Lit (m * 2 ^ k)) arithA)
        [nearValue arithAName (2 ^ k)]

    -- two ops of one kind whose operands can have equal magnitudes: congruence links
    congruenceCase shape op =
      withBindings shape (Expr.add (op arithA arithB) (op arithC arithB)) $
        (\bs -> do
            sameMagnitude <- elements [id, negate]
            pure $ replaceBinding arithCName (sameMagnitude (lookupBinding arithAName bs)) bs)
        : signedEdges

    -- same, with the divisor negated: the sign of the result then depends on
    -- which operand the op takes it from
    divisorCongruenceCase shape op =
      withBindings shape (Expr.add (op arithA arithB) (op arithA arithC)) $
        (\bs -> do
            sameMagnitude <- elements [id, negate]
            pure $ replaceBinding arithCName (sameMagnitude (lookupBinding arithBName bs)) bs)
        : signedEdges

    -- |2^255| wraps to 2^255, and 2^255 / -1 overflows
    signedEdges = [nearValue arithAName (2 ^ (255 :: Int)), nearValue arithBName maxBound]

arithAName, arithBName, arithCName :: Text
arithAName = T.pack "abstract_arith_a"
arithBName = T.pack "abstract_arith_b"
arithCName = T.pack "abstract_arith_c"

arithA, arithB, arithC :: Expr EWord
arithA = Var arithAName
arithB = Var arithBName
arithC = Var arithCName

genArithBindings :: Gen [(Text, W256)]
genArithBindings = mapM genBinding [arithAName, arithBName, arithCName]
  where
    genBinding name = do
      value <- genArithValue
      pure (name, value)

-- Small values exercise active lemma guards often; boundary values exercise
-- the overflow (2^128), sign (2^255) and zero-divisor guards.
genArithValue :: Gen W256
genArithValue = frequency
  [ (8, fromInteger <$> chooseInteger (0, 0xffff))
  , (2, negate . fromInteger <$> chooseInteger (1, 0xffff))
  , (3, elements [0, 1, 2, 2 ^ (128 :: Int) - 1, 2 ^ (128 :: Int), 2 ^ (128 :: Int) + 1
                 , 2 ^ (255 :: Int) - 1, 2 ^ (255 :: Int), 2 ^ (255 :: Int) + 1, maxBound - 1, maxBound])
  , (1, arbitrary)
  ]

-- Constants for the constant-lemma shapes: small, decimal scaling factors, or
-- near a power of two, so products of two constants can reach 2^256.
genArithConst :: Gen W256
genArithConst = frequency
  [ (6, genSmallNonZero)
  , (2, (10 ^) <$> chooseInteger (1, 27))
  , (1, chooseInteger (1, 255) >>= \k -> elements [2 ^ k - 1, 2 ^ k, 2 ^ k + 1])
  ]

genSmallNonZero :: Gen W256
genSmallNonZero = fromInteger <$> chooseInteger (1, 1000)

genSmallFactor :: Gen W256
genSmallFactor = fromInteger <$> chooseInteger (2, 1000)

-- Usually, move a binding to within one of a guard bound.
nearValue :: Text -> W256 -> [(Text, W256)] -> Gen [(Text, W256)]
nearValue name bound bs = do
  delta <- elements [Nothing, Just (-1), Just 0, Just 1]
  pure $ maybe bs (\d -> replaceBinding name (bound + d) bs) delta

-- Usually, move a binding to where its product with coeff starts to overflow.
-- A product of two constants can wrap to a zero coeff, which never overflows.
nearOverflow :: Text -> W256 -> [(Text, W256)] -> Gen [(Text, W256)]
nearOverflow name coeff
  | coeff == 0 = pure
  | otherwise = nearValue name (maxBound `div` coeff)

-- Usually, move a binding to within one of another binding.
nearVar :: Text -> Text -> [(Text, W256)] -> Gen [(Text, W256)]
nearVar name other bs = nearValue name (lookupBinding other bs) bs

lookupBinding :: Text -> [(Text, W256)] -> W256
lookupBinding name bs = case lookup name bs of
  Just value -> value
  Nothing -> internalError $ "missing arithmetic binding: " <> show name

replaceBinding :: Text -> W256 -> [(Text, W256)] -> [(Text, W256)]
replaceBinding name value = fmap $ \(key, oldValue) ->
  if key == name then (key, value) else (key, oldValue)

substVar :: Text -> Expr EWord -> Expr EWord -> Expr EWord
substVar name replacement = mapExpr go
  where
    go :: Expr a -> Expr a
    go (Var n) | n == name = replacement
    go e = e

genEnd :: Int -> Gen (Expr End)
genEnd 0 = oneof
  [ fmap (Failure mempty mempty . UnrecognizedOpcode) arbitrary
  , pure $ Failure mempty mempty IllegalOverflow
  , pure $ Failure mempty mempty SelfDestruction
  ]
genEnd sz = oneof
  [ Failure <$> subProp <*> (pure mempty) <*> (fmap Revert subBuf)
  , Success <$> subProp <*> (pure mempty) <*> subBuf <*> arbitrary
  -- TODO Partial
  ]
  where
    subBuf = defaultBuf (sz `div` 2)
    subProp = genProps False (sz `div` 2)

-- | Subterms with their tree sizes, so that larger terms built from them share subterms
data Pool = Pool
  { pWords  :: [(Int, Expr EWord)]
  , pBufs   :: [(Int, Expr Buf)]
  , pStores :: [(Int, Expr Storage)]
  , pBytes  :: [(Int, Expr Byte)]
  , pAddrs  :: [Expr EAddr]
  }

poolVars :: [Text]
poolVars = ["esc_word_a", "esc_word_b", "esc_word_c"]

-- | Values that an offset, a size or a sum of the two carries past 2^256 (or past the sign bit)
genWrapValue :: Gen W256
genWrapValue = frequency
  [ (6, negate . fromInteger <$> chooseInteger (1, 100))
  , (1, (\d -> negate (Expr.maxBytes + 50 - fromInteger d)) <$> chooseInteger (0, 100))
  -- never just below maxBytes: the simplifier would materialize a buffer of that size
  , (1, (\d -> Expr.maxBytes + fromInteger d) <$> chooseInteger (0, 100))
  , (2, (\d -> 2 ^ (255 :: Int) + 50 - fromInteger d) <$> chooseInteger (0, 100))
  ]

-- | Sharing makes the tree size exponential in the depth, so entries above @cap@ are dropped
genPool :: Int -> Int -> Gen Pool
genPool steps cap = do
  lits <- (<>) <$> vectorOf 2 (fmap Lit arbitrary) <*> vectorOf 3 (Lit <$> genWrapValue)
  keys <- vectorOf 3 genStorageKey
  env <- elements [Origin, Coinbase, Timestamp, BlockNumber, PrevRandao, GasLimit, ChainId, BaseFee, TxValue]
  buf <- ConcreteBuf <$> resize 40 arbitrary
  store <- ConcreteStore . Map.fromList <$> listOf ((,) <$> (fromIntegral <$> chooseInt (0, 20)) <*> arbitrary)
  byte <- LitByte <$> arbitrary
  let leaf x = (1, x)
      seed = Pool
        { pWords = fmap leaf $ [Lit 0, Lit 1, Lit 32, Lit Expr.maxLit, env, Gas "esc_gas" 0, Gas "esc_gas" 1] <> fmap Var poolVars <> lits <> keys
        , pBufs = fmap leaf [ConcreteBuf "", AbstractBuf "esc_buf_a", AbstractBuf "esc_buf_b", buf]
        , pStores = fmap leaf [AbstractStore (SymAddr "esc_addr_a") Nothing, AbstractStore (SymAddr "esc_addr_a") (Just 1), AbstractStore (LitAddr 0x1234) Nothing, store]
        , pBytes = fmap leaf [LitByte 0, LitByte 0xff, byte]
        , pAddrs = [SymAddr "esc_addr_a", SymAddr "esc_addr_b", LitAddr 0x1234]
        }
  foldM (\p _ -> growPool cap p) seed [1 .. steps]

growPool :: Int -> Pool -> Gen Pool
growPool cap p = frequency
  [ (10, (\x -> p { pWords = keep x p.pWords }) <$> word)
  , (3, (\x -> p { pBufs = keep x p.pBufs }) <$> buf)
  , (3, (\x -> p { pStores = keep x p.pStores }) <$> (n3 SStore <$> w <*> w <*> s))
  , (2, (\x -> p { pBytes = keep x p.pBytes }) <$> oneof [n2 IndexWord <$> w <*> w, n2 ReadByte <$> idx <*> b])
  ]
  where
    keep :: (Int, a) -> [(Int, a)] -> [(Int, a)]
    keep x xs = if fst x <= cap then x : xs else xs
    w = elements p.pWords
    b = elements p.pBufs
    s = elements p.pStores
    y = elements p.pBytes
    a = (\x -> (1, x)) <$> elements p.pAddrs
    -- literal offsets are small or wrap around 2^256: the simplifier materializes concrete
    -- buffers up to a literal one
    idx = frequency
      [ (5, (\n -> (1, Lit (fromIntegral n))) <$> chooseInt (0, 100))
      , (3, (\x -> (1, Lit x)) <$> genWrapValue)
      , (2, n2 And (1, Lit 0x3ff) <$> w)
      , (1, n2 Sub <$> w <*> ((\n -> (1, Lit (fromIntegral n))) <$> chooseInt (1, 64)))
      , (1, w)
      ]
    size = frequency
      [ (5, (\n -> (1, Lit (fromIntegral n))) <$> chooseInt (0, 100))
      , (1, (\x -> (1, Lit x)) <$> genWrapValue)
      , (1, w)
      ]
    n1 f (sx, x) = (1 + sx, f x)
    n2 f (sx, x) (sy, x') = (1 + sx + sy, f x x')
    n3 f (sx, x) (sy, x') (sz, x'') = (1 + sx + sy + sz, f x x' x'')
    word = frequency
      [ (12, n2 <$> elements
          [ Add, Sub, Mul, Div, SDiv, Mod, SMod, Exp, SEx, Min, Max, LT, GT, LEq, GEq, SLT, SGT, Eq
          , And, Or, Xor, SHL, SHR, SAR ] <*> w <*> w)
      , (3, n1 <$> elements [IsZero, Not, CLZ] <*> w)
      , (2, n3 <$> elements [AddMod, MulMod, ITE] <*> w <*> w <*> w)
      , (2, n1 Keccak <$> b)
      , (1, n1 BufLength <$> b)
      , (3, n2 ReadWord <$> idx <*> b)
      , (3, n2 SLoad <$> w <*> s)
      , (1, n2 EqByte <$> y <*> y)
      , (1, (\ys -> (1 + sum (fmap fst ys), joinBytesFromList (fmap snd ys))) <$> vectorOf 32 y)
      , (1, oneof [n1 BlockHash <$> w, n1 WAddr <$> a, n1 Balance <$> a, n1 CodeSize <$> a, n1 CodeHash <$> a])
      ]
    buf = oneof
      [ n3 WriteWord <$> idx <*> w <*> b
      , n3 WriteByte <$> idx <*> y <*> b
      , (\(s1, so) (s2, d) (s3, sz) (s4, src) (s5, dst) -> (1 + s1 + s2 + s3 + s4 + s5, CopySlice so d sz src dst))
          <$> idx <*> idx <*> size <*> b <*> b
      ]

genPoolProp :: Pool -> Int -> Gen Prop
genPoolProp p 0 = elements [PEq, PLT, PGT, PLEq, PGEq] <*> w <*> w
  where w = snd <$> elements p.pWords
genPoolProp p depth = oneof
  [ genPoolProp p 0
  , PNeg <$> sub
  , elements [PAnd, POr, PImpl] <*> sub <*> sub
  ]
  where sub = genPoolProp p (depth - 1)

genPoolEnd :: Pool -> Gen (Expr End)
genPoolEnd p = oneof
  [ Failure <$> props <*> pure mempty <*> (Revert <$> b)
  , Success <$> props <*> pure mempty <*> b <*> (Map.fromList <$> resize 2 (listOf ((,) <$> elements p.pAddrs <*> contract)))
  ]
  where
    b = snd <$> elements p.pBufs
    s = snd <$> elements p.pStores
    props = resize 3 (listOf (genPoolProp p 1))
    contract = C <$> code <*> s <*> s <*> (snd <$> elements p.pWords) <*> arbitrary
    code = oneof
      [ UnknownCode <$> elements p.pAddrs
      , InitCode <$> resize 8 arbitrary <*> b
      , RuntimeCode . ConcreteRuntimeCode <$> resize 8 arbitrary
      , RuntimeCode . SymbolicRuntimeCode . V.fromList <$> resize 4 (listOf (snd <$> elements p.pBytes))
      ]

-- | A handful of terms of every type, all cut from one 'Pool' so they overlap heavily
data SharedTerms = SharedTerms
  { words  :: [Expr EWord]
  , bufs   :: [Expr Buf]
  , stores :: [Expr Storage]
  , bytes  :: [Expr Byte]
  , props  :: [Prop]
  , ends   :: [Expr End]
  }

-- the property that fails prints the offending term
instance Show SharedTerms where
  show t = "<SharedTerms: " <> show (length t.words) <> " words>"

instance Arbitrary SharedTerms where
  arbitrary = sized $ \sz -> do
    p <- genPool (10 + sz) 300
    let pick n xs = take n . fmap snd <$> shuffle xs
    SharedTerms
      <$> pick 12 p.pWords
      <*> pick 6 p.pBufs
      <*> pick 6 p.pStores
      <*> pick 6 p.pBytes
      <*> vectorOf 6 (genPoolProp p 2)
      <*> vectorOf 3 (genPoolEnd p)

-- | A word that depends on one or two symbolic subterms only through a few values, with path
-- conditions that may bound them, for 'Expr.enumerateViaSmallSubterm'. It may hash them as
-- (nested) mapping slots do.
data SmallRange = SmallRange Int [Prop] (Expr EWord)
  deriving (Show)

instance Arbitrary SmallRange where
  arbitrary = do
    two <- arbitrary
    limit <- if two then chooseInt (16, 100) else chooseInt (1, 40)
    (base, atom) <- genAtom two limit "x"
    (base2, atom2) <- genAtom two limit "z"
    let atoms = if two then [atom, atom2] else [atom]
    e <- frequency $ [(3, genOver atoms 3), (2, genMapSlot atoms 2)]
      <> [(2, elements [Add, Mul, Xor, LT] <*> genOver [atom] 2 <*> genOver [atom2] 2) | two]
    props <- chooseInt (0, 4) >>= \n ->
      replicateM n (genBound (fromIntegral limit + 8) ([base, atom, atom, Var "x"] <> [t | length atoms > 1, t <- [base2, atom2]]))
    pure $ SmallRange limit props e
    where
      -- with two atoms, mostly narrow ones, so that their combinations fit in the limit
      genAtom :: Bool -> Int -> Text -> Gen (Expr EWord, Expr EWord)
      genAtom two limit v = do
        base <- elements [Var v, Add (Var v) (Lit 7), Mul (Lit 3) (Var v), SHR (Lit 8) (Var v)
                         , Not (Var v), SAR (Lit 4) (Var v), BufLength (AbstractBuf (v <> "b")), TxValue]
        atom <- frequency $
          [ (2, pure base)
          , (2, Mod base . Lit <$> genEdge 1 (fromIntegral limit + 2))
          , (2, (\m -> And (Lit m) base) <$> genEdge 0 (fromIntegral limit * 2))
          , (1, (\k -> SHR (Lit k) base) <$> genEdge 250 256)
          ] <> [ (8, (\m -> And (Lit m) base) <$> elements [1, 3, 7]) | two ]
            <> [ (4, Mod base . Lit <$> elements [2, 3, 5]) | two ]
        pure (base, atom)
      genOver :: [Expr EWord] -> Int -> Gen (Expr EWord)
      genOver atoms 0 = frequency [(3, elements atoms), (1, Lit <$> genEdge 0 40), (1, pure (Var "y"))]
      genOver atoms n = let sub = genOver atoms (n - 1) in frequency
        [ (2, genOver atoms 0)
        , (1, Add <$> sub <*> sub), (1, Sub <$> sub <*> sub), (1, Mul <$> sub <*> sub)
        , (1, Div <$> sub <*> sub), (1, Mod <$> sub <*> sub), (1, And <$> sub <*> sub)
        , (1, SHL <$> sub <*> sub), (1, Eq <$> sub <*> sub), (1, LT <$> sub <*> sub)
        , (1, IsZero <$> sub), (1, ITE <$> sub <*> sub <*> sub)
        ]
      -- keccak(key . idx), with the key over the atoms, possibly hashing a nested slot as idx
      genMapSlot :: [Expr EWord] -> Int -> Gen (Expr EWord)
      genMapSlot atoms n = do
        key <- frequency [(2, elements atoms), (1, genOver atoms 1)]
        idx <- if n > 1 then frequency [(1, Lit <$> genEdge 0 3), (2, genMapSlot atoms (n - 1))] else Lit <$> genEdge 0 3
        off <- elements [0, 0x40]
        let mem = WriteWord (Lit (off + 32)) idx (WriteWord (Lit off) key (ConcreteBuf ""))
        elements [ Keccak (WriteWord (Lit 0) key (WriteWord (Lit 32) idx (ConcreteBuf "")))
                 , Keccak (CopySlice (Lit off) (Lit 0) (Lit 64) mem (ConcreteBuf "")) ]
      genBound :: W256 -> [Expr EWord] -> Gen Prop
      genBound hi ts = do
        t <- elements ts
        c <- Lit <$> genEdge 0 hi
        frequency
          [ (2, pure (PLEq t c)), (2, pure (PLT t c)), (2, pure (PLEq c t)), (2, pure (PLT c t))
          , (1, pure (PEq c t)), (1, pure (PEq t c)), (4, pure (PNeg (PEq c t)))
          , (1, pure (PEq (Lit 0) (Xor c t))), (2, pure (PNeg (PEq (Lit 0) (Xor t c))))
          , (1, pure (PGEq t c)), (1, PAnd <$> genBound hi ts <*> genBound hi ts)
          ]
      -- mostly in range, sometimes at the edges of the word
      genEdge :: W256 -> W256 -> Gen W256
      genEdge lo hi = frequency
        [ (8, fromIntegral <$> chooseInteger (toInteger lo, toInteger hi))
        , (1, elements [0, 1, Expr.maxLit - 1, Expr.maxLit])
        ]
