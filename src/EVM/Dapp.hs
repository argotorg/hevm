module EVM.Dapp where

import EVM.ABI
import EVM.Solidity
import EVM.Types
import EVM.Expr (maybeLitByteSimp, maybeLitWordSimp)

import Control.Applicative ((<|>))
import Control.Arrow ((>>>), second)
import Data.ByteString (ByteString)
import Data.ByteString qualified as BS
import Data.List (find, sortOn)
import Data.Map (Map)
import Data.Map qualified as Map
import Data.Maybe (isJust)
import Data.Sequence qualified as Seq
import Data.Text (Text, pack)
import Data.Text.Encoding (encodeUtf8)
import Data.Vector qualified as V
import Data.Word (Word8)
import Optics.Core

data DappInfo = DappInfo
  { root       :: FilePath
  , solcByName :: Map Text SolcContract
  , solcByHash :: Map W256 (CodeType, SolcContract)
  , solcByCode :: [(Code, SolcContract)] -- for contracts with `immutable` vars.
  , sources    :: SourceCache
  , abiMap     :: Map FunctionSelector Method
  , eventMap   :: Map W256 Event
  , errorMap   :: Map W256 SolError
  }

-- | bytecode modulo immutables, to identify contracts
data Code = Code
  { raw :: ByteString
  , immutableLocations :: [Reference]
  }
  deriving Show

data DappContext = DappContext
  { info :: DappInfo
  , contracts :: Map (Expr EAddr) Contract
  , labels :: Map Addr Text
  }

data TestMethodInfo = TestMethodInfo
  { contract :: SolcContract
  , methodSignature :: Sig
  }

type TestMethodFilter = TestMethodInfo -> Bool

dappInfo :: FilePath -> BuildOutput -> DappInfo
dappInfo root (BuildOutput (Contracts cs) sources) =
  let
    solcs = Map.elems cs
    immutables = filter ((/=) mempty . (.immutableReferences)) solcs

  in DappInfo
    { root = root
    , sources = sources
    , solcByName = cs
    , solcByHash =
        let
          f g k = Map.fromList [(g x, (k, x)) | x <- solcs]
        in
          mappend
           (f (.runtimeCodehash)  Runtime)
           (f (.creationCodehash) Creation)
      -- contracts with immutable locations can't be id by hash
    , solcByCode =
      [(Code x.runtimeCode (concat $ Map.elems x.immutableReferences), x) | x <- immutables]
      -- Sum up the ABI maps from all the contracts.
    , abiMap   = mconcat (map (.abiMap) solcs)
    , eventMap = mconcat (map (.eventMap) solcs)
    , errorMap = mconcat (map (.errorMap) solcs)
    }

emptyDapp :: DappInfo
emptyDapp = dappInfo "" mempty

-- Unit tests are detected by searching within abi methods
-- in a contract with the "IS_TEST()" abi marker.

unitTestMarkerAbi :: FunctionSelector
unitTestMarkerAbi = abiKeccak (encodeUtf8 "IS_TEST()")

mkSig :: Method -> Sig
mkSig method = Sig method.name argtypes
  where
    argtypes = snd <$> method.inputs

findUnitTests :: TestMethodFilter -> SolcContract -> [Sig]
findUnitTests methodFilter c = if isTestContract c then contractMethodsFiltered methodFilter c else []
  where
    isTestContract c' = not (BS.null c'.runtimeCode) && (isJust $ Map.lookup unitTestMarkerAbi c'.abiMap)

contractMethodsFiltered :: TestMethodFilter -> SolcContract -> [Sig]
contractMethodsFiltered testMethodFilter c = filter (\sig -> testMethodFilter (TestMethodInfo c sig)) $ contractMethods c

contractMethods :: SolcContract -> [Sig]
contractMethods =
  (.abiMap)
  >>> Map.elems
  >>> map mkSig

traceSrcMap :: DappInfo -> Trace -> Maybe SrcMap
traceSrcMap dapp trace = srcMap dapp trace.contract trace.opIx

srcMap :: DappInfo -> Contract -> Int -> Maybe SrcMap
srcMap dapp contr opIndex = do
  sol <- findSrc contr dapp
  case contr.code of
    UnknownCode _ -> Nothing
    InitCode _ _ ->
     Seq.lookup opIndex sol.creationSrcmap
    RuntimeCode _ ->
      Seq.lookup opIndex sol.runtimeSrcmap

findSrc :: Contract -> DappInfo -> Maybe SolcContract
findSrc c dapp = byHash <|> lookupCode c.code dapp
  where
    byHash = do
      hash <- maybeLitWordSimp c.codehash
      snd <$> Map.lookup hash dapp.solcByHash


lookupCode :: ContractCode -> DappInfo -> Maybe SolcContract
lookupCode (UnknownCode _) _ = Nothing
lookupCode (InitCode c _) a =
  snd <$> Map.lookup (keccak' (stripBytecodeMetadata c)) a.solcByHash
lookupCode (RuntimeCode (ConcreteRuntimeCode c)) a =
  case snd <$> Map.lookup (keccak' (stripBytecodeMetadata c)) a.solcByHash of
    Just x -> pure x
    Nothing -> snd <$> find (compareCode c . fst) a.solcByCode
lookupCode (RuntimeCode (SymbolicRuntimeCode c)) a =
  let bytes = V.map maybeLitByteSimp c
  in case traverse id (V.toList bytes) of
    Just bs -> lookupCode (RuntimeCode (ConcreteRuntimeCode (BS.pack bs))) a
    Nothing -> snd <$> find (matchesTemplate (V.length bytes) (bytes V.!) . fst) a.solcByCode

compareCode :: ByteString -> Code -> Bool
compareCode raw = matchesTemplate (BS.length raw) (Just . BS.index raw)

-- Unknown bytes are allowed only inside the compiler's immutable references.
matchesTemplate :: Int -> (Int -> Maybe Word8) -> Code -> Bool
matchesTemplate size byteAt (Code template refs) =
  size == BS.length template && matchFrom 0 (sortOn (.start) refs)
  where
    matches start end = all (\i -> byteAt i == Just (BS.index template i)) [start .. end - 1]
    matchFrom pos [] = matches pos size
    matchFrom pos (Reference start len : rest) =
      start >= 0 && start <= size && len >= 0 && len <= size - start
      && matches pos start && matchFrom (max pos (start + len)) rest

showTraceLocation :: DappInfo -> Trace -> Either Text Text
showTraceLocation dapp trace =
  case traceSrcMap dapp trace of
    Nothing -> Left "<no source map>"
    Just sm ->
      case srcMapCodePos dapp.sources sm of
        Just (fileName, lineIx) ->
          Right (pack fileName <> ":" <> pack (show lineIx))
        -- srcmap points to a file not in the source cache (e.g. compiler-
        -- generated panic handler).  Walk backwards through the contract's
        -- srcmap to find the nearest entry with a valid source location —
        -- this typically resolves to the assert/require that triggered the
        -- error.
        Nothing ->
          case fallbackSrcPos dapp trace of
            Just (fileName, lineIx) ->
              Right (pack fileName <> ":" <> pack (show lineIx))
            Nothing -> Left "<source not found>"

-- | Walk backwards from the current opIx to find the nearest srcmap entry
-- whose file index exists in the source cache.
fallbackSrcPos :: DappInfo -> Trace -> Maybe (FilePath, Int)
fallbackSrcPos dapp trace = do
  sol <- findSrc trace.contract dapp
  let srcmaps = case trace.contract.code of
        InitCode _ _ -> sol.creationSrcmap
        RuntimeCode _ -> sol.runtimeSrcmap
        UnknownCode _ -> mempty
  go (trace.opIx - 1) srcmaps
  where
    go i srcmaps
      | i < 0     = Nothing
      | otherwise = case Seq.lookup i srcmaps >>= srcMapCodePos dapp.sources of
          Just pos -> Just pos
          Nothing  -> go (i - 1) srcmaps

srcMapCodePos :: SourceCache -> SrcMap -> Maybe (FilePath, Int)
srcMapCodePos cache sm =
  fmap (second f) $ cache.files ^? ix sm.file
  where
    f v = BS.count 0xa (BS.take sm.offset v) + 1

srcMapCode :: SourceCache -> SrcMap -> Maybe ByteString
srcMapCode cache sm =
  fmap f $ cache.files ^? ix sm.file
  where
    f (_, v) = BS.take (min 80 sm.length) (BS.drop sm.offset v)
