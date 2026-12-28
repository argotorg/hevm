{-# LANGUAGE ImplicitParams #-}

module EVM.ConcreteExecution.PrecompileTests (tests) where

import Control.Concurrent.Async (forConcurrently_)
import Control.Monad (forM_)
import Control.Monad.ST (stToIO)
import Control.Monad.State.Strict (execStateT, runStateT)
import Data.ByteString (ByteString)
import Data.ByteString qualified as BS
import EVM qualified
import EVM.Effects qualified as Effects
import EVM.Precompiled (execute)
import EVM.Test.Helpers (hex)
import EVM.Types
import Test.Tasty
import Test.Tasty.HUnit

-- EELS tests/cancun/eip4844_blobs/test_point_evaluation_precompile.py, mainnet_1.
mainnetProof :: ByteString
mainnetProof = hex $
  "018156b94fe9735e573bab36dad05d60feb720d424ccd20aaf719343c31e4246" <>
  "019123bcb9d06356701f7be08b4494625b87a7b02edc566126fb81f6306e915f" <>
  "6c2eb1e94c2532935b8465351ba1bd88eabe2b3fa1aadff7d1cd816e8315bd38" <>
  "a9546d41993e10df2a7429b8490394ea9ee62807bae6f326d1044a51581306f58d4b9dfd5931e044688855280ff3799e" <>
  "a2ea83d9391e0ee42e0c650acc7a1f842a7d385189485ddb4fd54ade3d9fd50d608167dca6c776aad4b8ad5c20691bfe"

scalarModulus :: W256
scalarModulus = 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001

pointEvaluationResult :: ByteString
pointEvaluationResult = word256Bytes 4096 <> word256Bytes scalarModulus

zeroProof :: W256 -> W256 -> ByteString
zeroProof z y =
  let infinity = BS.cons 0xc0 (BS.replicate 47 0)
  in hex "010657f37554c781402a22917dee2f75def7ab966d7b770905398eba3c444014" <>
     word256Bytes z <> word256Bytes y <> infinity <> infinity

tests :: TestTree
tests = testGroup "Native precompiles" [pointEvaluation, dispatch]

pointEvaluation :: TestTree
pointEvaluation = testGroup "EIP-4844 point evaluation"
  [ testCase "concurrent setup and verification" $
      forConcurrently_ [1..16] $ \z ->
        execute 0x0a (zeroProof z 0) 64 @?= Just pointEvaluationResult
  , testCase "nontrivial mainnet proof" $
      execute 0x0a mainnetProof 64 @?= Just pointEvaluationResult
  , testCase "canonical scalars, versioned hash, proof and exact sizes" $ do
      execute 0x0a (zeroProof (scalarModulus - 1) 0) 64 @?= Just pointEvaluationResult
      forM_ [ zeroProof scalarModulus 0, zeroProof 0 scalarModulus, zeroProof 0 1
            , BS.cons 2 (BS.drop 1 mainnetProof), hex "0100" <> BS.drop 2 mainnetProof
            , BS.take 144 mainnetProof <> BS.drop 96 (BS.take 144 mainnetProof)
            , BS.init mainnetProof, BS.snoc mainnetProof 0
            ] $ \input -> execute 0x0a input 64 @?= Nothing
      forM_ [63, 65] $ \size -> execute 0x0a mainnetProof size @?= Nothing
  ]

dispatch :: TestTree
dispatch = testGroup "Dispatch"
  [ testCase "gas boundaries, returndata and output memory" $ do
      let sentinel = BS.replicate 288 0xab
          check op input forwarded charged limit expected = do
            vm :: VM Concrete <- stToIO $ EVM.makeVm (EVM.defaultVMOpts @Concrete) { gas = 100000 }
            let ?op = 0xfa
            let invoke = do
                  setMemoryExpression (ConcreteBuf (sentinel <> input))
                  EVM.executePrecompile op forwarded (Lit 288) (Lit (fromIntegral (BS.length input)))
                    (Lit 0) (Lit (fromIntegral limit)) []
                  EVM.readMemory (Lit 0) (Lit 288)
            (memory, result) <- stToIO $ runStateT invoke
              vm { state = vm.state { returndata = ConcreteBuf "stale" } }
            result.state.gas @?= 100000 - charged
            result.state.stack @?= [maybe 0 (const 1) expected]
            result.state.returndata @?= ConcreteBuf (maybe mempty id expected)
            let copied = maybe mempty (BS.take limit) expected
            memory @?= ConcreteBuf (copied <> BS.drop (BS.length copied) sentinel)
      forM_ [(0x0a, mainnetProof, 50000, pointEvaluationResult)] $ \(op, input, cost, expected) -> do
              check op input cost cost 288 (Just expected)
              check op input (cost + 9) cost 31 (Just expected)
              check op input (cost - 1) (cost - 1) 288 Nothing
              check op (BS.snoc input 0) (cost + 9) (cost + 9) 288 Nothing
  , testCase "symbolic execution evaluates concrete calldata" $
      forM_ [(0x0a, mainnetProof, pointEvaluationResult)] $
        \(op, input, expected) -> do
          vm :: VM Symbolic <- stToIO $ EVM.makeVm EVM.defaultVMOpts
            { address = LitAddr op, calldata = (ConcreteBuf input, []) }
          result <- stToIO $ execStateT (EVM.exec1 Effects.defaultConfig) vm
          case result.result of
            Just (VMSuccess output) -> output @?= ConcreteBuf expected
            other -> assertFailure $ "expected concrete success, got " <> show other
  , testCase "dynamic input remains a partial result on direct calls" $
      forM_ [0x0a] $ \op -> do
        vm :: VM Symbolic <- stToIO $ EVM.makeVm EVM.defaultVMOpts
          { address = LitAddr op, calldata = (AbstractBuf "input", []) }
        result <- stToIO $ execStateT (EVM.exec1 Effects.defaultConfig) vm
        case result.result of
          Just (Unfinished (UnexpectedSymbolicArg { opcode = name })) ->
            assertBool "expected a precompile name" (not (null name))
          other -> assertFailure $ "expected a partial result, got " <> show other
  ]
