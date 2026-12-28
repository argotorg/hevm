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
import EVM.FeeSchedule (feeSchedule)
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
tests = testGroup "Native precompiles" [pointEvaluation, bls, dispatch]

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

-- EIP-2537 generators, with Fp2 in c0, c1 order.
g1, g2 :: ByteString
g1 = BS.replicate 16 0 <> hex "17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb" <>
     BS.replicate 16 0 <> hex "08b3f481e3aaa0f1a09e30ed741d8ae4fcf5e095d5d00af600db18cb2c04b3edd03cc744a2888ae40caa232946c5e7e1"
g2 = BS.replicate 16 0 <> hex "024aa2b2f08f0a91260805272dc51051c6e47ad4fa403b02b4510b647ae3d1770bac0326a805bbefd48056c8c121bdb8" <>
     BS.replicate 16 0 <> hex "13e02b6052719f607dacd3a088274f65596bd0d09920b61ab5da61bbdc7f5049334cf11213945d57e5ac7d055d042b7e" <>
     BS.replicate 16 0 <> hex "0ce5d527727d6e118cc9cdc6da2e351aadfd9baa8cbdd3a76d429a695160d12c923ac9cc3baca289e193548608b82801" <>
     BS.replicate 16 0 <> hex "0606c4a02ea734cc32acd2b02bc28b99cb3e287e85a763af267492ab572e99ab3f370d275cec1da1aaa9075ff05f79be"

bls :: TestTree
bls = testGroup "EIP-2537 BLS12-381"
  [ testCase "subgroup check applies only to MSM and pairing" $ do
      let torsion = BS.replicate 127 0 <> BS.singleton 2 -- (0, 2) has order three
      execute 0x0b (torsion <> BS.replicate 128 0) 128 @?= Just torsion
      execute 0x0c (torsion <> word256Bytes 0) 128 @?= Nothing
      execute 0x0f (torsion <> BS.replicate 256 0) 32 @?= Nothing
  , testCase "pairing false is successful" $ do
      execute 0x0f (g1 <> g2) 32 @?= Just (word256Bytes 0)
      execute 0x0f (g1 <> BS.replicate 256 0) 32 @?= Just (word256Bytes 1)
  , testCase "reject noncanonical field elements and nonzero padding" $ do
      let p = BS.replicate 16 0 <> hex "1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab"
      forM_ [p, BS.cons 1 (BS.replicate 63 0)] $ \bad -> do
        execute 0x10 bad 128 @?= Nothing
        execute 0x11 (BS.replicate 64 0 <> bad) 256 @?= Nothing
  , testCase "empty and partial groups, exact output sizes" $
      forM_ [(0x0c, g1 <> word256Bytes 1, 128), (0x0e, g2 <> word256Bytes 1, 256), (0x0f, g1 <> g2, 32)] $
        \(op, group, size) -> do
          forM_ [mempty, BS.init group, BS.snoc group 0] $ \bad -> execute op bad size @?= Nothing
          forM_ [size - 1, size + 1] $ \wrong -> execute op group wrong @?= Nothing
  , testCase "full-width scalar and MSM discount cap" $
      forM_ [(0x0c, g1, 12000, 519), (0x0e, g2, 22500, 524)] $ \(op, point, base, cap) -> do
        let pair x = point <> word256Bytes x
            cost = EVM.costOfPrecompile feeSchedule op . ConcreteBuf
            run bytes = execute (fromIntegral op) bytes (BS.length point)
        run (pair (2 * scalarModulus + 1)) @?= Just point
        cost (BS.init (pair 1)) @?= 0
        cost (BS.snoc (pair 1) 0) @?= base
        forM_ [1, 128, 129] $ \k -> do
          let input = BS.concat (replicate k (pair 1))
              discount = if k == 1 then 1000 else cap
          cost input @?= fromIntegral k * base * discount `div` 1000
          Just expected <- pure (run (pair (fromIntegral k)))
          run input @?= Just expected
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
      -- Compare caller-visible memory and gas against the complete map outputs.
      let fp = BS.replicate 64 0
      Just mappedG1 <- pure (execute 0x10 fp 128)
      Just mappedG2 <- pure (execute 0x11 (fp <> fp) 256)
      forM_ [ (0x0a, mainnetProof, 50000, pointEvaluationResult)
            , (0x0b, g1 <> BS.replicate 128 0, 375, g1)
            , (0x0c, g1 <> word256Bytes 1, 12000, g1)
            , (0x0d, g2 <> BS.replicate 256 0, 600, g2)
            , (0x0e, g2 <> word256Bytes 1, 22500, g2)
            , (0x0f, g1 <> g2, 70300, word256Bytes 0)
            , (0x10, fp, 5500, mappedG1)
            , (0x11, fp <> fp, 23800, mappedG2)
            ] $ \(op, input, cost, expected) -> do
              check op input cost cost 288 (Just expected)
              check op input (cost + 9) cost 31 (Just expected)
              check op input (cost - 1) (cost - 1) 288 Nothing
              check op (BS.snoc input 0) (cost + 9) (cost + 9) 288 Nothing
  , testCase "symbolic execution evaluates concrete calldata" $
      forM_ [(0x0a, mainnetProof, pointEvaluationResult), (0x0f, g1 <> g2, word256Bytes 0)] $
        \(op, input, expected) -> do
          vm :: VM Symbolic <- stToIO $ EVM.makeVm EVM.defaultVMOpts
            { address = LitAddr op, calldata = (ConcreteBuf input, []) }
          result <- stToIO $ execStateT (EVM.exec1 Effects.defaultConfig) vm
          case result.result of
            Just (VMSuccess output) -> output @?= ConcreteBuf expected
            other -> assertFailure $ "expected concrete success, got " <> show other
  , testCase "dynamic input remains a partial result on direct calls" $
      forM_ [0x0a..0x11] $ \op -> do
        vm :: VM Symbolic <- stToIO $ EVM.makeVm EVM.defaultVMOpts
          { address = LitAddr op, calldata = (AbstractBuf "input", []) }
        result <- stToIO $ execStateT (EVM.exec1 Effects.defaultConfig) vm
        case result.result of
          Just (Unfinished (UnexpectedSymbolicArg { opcode = name })) ->
            assertBool "expected a precompile name" (not (null name))
          other -> assertFailure $ "expected a partial result, got " <> show other
  ]
