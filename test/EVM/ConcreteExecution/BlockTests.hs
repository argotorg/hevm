{-# LANGUAGE DataKinds #-}
{-# LANGUAGE GADTs #-}
module EVM.ConcreteExecution.BlockTests (tests) where

import Control.Monad (foldM, forM_, when)
import Control.Monad.ST (stToIO)
import Control.Monad.State.Strict (evalStateT, execStateT, runStateT)
import Data.ByteString qualified as BS
import Data.Map.Strict qualified as Map
import Data.Set qualified as Set
import Data.Vector.Storable qualified as VS
import Data.Vector.Storable.Mutable qualified as VSM
import Data.Vector.Unboxed qualified as U
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (assertBool, assertEqual, assertFailure, testCase)
import Witch (into, unsafeInto)

import EVM (cheatCode, defaultVMOpts, exec1, initialContract, makeVm, readMemory)
import EVM.Concrete.Blocks (newProgramCache, newScratch, prepareProgram, runConcreteBlocks)
import EVM.Effects (defaultConfig)
import EVM.Expr qualified as Expr
import EVM.Exec (newConcreteExec, vmForEthrunCreation)
import EVM.Types qualified as EVM

tests :: TestTree
tests = testGroup "Concrete stack blocks"
  [ testCase "stack, gas, PC and visits agree with individual hevm steps" $ do
      base <- stToIO (vmForEthrunCreation BS.empty) :: IO (EVM.VM EVM.Concrete)
      scratch <- newScratch
      cache <- newProgramCache
      let straightLine = [0x60,0xa5,0x80,0x90,0x01,0x50,0x5b,0x00] -- PUSH, DUP, SWAP, ADD, POP
          arithmetic = [[0x60,b,0x60,7,op,0] | b <- [0,2], op <- [0x02,0x04,0x06]]
          programs =
            [ straightLine
            , [0x8f,0x50,0] -- DUP16 and POP reuse the entire entry stack
            , [0x8f,0x01,0] -- keep the prefix result above a shared suffix
            , [0x5b,0x60,0,0x56]                        -- backward jump until out of gas
            , [0x60,0x5b,0x60,1,0x56]                    -- jump into PUSH data
            , [0x60,0,0x60,0xff,0x57,0x5b,0]             -- false condition, invalid destination
            , [0x9f,0x8f,0x03,0x15,0x19,0x1b,0]
            , [0x62,0x11,0x22]                           -- truncated immediate
            , replicate 63 0x50 ++ [0x9f,0]                 -- highest scratch input: 63 POPs then SWAP16
            , replicate 64 0x19 ++ [0]                       -- sixty-four dependent temporaries
            , replicate 65 0x5f ++ replicate 65 0x50 ++ [0]
            ]
          single op = [op,0]
          oneStep = stToIO . execStateT (exec1 defaultConfig)
          observe v = (v.state.pc, v.state.gas, v.burned, v.state.stack)
      forM_ (programs ++ arithmetic ++ map single ([1,2,3,4,6,0x53,0x33,0x34,0x35,0x36,0x3d,0x5a] ++ [0x10..0x19] ++ [0x80..0x9f])) $ \ops -> do
        let code = EVM.RuntimeCode (EVM.ConcreteRuntimeCode (BS.pack ops))
        plan <- prepareProgram cache code
        forM_ [0,1,2,17,80,1023,1024] $ \depth -> forM_ [0,2,3,4,5,7,141,200] $ \gas -> do
          let stack = take depth (cycle [3,2^(255::Int),0])
              frame = base.state { EVM.code = code, EVM.stack = stack, EVM.gas = gas
                                 , EVM.callEnv = base.state.callEnv { EVM.calldata = EVM.ConcreteBuf (BS.pack [1..36])
                                                                    , EVM.callvalue = EVM.Lit 19 }
                                 , EVM.returndata = EVM.ConcreteBuf (BS.pack [1..12])
                                 }
              contracts = Map.insert frame.callEnv.codeContract (initialContract code) base.env.contracts
              start :: EVM.VM EVM.Concrete
              start = base { EVM.state = frame, EVM.env = base.env { EVM.contracts = contracts } }
              visit pc seen = pure (pc:seen)
              visitMany pcs seen = foldM (flip visit) seen (U.toList pcs)
          (got, reversePCs) <- runConcreteBlocks scratch plan visit visitMany start []
          expected <- foldM (\vm pc -> assertEqual "covered PC" vm.state.pc pc >> oneStep vm)
                            start (reverse reversePCs)
          assertEqual (show (ops,depth,gas)) (observe expected) (observe got)
          when (ops == [0x62,0x11,0x22] && depth == 0 && gas == 141) $ do
            assertEqual "truncated PUSH3 executed" [0] reversePCs
            assertEqual "missing low byte is zero" [0x112200] got.state.stack
          when (ops == [0x5b,0x60,0,0x56] && depth == 0 && gas == 141) $
            assertEqual "taken jump reenters the destination" [0,1,3,0] (take 4 (reverse reversePCs))
          when (ops == [0x60,0x5b,0x60,1,0x56] && depth == 0 && gas == 141) $
            assertEqual "jump into PUSH data is handed to exec1" 4 got.state.pc
          when (length ops == 65 && depth == 80 && gas == 200) $
            assertEqual "full scratch-boundary block" [0..63] (reverse reversePCs)
          when (ops `elem` arithmetic && depth == 0 && gas == 141) $
            assertEqual "low-cost arithmetic stays in the decoded loop" [0,2,4] (reverse reversePCs)
          when (ops == straightLine && depth == 0 && gas == 141) $
            assertEqual "full affordable block" [0,2,3,4,5,6] (reverse reversePCs)
  , testCase "literal calldata offsets include partially padded and very large reads" $ do
      base <- stToIO (vmForEthrunCreation BS.empty) :: IO (EVM.VM EVM.Concrete)
      scratch <- newScratch
      cache <- newProgramCache
      let code = EVM.RuntimeCode (EVM.ConcreteRuntimeCode (BS.pack [0x35,0]))
      plan <- prepareProgram cache code
      forM_ [BS.empty, BS.pack [1..63]] $ \bytes ->
        forM_ [0,1,31,32,62,63,64,maxBound-1,maxBound] $ \offset -> do
          let start :: EVM.VM EVM.Concrete
              start = base { EVM.state = base.state { EVM.code = code, EVM.gas = 10
                           , EVM.stack = [offset], EVM.callEnv = base.state.callEnv { EVM.calldata = EVM.ConcreteBuf bytes } } }
          (actual,seen) <- runConcreteBlocks scratch plan (\pc _ -> pure [pc]) (\_ xs -> pure xs) start []
          reference <- stToIO (execStateT (exec1 defaultConfig) start)
          assertEqual "executed calldata load" [0] seen
          let suffix = if offset < unsafeInto (BS.length bytes)
                       then BS.take 32 (BS.drop (unsafeInto offset) bytes)
                       else BS.empty
              expected = EVM.word (EVM.padRight 32 suffix)
          assertEqual "zero-padded calldata word" [expected] actual.state.stack
          assertEqual "calldata word" reference.state.stack actual.state.stack
          assertEqual "calldata gas" reference.state.gas actual.state.gas
  , testCase "word and byte accesses match scalar execution on independent memory slices" $ do
      vm <- stToIO (vmForEthrunCreation BS.empty) :: IO (EVM.VM EVM.Concrete)
      scratch <- newScratch
      cache <- newProgramCache
      let value = 2^(255::Int) + 2^(150::Int) + 2^(65::Int) + 0x1234
      forM_ [[0x51,0], [0x52,0], [0x52,0x51,0], [0x53,0], [0x53,0x51,0]] $ \ops -> do
        let code = EVM.RuntimeCode (EVM.ConcreteRuntimeCode (BS.pack ops))
        plan <- prepareProgram cache code
        forM_ [0,1,8,31,32,65,96,97,127,128,2^(64::Int),maxBound] $ \offset ->
          forM_ [(0,1000),(31,100),(32,5),(128,6),(128,3),(128,2),(160,3)] $ \(size,gas) ->
            forM_ [0,1] $ \shift -> do
              let fresh = do
                    backing <- VS.thaw (VS.fromList (take (128 + shift) (iterate (+ 101) 0)))
                    let frame = vm.state { EVM.code = code, EVM.gas = gas, EVM.memorySize = size
                                         , EVM.stack = [offset,value,offset]
                                         , EVM.memory = EVM.ConcreteMemory (VSM.slice shift 128 backing) }
                    pure (vm { EVM.state = frame } :: EVM.VM EVM.Concrete)
                  observe (x :: EVM.VM EVM.Concrete) = case x.state.memory of
                    EVM.ConcreteMemory mem -> do
                      bytes <- VS.freeze mem
                      pure (x.state.pc, x.state.gas, x.burned, x.state.stack, x.state.memorySize, bytes)
                  visit pc seen = pure (pc:seen)
              start <- fresh
              reference <- fresh
              (got, pcs) <- runConcreteBlocks scratch plan visit (\v xs -> foldM (flip visit) xs (U.toList v)) start []
              expected <- foldM (\before pc -> do
                assertEqual "word access PC" before.state.pc pc
                stToIO (execStateT (exec1 defaultConfig) before)) reference (reverse pcs)
              wanted <- observe expected
              actual <- observe got
              assertEqual (show (ops,offset,size,gas,shift)) wanted actual
              when (offset == 0 && size == 128 && gas >= 3) $
                assertBool "covered direct memory access" (0 `elem` pcs)
              when (ops == [0x53,0]) $ do
                let fits = offset < 128 && offset < into size && size `mod` 32 == 0 && gas >= 3
                assertEqual "MSTORE8 observer and fallback" [0 | fits] pcs
                when fits $ case got.state.memory of
                  EVM.ConcreteMemory mem ->
                    assertEqual "low byte of the stored word" 0x34 =<< VSM.read mem (unsafeInto offset)
  , testCase "call frames and cheatcodes respect the supplied selector length" $ do
      let runtime = EVM.RuntimeCode . EVM.ConcreteRuntimeCode . BS.pack
          child = EVM.LitAddr 0xca11
          selector = BS.take 4 (EVM.keccakBytes "activeFork()")
          call target size = do
            vm <- stToIO (makeVm defaultVMOpts { EVM.contract = initialContract (runtime [0xf1])
                     , EVM.otherContracts = [(child, initialContract (runtime [0]))] })
            memory <- VS.thaw (VS.fromList (BS.unpack selector))
            let frame = vm.state { EVM.memory = EVM.ConcreteMemory memory
                                 , EVM.stack = [10000, target, 0, 0, size, 0, 0] }
            stToIO (execStateT (exec1 defaultConfig) (vm { EVM.state = frame } :: EVM.VM EVM.Concrete))
      forM_ [0..4] $ \size -> do
        ordinary <- call 0xca11 size
        case ordinary.frames of
          EVM.Frame { EVM.context = EVM.CallContext { EVM.abi = abi } } : _ -> do
            assertEqual "callee input" (EVM.ConcreteBuf (BS.take (unsafeInto size) selector)) ordinary.state.callEnv.calldata
            assertEqual "trace selector" (if size == 4 then Just (EVM.word selector) else Nothing) abi
          _ -> assertFailure "ordinary call did not enter its callee"
        cheat <- call (EVM.forceLit (EVM.forceEAddrToEWord cheatCode)) size
        assertEqual "cheatcode call success flag" [if size == 4 then 1 else 0] cheat.state.stack
  , testCase "native offsets reject words outside the signed index range" $ do
      let largest = maxBound :: Int
          lastIndex = unsafeInto largest :: EVM.W256
      assertEqual "zero" (Just 0) (EVM.toIntOffset 0)
      assertEqual "last index" (Just largest) (EVM.toIntOffset lastIndex)
      assertEqual "sign bit" Nothing (EVM.toIntOffset (lastIndex + 1))
      assertEqual "high limb" Nothing (EVM.toIntOffset (2 ^ (64 :: Int)))
  , testCase "concrete memory reads return immutable snapshots of sliced backing" $ do
      vm <- stToIO (vmForEthrunCreation BS.empty) :: IO (EVM.VM EVM.Concrete)
      backing <- VS.thaw (VS.fromList [10,20,30,40])
      let mem = VSM.slice 1 2 backing
          start = vm { EVM.state = vm.state { EVM.memory = EVM.ConcreteMemory mem } }
                  :: EVM.VM EVM.Concrete
          readAt offset len = stToIO (evalStateT (readMemory (EVM.Lit offset) (EVM.Lit len)) start)
      snapshot <- readAt 0 2
      VSM.write mem 1 99
      assertEqual "original bytes" (EVM.ConcreteBuf (BS.pack [20,30])) snapshot
      assertEqual "extends past backing" (EVM.ConcreteBuf (BS.pack [99,0])) =<< readAt 1 2
      assertEqual "wide offset" (EVM.ConcreteBuf (BS.singleton 0)) =<< readAt (2^(64::Int)) 1
  , testCase "short Keccak keeps its input snapshot and honors preimage recording" $ do
      vm <- stToIO (vmForEthrunCreation BS.empty) :: IO (EVM.VM EVM.Concrete)
      scratch <- newScratch
      cache <- newProgramCache
      let code = EVM.RuntimeCode (EVM.ConcreteRuntimeCode (BS.pack [0x20,0]))
          bytes = BS.pack [0..159]
      plan <- prepareProgram cache code
      forM_ [(1,135,60,False,True), (1,135,59,False,False), (0,136,60,False,False)
            ,(127,33,42,False,True), (128,33,42,False,False), (0,64,42,True,False), (0,0,30,False,False)] $
        \(off,len,gas,record,expectedVisit) -> do
          mem <- VS.thaw (VS.fromList (BS.unpack bytes))
          let frame = vm.state { EVM.code = code, EVM.pc = 0, EVM.gas = gas
                               , EVM.stack = [unsafeInto off, unsafeInto len]
                               , EVM.memory = EVM.ConcreteMemory mem, EVM.memorySize = 160 }
              start = vm { EVM.state = frame, EVM.config = vm.config { EVM.recordKeccakPreImgs = record } }
                      :: EVM.VM EVM.Concrete
          (got, visited) <- runConcreteBlocks scratch plan (\pc _ -> pure [pc]) (\_ xs -> pure xs) start []
          assertEqual "only complete short reads use the block" [0 | expectedVisit] visited
          reference <- if expectedVisit then stToIO (execStateT (exec1 defaultConfig) start) else pure start
          VSM.set mem 255
          assertEqual "PC, gas, stack and preimages"
            (reference.state.pc, reference.state.gas, reference.burned, reference.state.memorySize, reference.state.stack, reference.keccakPreImgs)
            (got.state.pc, got.state.gas, got.burned, got.state.memorySize, got.state.stack, got.keccakPreImgs)
          when expectedVisit $
            assertEqual "hash of bytes before mutation"
              [EVM.word (EVM.keccakBytes (BS.take len (BS.drop off bytes)))] got.state.stack
  , testCase "fresh frame backing is zeroed and isolated before memory expansion" $ do
      let fresh = stToIO (vmForEthrunCreation BS.empty) :: IO (EVM.VM EVM.Concrete)
      left <- fresh
      right <- fresh
      symbolic <- stToIO (vmForEthrunCreation BS.empty) :: IO (EVM.VM EVM.Symbolic)
      case symbolic.state.memory of
        EVM.ConcreteMemory mem -> assertEqual "symbolic backing starts empty" 0 (VSM.length mem)
        EVM.SymbolicMemory{} -> assertFailure "expected a fresh mutable buffer"
      assertEqual "initial logical size" 0 right.state.memorySize
      case (left.state.memory, right.state.memory) of
        (EVM.ConcreteMemory first, EVM.ConcreteMemory second) -> do
          assertBool "initial backing" (VSM.length first >= 96 && VSM.length second >= 96)
          VSM.write first 64 7
          actual <- stToIO (evalStateT (readMemory (EVM.Lit 64) (EVM.Lit 32)) right)
          assertEqual "other frame still empty" (EVM.ConcreteBuf (BS.replicate 32 0)) actual
  , testCase "literal MSTORE preserves sparse bytes across frame growth" $ do
      vm <- stToIO (vmForEthrunCreation BS.empty) :: IO (EVM.VM EVM.Concrete)
      let code = EVM.RuntimeCode (EVM.ConcreteRuntimeCode (BS.singleton 0x52))
          writes = [(1, maxBound), (480, 42), (511, 256), (8190, 0xfedcba), (2, 17)]
          size = 8224
          write before (off, value) = do
            let frame = before.state { EVM.code = code, EVM.pc = 0, EVM.stack = [unsafeInto off,value] }
            stToIO (execStateT (exec1 defaultConfig) (before { EVM.state = frame } :: EVM.VM EVM.Concrete))
          expected bytes (off, value) = BS.take off bytes <> EVM.word256Bytes value <> BS.drop (off+32) bytes
          start = vm { EVM.state = vm.state { EVM.gas = 1000000 } } :: EVM.VM EVM.Concrete
      result <- foldM write start writes
      assertEqual "logical size" (unsafeInto size) result.state.memorySize
      actual <- stToIO (evalStateT (readMemory (EVM.Lit 0) (EVM.Lit (unsafeInto size))) result)
      assertEqual "contents including unwritten gaps" (EVM.ConcreteBuf (foldl expected (BS.replicate size 0) writes)) actual
  , testCase "PUSH immediates span an initcode prefix and its constructor data" $ do
      let prefix = BS.pack [0x62, 0x11]
          arg = EVM.IndexWord (EVM.Lit 31) (EVM.Var "constructorArg")
          run args = do
            let contract = initialContract (EVM.InitCode prefix args)
            vm <- stToIO (makeVm defaultVMOpts { EVM.contract = contract }) :: IO (EVM.VM EVM.Symbolic)
            result <- stToIO (execStateT (exec1 defaultConfig) vm)
            pure result.state.stack
      forM_ [(BS.empty, 0x110000), (BS.pack [0x22], 0x112200), (BS.pack [0x22,0x33,0x44], 0x112233)] $
        \(args, wanted) -> run (EVM.ConcreteBuf args) >>= assertEqual "constructor bytes and padding" [EVM.Lit wanted]
      actual <- run (Expr.writeByte (EVM.Lit 0) arg mempty)
      assertEqual "symbolic byte followed by zero padding" [Expr.joinBytes [EVM.LitByte 0x11, arg, EVM.LitByte 0]] actual
  , testCase "warm SLOAD under DELEGATECALL reads the caller's storage" $ do
      let runtime = EVM.RuntimeCode . EVM.ConcreteRuntimeCode . BS.pack
          target = EVM.LitAddr 0xca11
          account code value = (initialContract code)
            { EVM.storage = EVM.ConcreteStore (Map.singleton 7 value) } :: EVM.Contract
          snapshot (v :: EVM.VM EVM.Concrete) =
            (v.state.pc, v.state.gas, v.burned, v.state.stack, v.tx.subState.accessedStorageKeys)
          step = stToIO . execStateT (exec1 defaultConfig)
      scratch <- newScratch
      cache <- newProgramCache
      forM_ [7,8] $ \slot -> do
        let code = runtime [0x60,slot,0x54,0]
        vm <- stToIO (makeVm defaultVMOpts
          { EVM.contract = account (runtime [0xf4,0]) 42
          , EVM.otherContracts = [(target, account code 99)] }) :: IO (EVM.VM EVM.Concrete)
        let owner = vm.state.callEnv.contract
        delegated <- step vm { EVM.state = vm.state { EVM.stack = [10000,0xca11,0,0,0,0] } }
        assertEqual "delegated code" target delegated.state.callEnv.codeContract
        assertEqual "storage owner" owner delegated.state.callEnv.contract
        loaded <- step delegated -- PUSH the slot
        plan <- prepareProgram cache code
        forM_ [False,True] $ \warm ->
          forM_ [False,True] $ \external ->
            forM_ [99,100,101] $ \gas -> do
              let keys = Set.fromList $ (target, into slot) : [(owner, into slot) | warm]
                  sub = loaded.tx.subState { EVM.accessedStorageKeys = keys }
                  accounts = Map.adjust (\a -> a { EVM.external = external }) owner loaded.env.contracts
                  start = loaded { EVM.state = loaded.state { EVM.gas = gas }
                                 , EVM.env = loaded.env { EVM.contracts = accounts }
                                 , EVM.tx = loaded.tx { EVM.subState = sub } } :: EVM.VM EVM.Concrete
              (after, pcs) <- runConcreteBlocks scratch plan (\pc seen -> pure (pc:seen))
                                (\positions seen -> pure (U.toList positions ++ seen)) start []
              if warm && not external && gas >= 100
                then do
                  reference <- step start
                  assertEqual "covered SLOAD" [2] pcs
                  assertEqual "scalar state" (snapshot reference) (snapshot after)
                  assertEqual "caller slot or zero" [if slot == 7 then 42 else 0] after.state.stack
                else do
                  assertEqual "fallback covers its own PC" [] pcs
                  assertEqual "before scalar dispatch" (snapshot start) (snapshot after)
  , testCase "a plan for other runtime bytecode falls back" $ do
      vm <- stToIO (vmForEthrunCreation BS.empty) :: IO (EVM.VM EVM.Concrete)
      scratch <- newScratch
      cache <- newProgramCache
      let code ops = EVM.RuntimeCode (EVM.ConcreteRuntimeCode (BS.pack ops))
          start :: EVM.VM EVM.Concrete
          start = vm { EVM.state = vm.state { EVM.code = code [0x5f,0] } }
      plan <- prepareProgram cache (code [0x60,1,0])
      (_,visited) <- runConcreteBlocks scratch plan (\_ _ -> pure True) (\_ _ -> pure True) start False
      assertBool "stale plan bypassed" (not visited)
  , testCase "exec pauses for a query between blocks and resumes with the supplied balance" $ do
      -- BALANCE(0xcafe) + 2, returned as a 32-byte word.
      let code = EVM.RuntimeCode . EVM.ConcreteRuntimeCode . BS.pack
          ops = [0x61,0xca,0xfe,0x31,0x60,2,0x01,0x5f,0x52,0x60,32,0x5f,0xf3]
          account = (initialContract (code [])) { EVM.balance = EVM.Lit 40 } :: EVM.Contract
      start <- stToIO (makeVm defaultVMOpts { EVM.contract = initialContract (code ops) })
               :: IO (EVM.VM EVM.Concrete)
      execute <- newConcreteExec
      (pending, paused) <- stToIO (runStateT (execute defaultConfig) start)
      case pending of
        EVM.HandleEffect (EVM.Query (EVM.PleaseFetchContract addr _ supply)) -> do
          assertEqual "account requested" 0xcafe addr
          result <- stToIO (evalStateT (supply account >> execute defaultConfig) paused)
          case result of
            EVM.VMSuccess buf -> assertEqual "returned word" (EVM.ConcreteBuf (EVM.word256Bytes 42)) buf
            other -> assertFailure (show other)
        other -> assertFailure (show other)
  ]
