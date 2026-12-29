module EVM.Invariant.CallTests (tests) where

import Control.Monad (forM_)
import Control.Monad.ST (stToIO)
import Control.Monad.State.Strict (execStateT)
import Data.ByteString qualified as BS
import Data.Map.Strict qualified as Map
import Data.Set qualified as Set
import Test.Tasty
import Test.Tasty.HUnit

import EVM (accessConcreteStorage, defaultVMOpts, emptyContract, initialContract, makeVm, symbolify, traceForest)
import EVM.ABI (Sig(..))
import EVM.Assembler (assembleBytes)
import EVM.Effects (defaultConfig, runApp)
import EVM.Exec (run)
import EVM.Expr qualified as Expr
import EVM.Fetch (noRpc, noRpcConcreteFetcher)
import EVM.Invariant (ValueTransfer(..), startCall)
import EVM.Invariant.Driver (ConcreteCall(..), replayCall)
import EVM.StateGas qualified as StateGas
import EVM.Stepper qualified as Stepper
import EVM.Types
import EVM.UnitTest (TestVMParams(..), makeTxCall, paramsFromRpc)

runtime :: [Op] -> Contract
runtime = initialContract . RuntimeCode . ConcreteRuntimeCode . assembleBytes

push :: W256 -> Op
push = OpPush . Lit

success :: VM t -> Assertion
success vm = case vm.result of
  Just VMSuccess{} -> pure ()
  other -> assertFailure (show other)

tests :: TestTree
tests = testGroup "transaction boundaries"
  [ testCase "replay: clearing a previous write cannot repay another slot's spill" $ do
      -- A byte of calldata sets slot 0; empty calldata allocates slot 1
      -- before clearing slot 0. Both writes in the second call are cold.
      let target = LitAddr 0xaa
          contract = runtime [OpCalldatasize, OpIszero, push 1, OpSstore, OpGas,
                              OpCalldatasize, OpPush0, OpSstore, OpGas]
          invoke vm cd = do
            let call = ConcreteCall 0xaa 0xbb 0xbb 0 TransferValue (Sig "write" []) [] cd 0 0 (0,0)
            (end, _) <- runApp $ replayCall noRpcConcreteFetcher 200000 vm call
            success end
            pure end
          slots vm = let c = vm.env.contracts Map.! target
                     in map (accessConcreteStorage c.storage) [0,1]
      vm <- stToIO $ makeVm (defaultVMOpts @Concrete) { address = target, contract }
      first <- invoke vm "x"
      first.state.stack @?= [87864,197890]
      first.tx.subState.refunds @?= []
      slots first @?= [1,0]
      second <- invoke first ""
      second.state.stack @?= [77864,89970]
      second.burned @?= 122136
      second.state.reservoir.spill @?= 97920
      second.tx.subState.refunds @?= [(target,11616)]
      slots second @?= [0,1]
      third <- invoke second "x"
      third.state.stack @?= [77864,187890]
      third.tx.subState.refunds @?= [(target,11616)]
      slots third @?= [1,0]
  , testCase "symbolic calls: new GAS names and no refill for a prior transaction's slot" $ do
      let target = LitAddr 0xaa
          contract = runtime [OpGas, OpPush0, OpCalldataload, OpPush0, OpSstore, OpGas]
          invoke vm value = stToIO $ flip execStateT vm $ do
            startCall target (LitAddr 0xbb) 200000 "write" (Expr.writeWord (Lit 0) value mempty, [])
            run defaultConfig
          g = Gas ""
      vm <- stToIO $ makeVm (defaultVMOpts @Symbolic) { address = target, contract }
      first <- invoke vm (Var "value")
      success first
      second <- invoke first (Lit 0)
      success second
      second.state.stack @?= [g 4, g 3]
      second.constraints @?= [PGT (g 3) (g 4), PGT (g 1) (g 2)]
      let c = second.env.contracts Map.! target
      Expr.readStorage' (Lit 0) c.origStorage @?= Var "value"
      Expr.readStorage' (Lit 0) c.storage @?= Lit 0
  , testCase "unit calls: accesses are cold again, only implicit warmth survives" $ do
      base <- runApp $ paramsFromRpc noRpc Nothing
      let target = LitAddr 0xaa
          other = LitAddr 0xbb
          sender = LitAddr 0xcc
          params = base { address = target, origin = sender, caller = sender, gasCall = 6000, gasprice = 1 }
          funded = (emptyContract :: Contract) { balance = Lit 12000 }
          contract = (runtime [OpPush0, OpTload, OpPush0, OpSload, push 0xbb, OpBalance,
                               OpAddress, OpBalance, OpPush0, OpPush0, OpLog 0, OpGas] :: Contract)
            { tStorage = ConcreteStore (Map.singleton 0 7) }
          invoke vm = do
            ready <- stToIO $ execStateT (makeTxCall params mempty) vm
            ready.tx.subState.accessedAddresses @?= Set.fromList
              ([sender, target, vm.block.coinbase] <> map LitAddr ([1..0x11] <> [0x100]))
            ready.tx.subState.touchedAccounts @?= [sender]
            ready.tx.subState.accessedStorageKeys @?= mempty
            ready.tx.accountReads @?= mempty
            ready.tx.slotReads @?= mempty
            ready.tx.gaslimit @?= 6000
            ready.tx.txdataFloorGas @?= 0
            ready.state.reservoir @?= StateGas.open 0
            end <- stToIO $ execStateT (run defaultConfig) ready
            success end
            end.state.stack @?= [310,0,0,0,0]
            end.burned @?= 5690
            end.tx.accountReads @?= Set.fromList [target, other]
            end.tx.slotReads @?= Set.singleton (target,0)
            length end.logs @?= 1
            pure end
      vm <- stToIO $ makeVm (defaultVMOpts @Concrete)
        { address = target, contract, origin = sender, gasprice = 1
        , otherContracts = [(other,emptyContract), (sender,funded)]
        , txAccessList = Map.fromList [(other,[]), (target,[0])], stateGas = 100 }
      first <- invoke vm
      (first.env.contracts Map.! sender).balance @?= Lit 6310
      second <- invoke first
      (second.env.contracts Map.! sender).balance @?= Lit 620
      -- Only the current call's log belongs in the receipt, but diagnostics
      -- should still show both calls' events.
      length (traceForest second) @?= 2
  , testCase "SELFDESTRUCT in a later unit call keeps deployed code, nonce and storage" $ do
      base <- runApp $ paramsFromRpc noRpc Nothing
      let params = base { origin = LitAddr 0, caller = LitAddr 0, gasCall = 500000 }
          -- The child's constructor stores 7, then returns ADDRESS SELFDESTRUCT.
          child = assembleBytes [OpAddress, OpSelfdestruct]
          initcode = assembleBytes [push 7, OpPush0, OpSstore, push (word child), OpPush0,
                                   OpMstore, push 2, push 30, OpReturn]
          len = fromIntegral (BS.length initcode)
          factory = (runtime [push (word initcode), OpPush0, OpMstore, push len,
                              push (32-len), push 2000, OpCreate] :: Contract) { balance = Lit 2000 }
      vm <- stToIO $ makeVm (defaultVMOpts @Concrete) { address = params.address, contract = factory }
      deployed <- runApp $ Stepper.interpret noRpcConcreteFetcher vm $ do
        Stepper.evm $ makeTxCall params mempty
        Stepper.runFully
      success deployed
      length deployed.logs @?= 1
      [addr] <- pure $ Set.toList deployed.tx.subState.createdContracts
      let destroy :: VMOps t => EVM t ()
          destroy = makeTxCall params { address = addr, gasCall = 5002 } mempty
      concrete <- stToIO $ execStateT (destroy >> run defaultConfig) deployed
      symbolic <- stToIO $ execStateT (destroy >> run defaultConfig) (symbolify deployed)
      success concrete
      success symbolic
      concrete.state.gas @?= 0
      concrete.logs @?= []
      symbolic.logs @?= []
      forM_ [concrete.env, symbolic.env] $ \env -> do
        let c = env.contracts Map.! addr
        c.code @?= RuntimeCode (ConcreteRuntimeCode child)
        c.nonce @?= Just 1
        c.balance @?= Lit 2000
        Expr.readStorage' (Lit 0) c.storage @?= Lit 7
  ]
