module Main where

import Control.Monad (when)
import Data.Maybe (isNothing)
import System.Environment (lookupEnv, setEnv)
import Test.Tasty
import Test.Tasty.Ingredients.ConsoleReporter (consoleTestReporterWithHook)
import Test.Tasty.Runners (listingTests)
import EVM.Test.BlockchainTests qualified as BlockchainTests

main :: IO ()
main = do
  -- Individual files and memory-expansion cases can use several GiB.
  -- Do not multiply peak memory by the CI host's processor count.
  -- TASTY_NUM_THREADS or an explicit -j can still override this.
  threads <- lookupEnv "TASTY_NUM_THREADS"
  when (isNothing threads) $ setEnv "TASTY_NUM_THREADS" "1"
  tests <- BlockchainTests.prepareTests
  -- The default reporter searches every test name for each failure to
  -- suggest a unique rerun pattern. This is quadratic on a fork upgrade.
  defaultMainWithIngredients [listingTests, consoleTestReporterWithHook (const pure)] tests
