// Which functions `hevm test` checks, chosen from the ABIs, since its --prefix always
// adds invariant_ functions and with an empty prefix would take setUp and IS_TEST too.
import type { StandardOutput } from "../solc";

export interface TestContract {
  file: string;
  contract: string;
  functions: string[];
}

interface AbiEntry {
  type: string;
  name?: string;
}

const notTests = new Set([
  "setUp",
  "IS_TEST",
  "failed",
  "afterInvariant",
  "targetContracts",
  "targetSenders",
  "targetSelectors",
  "targetArtifacts",
  "targetArtifactSelectors",
  "targetInterfaces",
  "excludeContracts",
  "excludeSenders",
  "excludeSelectors",
  "excludeArtifacts",
]);

/** "*" for every function */
export const allFunctions = "*";

/** The deployable contracts with IS_TEST(), and their functions whose names start with the prefix */
export function testContracts(out: StandardOutput, prefix: string): TestContract[] {
  const found: TestContract[] = [];
  for (const [file, contracts] of Object.entries(out.contracts ?? {})) {
    for (const [contract, c] of Object.entries(contracts)) {
      const fns = (c.abi as AbiEntry[]).filter((e) => e.type === "function" && e.name !== undefined).map((e) => e.name!);
      if (!fns.includes("IS_TEST") || !c.evm.bytecode.object) continue;
      const functions = [...new Set(fns)].filter(
        (f) => !notTests.has(f) && !f.startsWith("invariant_") && (prefix === allFunctions || f.startsWith(prefix)),
      );
      found.push({ file, contract, functions });
    }
  }
  return found;
}

/** The arguments that make `hevm test` check exactly these functions */
export function selectArgs(tests: TestContract[]): string[] {
  const names = [...new Set(tests.flatMap((t) => t.functions))].map((f) => f.replaceAll("$", "\\$"));
  return ["--prefix", "", "--match", `^(${names.join("|")})$`];
}
