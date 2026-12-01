// The `hevm test` options the plugin offers; only those changed from hevm's defaults are passed.

export type Setting =
  | { key: string; flag: string; label: string; help: string; kind: "int"; def: string; min: number; optional?: boolean }
  | { key: string; flag: string; label: string; help: string; kind: "bool"; def: boolean }
  | { key: string; flag: string; label: string; help: string; kind: "choice"; def: string; choices: string[] };

export const settings: Setting[] = [
  { key: "smtTimeout", flag: "--smt-timeout", label: "SMT timeout (s)", kind: "int", def: "300", min: 1,
    help: "Time the solver gets for each query that decides whether a counterexample exists" },
  { key: "branchTimeout", flag: "--smt-branch-timeout", label: "Branch query timeout (s)", kind: "int", def: "20", min: 1,
    help: "Time the solver gets to decide which side of a branch is reachable; undecided branches are explored both ways" },
  { key: "maxIterations", flag: "--max-iterations", label: "Loop limit", kind: "int", def: "5", min: -1,
    help: "Times a loop may run with a symbolic condition; -1 for no limit" },
  { key: "askSmtIterations", flag: "--ask-smt-iterations", label: "Ask the solver after", kind: "int", def: "1", min: 0,
    help: "Loop iterations before hevm asks the solver whether the loop can go on" },
  { key: "loopHeuristic", flag: "--loop-detection-heuristic", label: "Loop detection", kind: "choice", def: "StackBased",
    choices: ["StackBased", "Naive"], help: "How hevm tells that it is back at the same loop" },
  { key: "maxDepth", flag: "--max-depth", label: "Max branching depth", kind: "int", def: "", min: 1, optional: true,
    help: "Stop exploring a path after this many branches; empty for no limit" },
  { key: "maxDynSize", flag: "--max-dyn-size", label: "Max dynamic argument length", kind: "int", def: "64", min: 0,
    help: "Longest bytes, string or array argument considered" },
  { key: "maxWidth", flag: "--max-width", label: "Max values per symbolic value", kind: "int", def: "100", min: 1,
    help: "Concrete values explored where a symbolic value must be made concrete, e.g. a jump target" },
  { key: "noEarlyAbort", flag: "--no-early-abort", label: "Find all counterexamples", kind: "bool", def: false,
    help: "Keep exploring after the first counterexample" },
  { key: "promiseNoReent", flag: "--promise-no-reent", label: "Assume no reentrancy", kind: "bool", def: false,
    help: "Calls out of the contracts cannot call back into them" },
  { key: "noAbstractArith", flag: "--no-abstract-arith", label: "Exact arithmetic only", kind: "bool", def: false,
    help: "Don't abstract multiplication and division for the solver" },
];

export type Values = Record<string, string | boolean>;

export function defaults(): Values {
  return Object.fromEntries(settings.map((s) => [s.key, s.def]));
}

/** Reads saved values, keeping only known keys whose type is right */
export function restore(saved: unknown): Values {
  const values = defaults();
  if (saved && typeof saved === "object") {
    for (const s of settings) {
      const v = (saved as Record<string, unknown>)[s.key];
      if (typeof v === typeof s.def) values[s.key] = v as string | boolean;
    }
  }
  return values;
}

/** The value's problem, if it has one */
export function invalid(s: Setting, v: string | boolean): string | undefined {
  if (s.kind === "bool") return undefined;
  if (s.kind === "choice") return s.choices.includes(v as string) ? undefined : `${s.label}: one of ${s.choices.join(", ")}`;
  const text = (v as string).trim();
  if (text === "" && s.optional) return undefined;
  if (!/^-?\d+$/.test(text) || Number(text) < s.min) return `${s.label}: a whole number, at least ${s.min}`;
  return undefined;
}

export function settingsArgs(values: Values): string[] {
  const args: string[] = [];
  for (const s of settings) {
    const v = values[s.key] ?? s.def;
    if (s.kind === "bool") {
      if (v === true) args.push(s.flag);
    } else {
      const text = String(v).trim();
      if (text !== s.def && text !== "") args.push(s.flag, text);
    }
  }
  return args;
}
