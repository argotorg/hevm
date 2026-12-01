import "./style.css";
import { PluginClient } from "@remixproject/plugin";
import { createClient } from "@remixproject/plugin-webview";
import { $, el } from "../dom";
import { progressPath, stripAnsi } from "../hevm";
import { newStats, onProgress, onStdout, testsDone } from "../progress";
import { describeResult, parseTestOutput, readableNumbers, type Counterexample, type TestResult } from "../results";
import { forgeOut, type Source, type StandardOutput } from "../solc";
import type { WorkerStream } from "../worker";
import { Runner } from "./runner";
import { allFunctions, selectArgs, testContracts, type TestContract } from "./tests";

interface Compilation {
  target: string;
  output: StandardOutput;
  sources: Source[];
}

interface RemixSources {
  sources?: Record<string, { content: string }>;
  target?: string;
}

const client = createClient(new PluginClient());
// the typings of plugin-api 0.3.44 lag behind Remix's methods and events
const call = client.call.bind(client) as (plugin: string, method: string, ...args: unknown[]) => Promise<unknown>;
const on = client.on.bind(client) as (plugin: string, event: string, cb: (...args: never[]) => void) => void;
const runner = new Runner(new URL("../hevm.wasm", document.baseURI).href);

const target = $<HTMLElement>("target");
const prefixInput = $<HTMLInputElement>("prefix");
const selection = $<HTMLElement>("selection");
const runButton = $<HTMLButtonElement>("run");
const stopButton = $<HTMLButtonElement>("stop");
const status = $<HTMLElement>("status");
const results = $<HTMLElement>("results");
const outputWrap = $<HTMLDetailsElement>("output-wrap");
const output = $<HTMLElement>("output");

let compilation: Compilation | undefined;
let annotated = new Set<string>();

function compilationOf(target: string, output: StandardOutput, remix: RemixSources, input?: string): Compilation {
  let sources = remix.sources;
  try {
    // the input has every source solc read, imports included
    if (input) sources = (JSON.parse(input) as RemixSources).sources ?? sources;
  } catch {}
  return {
    target,
    output,
    sources: Object.entries(sources ?? {}).map(([path, s]) => ({ path, content: s.content })),
  };
}

const prefix = () => prefixInput.value.trim() || allFunctions;

function selected(): TestContract[] {
  return compilation ? testContracts(compilation.output, prefix()) : [];
}

const snippet = `contract MyTest {
    bool public IS_TEST = true;
    MyContract c;

    function setUp() public {
        c = new MyContract();
    }

    // hevm checks it for all x: require() limits x, assert() states what must hold
    function prove_something(uint256 x) public {
        require(x < 100);
        assert(c.f(x) != 0);
    }
}`;

function showSelection() {
  selection.replaceChildren();
  if (!compilation) return;
  const tests = selected();
  const count = tests.reduce((n, t) => n + t.functions.length, 0);
  if (!tests.length) {
    selection.append(
      el("p", "mb-1", "No test contract in this compilation. A contract is a test when it has"),
      el("pre", "mb-1", "bool public IS_TEST = true;"),
      el("p", "mb-1", "for example:"),
      el("pre", "snippet", snippet),
    );
  } else if (!count) {
    selection.append(el("p", "mb-0", `No function in ${tests.map((t) => t.contract).join(", ")} starts with "${prefix()}".`));
  } else {
    const list = el("ul", "mb-0 ps-3");
    for (const t of tests.filter((t) => t.functions.length)) {
      list.append(el("li", undefined, `${t.contract}: ${t.functions.join(", ")}`));
    }
    selection.append(el("p", "mb-1", `Checks ${count} function${count === 1 ? "" : "s"}:`), list);
  }
  runButton.disabled = !count;
}

function setCompilation(c: Compilation) {
  compilation = c;
  target.textContent = `Last compiled: ${c.target}`;
  showSelection();
}

/** Line and column are 1-based in hevm's output, 0-based in Remix's editor */
async function showLocation(c: Counterexample) {
  const at = c.at!;
  const start = { line: at.line - 1, column: at.column - 1 };
  await call("editor", "discardHighlight");
  await call("editor", "highlight", { start, end: { line: start.line, column: start.column + at.code.length } }, at.file, "", { focus: true });
}

function renderTest(t: TestResult) {
  const card = el("article", `card mb-2 test ${t.status}`);
  const body = el("div", "card-body p-2");
  const head = el("div", "d-flex gap-2 align-items-center");
  const badge = { pass: "bg-success", fail: "bg-danger", running: "bg-secondary" }[t.status];
  head.append(el("span", `badge ${badge}`, t.status === "running" ? "…" : t.status.toUpperCase()), el("code", "name", t.name));
  body.append(head);
  if (t.status === "pass" && !t.counterexamples.length) body.append(el("p", "small text-muted mb-0 mt-1", "No input breaks it."));
  for (const c of t.counterexamples) {
    const dl = el("dl", "small mb-0 mt-1");
    dl.append(el("dt", undefined, "Counterexample"), el("dd", "mono", readableNumbers(c.calldata)));
    dl.append(el("dt", undefined, "Result"), el("dd", undefined, describeResult(c.result)));
    if (c.at) {
      const link = el("a", "mono", `${c.at.file}:${c.at.line}: ${c.at.code}`);
      link.href = "#";
      link.title = "Show in the editor";
      link.addEventListener("click", (e) => {
        e.preventDefault();
        void showLocation(c);
      });
      const dd = el("dd");
      dd.append(link);
      dl.append(el("dt", undefined, "Fails at"), dd);
    }
    if (c.validated === false) dl.append(el("dd", "text-muted", "could not be reproduced concretely"));
    body.append(dl);
  }
  for (const n of t.notes) body.append(el("p", "small text-muted mb-0 mt-1", n));
  card.append(body);
  return card;
}

async function clearEditor() {
  await call("editor", "discardHighlight");
  for (const file of annotated) await call("editor", "clearAnnotations", file);
  annotated = new Set();
}

async function annotate(tests: TestResult[]) {
  for (const t of tests) {
    for (const c of t.counterexamples) {
      if (!c.at) continue;
      const text = `hevm: ${t.name.split("(")[0]} fails for ${readableNumbers(c.calldata)}: ${describeResult(c.result)}`;
      await call("editor", "addAnnotation", { row: c.at.line - 1, column: c.at.column - 1, text, type: "error" }, c.at.file);
      annotated.add(c.at.file);
    }
  }
}

const fmt = (secs: number) => (secs < 10 ? secs.toFixed(1) : secs.toFixed(0)) + "s";

async function lastCompilation(): Promise<Compilation | undefined> {
  const last = (await call("solidity", "getCompilationResult")) as { data?: StandardOutput; source?: RemixSources } | null;
  if (!last?.data || !last.source) return undefined;
  return compilationOf(last.source.target ?? "", last.data, last.source);
}

async function run() {
  if (!compilation) {
    const last = await lastCompilation().catch(() => undefined);
    if (!last) {
      status.textContent = "Compile a Solidity file first.";
      return;
    }
    setCompilation(last);
    if (runButton.disabled) return;
  }
  const c = compilation!;
  const tests = selected();
  runButton.hidden = true;
  stopButton.hidden = false;
  prefixInput.disabled = true;
  results.replaceChildren();
  outputWrap.hidden = true;
  await clearEditor();
  const stats = newStats();
  const stdout: string[] = [];
  const started = performance.now();
  const elapsed = () => (performance.now() - started) / 1000;
  const showProgress = () => {
    const current = stats.tests.at(-1);
    const name = current && current.secs === undefined ? `${current.name.split("(")[0]} · ` : "";
    status.textContent = `${name}${testsDone(stats)} of ${stats.total || "?"} · ${stats.queriesDone} SMT queries · ${fmt(elapsed())}`;
  };
  const showTests = () => {
    const parsed = parseTestOutput(stdout.join("\n"));
    results.replaceChildren(...parsed.map(renderTest));
    return parsed;
  };
  let frame = 0;
  const clock = setInterval(showProgress, 250);
  showProgress();
  const onStream = (m: WorkerStream) => {
    if ("stdout" in m) {
      stdout.push(m.stdout);
      onStdout(stats, m.stdout);
    } else {
      onProgress(stats, m.progress);
    }
    frame ||= requestAnimationFrame(() => {
      frame = 0;
      showTests();
    });
  };
  try {
    const project = forgeOut(c.output, c.sources);
    const args = ["test", "--root", "/", "--progress-log", progressPath, ...selectArgs(tests)];
    const res = await runner.run(args, project.files, onStream);
    clearInterval(clock);
    cancelAnimationFrame(frame);
    stdout.splice(0, stdout.length, ...res.stdout.split("\n"));
    const parsed = showTests();
    const failed = parsed.filter((t) => t.status === "fail").length;
    const summary = parsed.length
      ? `${parsed.length - failed} passed, ${failed} failed in ${fmt(elapsed())}`
      : `hevm checked nothing (exit code ${res.exitCode})`;
    status.textContent = summary;
    output.textContent = stripAnsi([res.stdout, res.stderr].filter(Boolean).join("\n"));
    outputWrap.hidden = false;
    if (!parsed.length || res.exitCode !== 0 && !failed) outputWrap.open = true;
    await annotate(parsed);
    await call("terminal", "log", { type: failed ? "error" : "info", value: `hevm on ${c.target}: ${summary}` });
  } catch (err) {
    clearInterval(clock);
    cancelAnimationFrame(frame);
    status.textContent = String(err instanceof Error ? err.message : err);
  } finally {
    runButton.hidden = false;
    stopButton.hidden = true;
    prefixInput.disabled = false;
  }
}

prefixInput.addEventListener("input", showSelection);
runButton.addEventListener("click", () => void run());
stopButton.addEventListener("click", () => runner.stop());

client.onload(() => {
  on("solidity", "compilationFinished", (file: string, source: RemixSources, _lang: string, data: StandardOutput, input: string) => {
    setCompilation(compilationOf(file, data, source, input));
  });
});
