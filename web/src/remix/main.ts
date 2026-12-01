import "./style.css";
import { PluginClient } from "@remixproject/plugin";
import { createClient } from "@remixproject/plugin-webview";
import { $, el } from "../dom";
import { progressPath, stripAnsi } from "../hevm";
import { newStats, onProgress, onStdout, testsDone, type Stats } from "../progress";
import { describeResult, parseTestOutput, readableNumbers, type Counterexample, type TestResult } from "../results";
import { forgeOut, type Source, type StandardOutput } from "../solc";
import type { WorkerStream } from "../worker";
import { Runner } from "./runner";
import { defaults, invalid, restore, settings, settingsArgs, type Values } from "./settings";
import { selectArgs, testContracts, type TestContract } from "./tests";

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
const state = $<HTMLElement>("state");
const results = $<HTMLElement>("results");
const outputWrap = $<HTMLDetailsElement>("output-wrap");
const output = $<HTMLElement>("output");
const settingsForm = $<HTMLFieldSetElement>("settings-form");
const settingsChanged = $<HTMLElement>("settings-changed");
const statsSection = $<HTMLElement>("stats");

let compilation: Compilation | undefined;
let running = false;

type State = "idle" | "running" | "done" | "stopped" | "error";

/** One line in Remix's terminal, red for counterexamples and errors */
function log(text: string, red = false) {
  void call("terminal", "log", red ? { type: "error", value: text } : text).catch(() => {});
}

function setState(kind: State, label: string) {
  state.className = `state ${kind}`;
  state.querySelector(".label")!.textContent = label;
}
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

const prefix = () => prefixInput.value.trim();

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
  runButton.disabled = running || !count;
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
  head.append(el("span", `badge ${badge}`, t.status === "running" ? "…" : t.status.toUpperCase()), el("span", "name mono", t.name));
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

// Remix keeps a plugin's annotations across its reloads, so every source is cleared, not only
// those this page annotated; it throws for a file the editor has not opened
async function clearEditor(c: Compilation) {
  await call("editor", "discardHighlight").catch(() => {});
  const files = new Set([...annotated, ...c.sources.map((s) => s.path)]);
  for (const file of files) await call("editor", "clearAnnotations", file).catch(() => {});
  annotated = new Set();
}

async function annotate(tests: TestResult[]) {
  const seen = new Set<string>();
  for (const t of tests) {
    for (const c of t.counterexamples) {
      if (!c.at) continue;
      const text = `hevm: ${t.name.split("(")[0]} fails for ${readableNumbers(c.calldata)}: ${describeResult(c.result)}`;
      const key = `${c.at.file}:${c.at.line}:${text}`;
      if (seen.has(key)) continue;
      seen.add(key);
      await call("editor", "addAnnotation", { row: c.at.line - 1, column: c.at.column - 1, text, type: "error" }, c.at.file).catch(() => {});
      annotated.add(c.at.file);
    }
  }
}

const fmt = (secs: number) => (secs < 10 ? secs.toFixed(1) : secs.toFixed(0)) + "s";

const settingsKey = "hevm-remix-settings";
let values: Values = defaults();
try {
  values = restore(JSON.parse(localStorage.getItem(settingsKey) ?? "null"));
} catch {}

function settingsErrors(): string[] {
  return settings.map((s) => invalid(s, values[s.key]!)).filter((e) => e !== undefined);
}

function showSettingsState() {
  const changed = settingsArgs(values).filter((a) => a.startsWith("--")).length;
  const errors = settingsErrors();
  settingsChanged.textContent = errors.length ? "(invalid)" : changed ? `(${changed} changed)` : "";
  try {
    localStorage.setItem(settingsKey, JSON.stringify(values));
  } catch {}
}

function renderSettings() {
  settingsForm.replaceChildren();
  for (const s of settings) {
    const row = el("label", s.kind === "bool" ? "setting check" : "setting");
    row.title = s.help;
    const name = el("span", undefined, s.label);
    if (s.kind === "bool") {
      const box = el("input");
      box.type = "checkbox";
      box.checked = values[s.key] === true;
      box.addEventListener("change", () => {
        values[s.key] = box.checked;
        showSettingsState();
      });
      row.append(box, name);
    } else if (s.kind === "choice") {
      const select = el("select", "form-select form-select-sm");
      for (const c of s.choices) select.append(new Option(c, c, false, values[s.key] === c));
      select.addEventListener("change", () => {
        values[s.key] = select.value;
        showSettingsState();
      });
      row.append(name, select);
    } else {
      const input = el("input", "form-control form-control-sm");
      input.inputMode = "numeric";
      input.value = values[s.key] as string;
      input.placeholder = s.optional ? "no limit" : s.def;
      input.addEventListener("input", () => {
        values[s.key] = input.value;
        input.classList.toggle("is-invalid", invalid(s, input.value) !== undefined);
        showSettingsState();
      });
      row.append(name, input);
    }
    settingsForm.append(row);
  }
  showSettingsState();
}

/** The run as a command line, to repeat it with hevm in a forge project */
function commandLine(args: string[]): string {
  const quote = (a: string) => (/^[\w@%+=:,./-]+$/.test(a) ? a : `'${a.replaceAll("'", "'\\''")}'`);
  return ["hevm", ...args].map(quote).join(" ");
}

function renderStats(stats: Stats, elapsed: number, running: boolean) {
  const counters = el("dl", "counters");
  const add = (k: string, v: string) => {
    const item = el("div");
    item.append(el("dt", undefined, k), el("dd", undefined, v));
    counters.append(item);
  };
  add("Functions", `${testsDone(stats)} / ${stats.total || "?"}`);
  add("Paths", String(stats.paths));
  add("Branches", String(stats.forks));
  add("SMT queries", stats.queriesDone + (stats.queriesInFlight ? ` (+${stats.queriesInFlight})` : ""));
  add("Solver time", fmt(stats.solveSecs));
  add("Elapsed", fmt(elapsed));
  const parts: HTMLElement[] = [el("h2", undefined, running ? "Statistics (running)" : "Statistics"), counters];
  if (stats.tests.length) {
    const table = el("table");
    const row = (cells: string[], tag: "th" | "td" = "td") => {
      const tr = el("tr");
      cells.forEach((c, i) => tr.append(el(tag, i ? "num" : undefined, c)));
      return tr;
    };
    table.append(row(["Function", "Paths", "Branches", "Queries", "Solver", "Time", "Cex"], "th"));
    for (const t of stats.tests) {
      const tr = row([t.name.split("(")[0]!, String(t.paths), String(t.forks), String(t.queries), fmt(t.solveSecs), t.secs === undefined ? "…" : fmt(t.secs), String(t.cex)]);
      tr.firstElementChild!.setAttribute("title", t.name);
      table.append(tr);
    }
    const wrap = el("div", "table-wrap");
    wrap.append(table);
    parts.push(wrap);
  }
  const results = Object.entries(stats.results).map(([r, n]) => `${n} ${r}`).join(", ");
  if (results) parts.push(el("p", "text-muted mb-0", `Solver answers: ${results}`));
  statsSection.replaceChildren(...parts);
  statsSection.hidden = false;
}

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
  const errors = settingsErrors();
  if (errors.length) {
    status.textContent = errors.join("; ");
    $<HTMLDetailsElement>("settings").open = true;
    return;
  }
  const c = compilation!;
  const tests = selected();
  const args = ["test", ...selectArgs(tests), ...settingsArgs(values)];
  running = true;
  runButton.disabled = true;
  stopButton.disabled = false;
  setState("running", "Running");
  log(`Running hevm on ${c.target}...`);
  prefixInput.disabled = true;
  settingsForm.disabled = true;
  results.replaceChildren();
  outputWrap.hidden = true;
  await clearEditor(c);
  const stats = newStats();
  const stdout: string[] = [];
  const started = performance.now();
  const elapsed = () => (performance.now() - started) / 1000;
  const showProgress = () => {
    const current = stats.tests.at(-1);
    const name = current && current.secs === undefined ? `${current.name.split("(")[0]} · ` : "";
    status.textContent = `${name}${testsDone(stats)} of ${stats.total || "?"} · ${stats.queriesDone} SMT queries · ${fmt(elapsed())}`;
    renderStats(stats, elapsed(), true);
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
    const res = await runner.run([...args, "--root", "/", "--progress-log", progressPath], project.files, onStream);
    clearInterval(clock);
    cancelAnimationFrame(frame);
    stdout.splice(0, stdout.length, ...res.stdout.split("\n"));
    const parsed = showTests();
    const failed = parsed.filter((t) => t.status === "fail").length;
    const summary = parsed.length
      ? `${parsed.length - failed} passed, ${failed} failed in ${fmt(elapsed())}`
      : `hevm checked nothing (exit code ${res.exitCode})`;
    status.textContent = summary;
    setState(parsed.length ? "done" : "error", parsed.length ? "Finished" : "Error");
    renderStats(stats, elapsed(), false);
    output.textContent = stripAnsi([`$ ${commandLine(args)}`, res.stdout, res.stderr].filter(Boolean).join("\n"));
    outputWrap.hidden = false;
    if (!parsed.length || res.exitCode !== 0 && !failed) outputWrap.open = true;
    await annotate(parsed);
    log(`hevm on ${c.target}: ${summary}`, failed > 0 || !parsed.length);
    log("hevm done");
  } catch (err) {
    clearInterval(clock);
    cancelAnimationFrame(frame);
    const message = String(err instanceof Error ? err.message : err);
    status.textContent = message;
    setState(message === "Stopped" ? "stopped" : "error", message === "Stopped" ? "Stopped" : "Error");
    log(message === "Stopped" ? "Stopped." : `hevm failed: ${message}`, message !== "Stopped");
    renderStats(stats, elapsed(), false);
  } finally {
    running = false;
    stopButton.disabled = true;
    runButton.disabled = false;
    showSelection();
    prefixInput.disabled = false;
    settingsForm.disabled = false;
  }
}

prefixInput.addEventListener("input", showSelection);
$("settings-reset").addEventListener("click", () => {
  values = defaults();
  renderSettings();
});
renderSettings();
runButton.addEventListener("click", () => void run());
stopButton.addEventListener("click", () => runner.stop());

client.onload(() => {
  on("solidity", "compilationFinished", (file: string, source: RemixSources, _lang: string, data: StandardOutput, input: string) => {
    setCompilation(compilationOf(file, data, source, input));
  });
});
