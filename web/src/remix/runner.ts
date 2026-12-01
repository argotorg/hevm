import type { Files, RunResult } from "../hevm";
import type { WorkerRequest, WorkerResponse, WorkerStream } from "../worker";

// hevm cannot be interrupted, so stopping it terminates its worker
export class Runner {
  private worker?: Worker;
  private pending?: { resolve: (r: RunResult) => void; reject: (e: Error) => void };

  constructor(private readonly wasmUrl: string) {}

  run(args: string[], files: Files, onStream: (m: WorkerStream) => void): Promise<RunResult> {
    this.worker ??= this.start();
    return new Promise((resolve, reject) => {
      this.pending = { resolve, reject };
      this.onStream = onStream;
      const req: WorkerRequest = { id: 0, wasmUrl: this.wasmUrl, solcUrl: "", kind: "hevm", args, files, stream: true };
      this.worker!.postMessage(req);
    });
  }

  stop() {
    this.worker?.terminate();
    this.worker = undefined;
    this.pending?.reject(new Error("Stopped"));
    this.pending = undefined;
  }

  private onStream: (m: WorkerStream) => void = () => {};

  private start() {
    const worker = new Worker(new URL("../worker.ts", import.meta.url), { type: "module" });
    worker.onmessage = (e: MessageEvent<WorkerResponse | WorkerStream>) => {
      if ("stream" in e.data) return this.onStream(e.data);
      const p = this.pending;
      this.pending = undefined;
      if (!e.data.ok) p?.reject(new Error(e.data.error));
      else if ("result" in e.data) p?.resolve(e.data.result);
    };
    return worker;
  }
}
