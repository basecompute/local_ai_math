#!/usr/bin/env python3
"""Dashboard server.  python3 harness/serve.py [--run NAME] [--port 8765]

Serves harness/dashboard.html at /, the run's state.json at /state.json, and files under the run directory
at /files/... (attempt transcripts, Solution.lean, verdicts). Read-only, bound to localhost.
"""
import argparse, http.server, json, os, threading, urllib.parse

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)


def make_handler(run_dir):
    class H(http.server.SimpleHTTPRequestHandler):
        def log_message(self, *a):
            pass

        def send_file(self, path, ctype):
            try:
                data = open(path, "rb").read()
            except OSError:
                self.send_error(404)
                return
            self.send_response(200)
            self.send_header("Content-Type", ctype)
            self.send_header("Cache-Control", "no-store")
            self.send_header("Content-Length", str(len(data)))
            self.end_headers()
            self.wfile.write(data)

        def do_GET(self):
            path = urllib.parse.urlparse(self.path).path
            if path in ("/", "/index.html"):
                return self.send_file(os.path.join(HERE, "dashboard.html"), "text/html; charset=utf-8")
            if path == "/state.json":
                return self.send_file(os.path.join(run_dir, "state.json"), "application/json; charset=utf-8")
            if path.startswith("/files/"):
                rel = urllib.parse.unquote(path[len("/files/"):])
                full = os.path.realpath(os.path.join(ROOT, rel))
                if not full.startswith(os.path.realpath(os.path.join(ROOT, "runs")) + os.sep):
                    return self.send_error(403)
                return self.send_file(full, "text/plain; charset=utf-8")
            self.send_error(404)

    return H


def start_background(run_dir, port):
    srv = http.server.ThreadingHTTPServer(("127.0.0.1", port), make_handler(run_dir))
    threading.Thread(target=srv.serve_forever, daemon=True).start()
    return srv


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--run")
    ap.add_argument("--port", type=int)
    a = ap.parse_args()
    cfg = json.load(open(os.path.join(ROOT, "config.json"), encoding="utf-8"))
    run_dir = os.path.join(ROOT, "runs", a.run or cfg["run_name"])
    port = a.port or cfg.get("dashboard_port", 8765)
    srv = http.server.ThreadingHTTPServer(("127.0.0.1", port), make_handler(run_dir))
    print(f"dashboard for {run_dir}: http://localhost:{port}/")
    srv.serve_forever()


if __name__ == "__main__":
    main()
