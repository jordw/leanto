#!/usr/bin/env python3
"""A stub of crates.io's PUT /api/v1/crates/new, for tests/packaging/crates.sh.

Records each PUT's raw body and headers (request-<n>.body / .json in the
output directory, n from 1) and answers 200 with empty warnings, so the
test can validate the framing, the exact .crate bytes and the metadata
offline (check_crates_body.py). GET / answers 200 (readiness probe).
Usage: crates_upload_stub.py <outdir> <port-file>
"""
import json
import sys
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path

out = Path(sys.argv[1])
port_file = Path(sys.argv[2])
out.mkdir(parents=True, exist_ok=True)
count = {"n": 0}


class Handler(BaseHTTPRequestHandler):
    def log_message(self, *args):
        pass

    def do_GET(self):
        self.send_response(200)
        self.end_headers()
        self.wfile.write(b"ok\n")

    def do_PUT(self):
        length = int(self.headers.get("Content-Length") or 0)
        body = self.rfile.read(length) if length else b""
        count["n"] += 1
        n = count["n"]
        (out / f"request-{n}.body").write_bytes(body)
        (out / f"request-{n}.json").write_text(json.dumps({
            "method": "PUT",
            "path": self.path,
            "authorization": self.headers.get("Authorization"),
            "content_type": self.headers.get("Content-Type"),
            "accept": self.headers.get("Accept"),
        }, indent=1) + "\n")
        payload = json.dumps({"warnings": {
            "invalid_categories": [], "invalid_badges": [], "other": []}}).encode()
        self.send_response(200)
        self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(payload)))
        self.end_headers()
        self.wfile.write(payload)


server = ThreadingHTTPServer(("127.0.0.1", 0), Handler)
port_file.write_text(str(server.server_address[1]) + "\n")
server.serve_forever()
