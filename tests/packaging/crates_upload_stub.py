#!/usr/bin/env python3
"""A stub of crates.io's PUT /api/v1/crates/new, for tests/packaging/crates.sh.

Records each PUT's raw body and headers (request-<n>.body / .json in the
output directory, n from 1) and answers 200 with empty warnings, so the
test can validate the framing, the exact .crate bytes and the metadata
offline (check_crates_body.py). GET / answers 200 (readiness probe).

What crates.io holds is the file `published` in the output directory (the
sha256 of the version's .crate; absent: not published), and
GET /api/v1/crates/<name>/<vers> answers from it (404 when absent). The
file `mode` (absent: ok) says how the next PUTs are answered:
  ok        200 with empty warnings; the .crate is published
  errors200 200 with {"errors": [...]}; nothing is published
  drop      the .crate is published, and the connection is closed with no
            answer (a lost response)
  exists    400 "already exists"; nothing changes
Usage: crates_upload_stub.py <outdir> <port-file>
"""
import hashlib
import json
import struct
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

    def answer(self, code, obj):
        payload = json.dumps(obj).encode()
        self.send_response(code)
        self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(payload)))
        self.end_headers()
        self.wfile.write(payload)

    def do_GET(self):
        if self.path.startswith("/api/v1/crates/"):
            held = out / "published"
            if held.exists():
                self.answer(200, {"version": {"checksum": held.read_text().strip()}})
            else:
                self.answer(404, {"errors": [{"detail": "Not Found"}]})
            return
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
        mode = (out / "mode").read_text().strip() if (out / "mode").exists() else "ok"
        mlen = struct.unpack_from("<I", body, 0)[0]
        crate = body[8 + mlen:]
        if mode in ("ok", "drop"):
            (out / "published").write_text(hashlib.sha256(crate).hexdigest() + "\n")
        if mode == "drop":
            self.close_connection = True
            return
        if mode == "errors200":
            self.answer(200, {"errors": [{"detail": "stub refusal"}]})
        elif mode == "exists":
            self.answer(400, {"errors": [{"detail": "crate version already exists"}]})
        else:
            self.answer(200, {"warnings": {
                "invalid_categories": [], "invalid_badges": [], "other": []}})


server = ThreadingHTTPServer(("127.0.0.1", 0), Handler)
port_file.write_text(str(server.server_address[1]) + "\n")
server.serve_forever()
