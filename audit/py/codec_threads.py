"""`rt._deep` raises and restores the process-wide recursion limit, so a
codec call in one thread can lower it under another thread's deep decode.
    python3 audit/py/codec_threads.py"""
import sys, threading
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from gen import leanto_rt as rt
from gen.probe import deep as d

deep_text = '{"tag":"cons","h":"0","t":' * 3000 + '{"tag":"nil"}' + "}" * 3000
stop = False
def small():
    while not stop:
        rt.nat_codec.decode('"1"')
errors = 0
t = threading.Thread(target=small); t.start()
for i in range(200):
    try:
        d.chain_codec.decode(deep_text)
    except RecursionError:
        errors += 1
stop = True; t.join()
print(f"deep decodes failing with RecursionError while another thread decodes small values: {errors}/200")
print("same decode, single thread:", "ok" if d.chain_codec.decode(deep_text) else "?")
