"""Copy stdin to stdout, adding "_t" (seconds since start) to each JSON line."""
import json
import sys
import time

t0 = time.monotonic()
for line in sys.stdin:
    s = line.strip()
    if s.startswith("{"):
        try:
            d = json.loads(s)
            d["_t"] = round(time.monotonic() - t0, 3)
            line = json.dumps(d) + "\n"
        except ValueError:
            pass
    sys.stdout.write(line)
    sys.stdout.flush()
