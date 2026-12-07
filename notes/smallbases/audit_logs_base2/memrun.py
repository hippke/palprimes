"""Run a command, log stdout+stderr, and report peak total RSS (MB), wall time, and exit code."""
import subprocess, sys, time, os

def tree_rss(pid):
    tot = 0
    stack = [pid]
    seen = set()
    while stack:
        p = stack.pop()
        if p in seen:
            continue
        seen.add(p)
        try:
            with open(f"/proc/{p}/status") as f:
                for line in f:
                    if line.startswith("VmRSS:"):
                        tot += int(line.split()[1])
            for t in os.listdir(f"/proc/{p}/task"):
                with open(f"/proc/{p}/task/{t}/children") as f:
                    stack += [int(c) for c in f.read().split()]
        except Exception:
            pass
    return tot

t0 = time.time()
with open(sys.argv[1], "w") as out:
    p = subprocess.Popen(sys.argv[2:], stdout=out, stderr=subprocess.STDOUT)
    peak = 0
    while p.poll() is None:
        peak = max(peak, tree_rss(p.pid))
        time.sleep(0.5)
print(f"peak_MB {peak // 1000} wall_s {time.time() - t0:.1f} rc {p.returncode}")
