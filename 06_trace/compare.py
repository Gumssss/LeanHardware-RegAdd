"""Run a shared trace through Icarus, the frozen specification and real LeanRTL."""
import csv
import itertools
import subprocess
from pathlib import Path

out = Path("06_trace")
demo = [(1, 3, 5), (0, 3, 5), (0, 15, 1), (0, 9, 14),
        (1, 3, 5), (0, 2, 4), (0, 0, 0)]
stimulus = demo + list(itertools.product(range(2), range(16), range(16)))
(out / "inputs.txt").write_text("".join(f"{rst} {a} {b}\n" for rst, a, b in stimulus))

def run(args, target):
    with (out / target).open("w") as log:
        subprocess.run(args, stdout=log, check=True)
    return (out / target).read_text().lower().splitlines()

ivl = ["-B", ".build/ivl"] if Path(".build/ivl").is_dir() else []
subprocess.run(["iverilog", *ivl, "-g2012", "-s", "tb", "-o", ".build/tb.vvp",
                "03_rtl/reg_add.v", "06_trace/tb.v"], check=True)
sim = run(["vvp", ".build/tb.vvp"], "iverilog.log")
lean = run(["lean", "--run", "06_trace/Trace.lean"], "lean.log")
header = "edge rst A B spec_before leanrtl_before verilog_before spec_after leanrtl_after verilog_after".split()
rows = []
previous = None
for edge, ((rst, a, b), v, l) in enumerate(zip(stimulus, sim, lean, strict=True), 1):
    vb, va = v.split(",")
    sb, rb, sa, ra = l.split(",")
    expected = str(0 if rst else (a+b) % 16)
    if not (sa == ra == va == expected):
        raise ValueError(f"after edge {edge}: {sa}, {ra}, {va}, expected {expected}")
    if previous is not None and not (sb == rb == vb == previous):
        raise ValueError(f"before edge {edge}: {sb}, {rb}, {vb}, expected {previous}")
    rows.append([edge, rst, a, b, sb, rb, vb, sa, ra, va])
    previous = expected

for name, data in [("demo.csv", rows[:len(demo)]), ("all.csv", rows)]:
    with (out / name).open("w", newline="") as f:
        writer = csv.writer(f)
        writer.writerow(header)
        writer.writerows(data)
print(f"PASS: {len(demo)} demo + {len(rows)-len(demo)} exhaustive input triples")
print(f"Checked {len(rows)} post-edge outputs and {len(rows)-1} constrained pre-edge outputs.")
