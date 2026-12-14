import json
from pathlib import Path

laws = {}
for d in (2, 4, 7):
    laws[f"Power{d}"] = dict(
        base=["a", f"a**{d}", "b"],
        step=["x0+u", f"(x0+u)**{d}", "v"],
        fork=["x0*y0", "x1*y1", "y2"],
    )
laws["Warp"] = dict(
    base=["a+b**2", "b", "a**3+k*b"], step=["x0", "x1", "x2"], fork=["x0", "x1", "x2"]
)
laws["Break"] = dict(base=["a", "a**2"], step=["x0", "x1+1"], fork=["x0", "x1"])
Path("laws.json").write_text(json.dumps(laws))
