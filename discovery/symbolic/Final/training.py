import json
from pathlib import Path

models = [
    (
        ["a", "a**2"],
        ["x0+u", "x1+2*u*x0+u**2"],
        ["x0-1", "x1-2*x0+1"],
        ["x0+y0", "x1+y1+2*x0*y0"],
        "x1-x0**2",
    ),
    (
        ["1", "a", "0", "1"],
        ["x0+u*x2", "x1+u*x3", "x2", "x3"],
        ["x0", "x1", "x2+v*x0", "x3+v*x1"],
        ["x0*y0+x1*y2", "x0*y1+x1*y3", "x2*y0+x3*y2", "x2*y1+x3*y3"],
        "x0*x3-x1*x2-1",
    ),
    (
        ["a", "a**2", "a**3"],
        ["x0+u", "x1+2*u*x0+u**2", "x2+3*u*x1+3*u**2*x0+u**3"],
        ["-x0", "x1", "-x2"],
        ["x0+y0", "x1+y1+2*x0*y0", "x2+y2+3*x1*y0+3*x0*y1"],
        "x2-x0**3",
    ),
    (
        ["a", "k*a", "a**2"],
        ["x0+u", "x1+k*u", "x2+2*x0*u+u**2"],
        ["x0*v", "x1*v", "x2*v**2"],
        ["x0+y0", "x1+y1", "x2+y2+2*x0*y0"],
        "x1**2-k**2*x2",
    ),
]
Path("laws.json").write_text(
    json.dumps(
        [dict(zip(["leaf", "first", "second", "fork"], m[:4])) for m in models],
        indent=2,
    )
)
Path("goals.json").write_text(json.dumps([m[-1] for m in models], indent=2))
Path("outside.json").write_text(
    json.dumps([["0", "1"], ["0", "0", "0", "0"], ["0", "0", "1"], ["0", "1", "0"]])
)
