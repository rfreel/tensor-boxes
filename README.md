# Tensor boxes | v0.1.0

[Frame C factory and review guide](lean/docs/frame-c.md) · [Conjecture ledger](LEDGER.md)

One Git history for the tensor-box, invariant-discovery and descent projects.
The original projects remain independently runnable. Each retains its own
Lean module names, inputs, frozen experiments, logs and local instructions.

**Start here** · [current tensor engine](discovery/escape/README.md) ·
[descent synthesis](descent/strategy/README.md) ·
[version and recovery guide](docs/versions.md) ·
[full delivery index](docs/index.md)

## Project map

| Area | Entry points | What to use it for |
|---|---|---|
| Core | [rational tensors](core/tensor/zwicky.py), [quotient](core/quotient/README.md), [recursion](core/recursive/README.md), [Lean proofs](core/lean/README.md) | Construct boxes and retain observable state |
| Discovery | [finite](discovery/finite/README.md), [forge](discovery/forge/README.md), [recursive](discovery/recursive/README.md) | Compare finite closure and recurrence synthesis |
| Symbolic discovery | [polynomials](discovery/symbolic/README.md), [adaptive](discovery/adaptive/README.md), [language limits](discovery/escape/README.md) | Read learned invariants and their certified limits |
| Descent | [dyadic](descent/dyadic/README.md), [joint](descent/joint/README.md), [strategy](descent/strategy/README.md), [five proofs](descent/strategy/Five.lean) | Trace the move from covers to synthesized strategies |
| Applications | [Hendel 8](applications/hendel/08/README.md), [12](applications/hendel/12/README.md), [13](applications/hendel/13/README.md) | Check run lengths and square words |
| Tensor path | [proof](applications/path/proof/README.md), [asymptotic](applications/path/asymptotic/README.md), [strict](applications/path/strict/README.md) | Compare the path bounds and formalization |
| Backend | [Bend 2 and Lean](backends/bend2/README.md) | Reproduce the cross-language checks |

## First checks

Run from this directory after extracting the entire archive with its hidden Git folder.
Use Git and Python 3.10 or newer. The proof check also needs Lean 4.36.0
and leanchecker on PATH.

```sh
git status --short --branch
python3 tools/check.py
python3 tools/check.py --proofs
```

The fast check validates the imported files against the preserved baseline.
The proof check replays 15 existing Lean solution or theorem exports and
builds and checks Five.lean in a temporary directory. It does not rebuild
all projects or check that each exported statement matches a mathematical
question. See [release checks](docs/checks.md) for the scope.

## Next experiment

```sh
git switch -c experiment/next-language
python3 tools/start.py discovery/escape next-language
git add work/next-language
git commit -m "Start language experiment from the frozen escape engine"
```

Keep new runs under `work/`. The copied logs belong to the earlier run.
For a new release, regenerate relevant evidence and record any unresolved
claims. The open Sierpiński minimum problems remain unresolved here.
