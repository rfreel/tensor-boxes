# Relational observation and computational savings

Evidence snapshot, 2026-12-15. **UNKNOWN for promotion.** The objective is to preserve the derivations, adverse examples and reported performance comparisons for review. No performance record, novel theorem, Beal proof or simulator speedup is claimed.

## Reading the evidence

Start with [the perspective ledger](perspective-ledger.md). Keep the ability to notice, postpone commitment and preserve alternative interpretations. The [cumulative Lean file](AcidRain.lean) uses Rel as the domain primitive. Lean supplies logic, equality, types, arithmetic and classical reasoning where indicated. The earlier files in history are standalone working snapshots, including exploratory definitions. Do not import them together or count overlapping proofs twice.

| Question | Evidence in AcidRain.lean | Limit |
|---|---|---|
| Does availability imply a joint observation? | Joint.different_joint | Separate witnesses can disagree. |
| Do pairwise tensors preserve every distinction? | Shadow.no_common_decoder, Parity.no_global_match | Even exact local correspondences can conflict. |
| Can a model merge indistinguishable states? | Future.exact_merge, Experiment.cannot_merge | Depends on allowed inputs and tests. |
| Can uncertainty identify a useful question? | Ledger.derives_cell, Active.ask_merge_exact | Finite gaps and unconstrained completions. OpenWorld.no_universal_decider blocks unrestricted extrapolation. |
| Can an observer be chosen later? | Rain.reentry, Nonuniform.failure, Capacity.one_more | Uniformity matters. An arbitrary future predicate requires injectivity. |
| Does the fused generator cover every allowed history? | StreamRain.all_words, StreamRain.finite_depth | Exact membership and merge decisions do not imply a runtime gain. |

## Replay

From this directory, use a separate Lean and Mathlib v4.19.0 environment with Mathlib on LEAN_PATH. Run the following with Python 3 and assertions enabled.

```sh
sha256sum -c SHA256SUMS
python3 replay.py
python3 checks/moments.py
python3 checks/completions.py
```

The transcript records axiom dependencies for 343 named theorems and executable outputs. The Python examples independently check the complementary incidence tables and all 16 completions of the four-state example. The first blank alone can change the answer. The distinguishing input is [0,1]. These checks are development evidence, without independent sealed custody. Earlier failed controls included an irrelevant question admitted by a weaker rule (Ledger.spurious), and false agreement after hiding input zero (ExampleRun.missing).

The base repo's tensor/v1/ci.sh stopped at REBUILT after its initial controls. Its v4.36.0 checker suite, sealed comparisons and independent approval remain outstanding. The earlier successful transcript is archived. Export-time retries including one worker and direct execution were killed (SIGKILL). Fresh full replay remains UNKNOWN. Both Python checks passed. No repository gate was changed.

The observer directory preserves visualizations, the compressed 4,547-row index, reader and external archive checksum. The 192,775,522-byte observer-records.zip stays outside Git. Extract it separately before using the archive reader. The archive README describes the full archive.

## Computational savings ledger

Published comparisons only. Each row has its own denominator. No universal maximum follows.

| Method and primary source | Reported or calculated savings | Qualification |
|---|---|---|
| [Weighted ensemble](https://pmc.ncbi.nlm.nih.gov/articles/PMC3790806/) | About 10^18 in tail sampling, about 3 × 10^14 for a specified probability and precision | Extrapolated brute-force effort, statistical estimation |
| [Tokamak transport](https://nucleus.iaea.org/sites/fusionportal/Shared%20Documents/FEC%202020/fec2020-preprints/preprint1293.pdf) | Up to 10^12 for a surrogate component. Integrated example about 36× elapsed and 576× core-hours | Different baselines. Approximation, training outside inference |
| [Covered area](https://users.ime.usp.br/~egbirgin/publications/coveringsecond.pdf) | 271.92 seconds versus approximately one microsecond | Special two-disk example, different precision |
| [Routing](https://turing.iem.thm.de/routeplanning/hwy/hhTransit.pdf) | Over a million times for queries | Preprocessed road network |
| [HFusion](https://www.fing.edu.uy/inco/proyectos/fusion/benchmark.html) | 9.44 s to 0.001 s on a repetitive tree | Small benchmark. [Stream fusion](https://www.cs.tufts.edu/~nr/cs257/archive/duncan-coutts/stream-fusion.pdf) averaged 3% improvement with one 24% slowdown |
| [Genealogy compression](https://pmc.ncbi.nlm.nih.gov/articles/PMC13142413/) | 4,700× on one analysis, 110× against faster configuration | Lossless storage, statistical outputs highly concordant |
| [F-IVM](https://link.springer.com/article/10.1007/s00778-023-00817-w) | Up to three orders of magnitude for covariance maintenance | Query and workload dependent |
| [Symbolic verification](https://faculty.sist.shanghaitech.edu.cn/faculty/songfu/cav/BCLMD94.pdf) | Over 100× fewer nodes in one comparison | Separate pipeline with over 10^120 reachable states checked in 85 CPU minutes. State count is not speedup |

[Acid Rain and program fusion](https://dcastrop.github.io/files/2025-itp-hylomorphisms.pdf) motivated the late-observer experiment. The [Beal formalization scope](https://github.com/openai/math/blob/main/lean/docs/385.md) distinguishes its formal argument from the paper. Any transfer to simulation is a hypothesis. The next empirical test would compare equivalent outputs against a strong baseline with preprocessing, memory, querying and reconstruction included.
