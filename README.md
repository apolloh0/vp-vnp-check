# vp-vnp-check

A reproduction kit for an independent check of the Lean 4 formalisation of **VP ≠ VNP** in
[anthropics/formal-math](https://github.com/anthropics/formal-math) (folder `vp-vnp/`), at commit
[`11b6c7e3c927df2658f513b6b68ea7f8929c62c5`](https://github.com/anthropics/formal-math/tree/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp).

The results of the run are in [RESULTS.md](RESULTS.md). The write-up is
[What Did Lean Actually Prove?](https://gradprop.org/posts/what-did-lean-actually-prove) on Gradprop.

## Contents

| File | What it is | sha256 |
|---|---|---|
| [`verify-vp-vnp.sh`](verify-vp-vnp.sh) | Step 1: clones the pinned commit, builds it, and checks `sorry` warnings and axioms | `e0ff3e04b1439a8cfcdddbbe2dfd7b30b23347e8d02e17a2f047f9d9a40b4c4c` |
| [`probes/Probes.lean`](probes/Probes.lean) | Step 2: small known-answer tests of the definitions in `Statement.lean` | `8f548f0bee527de6d6b4b8f47441c4d51e341fa866209c4f9a63006ede93b725` |
| `README.md`, `RESULTS.md` | This documentation | |

Step 3 uses the upstream repository's own `comparator-check.sh` script, which is not copied here; the clone from Step 1 includes it.

## Requirements

- Steps 1 and 2: macOS or Linux, `bash` (macOS's stock 3.2 is fine), `git`, `curl`, about 10 GB of free disk. The
  script installs elan (Lean's toolchain manager) if it is missing. Lean and Mathlib come from the project's own
  `lean-toolchain` and `lake-manifest.json`.
- Step 3: **Linux only** (it needs a Landlock sandbox), plus Go, a Rust toolchain (`cargo`), `gcc`, `jq` and `git`.

## Step 1: build and axiom check

```bash
bash verify-vp-vnp.sh "$PWD/work"
```

The single argument is the work folder. The checkout goes in `work/repo` and the logs go in `work/logs/<timestamp>/`. If
you leave the argument out, the script uses a default folder under `$HOME`. The script:

1. installs elan if `lake` is not on `PATH` (into elan's default location under `$HOME`);
2. makes a sparse clone of `vp-vnp/` and `.github/` at the pinned commit and checks that `HEAD` is that commit;
3. checks that `vp-vnp/Statement.lean` has sha256 `f090345dafa13c7629ff0c0737bb1c2fe5d60e8b2d08372281cbb2e65b506ffd`
   (the file that was read and reviewed), that `Statement.lean` imports only `Mathlib`, and that `Challenge.lean`
   imports only `Statement`;
4. downloads Mathlib's prebuilt files (`lake exe cache get`);
5. runs `lake build` and checks that every `declaration uses sorry` warning is in `Challenge.lean`, and that there are
   as many as `Challenge.lean` has bare `sorry` lines;
6. runs the project's `scripts/PrintAxioms.lean` and checks that each of the five headline theorems
   (`Solution.mainTheorem`, `.mainTheoremApprox`, `.separation`, `.separationClosure`, `.permanent_over_real`) depends
   only on `propext`, `Classical.choice` and `Quot.sound`.

It prints `PASS`/`FAIL` for each check and ends with `RESULT: PASS` or `RESULT: FAIL`. The exit status is 0 only on a
pass. Options are set as environment variables: `FM_COMMIT=<sha>` checks another commit (a `Statement.lean` hash
mismatch then only gives a warning), and `HEARTBEAT=<sec>` sets how often a progress line prints (default 30). On macOS
the script keeps the machine awake with `caffeinate` while it runs.

## Step 2: known-answer probes

After Step 1 has built the project, run these commands, with `/path/to/vp-vnp-check` replaced by where you cloned this repo:

```bash
cd work/repo/vp-vnp
lake env lean /path/to/vp-vnp-check/probes/Probes.lean
```

Expected result: exit 0 with no errors and no warnings, then ten `#print axioms` lines (`Probes.P1` … `Probes.P8`, with
P6 split into `P6a`, `P6b`, `P6c`), each listing only `[propext, Classical.choice, Quot.sound]`. The file imports only
`Statement` and contains no `sorry`.

The probes test these definitions on small cases:

| Probe | Checks |
|---|---|
| P1 | `Computes` accepts an honest 5-gate circuit for `x₀·x₁ + 3` |
| P2 | `Computes` with 0 gates computes nothing |
| P3 | `perm ℚ 2` is the 2 × 2 permanent |
| P4 | `hc ℚ 2` is the 2 × 2 Hamiltonian cycle polynomial |
| P5 | `hc ℚ 3` is exactly the two 3-cycles |
| P6a/P6b | `Beyond` is neither vacuous nor always true (`c = 1`, `m = 2`) |
| P6c | `Beyond`'s threshold is strict at `m = 256`, where the bound is exactly 65536 |
| P7 | `Approximates` accepts an exact circuit |
| P8 | `VP` contains a trivially easy family |

## Step 3: comparator + nanoda (Linux)

Make a clone the same way as Step 1. Running `verify-vp-vnp.sh` on the Linux machine is the simplest way. Then run:

```bash
cd work/repo/vp-vnp
bash ../.github/scripts/comparator-check.sh
```

This is the upstream project's own CI check. It builds
comparator, lean4export, nanoda_lib and landrun at the commits the script
pins. It then checks that the proved theorems match the statements in `comparator.json` and use only the permitted
axioms, and has both the nanoda kernel and Lean's own kernel replay the exported proof. Success ends with
`Your solution is okay!` and `All 1 comparator configuration(s) accepted.`

## What this checks

- At the pinned commit, the project builds against its pinned Lean and Mathlib.
- The only `sorry`s are in `Challenge.lean`, the file of statements left to be proved. They are not in the solution.
- The five headline theorems depend only on Lean's three standard axioms: no `sorryAx`, and no axioms added by the
  project.
- The statement file is byte-for-byte the one that was reviewed.
- Two independent kernels (Lean's and nanoda) both accept the exported proof, and comparator confirms that the
  theorems proved are the ones stated in `comparator.json` (Step 3).
- On small cases, the definitions in `Statement.lean` (`Computes`, `Approximates`, `perm`, `hc`, `Beyond`, `VP`) give
  the expected answers (Step 2).

## What this does not establish

- **That `Statement.lean` formalises the mathematical claim correctly in general.** Every check above shows that
  *the Lean statement* is proved. Whether that statement means "VP ≠ VNP" as complexity theory defines it rests on a
  human reading of `Statement.lean`. The probes are evidence from small cases, not a proof of faithfulness.
- Anything about other commits. A different commit needs its own review of `Statement.lean`.
- That the tools themselves are correct: Lean, Mathlib, comparator, nanoda, lean4export and landrun are trusted.
- Full sandbox isolation in Step 3 on kernels with Landlock below ABI v9. See RESULTS.md: the run used landrun's
  best-effort mode on ABI v8. This affects only how the checking run is protected from the code it checks, not the
  verdict.
- Anything about the paper's prose, its novelty, or results it cites but does not formalise.

## Licence

- Code (`verify-vp-vnp.sh`, `probes/Probes.lean`): [Apache License 2.0](LICENSE).
- Documentation (`README.md`, `RESULTS.md`): [Creative Commons Attribution 4.0 International](LICENSE-docs).

Neither licence covers anthropics/formal-math itself, which this repo does not contain or redistribute.
