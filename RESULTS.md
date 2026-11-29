# VP ≠ VNP: verification results

Run dates: Step 1 on 2026-11-28 (re-run with the corrected script); Steps 2 and 3 on 2026-11-24. **All three steps
passed.** There is one caveat, below: Step 3's sandbox ran in best-effort mode. An earlier Step 1 run, on 2026-11-24,
used a script version with a defective `sorry` check; that is described under Step 1.

- Repository: https://github.com/anthropics/formal-math, folder `vp-vnp/`
- Commit checked: `11b6c7e3c927df2658f513b6b68ea7f8929c62c5` (confirmed with `git rev-parse HEAD`)
- `Statement.lean` sha256: `f090345dafa13c7629ff0c0737bb1c2fe5d60e8b2d08372281cbb2e65b506ffd` (the reviewed file)
- Toolchain: elan 4.4.0, Lean 4.33.1, Mathlib as pinned in the project's manifest (via `lake exe cache get`)
- Steps 1–2 ran on macOS (Apple silicon). Step 3 ran in an Ubuntu 26.04 arm64 virtual machine on the same computer.
- Checkouts were sparse (`vp-vnp/` and `.github/` only). No tracked files were modified (`git status` clean).

The run logs are not part of this repository. The quoted lines below are copied verbatim from them.

## Step 1: build and axioms: PASS

Run on 2026-11-28 with `verify-vp-vnp.sh` exactly as in this repository (sha256
`e0ff3e04b1439a8cfcdddbbe2dfd7b30b23347e8d02e17a2f047f9d9a40b4c4c`), in a new, empty work folder. The script took
17m51s. Check lines from `summary.txt` (each starts with the clock time and the time since the start):

```
[17:10:48 +0m09s] PASS  Statement.lean is the reviewed file (sha256 f090345dafa13c7629ff0c0737bb1c2fe5d60e8b2d08372281cbb2e65b506ffd)
[17:12:42 +2m03s] PASS  Mathlib cache fetched
[17:28:14 +17m35s] PASS  lake build succeeded
[17:28:14 +17m35s] PASS  sorry warnings: 5, all in Challenge.lean (it has 5 sorry lines)
[17:28:29 +17m50s] PASS  Solution.mainTheorem uses only standard axioms
[17:28:29 +17m50s] PASS  Solution.mainTheoremApprox uses only standard axioms
[17:28:29 +17m50s] PASS  Solution.separation uses only standard axioms
[17:28:29 +17m50s] PASS  Solution.separationClosure uses only standard axioms
[17:28:29 +17m50s] PASS  Solution.permanent_over_real uses only standard axioms
[17:28:30 +17m51s] RESULT: PASS. The headline theorems build and rest only on Lean's three standard axioms.
[17:28:30 +17m51s] Not covered here: the comparator/nanoda re-check (Linux only) and whether Statement.lean says what is claimed.
```

Axiom lines (`axioms.log`):

```
'Solution.mainTheorem' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.mainTheoremApprox' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.separation' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.separationClosure' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.permanent_over_real' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`lake build` ended with `Build completed successfully (9032 jobs).`

`build.log` contains exactly 5 `sorry` warnings, all in `Challenge.lean`. No other line of the log mentions `sorry`:

```
warning: Challenge.lean:17:8: declaration uses `sorry`
warning: Challenge.lean:20:8: declaration uses `sorry`
warning: Challenge.lean:23:8: declaration uses `sorry`
warning: Challenge.lean:26:8: declaration uses `sorry`
warning: Challenge.lean:29:8: declaration uses `sorry`
```

The axiom check also rules out `sorry` in the headline theorems on its own, because a `sorry` would appear there as
`sorryAx`.

### History: the `sorry` check in the first run could not fail

The first Step 1 run, on 2026-11-24, used an earlier version of the script and reported
`sorry warnings: 0, all in Challenge.lean (expected 5)`. Lean 4.33.1 prints ``declaration uses `sorry` `` with
backticks, but that version searched for `declaration uses 'sorry'` with single quotes. The pattern never matched, so
the check passed without testing anything. A manual re-check of that run's `build.log` found the same 5 warnings as
above, so its conclusion stood.

The script in this repository is the corrected version. Its `sorry` check matches either quote style
(`declaration uses .sorry.`) and fails when the count differs from the number of bare `sorry` lines in
`Challenge.lean`. **This exact version was run on 2026-11-28**, and its output is quoted above.

## Step 2: known-answer probes: all proved

`probes/Probes.lean` imports only `Statement` and sits outside the clone. It was checked from `vp-vnp/` with
`lake env lean <path>/Probes.lean`: exit 0, no errors, no warnings. The file contains no `sorry`; the word appears only
in comments.

| Probe | Statement | Result |
|---|---|---|
| P1 | `Computes (X 0 * X 1 + C 3 : MvPolynomial (Fin 2) ℚ) 5` | proved (circuit x₀, x₁, x₀x₁, 3, x₀x₁+3) |
| P2 | `¬ Computes (X 0 : MvPolynomial (Fin 1) ℚ) 0` | proved |
| P3 | `perm ℚ 2 = X (0,0) * X (1,1) + X (1,0) * X (0,1)` | proved |
| P4 | `hc ℚ 2 = X (0,1) * X (1,0)` | proved |
| P5 | `hc ℚ 3 = X (0,1) * X (1,2) * X (2,0) + X (0,2) * X (2,1) * X (1,0)` | proved |
| P6 | `¬ Beyond 1 2 1` and `Beyond 1 2 3` | both proved (P6a, P6b) |
| P6c | `¬ Beyond 1 256 65536 ∧ Beyond 1 256 65537` | proved (added after Step 3; the bound is exactly 256^(8^(1/3)) = 256² = 65536) |
| P7 | `Approximates (X 0 : MvPolynomial (Fin 1) ℚ) 1` | proved |
| P8 | `{ vars := fun _ => Fin 1, poly := fun _ => X 0 } ∈ VP ℚ` | proved (a = 1) |

Axioms of the probes themselves (`#print axioms`):

```
'Probes.P1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Probes.P2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Probes.P3' depends on axioms: [propext, Classical.choice, Quot.sound]
'Probes.P4' depends on axioms: [propext, Classical.choice, Quot.sound]
'Probes.P5' depends on axioms: [propext, Classical.choice, Quot.sound]
'Probes.P6a' depends on axioms: [propext, Classical.choice, Quot.sound]
'Probes.P6b' depends on axioms: [propext, Classical.choice, Quot.sound]
'Probes.P6c' depends on axioms: [propext, Classical.choice, Quot.sound]
'Probes.P7' depends on axioms: [propext, Classical.choice, Quot.sound]
'Probes.P8' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Notes:

- P5 is proved, not assumed. A helper lemma (`isCycleOn_univ_iff`) shows that on a finite type, `IsCycleOn Set.univ`
  means every point reaches every other point in fewer than |Perm α| steps. That makes the filter in `hc` decidable.
  `decide` then checks all 6 permutations of `Fin 3` and finds exactly `finRotate 3` and its inverse.
- The probe statements were not changed from their original specification while they were being proved.
- P6c was re-checked with the same command (exit 0, no errors, no warnings; the axiom lines above come from that run).
  It tests that `Beyond` uses a strict `<` at a non-trivial `m`, where both `logb` and the cube root have to be
  evaluated: `logb 2 256 = 8` via `Real.logb_rpow`, `8 ^ (1/3) = 2` via `Real.rpow_mul` on `2 ^ 3`, then
  `256 ^ (2 : ℝ) = 65536`. The bound is exactly 65536, so 65536 gates is not "beyond" and 65537 is. Helper lemmas:
  `logb_256`, `cuberoot_8`, `bound_256`.
- P1–P8 test the definitions on small cases. They do not show that `Statement.lean` matches the paper's claim in
  general.

## Step 3: comparator + nanoda on Linux: PASS (`Your solution is okay!`)

Machine: Ubuntu 26.04 ("resolute"), arm64, 12 CPUs, 15 GB RAM, created fresh for this step. Active Linux security
modules: `capability,landlock,yama,bpf`. Tools: Go 1.26.8, jq 1.8.1, git 2.53.0, gcc 15.2.0 (from apt); cargo/rustc
1.100.0 (rustup); elan 4.4.0.

The clone was a fresh sparse checkout made inside the VM, with the same layout as Step 1. `HEAD` =
`11b6c7e3c927df2658f513b6b68ea7f8929c62c5`. `Statement.lean` sha256 = `f090345d…6ffd` (the reviewed file).
`comparator-check.sh` sha256 = `44e52bf0…7bc3a`, byte-identical to the copy in the Step 1 clone.

`lake exe cache get`: all 8690 Mathlib files downloaded and decompressed, exit 0.

`bash ../.github/scripts/comparator-check.sh` (run from `vp-vnp/`): exit 0, 9m13s. Tool versions as built by the script:

| Tool | Commit | Note |
|---|---|---|
| comparator | `575674928e239f5bc452aab72d1dd7b0f1326494` | built with its own pinned toolchain, Lean 4.34.0-rc1 |
| lean4export | `15f6055e299ad5b89345e533cc2192f4cc00f659` | tag `v4.33.0`. There is no `v4.33.1` tag, so the script's documented fallback took v4.33.0 and built it with the project's 4.33.1 |
| nanoda_lib | `68d5ca9db226849b41a6fff59d796ff19d0a8840` | `cargo build --release --locked` |
| landrun | `811cfff51ceaf3d9843708aa6d22e9b84ccac8b4` | `go install`, CGO off |

Config: `comparator.json`, the project's only comparator config. It lists five theorems (`Solution.mainTheorem`,
`.mainTheoremApprox`, `.separation`, `.separationClosure`, `.permanent_over_real`) and permits exactly the axioms
propext, Quot.sound and Classical.choice. The script forces nanoda on. Final lines of the comparator output:

```
Running nanoda kernel on solution
nanoda kernel accepts the solution
Running Lean default kernel on solution.
Lean default kernel accepts the solution
Your solution is okay!
PASS comparator.json
All 1 comparator configuration(s) accepted.
```

Inside the sandboxed builds, the only `sorry` warnings are the same five in `Challenge.lean` (lines 17, 20, 23, 26, 29).
The other 79 warnings are linter notes (unused variables, unused tactics, exponent threshold). There are no errors.

### Caveat: the sandbox ran in best-effort mode on Landlock ABI v8

Run on its own, this landrun build refuses to start on the VM's kernel: `missing kernel Landlock support. Got Landlock
ABI v8, wanted {Landlock V9; …}`. comparator always calls it with `--best-effort --ro / --rw /dev -ldd -add-exec`
(comparator `Main.lean:81`), so landrun fell back to the ABI v8 rules. To check that the fallback still enforces
something, landrun was run with comparator's exact flags:

- write to the home directory without a grant: `Permission denied` (blocked)
- write to the home directory with an explicit `--rwx` grant for it: succeeds (control)
- a granted `bash` running an ungranted `/usr/bin/id`: `Permission denied`, exit 126 (blocked)

So writes and program execution were restricted during the run. Whatever ABI v9 adds over v8 was not enforced. The
sandbox only protects the checking run from the code being checked. The verdict itself comes from comparator's
statement comparison and from the two kernels replaying the export, and both kernels accepted.

### Other observations

- elan was installed with `curl … elan-init.sh | sh -s -- -y --default-toolchain none` from elan's `master` branch,
  not a pinned version. By default elan-init adds a line to the shell profile that puts elan on `PATH`. Shells opened
  before the install need to source elan's `env` file.
- Disk: the checkout with `.lake` takes 9.8 GB. Mathlib's download cache is stored separately.
- In the VM, downloads from `static.rust-lang.org` failed twice with `TLS connect error … unexpected eof while reading`
  and then worked. Name resolution pointed at an address range that local proxies and VPNs use for fake IPs, so the
  failures were probably on the local network path, not upstream. The apt `rustc`/`cargo` fallback was not needed.

## Not covered

No step checks whether `Statement.lean` says what the paper claims in general. That rests on a human reading of
`Statement.lean`, with P1–P8 as evidence on small cases. See also "What this does not establish" in
[README.md](README.md).
