#!/usr/bin/env bash
# verify-vp-vnp.sh — build Anthropic's VP ≠ VNP Lean proof and check what it rests on.
#
# What it does, at the commit that was reviewed (pinned below):
#   1. installs elan (Lean's toolchain manager) if it is missing
#   2. clones only vp-vnp/ and .github/ of anthropics/formal-math, at the pinned commit
#   3. checks that Statement.lean is byte-identical to the reviewed one
#   4. downloads Mathlib's prebuilt files (lake exe cache get)
#   5. builds the project (lake build) and checks that 'sorry' appears only in Challenge.lean
#   6. prints the axioms of the five headline theorems and checks they are only
#      propext, Classical.choice and Quot.sound
# A heartbeat line every HEARTBEAT seconds shows the run is alive; the Mac is kept awake
# while it runs (caffeinate). The checkout and logs stay under the work folder (logs in <workdir>/logs/);
# elan and the Lean toolchain go to ~/.elan, and Mathlib's download cache usually to ~/.cache/mathlib.
#
# Usage:  bash verify-vp-vnp.sh [workdir]        default workdir: ~/scratch/formal-math
# Env:    FM_COMMIT=<sha>  check another commit (the Statement.lean hash check is then only a warning)
#         HEARTBEAT=<sec>  progress interval, default 30
#
# Works with macOS's stock bash 3.2. Needs git and curl. About 10 GB of free disk.
set -euo pipefail

FM_URL="https://github.com/anthropics/formal-math"
REVIEWED_COMMIT="11b6c7e3c927df2658f513b6b68ea7f8929c62c5"
REVIEWED_STATEMENT_SHA256="f090345dafa13c7629ff0c0737bb1c2fe5d60e8b2d08372281cbb2e65b506ffd"
FM_COMMIT="${FM_COMMIT:-$REVIEWED_COMMIT}"
WORKDIR="${1:-$HOME/scratch/formal-math}"
HEARTBEAT="${HEARTBEAT:-30}"
ALLOWED_AXIOMS="propext Classical.choice Quot.sound"
THEOREMS="Solution.mainTheorem Solution.mainTheoremApprox Solution.separation Solution.separationClosure Solution.permanent_over_real"
MIN_FREE_GB=10

START=$(date +%s)
LOGDIR="$WORKDIR/logs/$(date +%Y%m%d-%H%M%S)"
mkdir -p "$LOGDIR"
SUMMARY="$LOGDIR/summary.txt"
FAILURES=0

elapsed() { local s=$(( $(date +%s) - START )); printf '%dm%02ds' $((s / 60)) $((s % 60)); }
say()  { printf '[%s +%s] %s\n' "$(date +%H:%M:%S)" "$(elapsed)" "$*" | tee -a "$SUMMARY"; }
pass() { say "PASS  $*"; }
fail() { say "FAIL  $*"; FAILURES=$((FAILURES + 1)); }
die()  { say "STOP  $*"; say "Logs: $LOGDIR"; exit 1; }

sha256_of() {
  if command -v shasum >/dev/null 2>&1; then shasum -a 256 "$1" | awk '{print $1}'
  else sha256sum "$1" | awk '{print $1}'; fi
}

# Run a command in the background with its output in a log, printing a heartbeat line
# (the latest "[n/N]" progress line, or else the last line of output) every HEARTBEAT seconds.
run_with_heartbeat() {  # <label> <logfile> <command...>
  local label="$1" log="$2" pid n=0 last rc
  shift 2
  "$@" >"$log" 2>&1 &
  pid=$!
  while kill -0 "$pid" 2>/dev/null; do
    sleep 1
    n=$((n + 1))
    if [ $((n % HEARTBEAT)) -eq 0 ]; then
      last=$(tr '\r' '\n' <"$log" | grep -Eo '\[[0-9]+/[0-9]+\].*' | tail -n 1 || true)
      [ -n "$last" ] || last=$(tr '\r' '\n' <"$log" | grep -v '^[[:space:]]*$' | tail -n 1 || true)
      say "$label ... $(printf '%s' "${last:-working}" | cut -c1-110)"
    fi
  done
  set +e
  wait "$pid"
  rc=$?
  set -e
  return "$rc"
}

# Keep the Mac awake for as long as this script runs.
if command -v caffeinate >/dev/null 2>&1; then caffeinate -i -w $$ & fi

say "VP != VNP verification run; work folder $WORKDIR; logs $LOGDIR"

# --- 0. Preflight ------------------------------------------------------------------------------------
for tool in git curl; do command -v "$tool" >/dev/null 2>&1 || die "$tool is required"; done
free_gb=$(( $(df -Pk "$WORKDIR" | awk 'NR == 2 {print $4}') / 1024 / 1024 ))
[ "$free_gb" -ge "$MIN_FREE_GB" ] || die "only ${free_gb} GB free under $WORKDIR; need ${MIN_FREE_GB} GB"
say "Free disk: ${free_gb} GB"

# --- 1. elan -----------------------------------------------------------------------------------------
if [ -f "$HOME/.elan/env" ]; then . "$HOME/.elan/env"; fi
if ! command -v lake >/dev/null 2>&1; then
  say "Installing elan (Lean toolchain manager) into ~/.elan"
  curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
    | sh -s -- -y --default-toolchain none >"$LOGDIR/elan-install.log" 2>&1 \
    || die "elan install failed; see $LOGDIR/elan-install.log"
  . "$HOME/.elan/env"
fi
say "elan: $(elan --version 2>/dev/null || echo unknown)"

# --- 2. Clone the pinned commit ------------------------------------------------------------------------
REPO="$WORKDIR/repo"
if [ ! -d "$REPO/.git" ]; then
  say "Cloning $FM_URL (vp-vnp/ and .github/ only)"
  git clone --quiet --filter=blob:none --no-checkout --depth 1 "$FM_URL" "$REPO"
fi
git -C "$REPO" sparse-checkout set vp-vnp .github
git -C "$REPO" fetch --quiet --depth 1 --filter=blob:none origin "$FM_COMMIT"
git -C "$REPO" checkout --quiet --detach FETCH_HEAD
head_now=$(git -C "$REPO" rev-parse HEAD)
[ "$head_now" = "$FM_COMMIT" ] || die "checked out $head_now, expected $FM_COMMIT"
say "Checked out $head_now"
main_now=$(git ls-remote "$FM_URL" refs/heads/main 2>/dev/null | awk '{print $1}' || true)
if [ -n "$main_now" ] && [ "$main_now" != "$FM_COMMIT" ]; then
  say "Note: the repo's main is now at $main_now; this run checks $FM_COMMIT"
fi

PROJECT="$REPO/vp-vnp"
cd "$PROJECT"

# --- 3. The trusted statement file ----------------------------------------------------------------------
stmt_sha=$(sha256_of Statement.lean)
if [ "$stmt_sha" = "$REVIEWED_STATEMENT_SHA256" ]; then
  pass "Statement.lean is the reviewed file (sha256 $stmt_sha)"
elif [ "$FM_COMMIT" = "$REVIEWED_COMMIT" ]; then
  fail "Statement.lean sha256 $stmt_sha differs from the reviewed $REVIEWED_STATEMENT_SHA256"
else
  say "Note: Statement.lean differs from the reviewed version (sha256 $stmt_sha); re-read it before trusting the result"
fi
if grep -v '^import Statement$' Challenge.lean | grep -q '^import '; then
  fail "Challenge.lean imports something besides Statement"
fi
if grep -v '^import Mathlib$' Statement.lean | grep -q '^import '; then
  fail "Statement.lean imports something besides Mathlib"
fi

# --- 4. Mathlib's prebuilt files ----------------------------------------------------------------------
say "Fetching dependencies and Mathlib's prebuilt files (several GB; first run takes a while)"
run_with_heartbeat "cache get" "$LOGDIR/cache-get.log" lake exe cache get \
  || die "lake exe cache get failed; see $LOGDIR/cache-get.log"
pass "Mathlib cache fetched"

# --- 5. Build -------------------------------------------------------------------------------------------
say "Building the project (lake build)"
if run_with_heartbeat "build" "$LOGDIR/build.log" lake build; then
  pass "lake build succeeded"
else
  tail -n 30 "$LOGDIR/build.log" | tee -a "$SUMMARY"
  die "lake build failed; see $LOGDIR/build.log"
fi
# Lean quotes the word as `sorry` (backticks) in current versions and 'sorry' in some older ones: match any quote.
# The count must equal the number of bare `sorry` lines in Challenge.lean, so a pattern that silently matches
# nothing fails instead of passing.
SORRY_PAT='declaration uses .sorry.'
sorry_expected=$(grep -cE '^[[:space:]]*sorry[[:space:]]*$' Challenge.lean || true)
sorry_all=$(grep -cE "$SORRY_PAT" "$LOGDIR/build.log" || true)
sorry_elsewhere=$(grep -E "$SORRY_PAT" "$LOGDIR/build.log" | grep -vc 'Challenge\.lean' || true)
if [ "${sorry_elsewhere:-0}" -ne 0 ]; then
  fail "$sorry_elsewhere sorry warning(s) outside Challenge.lean:"
  grep -E "$SORRY_PAT" "$LOGDIR/build.log" | grep -v 'Challenge\.lean' | tee -a "$SUMMARY"
elif [ "${sorry_expected:-0}" -gt 0 ] && [ "${sorry_all:-0}" -eq "$sorry_expected" ]; then
  pass "sorry warnings: $sorry_all, all in Challenge.lean (it has $sorry_expected sorry lines)"
else
  fail "found ${sorry_all:-0} sorry warning(s), expected $sorry_expected from Challenge.lean; check the build log's wording"
fi

# --- 6. Axioms ------------------------------------------------------------------------------------------
say "Printing the axioms of the headline theorems"
AXLOG="$LOGDIR/axioms.log"
lake env lean scripts/PrintAxioms.lean >"$AXLOG" 2>&1 || die "PrintAxioms failed; see $AXLOG"
cat "$AXLOG" >>"$SUMMARY"
for thm in $THEOREMS; do
  line=$(grep -F "'$thm' depends on axioms:" "$AXLOG" || true)
  if [ -z "$line" ]; then
    if grep -qF "'$thm' does not depend on any axioms" "$AXLOG"; then pass "$thm uses no axioms"
    else fail "$thm: no axiom report found"; fi
    continue
  fi
  bad=""
  for ax in $(printf '%s\n' "$line" | sed -E 's/.*\[(.*)\].*/\1/' | tr ',' ' '); do
    case " $ALLOWED_AXIOMS " in *" $ax "*) ;; *) bad="$bad $ax" ;; esac
  done
  if [ -z "$bad" ]; then pass "$thm uses only standard axioms"; else fail "$thm uses extra axiom(s):$bad"; fi
done

# --- Result ---------------------------------------------------------------------------------------------
say "Disk used by the checkout: $(du -sh "$REPO" 2>/dev/null | awk '{print $1}')"
if [ "$FAILURES" -eq 0 ]; then
  say "RESULT: PASS. The headline theorems build and rest only on Lean's three standard axioms."
  say "Not covered here: the comparator/nanoda re-check (Linux only) and whether Statement.lean says what is claimed."
else
  say "RESULT: FAIL ($FAILURES check(s) failed)"
fi
say "Summary: $SUMMARY"
[ "$FAILURES" -eq 0 ]
