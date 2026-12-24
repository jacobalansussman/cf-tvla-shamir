#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

echo "=== 1. Lake build ==="
lake build CFTVLAShamir Compare

echo "=== 2. Zero-cheat scan (excluding Challenge.lean) ==="
if grep -rnE '(^|[[:space:]])(sorry|admit|axiom|unsafe|implemented_by|native_decide|sorryAx|ofReduceBool)\b' \
    CFTVLAShamir.lean CFTVLAShamir/ Compare.lean; then
  echo "ERROR: Forbidden cheat token found!"
  exit 1
fi
echo "ZERO cheat tokens found."

echo "=== 3. Strict -DautoImplicit=false -DwarningAsError=true ==="
for f in \
  CFTVLAShamir/MomentLeakageAmbiguity.lean \
  CFTVLAShamir/MomentAttackBypass.lean \
  CFTVLAShamir/CFTVLACertification.lean \
  CFTVLAShamir/ShamirPrimeLeakageCFTVLA.lean \
  CFTVLAShamir/Defs.lean \
  CFTVLAShamir/DFTParseval.lean \
  CFTVLAShamir/SpectralCeiling.lean \
  CFTVLAShamir/AllOrderTVLABlind.lean \
  CFTVLAShamir/ShamirQuadraticThreshold.lean \
  CFTVLAShamir.lean \
  Compare.lean; do
  echo "  Checking $f ..."
  lake env lean -DautoImplicit=false -DwarningAsError=true "$f"
done

echo "=== 4. Challenge.lean compiles cleanly ==="
lake build Challenge

echo "=== 5. Structural Expr equality check (Challenge vs CFTVLAShamir) ==="
trap 'rm -f /tmp/check_expr_eq_b.lean' EXIT
cat << 'EOF' > /tmp/check_expr_eq_b.lean
import Lean
open Lean

def checkDecl (envC envS : Environment) (name : Name) (isDef : Bool) : IO Bool := do
  let some cC := envC.find? name | do IO.println s!"MISSING in Challenge: {name}"; return false
  let some cS := envS.find? name | do IO.println s!"MISSING in Solution: {name}"; return false
  let lpEq := cC.levelParams == cS.levelParams
  let tyEq := cC.type == cS.type
  let valEq := if isDef then cC.value? == cS.value? else true
  let extra := if isDef then s!", valueExactEq={valEq}" else ""
  IO.println s!"{name}: levelParams={lpEq}, typeExactEq={tyEq}{extra}"
  return lpEq && tyEq && valEq

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let envC ← importModules #[{ module := `Challenge }] {} 0
  let envS ← importModules #[{ module := `CFTVLAShamir }] {} 0
  let defs := [
    `CFTVLAShamir.dft,
    `CFTVLAShamir.wEven,
    `CFTVLAShamir.wOdd,
    `CFTVLAShamir.cfDiscrete,
    `CFTVLAShamir.cfGaussianSmoothed
  ]
  let thms := [
    `CFTVLAShamir.dft_parseval_exact,
    `CFTVLAShamir.cf_tvla_spectral_all_classifier_ceiling,
    `CFTVLAShamir.all_order_tvla_blind_cf_gaussian_separated,
    `CFTVLAShamir.shamir_quadratic_leakage_sharp_threshold
  ]
  let mut ok := true
  for d in defs do
    let r ← checkDecl envC envS d true
    ok := ok && r
  for t in thms do
    let r ← checkDecl envC envS t false
    ok := ok && r
  if ok then
    IO.println "COMPARATOR EXACT-EXPR CHECK: ALL PASSED"
  else
    IO.println "COMPARATOR EXACT-EXPR CHECK: FAILED"
    IO.Process.exit 1
EOF
lake env lean --run /tmp/check_expr_eq_b.lean
rm -f /tmp/check_expr_eq_b.lean

echo "=== 6. Fresh independent kernel replay (leanchecker on Compare) ==="
lake env leanchecker --verbose --fresh Compare

echo "=== ALL VERIFICATION CHECKS PASSED ==="
