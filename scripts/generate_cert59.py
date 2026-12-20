#!/usr/bin/env python3
"""
Generate the self-contained, pure-kernel Lean 4 certificate files for the
((59, 2, 9)) qubit permutation-invariant quantum deletion code refuting
Conjecture 3.1 of Bond et al. (arXiv:2603.10981).

Generates:
  - lean/PIDeletionCode/CertData59.lean
  - lean/PIDeletionCode/CertMatrixL59.lean
  - lean/PIDeletionCode/CertMatrixR59.lean
  - data/code_59_2_9.json
"""

import json
import math
import os
from fractions import Fraction
import numpy as np

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LEAN_DIR = os.path.join(ROOT, "lean", "PIDeletionCode")
DATA_DIR = os.path.join(ROOT, "data")
os.makedirs(DATA_DIR, exist_ok=True)

n, t = 59, 8
m = t // 2
S = 57       # common exponent so C(51,w) * 2^{52 + eqShift[i] - e[w+j] - e[w+k]} is Nat
bv = 24      # v0 denominator 2^24
bm = 8       # M denominator 2^8
bj = 15      # J_tilde denominator 2^15
bdelta = 14  # delta = 2^{-14}
bq = 8       # qTop denominator 2^8

D_pairs = [(j, k) for j in range(t + 1) for k in range(j, t + 1) if j + k < t]
C_pairs = [(j, k) for j in range(t + 1) for k in range(t + 1) if j + k < t]
assert len(D_pairs) == 20 and len(C_pairs) == 36
eqs = [(False, j, k) for (j, k) in D_pairs] + [(True, j, k) for (j, k) in C_pairs]

e59 = [int(math.floor(0.5 * math.log2(math.comb(n, r)))) for r in range(n + 1)]
assert all(e59[r] == e59[n - r] for r in range(n + 1))
assert e59[59] == 0 and max(e59) == 27

choose51 = [math.comb(n - t, w) for w in range(n - t + 1)]

# Build float quadratic matrices & compute eq_pow / eqShift
Q_float, eq_pow = [], []
for is_cross, j, k in eqs:
    M = np.zeros((n + 1, n + 1), dtype=np.float64)
    for w in range(n - t + 1):
        coeff = choose51[w] * (2.0 ** (-(e59[w + j] + e59[w + k])))
        if not is_cross:
            p1, q1 = w + j, w + k
            M[p1, q1] += 0.5 * coeff
            M[q1, p1] += 0.5 * coeff
            sgn = -1.0 if (j + k) % 2 == 0 else 1.0
            p2, q2 = n - (w + j), n - (w + k)
            M[p2, q2] += 0.5 * sgn * coeff
            M[q2, p2] += 0.5 * sgn * coeff
        else:
            sgn = 1.0 if (w + k) % 2 == 0 else -1.0
            p1, q1 = w + j, n - (w + k)
            M[p1, q1] += 0.5 * sgn * coeff
            M[q1, p1] += 0.5 * sgn * coeff
    p = int(round(math.log2(np.linalg.norm(M))))
    eq_pow.append(p)
    Q_float.append(M * (2.0 ** (-p)))

eq_shift = [5 - p for p in eq_pow]
assert all(s >= 2 for s in eq_shift)

# Solve seed = 6
rng = np.random.default_rng(6)
u = rng.normal(size=n + 1)
u /= np.linalg.norm(u)
for it in range(200):
    F = np.array([u @ Q @ u for Q in Q_float])
    J = np.array([2.0 * (Q @ u) for Q in Q_float])
    res = np.linalg.norm(F)
    if res < 1e-15:
        break
    u = u + np.linalg.solve(J.T @ J + min(1e-2, res) * np.eye(n + 1), -J.T @ F)
    u /= np.linalg.norm(u)
u = u / u[59]

fixed_vals = {0: Fraction(1, 1), 15: Fraction(1, 4), 28: Fraction(1, 2), 59: Fraction(1, 1)}
cols = [c for c in range(n + 1) if c not in fixed_vals]
assert len(cols) == 56

v = np.array([u[c] for c in cols], dtype=np.float64)
for it in range(50):
    uu = np.zeros(n + 1)
    for idx, c in enumerate(cols):
        uu[c] = v[idx]
    for c, val in fixed_vals.items():
        uu[c] = float(val)
    F = np.array([uu @ Q @ uu for Q in Q_float])
    J = np.array([2.0 * (Q @ uu) for Q in Q_float])[:, cols]
    if np.linalg.norm(F, np.inf) < 1e-15:
        break
    v = v + np.linalg.solve(J, -F)

# Exact integer data
v0_int = [int(round(x * (1 << bv))) for x in v]
u0_int = [0] * (n + 1)
for idx, c in enumerate(cols):
    u0_int[c] = v0_int[idx]
for c, val in fixed_vals.items():
    u0_int[c] = int(val * (1 << bv))

def cw_int(idx_eq, w):
    _, j, k = eqs[idx_eq]
    shift = 52 + eq_shift[idx_eq] - e59[w + j] - e59[w + k]
    assert shift >= 0
    return choose51[w] << shift

# Exact F0_int and J0_int
F0_int = []
for i, (is_cross, j, k) in enumerate(eqs):
    acc = 0
    for w in range(n - t + 1):
        cw = cw_int(i, w)
        if not is_cross:
            sgn = -1 if (j + k) % 2 == 0 else 1
            acc += cw * (u0_int[w + j] * u0_int[w + k] + sgn * u0_int[n - (w + j)] * u0_int[n - (w + k)])
        else:
            sgn = 1 if (w + k) % 2 == 0 else -1
            acc += sgn * cw * u0_int[w + j] * u0_int[n - (w + k)]
    F0_int.append(acc)

assert max(abs(x) for x in F0_int) <= (1 << 82)

J0_int = [[0] * 56 for _ in range(56)]
for i, (is_cross, j, k) in enumerate(eqs):
    for col_idx, c in enumerate(cols):
        acc = 0
        if not is_cross:
            if j <= c and c - j < 52:
                w = c - j
                acc += cw_int(i, w) * u0_int[w + k]
            if k <= c and c - k < 52:
                w = c - k
                acc += cw_int(i, w) * u0_int[w + j]
            sgn = -1 if (j + k) % 2 == 0 else 1
            if c + j <= n and n - (c + j) < 52:
                w = n - (c + j)
                acc += sgn * cw_int(i, w) * u0_int[n - (w + k)]
            if c + k <= n and n - (c + k) < 52:
                w = n - (c + k)
                acc += sgn * cw_int(i, w) * u0_int[n - (w + j)]
        else:
            if j <= c and c - j < 52:
                w = c - j
                sgn = 1 if (w + k) % 2 == 0 else -1
                acc += sgn * cw_int(i, w) * u0_int[n - (w + k)]
            if c + k <= n and n - (c + k) < 52:
                w = n - (c + k)
                sgn = 1 if (w + k) % 2 == 0 else -1
                acc += sgn * cw_int(i, w) * u0_int[w + j]
        J0_int[i][col_idx] = acc

shift_J = S + bv - bj  # 66
Jt_int = [[(J0_int[i][col] + (1 << (shift_J - 1))) >> shift_J for col in range(56)] for i in range(56)]
assert max(abs(J0_int[i][col] - (Jt_int[i][col] << shift_J)) for i in range(56) for col in range(56)) <= (1 << 65)

M_float = np.linalg.inv(J)
M_int = [[int(round(M_float[r, i] * (1 << bm))) for i in range(56)] for r in range(56)]
assert max(sum(abs(M_int[r][i]) for i in range(56)) for r in range(56)) <= 32768
assert sum(abs(M_int[r][i]) for r in range(56) for i in range(56)) <= 1048576

scale_MJ = 1 << (bm + bj)  # 8388608
assert max(
    sum(abs((scale_MJ if r == k else 0) - sum(M_int[r][i] * Jt_int[i][k] for i in range(56))) for k in range(56))
    for r in range(56)
) <= (scale_MJ >> 3)  # 1048576

assert max(
    sum(abs((scale_MJ if i == k else 0) - sum(Jt_int[i][j] * M_int[j][k] for j in range(56))) for k in range(56))
    for i in range(56)
) <= (scale_MJ >> 2)  # 2097152

q_int = []
for i, (is_cross, j, k) in enumerate(eqs):
    acc = sum(cw_int(i, w) for w in range(n - t + 1))
    q_int.append(2 * acc if not is_cross else acc)

shift_q = S - bq  # 49
qTop_int = [(q + (1 << shift_q) - 1) >> shift_q for q in q_int]
assert all(q_int[i] <= (qTop_int[i] << shift_q) for i in range(56))
assert max(sum(abs(M_int[r][i]) * qTop_int[i] for i in range(56)) for r in range(56)) <= (1 << 26)

print("All Python exact integer assertions PASSED!")

# Also verify directly on the raw Dicke/computational-basis matrices in float64!
uu_f = np.array([x / (1 << bv) for x in u0_int], dtype=np.float64)
# High-precision float polish for JSON export
v_hi = v.copy()
u_hi = np.zeros(n + 1)
for idx, c in enumerate(cols): u_hi[c] = v_hi[idx]
for c, val in fixed_vals.items(): u_hi[c] = float(val)
a_hi = np.array([u_hi[r] * (2.0 ** (-e59[r])) for r in range(n + 1)])
norm_a = math.sqrt(sum(math.comb(n, r) * (a_hi[r] ** 2) for r in range(n + 1)))
dicke_c = [float(a_hi[r] * math.sqrt(math.comb(n, r)) / norm_a) for r in range(n + 1)]

# Verify Dicke KL conditions for all s = 0..8 directly
max_kl_err = 0.0
for s in range(t + 1):
    # Matrix A_s[w, j] = c_{w+j} * sqrt(C(n-s, w) * C(s, j) / C(n, w+j))
    A = np.zeros((n - s + 1, s + 1))
    B = np.zeros((n - s + 1, s + 1))
    for w in range(n - s + 1):
        for j in range(s + 1):
            fac = math.sqrt(math.comb(n - s, w) * math.comb(s, j) / math.comb(n, w + j))
            A[w, j] = dicke_c[w + j] * fac
            b_wj = ((-1) ** (w + j)) * dicke_c[n - (w + j)]
            B[w, j] = b_wj * fac
    err_d = np.max(np.abs(A.T @ A - B.T @ B))
    err_c = np.max(np.abs(A.T @ B))
    max_kl_err = max(max_kl_err, err_d, err_c)
print(f"Direct Dicke KL check across all s = 0..8: max error = {max_kl_err:.3e}")

# Export JSON artifact for reproducibility & paper tables
with open(os.path.join(DATA_DIR, "code_59_2_9.json"), "w") as f:
    json.dump({
        "n": n, "d": t + 1, "t": t,
        "fixed_u": {str(k): str(val) for k, val in fixed_vals.items()},
        "cols": cols,
        "e59": e59,
        "eq_pow": eq_pow,
        "bv": bv, "bm": bm, "bj": bj, "bdelta": bdelta, "bq": bq,
        "u0_int_div_2p24": u0_int,
        "dicke_amplitudes_normalized": dicke_c,
        "direct_dicke_kl_max_err": max_kl_err,
        "krawczyk_bounds": {
            "max_F0_int": max(abs(x) for x in F0_int),
            "lim_F0_int": 1 << 82,
            "norm_M_inf": max(sum(abs(M_int[r][i]) for i in range(56)) for r in range(56)) / (1 << bm),
            "sum_all_M": sum(abs(M_int[r][i]) for r in range(56) for i in range(56)) / (1 << bm),
            "left_contraction_upper": 23 / 64,
            "right_inverse_upper": 5 / 16,
        }
    }, f, indent=2)

# Helper to format SVal in Lean
def fmt_sval(x: int) -> str:
    if x < 0:
        return f"(true, {-x})"
    return f"(false, {x})"

def fmt_list(items, per_line=8):
    lines = []
    for i in range(0, len(items), per_line):
        chunk = ", ".join(items[i:i+per_line])
        lines.append("  " + chunk)
    return "[\n" + ",\n".join(lines) + "\n]"

# ---- Generate CertData59.lean ----
out = []
out.append("import PIDeletionCode.CertUtil")
out.append("")
out.append("/-!")
out.append("# Exact Rational Certificate Data & Fast Kernel Checks for the `((59, 2, 9))` PI Code")
out.append("")
out.append("Auto-generated by `scripts/generate_cert59.py`. Contains purely `Nat`/`Bool` data")
out.append("and pure-kernel `rfl` verifications (zero `native_decide`, zero `sorry`).")
out.append("-/")
out.append("")
out.append("namespace PIDeletionCode.Cert59")
out.append("set_option maxRecDepth 2000")
out.append("")
out.append("def e59List : List Nat := " + fmt_list([str(x) for x in e59], 15))
out.append("def e59 (r : Nat) : Nat := e59List.getD r 0")
out.append("")
out.append("def choose51List : List Nat := " + fmt_list([str(x) for x in choose51], 4))
# Emit 51 intermediate Pascal rows so `choose51List = pascalRow 51` checks in 0.05s with zero call-by-name blowup!
for row_n in range(51):
    prow = [math.comb(row_n, k) for k in range(row_n + 1)]
    out.append(f"private def pRow_{row_n} : List Nat := [" + ", ".join(str(x) for x in prow) + "]")
out.append("private theorem hPR_0 : pRow_0 = pascalRow 0 := rfl")
for row_n in range(1, 51):
    out.append(f"private theorem hPR_{row_n} : pRow_{row_n} = pascalRow {row_n} := by rw [pascalRow, ← hPR_{row_n - 1}]; rfl")
out.append("theorem choose51List_eq : choose51List = pascalRow 51 := by rw [pascalRow, ← hPR_50]; rfl")
out.append("")
out.append("def eqSpecList : List (Bool × Nat × Nat) := " + fmt_list(
    [f"({'true' if ic else 'false'}, {j}, {k})" for (ic, j, k) in eqs], 4))
out.append("def eqSpec (i : Nat) : Bool × Nat × Nat := eqSpecList.getD i (false, 0, 0)")
out.append("")
out.append("def eqShiftList : List Nat := " + fmt_list([str(x) for x in eq_shift], 14))
out.append("def eqShift (i : Nat) : Nat := eqShiftList.getD i 2")
out.append("")
out.append("def colList : List Nat := " + fmt_list([str(x) for x in cols], 14))
out.append("def colOf (k : Nat) : Nat := colList.getD k 0")
out.append("")
# Precompute freeIdxList of length 60: `some k` or `none`
free_idx_list = []
for p in range(60):
    if p in cols:
        free_idx_list.append(f"some {cols.index(p)}")
    else:
        free_idx_list.append("none")
out.append("def freeIdxList : List (Option Nat) := " + fmt_list(free_idx_list, 10))
out.append("def freeIdx (p : Nat) : Option Nat := freeIdxList.getD p none")
out.append("")
out.append("def u0SValList : List SVal := " + fmt_list([fmt_sval(x) for x in u0_int], 4))
out.append("def u0SVal (r : Nat) : SVal := u0SValList.getD r (false, 0)")
out.append("")
out.append("def qTopList : List Nat := " + fmt_list([str(x) for x in qTop_int], 14))
out.append("def qTop (i : Nat) : Nat := qTopList.getD i 0")
out.append("")

# Emit M rows & cols (56 individual defs to keep AST shallow)
for r in range(56):
    out.append(f"def M_row_{r} : List SVal := [" + ", ".join(fmt_sval(M_int[r][i]) for i in range(56)) + "]")
out.append("def M_rows : List (List SVal) := [" + ", ".join(f"M_row_{r}" for r in range(56)) + "]")
out.append("")
for c in range(56):
    out.append(f"def M_col_{c} : List SVal := [" + ", ".join(fmt_sval(M_int[r][c]) for r in range(56)) + "]")
out.append("def M_cols : List (List SVal) := [" + ", ".join(f"M_col_{c}" for c in range(56)) + "]")
out.append("")

# Emit Jt rows & cols
for i in range(56):
    out.append(f"def Jt_row_{i} : List SVal := [" + ", ".join(fmt_sval(Jt_int[i][k]) for k in range(56)) + "]")
out.append("def Jt_rows : List (List SVal) := [" + ", ".join(f"Jt_row_{i}" for i in range(56)) + "]")
out.append("")
for k in range(56):
    out.append(f"def Jt_col_{k} : List SVal := [" + ", ".join(fmt_sval(Jt_int[i][k]) for i in range(56)) + "]")
out.append("def Jt_cols : List (List SVal) := [" + ", ".join(f"Jt_col_{k}" for k in range(56)) + "]")
out.append("")

# Define cNat, F0Acc, J0Acc, qNat in CertData59 so all fast kernel checks live here!
out.append("""/-- Exact natural coefficient `C(51, w) * 2^{52 + eqShift i - e59(w+j) - e59(w+k)}`. -/
def cNat (i w : Nat) : Nat :=
  let (_, j, k) := eqSpec i
  (choose51List.getD w 0) * (2 ^ (52 + eqShift i - e59 (w + j) - e59 (w + k)))

def sgnBool (m : Nat) : Bool := (m % 2 == 1)

/-- Single `w`-term contribution to `2^{105} * F(v0)_i` (two `SVal`s for `D`, one for `C`). -/
def F0AccAux (i : Nat) : Nat → Acc → Acc
  | 0, acc => acc
  | w + 1, acc =>
    let (isCross, j, k) := eqSpec i
    let cw := cNat i w
    let acc' :=
      if !isCross then
        let t1 := svalMulNat cw (svalMul (u0SVal (w + j)) (u0SVal (w + k)))
        let p2 := svalMul (u0SVal (59 - (w + j))) (u0SVal (59 - (w + k)))
        let t2 := svalMulNat cw (svalMul (!(sgnBool (j + k)), 1) p2)
        accAdd (accAdd acc t1) t2
      else
        let p1 := svalMul (u0SVal (w + j)) (u0SVal (59 - (w + k)))
        let t1 := svalMulNat cw (svalMul (sgnBool (w + k), 1) p1)
        accAdd acc t1
    F0AccAux i w acc'

def F0Acc (i : Nat) : Acc := F0AccAux i 52 (0, 0)

/-- Exact closed-form 2-to-4-term Jacobian entry `2^{81} * J0(i, l)` (pure `Nat` accumulator). -/
def J0Acc (i l : Nat) : Acc :=
  let (isCross, j, k) := eqSpec i
  let c := colOf l
  if !isCross then
    let acc0 : Acc := (0, 0)
    let acc1 := if j ≤ c ∧ c - j < 52 then
        let w := c - j
        accAdd acc0 (svalMulNat (cNat i w) (u0SVal (w + k)))
      else acc0
    let acc2 := if k ≤ c ∧ c - k < 52 then
        let w := c - k
        accAdd acc1 (svalMulNat (cNat i w) (u0SVal (w + j)))
      else acc1
    let sgn : SVal := (!(sgnBool (j + k)), 1)
    let acc3 := if c + j ≤ 59 ∧ 59 - (c + j) < 52 then
        let w := 59 - (c + j)
        accAdd acc2 (svalMulNat (cNat i w) (svalMul sgn (u0SVal (59 - (w + k)))))
      else acc2
    if c + k ≤ 59 ∧ 59 - (c + k) < 52 then
      let w := 59 - (c + k)
      accAdd acc3 (svalMulNat (cNat i w) (svalMul sgn (u0SVal (59 - (w + j)))))
    else acc3
  else
    let acc0 : Acc := (0, 0)
    let acc1 := if j ≤ c ∧ c - j < 52 then
        let w := c - j
        accAdd acc0 (svalMulNat (cNat i w) (svalMul (sgnBool (w + k), 1) (u0SVal (59 - (w + k)))))
      else acc0
    if c + k ≤ 59 ∧ 59 - (c + k) < 52 then
      let w := 59 - (c + k)
      accAdd acc1 (svalMulNat (cNat i w) (svalMul (sgnBool (w + k), 1) (u0SVal (w + j))))
    else acc1

/-- Exact `2^{57} * qBound_i` (no fixed-coord skipping needed). -/
def qNatAux (i : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | w + 1, acc => qNatAux i w (acc + cNat i w)

def qNat (i : Nat) : Nat :=
  let (isCross, _, _) := eqSpec i
  let s := qNatAux i 52 0
  if !isCross then 2 * s else s

def rowAbsSum : List SVal → Nat → Nat
  | [], acc => acc
  | x :: xs, acc => rowAbsSum xs (acc + x.2)

def totalAbsSum : List (List SVal) → Nat → Nat
  | [], acc => acc
  | r :: rs, acc => totalAbsSum rs (acc + rowAbsSum r 0)

def absDotNat : List SVal → List Nat → Nat → Nat
  | x :: xs, q :: qs, acc => absDotNat xs qs (acc + x.2 * q)
  | _, _, acc => acc

/-! ## Pure-Kernel `rfl` Verification of All Structural & Fast Bounds -/

theorem e59_symm_ok : allRange 60 (fun r => e59 (59 - r) == e59 r) = true := rfl
theorem e59_le27_ok : allRange 60 (fun r => Nat.ble (e59 r) 27) = true := rfl
theorem e59_59_eq : e59 59 = 0 := rfl
theorem eqShift_ge2_ok : allRange 56 (fun i => Nat.ble 2 (eqShift i)) = true := rfl
theorem eqSpec_bounds_ok :
    allRange 56 (fun i => let (_, j, k) := eqSpec i; Nat.ble j 8 && Nat.ble k 8) = true := rfl

-- Exact coverage of all 20 D-pairs and 36 C-pairs by `eqSpec`
def findEqD (j k : Nat) : Nat :=
  (List.range 20).find? (fun i => let (ic, j', k') := eqSpec i; !ic && j' == j && k' == k) |>.getD 0

def findEqC (j k : Nat) : Nat :=
  (List.range 36).find? (fun r => let (ic, j', k') := eqSpec (20 + r); ic && j' == j && k' == k)
    |>.map (20 + ·) |>.getD 20

theorem eqCoverD_ok :
    allRange 9 (fun j => allRange 9 (fun k =>
      if j ≤ k && j + k < 8 then
        let i := findEqD j k
        Nat.ble i 19 && (eqSpec i == (false, j, k))
      else true)) = true := rfl

theorem eqCoverC_ok :
    allRange 9 (fun j => allRange 9 (fun k =>
      if j + k < 8 then
        let i := findEqC j k
        Nat.ble 20 i && Nat.ble i 55 && (eqSpec i == (true, j, k))
      else true)) = true := rfl

-- Exact bijection between `colOf : Fin 56 → Fin 60` and `freeIdx : Fin 60 → Option Nat`
theorem colOf_bounds_ok : allRange 56 (fun l => Nat.ble (colOf l) 59) = true := rfl
theorem freeIdx_colOf_ok : allRange 56 (fun l => freeIdx (colOf l) == some l) = true := rfl
theorem colOf_freeIdx_ok :
    allRange 60 (fun p => match freeIdx p with
      | none => allRange 56 (fun l => !(colOf l == p))
      | some l => Nat.ble l 55 && (colOf l == p)) = true := rfl

-- Fixed coordinates of `u0SVal`
theorem u0_fixed_ok :
    (u0SVal 0 == (false, 16777216)) && (u0SVal 15 == (false, 4194304)) &&
    (u0SVal 28 == (false, 8388608)) && (u0SVal 59 == (false, 16777216)) = true := rfl

theorem fixed_coords_ok :
    allRange 60 (fun p => match freeIdx p with
      | none => (p == 0) || (p == 15) || (p == 28) || (p == 59)
      | some _ => true) = true := rfl

-- Matrix dimensions and transpose checks
theorem M_rows_len : M_rows.length = 56 := rfl
theorem M_cols_len : M_cols.length = 56 := rfl
theorem Jt_rows_len : Jt_rows.length = 56 := rfl
theorem Jt_cols_len : Jt_cols.length = 56 := rfl
theorem qTopList_len : qTopList.length = 56 := rfl

theorem M_row_lens_ok : allRange 56 (fun r => (M_rows.getD r []).length == 56) = true := rfl
theorem M_col_lens_ok : allRange 56 (fun c => (M_cols.getD c []).length == 56) = true := rfl
theorem Jt_row_lens_ok : allRange 56 (fun i => (Jt_rows.getD i []).length == 56) = true := rfl
theorem Jt_col_lens_ok : allRange 56 (fun k => (Jt_cols.getD k []).length == 56) = true := rfl

theorem M_trans_ok :
    allRange 56 (fun r => allRange 56 (fun c =>
      (M_rows.getD r []).getD c (false, 0) == (M_cols.getD c []).getD r (false, 0))) = true := rfl

theorem Jt_trans_ok :
    allRange 56 (fun i => allRange 56 (fun k =>
      (Jt_rows.getD i []).getD k (false, 0) == (Jt_cols.getD k []).getD i (false, 0))) = true := rfl

-- Norm bounds on `M` and `qTop`
theorem M_row_norm_ok :
    allRange 56 (fun r => Nat.ble (rowAbsSum (M_rows.getD r []) 0) 32768) = true := rfl

theorem M_total_norm_ok : Nat.ble (totalAbsSum M_rows 0) 1048576 = true := rfl

theorem qTop_ge_qNat_ok :
    allRange 56 (fun i => Nat.ble (qNat i) (qTop i * (2 ^ 49))) = true := rfl

theorem Mq_bound_ok :
    allRange 56 (fun r => Nat.ble (absDotNat (M_rows.getD r []) qTopList 0) (2 ^ 26)) = true := rfl

-- Residual bound `|F(v0)_i| ≤ 2^{-23}` (i.e. `accAbs (F0Acc i) ≤ 2^82`)
def checkF0Row (i : Nat) : Bool :=
  Nat.ble (accAbs (F0Acc i)) (2 ^ 82)
""")
for i in range(56):
    out.append(f"theorem F0_bound_{i} : checkF0Row {i} = true := rfl")
out.append("")
out.append("theorem F0_bound_all : ∀ i : Fin 56, checkF0Row i.val = true := by")
out.append("  intro ⟨i, hi⟩")
out.append("  match i, hi with")
for i in range(56):
    out.append(f"  | {i}, _ => exact F0_bound_{i}")
out.append("  | _ + 56, h => omega")
out.append("""
-- Entrywise Jacobian rounding bound `|J0(i, l) - Jt(i, l)| ≤ 2^{-16}`
-- i.e. `accAbs (accAdd (J0Acc i l) (svalNeg (svalMulNat (2^66) (Jt_rows[i][l])))) ≤ 2^65`
def checkJ0DiffRow (i : Nat) : Bool :=
  let jtRow := Jt_rows.getD i []
  allRange 56 (fun l =>
    let jt := jtRow.getD l (false, 0)
    let diff := accAdd (J0Acc i l) (svalNeg (svalMulNat (2 ^ 66) jt))
    Nat.ble (accAbs diff) (2 ^ 65))

""")

for i in range(56):
    out.append(f"theorem J0_diff_row_{i} : checkJ0DiffRow {i} = true := rfl")
out.append("")
out.append("theorem J0_diff_all : ∀ i : Fin 56, checkJ0DiffRow i.val = true := by")
out.append("  intro ⟨i, hi⟩")
out.append("  match i, hi with")
for i in range(56):
    out.append(f"  | {i}, _ => exact J0_diff_row_{i}")
out.append("  | _ + 56, h => omega")
out.append("")
out.append("end PIDeletionCode.Cert59")

with open(os.path.join(LEAN_DIR, "CertData59.lean"), "w") as f:
    f.write("\n".join(out) + "\n")

# ---- Generate CertMatrixL59.lean ----
outL = [
    "import PIDeletionCode.CertData59",
    "",
    "/-!",
    "# Pure-Kernel Verification of Left Preconditioner `‖I - M J̃‖_∞ ≤ 1/8`",
    "",
    "Each of the 56 rows is verified directly by kernel `rfl` on GMP `Nat` arithmetic",
    "(zero `native_decide`, zero `sorry`).",
    "-/",
    "",
    "namespace PIDeletionCode.Cert59",
    "set_option maxRecDepth 2000",
    "",
    "def checkMLRow (r : Nat) : Bool :=",
    "  Nat.ble (rowErrNormAux r 8388608 (M_rows.getD r []) 0 Jt_cols 0) 1048576",
    "",
]
for r in range(56):
    outL.append(f"theorem checkML_{r} : checkMLRow {r} = true := rfl")
outL.append("")
outL.append("theorem checkML_all : ∀ r : Fin 56, rowErrNormAux r.val 8388608 (M_rows.getD r.val []) 0 Jt_cols 0 ≤ 1048576 := by")
outL.append("  intro ⟨r, hr⟩")
outL.append("  apply Nat.le_of_ble_eq_true")
outL.append("  match r, hr with")
for r in range(56):
    outL.append(f"  | {r}, _ => exact checkML_{r}")
outL.append("  | _ + 56, h => omega")
outL.append("")
outL.append("end PIDeletionCode.Cert59")
with open(os.path.join(LEAN_DIR, "CertMatrixL59.lean"), "w") as f:
    f.write("\n".join(outL) + "\n")

# ---- Generate CertMatrixR59.lean ----
outR = [
    "import PIDeletionCode.CertData59",
    "",
    "/-!",
    "# Pure-Kernel Verification of Right Inverse `‖I - J̃ M‖_∞ ≤ 1/4`",
    "",
    "Each of the 56 rows is verified directly by kernel `rfl` on GMP `Nat` arithmetic",
    "(zero `native_decide`, zero `sorry`).",
    "-/",
    "",
    "namespace PIDeletionCode.Cert59",
    "set_option maxRecDepth 2000",
    "",
    "def checkMRRow (i : Nat) : Bool :=",
    "  Nat.ble (rowErrNormAux i 8388608 (Jt_rows.getD i []) 0 M_cols 0) 2097152",
    "",
]
for i in range(56):
    outR.append(f"theorem checkMR_{i} : checkMRRow {i} = true := rfl")
outR.append("")
outR.append("theorem checkMR_all : ∀ i : Fin 56, rowErrNormAux i.val 8388608 (Jt_rows.getD i.val []) 0 M_cols 0 ≤ 2097152 := by")
outR.append("  intro ⟨i, hi⟩")
outR.append("  apply Nat.le_of_ble_eq_true")
outR.append("  match i, hi with")
for i in range(56):
    outR.append(f"  | {i}, _ => exact checkMR_{i}")
outR.append("  | _ + 56, h => omega")
outR.append("")
outR.append("end PIDeletionCode.Cert59")
with open(os.path.join(LEAN_DIR, "CertMatrixR59.lean"), "w") as f:
    f.write("\n".join(outR) + "\n")

print("Generated CertData59.lean, CertMatrixL59.lean, CertMatrixR59.lean, and data/code_59_2_9.json!")
