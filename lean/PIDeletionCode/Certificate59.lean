import PIDeletionCode.CertData59
import PIDeletionCode.CertMatrixL59
import PIDeletionCode.CertMatrixR59

/-!
# Exact Real Root Existence for the `((59, 2, 9))` Kramers PI Code

Bridges the pure-kernel `Nat` verifications in `CertData59`, `CertMatrixL59`,
and `CertMatrixR59` to the real-number Krawczyk/Banach hypotheses of
`exists_exact_root_of_krawczyk`, proving the existence of an **exact** real vector
`a* : Fin 60 → R` with `a* 59 = 1` such that `(a*, kramersPartner 59 a*)`
satisfies all 56 reduced Knill–Laflamme equations for `n = 59, t = 8`.
-/

namespace PIDeletionCode.Cert59
set_option maxRecDepth 2000

/-! ## Structural Lemmas Extracted from Pure-Kernel `rfl` Checks -/

def eqCross (i : Fin 56) : Bool := (eqSpec i.val).1
def eqJ (i : Fin 56) : Nat := (eqSpec i.val).2.1
def eqK (i : Fin 56) : Nat := (eqSpec i.val).2.2

theorem choose51_eq (w : Fin 52) : choose51List.getD w.val 0 = choose 51 w.val := by
  rw [choose51List_eq]; exact pascalRow_getD 51 w.val

theorem e59_symm (r : Fin 60) : e59 (59 - r.val) = e59 r.val :=
  beq_iff_eq.mp (of_allRange e59_symm_ok r)

theorem e59_le27 (r : Fin 60) : e59 r.val ≤ 27 :=
  Nat.le_of_ble_eq_true (of_allRange e59_le27_ok r)

theorem eqShift_ge2 (i : Fin 56) : 2 ≤ eqShift i.val :=
  Nat.le_of_ble_eq_true (of_allRange eqShift_ge2_ok i)

theorem eqSpec_bounds (i : Fin 56) : eqJ i ≤ 8 ∧ eqK i ≤ 8 := by
  have h := of_allRange eqSpec_bounds_ok i
  simp only [Bool.and_eq_true] at h
  exact ⟨Nat.le_of_ble_eq_true h.1, Nat.le_of_ble_eq_true h.2⟩

theorem eqJ_le (i : Fin 56) : eqJ i ≤ 8 := (eqSpec_bounds i).1
theorem eqK_le (i : Fin 56) : eqK i ≤ 8 := (eqSpec_bounds i).2

theorem colOf_lt (l : Fin 56) : colOf l.val < 60 := by
  have h := Nat.le_of_ble_eq_true (of_allRange colOf_bounds_ok l); omega

theorem freeIdx_colOf (l : Fin 56) : freeIdx (colOf l.val) = some l.val :=
  beq_iff_eq.mp (of_allRange freeIdx_colOf_ok l)

theorem colOf_freeIdx_none {p : Fin 60} (h : freeIdx p.val = none) (l : Fin 56) :
    colOf l.val ≠ p.val := by
  have hall := of_allRange colOf_freeIdx_ok p
  rw [h] at hall
  have hl := of_allRange hall l
  intro heq
  rw [heq, beq_self_eq_true] at hl
  exact Bool.noConfusion hl

theorem colOf_freeIdx_some {p : Fin 60} {l : Nat} (h : freeIdx p.val = some l) :
    l < 56 ∧ colOf l = p.val := by
  have hall := of_allRange colOf_freeIdx_ok p
  rw [h] at hall
  simp only [Bool.and_eq_true] at hall
  exact ⟨by have := Nat.le_of_ble_eq_true hall.1; omega, beq_iff_eq.mp hall.2⟩

theorem M_row_len (r : Fin 56) : (M_rows.getD r.val []).length = 56 :=
  beq_iff_eq.mp (of_allRange M_row_lens_ok r)

theorem M_col_len (c : Fin 56) : (M_cols.getD c.val []).length = 56 :=
  beq_iff_eq.mp (of_allRange M_col_lens_ok c)

theorem Jt_row_len (i : Fin 56) : (Jt_rows.getD i.val []).length = 56 :=
  beq_iff_eq.mp (of_allRange Jt_row_lens_ok i)

theorem Jt_col_len (k : Fin 56) : (Jt_cols.getD k.val []).length = 56 :=
  beq_iff_eq.mp (of_allRange Jt_col_lens_ok k)

theorem M_trans (r c : Fin 56) :
    (M_rows.getD r.val []).getD c.val (false, 0) = (M_cols.getD c.val []).getD r.val (false, 0) :=
  beq_iff_eq.mp (of_allRange (of_allRange M_trans_ok r) c)

theorem Jt_trans (i k : Fin 56) :
    (Jt_rows.getD i.val []).getD k.val (false, 0) = (Jt_cols.getD k.val []).getD i.val (false, 0) :=
  beq_iff_eq.mp (of_allRange (of_allRange Jt_trans_ok i) k)

theorem eqCoverD (j k : Fin 9) (hjk : j.val ≤ k.val) (hsum : j.val + k.val < 8) :
    ∃ i : Fin 56, eqCross i = false ∧ eqJ i = j.val ∧ eqK i = k.val := by
  have h := of_allRange (of_allRange eqCoverD_ok j) k
  have hcond : (j.val ≤ k.val && j.val + k.val < 8) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hjk, hsum⟩
  simp only [hcond, ↓reduceIte, Bool.and_eq_true] at h
  have hle : findEqD j.val k.val ≤ 19 := Nat.le_of_ble_eq_true h.1
  have heq : eqSpec (findEqD j.val k.val) = (false, j.val, k.val) := beq_iff_eq.mp h.2
  refine ⟨⟨findEqD j.val k.val, by omega⟩, ?_, ?_, ?_⟩
  · unfold eqCross; rw [heq]
  · unfold eqJ; rw [heq]
  · unfold eqK; rw [heq]

theorem eqCoverC (j k : Fin 9) (hsum : j.val + k.val < 8) :
    ∃ i : Fin 56, eqCross i = true ∧ eqJ i = j.val ∧ eqK i = k.val := by
  have h := of_allRange (of_allRange eqCoverC_ok j) k
  have hcond : (j.val + k.val < 8) = true := by simp [hsum]
  simp only [hcond, ↓reduceIte, Bool.and_eq_true] at h
  have hle : findEqC j.val k.val ≤ 55 := Nat.le_of_ble_eq_true h.1.2
  have heq : eqSpec (findEqC j.val k.val) = (true, j.val, k.val) := beq_iff_eq.mp h.2
  refine ⟨⟨findEqC j.val k.val, by omega⟩, ?_, ?_, ?_⟩
  · unfold eqCross; rw [heq]
  · unfold eqJ; rw [heq]
  · unfold eqK; rw [heq]

/-! ## Generic Algebraic Helpers on `R` -/

private theorem mul_pair_swap (a b c d : R) : (a * b) * (c * d) = (c * a) * (d * b) := by
  calc (a * b) * (c * d)
      = (c * d) * (a * b) := R.mul_comm _ _
    _ = c * (d * (a * b)) := R.mul_assoc _ _ _
    _ = c * ((d * a) * b) := by rw [← R.mul_assoc d a b]
    _ = c * ((a * d) * b) := by rw [R.mul_comm d a]
    _ = c * (a * (d * b)) := by rw [R.mul_assoc a d b]
    _ = (c * a) * (d * b) := (R.mul_assoc _ _ _).symm

private theorem mul_pair_align (a b c d : R) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [mul_pair_swap, R.mul_comm c a, R.mul_comm d b]

private theorem sub_split_add (a b c : R) : a - b = (a - c) + -(b - c) := by
  simp only [R.sub_eq_add_neg, R.neg_add, R.neg_neg]
  rw [R.add_assoc a (-c), ← R.add_assoc (-c) (-b) c, R.add_comm (-c) (-b),
      R.add_assoc (-b) (-c) c, R.neg_add_cancel, R.add_zero]

private theorem sumFin_cast {m n : Nat} (h : m = n) (f : Fin m → R) (g : Fin n → R)
    (hfg : ∀ idx : Fin m, f idx = g ⟨idx.val, Nat.lt_of_lt_of_eq idx.isLt h⟩) :
    sumFin f = sumFin g := by
  subst h; apply sumFin_congr; exact hfg

theorem svalToR_sgnBool (m : Nat) : svalToR (sgnBool m, 1) = signR m := by
  unfold svalToR sgnBool signR
  by_cases h : m % 2 = 0
  · simp only [h, ↓reduceIte]; rfl
  · have h1 : (m % 2 == 1) = true := beq_iff_eq.mpr (by omega)
    simp only [h, h1, ↓reduceIte]; rfl

theorem svalToR_not_sgnBool (m : Nat) : svalToR (!(sgnBool m), 1) = -(signR m) := by
  have h1 := svalToR_sgnBool m
  have h2 := svalToR_neg (sgnBool m, 1)
  unfold svalNeg at h2
  rw [h2, h1]

theorem ofNat_rowAbsSum : ∀ (xs : List SVal) (acc : Nat),
    R.ofNat (rowAbsSum xs acc) =
    R.ofNat acc + sumFin (fun i : Fin xs.length => R.ofNat (xs.getD i.val (false, 0)).2) := by
  intro xs
  induction xs with
  | nil => intro acc; simp [rowAbsSum, sumFin, R.add_zero]
  | cons x xs ih =>
    intro acc
    simp only [rowAbsSum]
    rw [ih (acc + x.2), R.ofNat_add]
    have hpeel : ∀ (k : Nat) (g : Fin (k + 1) → R),
        sumFin g = g ⟨0, Nat.zero_lt_succ k⟩ + sumFin (fun i : Fin k => g ⟨i.val + 1, by omega⟩) := by
      intro k
      induction k with
      | zero => intro g; change 0 + g ⟨0, _⟩ = g ⟨0, _⟩ + 0; rw [R.zero_add, R.add_zero]
      | succ m ihm =>
        intro g
        change sumFin (fun i : Fin (m + 1) => g i.castSucc) + g (Fin.last (m + 1)) =
          g ⟨0, _⟩ + (sumFin (fun i : Fin m => g ⟨i.val + 1, by omega⟩) + g (Fin.last (m + 1)))
        rw [ihm (fun i => g i.castSucc), R.add_assoc]; rfl
    rw [hpeel xs.length]
    simp only [List.getD_cons_zero, List.getD_cons_succ, R.add_assoc]

theorem ofNat_totalAbsSum : ∀ (rs : List (List SVal)) (acc : Nat),
    R.ofNat (totalAbsSum rs acc) =
    R.ofNat acc + sumFin (fun i : Fin rs.length => R.ofNat (rowAbsSum (rs.getD i.val []) 0)) := by
  intro rs
  induction rs with
  | nil => intro acc; simp [totalAbsSum, sumFin, R.add_zero]
  | cons r rs ih =>
    intro acc
    simp only [totalAbsSum]
    rw [ih (acc + rowAbsSum r 0), R.ofNat_add]
    have hpeel : ∀ (k : Nat) (g : Fin (k + 1) → R),
        sumFin g = g ⟨0, Nat.zero_lt_succ k⟩ + sumFin (fun i : Fin k => g ⟨i.val + 1, by omega⟩) := by
      intro k
      induction k with
      | zero => intro g; change 0 + g ⟨0, _⟩ = g ⟨0, _⟩ + 0; rw [R.zero_add, R.add_zero]
      | succ m ihm =>
        intro g
        change sumFin (fun i : Fin (m + 1) => g i.castSucc) + g (Fin.last (m + 1)) =
          g ⟨0, _⟩ + (sumFin (fun i : Fin m => g ⟨i.val + 1, by omega⟩) + g (Fin.last (m + 1)))
        rw [ihm (fun i => g i.castSucc), R.add_assoc]; rfl
    rw [hpeel rs.length]
    simp only [List.getD_cons_zero, List.getD_cons_succ, R.add_assoc]

theorem ofNat_absDotNat : ∀ (xs : List SVal) (qs : List Nat) (acc : Nat),
    xs.length = qs.length →
    R.ofNat (absDotNat xs qs acc) =
    R.ofNat acc + sumFin (fun i : Fin xs.length =>
      R.ofNat (xs.getD i.val (false, 0)).2 * R.ofNat (qs.getD i.val 0)) := by
  intro xs
  induction xs with
  | nil =>
    intro qs acc hlen
    cases qs with
    | nil => simp [absDotNat, sumFin, R.add_zero]
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    intro qs acc hlen
    cases qs with
    | nil => simp at hlen
    | cons q qs =>
      simp only [List.length_cons] at hlen
      simp only [absDotNat]
      rw [ih qs (acc + x.2 * q) (by omega), R.ofNat_add, R.ofNat_mul]
      have hpeel : ∀ (k : Nat) (g : Fin (k + 1) → R),
          sumFin g = g ⟨0, Nat.zero_lt_succ k⟩ + sumFin (fun i : Fin k => g ⟨i.val + 1, by omega⟩) := by
        intro k
        induction k with
        | zero => intro g; change 0 + g ⟨0, _⟩ = g ⟨0, _⟩ + 0; rw [R.zero_add, R.add_zero]
        | succ m ihm =>
          intro g
          change sumFin (fun i : Fin (m + 1) => g i.castSucc) + g (Fin.last (m + 1)) =
            g ⟨0, _⟩ + (sumFin (fun i : Fin m => g ⟨i.val + 1, by omega⟩) + g (Fin.last (m + 1)))
          rw [ihm (fun i => g i.castSucc), R.add_assoc]; rfl
      rw [hpeel xs.length]
      simp only [List.getD_cons_zero, List.getD_cons_succ, R.add_assoc]

theorem sumFin_const (N : Nat) (c : R) :
    sumFin (fun _ : Fin N => c) = R.ofNat N * c := by
  induction N with
  | zero =>
    change (0 : R) = R.ofNat 0 * c
    rw [show R.ofNat 0 = 0 from rfl, R.zero_mul]
  | succ k ih =>
    change sumFin (fun _ : Fin k => c) + c = R.ofNat (k + 1) * c
    rw [ih, R.ofNat_add, show R.ofNat 1 = 1 from rfl, R.add_mul, R.one_mul]

/-! ## Definitions of the 56-Variable System `F59`, Exact Embedding, and Jacobian `J0_59` -/

def v0_59 (k : Fin 56) : Rat :=
  svalToRat (u0SVal (colOf k.val)) * twoPowNegRat 24

def M_59 (r i : Fin 56) : Rat :=
  svalToRat ((M_rows.getD r.val []).getD i.val (false, 0)) * twoPowNegRat 8

def Jt_59 (i k : Fin 56) : R :=
  svalToR ((Jt_rows.getD i.val []).getD k.val (false, 0)) * twoPowNeg 15

def qBound_59 (i : Fin 56) : Rat :=
  (qTop i.val : Rat) * twoPowNegRat 8

def δ_59 : Rat := twoPowNegRat 14

def embed59 (v : Fin 56 → R) (p : Fin 60) : R :=
  match freeIdx p.val with
  | some l => if hl : l < 56 then v ⟨l, hl⟩ else 0
  | none => svalToR (u0SVal p.val) * twoPowNeg 24

def a59 (u : Fin 60 → R) (r : Fin 60) : R :=
  twoPowNeg (e59 r.val) * u r

def indFree (p : Fin 60) (l : Fin 56) : R :=
  if p.val = colOf l.val then 1 else 0

theorem embed59_v0 (p : Fin 60) :
    embed59 (fun k => R.ofRat (v0_59 k)) p = svalToR (u0SVal p.val) * twoPowNeg 24 := by
  unfold embed59
  cases h : freeIdx p.val with
  | none => rfl
  | some l =>
    obtain ⟨hl, hcol⟩ := colOf_freeIdx_some h
    simp only [hl, ↓reduceDIte, v0_59, R.ofRat_mul, svalToR_ofRat, hcol]
    rfl

theorem embed59_last (v : Fin 56 → R) : embed59 v ⟨59, by omega⟩ = 1 := by
  unfold embed59
  have hf : freeIdx 59 = none := rfl
  have hu : u0SVal 59 = (false, 16777216) := rfl
  rw [hf, hu]
  show R.ofNat 16777216 * twoPowNeg 24 = 1
  have h16 : (16777216 : Nat) = 2 ^ 24 := rfl
  rw [h16, R.mul_comm, twoPowNeg_mul_pow2]

theorem embed59_sub (v w : Fin 56 → R) (p : Fin 60) :
    embed59 v p - embed59 w p = sumFin (fun l : Fin 56 => indFree p l * (v l - w l)) := by
  unfold embed59
  cases h : freeIdx p.val with
  | none =>
    rw [R.sub_self]
    have hz : sumFin (fun l : Fin 56 => indFree p l * (v l - w l)) =
        sumFin (fun _ : Fin 56 => (0 : R)) := by
      apply sumFin_congr; intro l
      have hne : p.val ≠ colOf l.val := fun eq => colOf_freeIdx_none h l eq.symm
      simp only [indFree, hne, ↓reduceIte, R.zero_mul]
    rw [hz, sumFin_zero]
  | some k =>
    obtain ⟨hk, hcol⟩ := colOf_freeIdx_some h
    simp only [hk, ↓reduceDIte]
    have hrew : (fun l : Fin 56 => indFree p l * (v l - w l)) =
        (fun l : Fin 56 => kroneckerR ⟨k, hk⟩ l * (v l - w l)) := by
      funext l
      unfold indFree kroneckerR
      have hiff : p.val = colOf l.val ↔ (⟨k, hk⟩ : Fin 56) = l := by
        constructor
        · intro heq
          have h1 := freeIdx_colOf l
          rw [← heq, h] at h1
          exact Fin.ext (Option.some.inj h1)
        · intro heq
          have hkl : k = l.val := congrArg Fin.val heq
          rw [← hkl, hcol]
      by_cases hc : (⟨k, hk⟩ : Fin 56) = l
      · simp only [hiff.mpr hc, hc, ↓reduceIte]
      · simp only [show p.val ≠ colOf l.val from fun h => hc (hiff.mp h), hc, ↓reduceIte]
    rw [hrew, sumFin_kronecker_mul]

theorem embed59_sub_abs_le {v w : Fin 56 → R} {B : R}
    (hB : 0 ≤ B) (hvw : ∀ k : Fin 56, (v k - w k).abs ≤ B) (p : Fin 60) :
    (embed59 v p - embed59 w p).abs ≤ B := by
  unfold embed59
  cases h : freeIdx p.val with
  | none => rw [R.sub_self, R.abs_zero]; exact hB
  | some k =>
    obtain ⟨hk, _⟩ := colOf_freeIdx_some h
    simp only [hk, ↓reduceDIte]
    exact hvw ⟨k, hk⟩

/-- Exact scaled 56-equation system `F59` on `Fin 56 → R`. -/
def F59 (v : Fin 56 → R) (i : Fin 56) : R :=
  let u := embed59 v
  twoPowNeg 57 * sumFin (fun w : Fin 52 =>
    if !eqCross i then
      R.ofNat (cNat i.val w.val) *
        (u ⟨w.val + eqJ i, by have := eqJ_le i; omega⟩ * u ⟨w.val + eqK i, by have := eqK_le i; omega⟩ +
         (-(signR (eqJ i + eqK i))) *
           (u ⟨59 - (w.val + eqJ i), by omega⟩ * u ⟨59 - (w.val + eqK i), by omega⟩))
    else
      R.ofNat (cNat i.val w.val) *
        (signR (w.val + eqK i) *
          (u ⟨w.val + eqJ i, by have := eqJ_le i; omega⟩ * u ⟨59 - (w.val + eqK i), by omega⟩)))

/-- Exact Jacobian `J0_59` defined directly via the 2-to-4-term closed form `J0Acc`. -/
def J0_59 (i l : Fin 56) : R :=
  twoPowNeg 81 * accToR (J0Acc i.val l.val)

/-! ## Exact Equivalence Between `F59` and Scaled `klDiag` / `klCross` -/

theorem cNat_scale_eq (i : Fin 56) (w : Fin 52) :
    twoPowNeg 57 * R.ofNat (cNat i.val w.val) =
    (R.ofNat (2 ^ eqShift i.val) * twoPowNeg 5) *
      (R.ofNat (choose 51 w.val) *
        (twoPowNeg (e59 (w.val + eqJ i)) * twoPowNeg (e59 (w.val + eqK i)))) := by
  have hj : eqJ i ≤ 8 := eqJ_le i
  have hk : eqK i ≤ 8 := eqK_le i
  have hej : e59 (w.val + eqJ i) ≤ 27 := e59_le27 ⟨w.val + eqJ i, by omega⟩
  have hek : e59 (w.val + eqK i) ≤ 27 := e59_le27 ⟨w.val + eqK i, by omega⟩
  have hsh : 2 ≤ eqShift i.val := eqShift_ge2 i
  have hsum : e59 (w.val + eqJ i) + e59 (w.val + eqK i) +
      (52 + eqShift i.val - e59 (w.val + eqJ i) - e59 (w.val + eqK i)) = 52 + eqShift i.val := by omega
  unfold cNat
  show twoPowNeg 57 * R.ofNat (choose51List.getD w.val 0 *
      2 ^ (52 + eqShift i.val - e59 (w.val + eqJ i) - e59 (w.val + eqK i))) = _
  rw [choose51_eq w, R.ofNat_mul]
  have hpow : twoPowNeg 57 * R.ofNat (2 ^ (52 + eqShift i.val - e59 (w.val + eqJ i) - e59 (w.val + eqK i))) =
      R.ofNat (2 ^ eqShift i.val) * twoPowNeg 5 *
        (twoPowNeg (e59 (w.val + eqJ i)) * twoPowNeg (e59 (w.val + eqK i))) := by
    have h57 : (57 : Nat) = 5 + 52 := rfl
    rw [← twoPowNeg_add]
    have hmul : twoPowNeg 57 * R.ofNat (2 ^ (52 + eqShift i.val - e59 (w.val + eqJ i) - e59 (w.val + eqK i))) *
        R.ofNat (2 ^ (e59 (w.val + eqJ i) + e59 (w.val + eqK i))) =
        R.ofNat (2 ^ eqShift i.val) * twoPowNeg 5 *
        twoPowNeg (e59 (w.val + eqJ i) + e59 (w.val + eqK i)) *
        R.ofNat (2 ^ (e59 (w.val + eqJ i) + e59 (w.val + eqK i))) := by
      rw [R.mul_assoc (twoPowNeg 57), ← R.ofNat_mul, ← Nat.pow_add, Nat.add_comm, hsum]
      rw [R.mul_assoc (R.ofNat (2 ^ eqShift i.val) * twoPowNeg 5), twoPowNeg_mul_pow2, R.mul_one]
      rw [Nat.pow_add, R.ofNat_mul, h57, twoPowNeg_add]
      calc (twoPowNeg 5 * twoPowNeg 52) * (R.ofNat (2 ^ 52) * R.ofNat (2 ^ eqShift i.val))
          = twoPowNeg 5 * ((twoPowNeg 52 * R.ofNat (2 ^ 52)) * R.ofNat (2 ^ eqShift i.val)) := by
              rw [R.mul_assoc, R.mul_assoc]
        _ = twoPowNeg 5 * (1 * R.ofNat (2 ^ eqShift i.val)) := by rw [twoPowNeg_mul_pow2]
        _ = R.ofNat (2 ^ eqShift i.val) * twoPowNeg 5 := by rw [R.one_mul, R.mul_comm]
    have hcan := congrArg (· * twoPowNeg (e59 (w.val + eqJ i) + e59 (w.val + eqK i))) hmul
    simp only [R.mul_assoc] at hcan
    rw [R.mul_comm (R.ofNat (2 ^ (e59 (w.val + eqJ i) + e59 (w.val + eqK i)))) (twoPowNeg _),
        twoPowNeg_mul_pow2, R.mul_one, R.mul_one, ← R.mul_assoc (R.ofNat (2 ^ eqShift i.val))] at hcan
    exact hcan
  calc twoPowNeg 57 * (R.ofNat (choose 51 w.val) *
        R.ofNat (2 ^ (52 + eqShift i.val - e59 (w.val + eqJ i) - e59 (w.val + eqK i))))
      = R.ofNat (choose 51 w.val) *
        (twoPowNeg 57 * R.ofNat (2 ^ (52 + eqShift i.val - e59 (w.val + eqJ i) - e59 (w.val + eqK i)))) := by
          rw [← R.mul_assoc, R.mul_comm (twoPowNeg 57), R.mul_assoc]
    _ = R.ofNat (choose 51 w.val) *
        (R.ofNat (2 ^ eqShift i.val) * twoPowNeg 5 *
          (twoPowNeg (e59 (w.val + eqJ i)) * twoPowNeg (e59 (w.val + eqK i)))) := by rw [hpow]
    _ = (R.ofNat (2 ^ eqShift i.val) * twoPowNeg 5) *
        (R.ofNat (choose 51 w.val) *
          (twoPowNeg (e59 (w.val + eqJ i)) * twoPowNeg (e59 (w.val + eqK i)))) := by
          rw [← R.mul_assoc, R.mul_comm (R.ofNat (choose 51 w.val)), R.mul_assoc]

theorem klDiag_eq_zero_of_F59_zero {v : Fin 56 → R} (hF : ∀ i : Fin 56, F59 v i = 0)
    (j k : Fin 9) (hjk : j.val ≤ k.val) (hsum : j.val + k.val < 8) :
    klDiag 59 8 (by omega) (a59 (embed59 v)) (kramersPartner 59 (a59 (embed59 v))) j k = 0 := by
  obtain ⟨i, hcr, hj, hk⟩ := eqCoverD j k hjk hsum
  have hFi := hF i
  have hscaled : F59 v i = (R.ofNat (2 ^ eqShift i.val) * twoPowNeg 5) *
      klDiag 59 8 (by omega) (a59 (embed59 v)) (kramersPartner 59 (a59 (embed59 v))) j k := by
    unfold F59 klDiag
    rw [← sumFin_mul_left, ← sumFin_mul_left]
    apply sumFin_congr; intro w
    simp only [hcr, Bool.not_false, ↓reduceIte]
    have hsc := cNat_scale_eq i w
    simp only [hj, hk] at hsc ⊢
    rw [← R.mul_assoc, hsc]
    simp only [a59, kramersPartner]
    have hej : e59 (59 - (w.val + j.val)) = e59 (w.val + j.val) := e59_symm ⟨w.val + j.val, by omega⟩
    have hek : e59 (59 - (w.val + k.val)) = e59 (w.val + k.val) := e59_symm ⟨w.val + k.val, by omega⟩
    rw [hej, hek]
    have hsg : signR (w.val + j.val) * signR (w.val + k.val) = signR (j.val + k.val) := by
      rw [← signR_add]
      have hpar : (w.val + j.val + (w.val + k.val)) % 2 = (j.val + k.val) % 2 := by omega
      unfold signR; rw [hpar]
    let ej := twoPowNeg (e59 (w.val + j.val))
    let ek := twoPowNeg (e59 (w.val + k.val))
    let u1 := embed59 v ⟨w.val + j.val, by omega⟩
    let u2 := embed59 v ⟨w.val + k.val, by omega⟩
    let v1 := embed59 v ⟨59 - (w.val + j.val), by omega⟩
    let v2 := embed59 v ⟨59 - (w.val + k.val), by omega⟩
    have hterm : (ej * ek) * (u1 * u2 + -(signR (j.val + k.val)) * (v1 * v2)) =
        (ej * u1) * (ek * u2) - (signR (w.val + j.val) * (ej * v1)) * (signR (w.val + k.val) * (ek * v2)) := by
      have h1 : (ej * ek) * (u1 * u2) = (ej * u1) * (ek * u2) := mul_pair_align ej ek u1 u2
      have h2 : (ej * ek) * (signR (j.val + k.val) * (v1 * v2)) =
          (signR (w.val + j.val) * (ej * v1)) * (signR (w.val + k.val) * (ek * v2)) := by
        rw [mul_pair_align (signR (w.val + j.val)) (ej * v1) (signR (w.val + k.val)) (ek * v2),
            hsg, mul_pair_align ej v1 ek v2, R.mul_comm (ej * ek), R.mul_assoc,
            R.mul_comm (v1 * v2) (ej * ek)]
      rw [R.mul_add, R.neg_mul, R.mul_neg, h1, h2, R.sub_eq_add_neg]
    rw [R.mul_assoc (R.ofNat (2 ^ eqShift i.val) * twoPowNeg 5)]
    apply congrArg ((R.ofNat (2 ^ eqShift i.val) * twoPowNeg 5) * ·)
    rw [R.mul_assoc (R.ofNat (choose 51 w.val)), hterm]
  rw [hscaled] at hFi
  have hinv := congrArg (fun z => (twoPowNeg (eqShift i.val) * R.ofNat (2 ^ 5)) * z) hFi
  rw [R.mul_zero, ← R.mul_assoc] at hinv
  have h1 : (twoPowNeg (eqShift i.val) * R.ofNat (2 ^ 5)) * (R.ofNat (2 ^ eqShift i.val) * twoPowNeg 5) = 1 := by
    rw [mul_pair_align, R.mul_comm (R.ofNat (2 ^ 5)) (twoPowNeg 5), twoPowNeg_mul_pow2, twoPowNeg_mul_pow2, R.mul_one]
  rw [h1, R.one_mul] at hinv
  exact hinv

theorem klCross_eq_zero_of_F59_zero {v : Fin 56 → R} (hF : ∀ i : Fin 56, F59 v i = 0)
    (j k : Fin 9) (hsum : j.val + k.val < 8) :
    klCross 59 8 (by omega) (a59 (embed59 v)) (kramersPartner 59 (a59 (embed59 v))) j k = 0 := by
  obtain ⟨i, hcr, hj, hk⟩ := eqCoverC j k hsum
  have hFi := hF i
  have hscaled : F59 v i = (R.ofNat (2 ^ eqShift i.val) * twoPowNeg 5) *
      klCross 59 8 (by omega) (a59 (embed59 v)) (kramersPartner 59 (a59 (embed59 v))) j k := by
    unfold F59 klCross
    rw [← sumFin_mul_left, ← sumFin_mul_left]
    apply sumFin_congr; intro w
    simp only [hcr, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hsc := cNat_scale_eq i w
    simp only [hj, hk] at hsc ⊢
    rw [← R.mul_assoc, hsc]
    simp only [a59, kramersPartner]
    have hek : e59 (59 - (w.val + k.val)) = e59 (w.val + k.val) := e59_symm ⟨w.val + k.val, by omega⟩
    rw [hek]
    let ej := twoPowNeg (e59 (w.val + j.val))
    let ek := twoPowNeg (e59 (w.val + k.val))
    let u1 := embed59 v ⟨w.val + j.val, by omega⟩
    let v2 := embed59 v ⟨59 - (w.val + k.val), by omega⟩
    let sg := signR (w.val + k.val)
    have hterm : (ej * ek) * (sg * (u1 * v2)) = (ej * u1) * (sg * (ek * v2)) := by
      calc (ej * ek) * (sg * (u1 * v2))
          = sg * ((ej * ek) * (u1 * v2)) := by rw [← R.mul_assoc, R.mul_comm (ej * ek) sg, R.mul_assoc]
        _ = sg * ((ej * u1) * (ek * v2)) := by rw [mul_pair_align]
        _ = (ej * u1) * (sg * (ek * v2)) := by rw [← R.mul_assoc, R.mul_comm sg (ej * u1), R.mul_assoc]
    rw [R.mul_assoc (R.ofNat (2 ^ eqShift i.val) * twoPowNeg 5)]
    apply congrArg ((R.ofNat (2 ^ eqShift i.val) * twoPowNeg 5) * ·)
    rw [R.mul_assoc (R.ofNat (choose 51 w.val)), hterm]
  rw [hscaled] at hFi
  have hinv := congrArg (fun z => (twoPowNeg (eqShift i.val) * R.ofNat (2 ^ 5)) * z) hFi
  rw [R.mul_zero, ← R.mul_assoc] at hinv
  have h1 : (twoPowNeg (eqShift i.val) * R.ofNat (2 ^ 5)) * (R.ofNat (2 ^ eqShift i.val) * twoPowNeg 5) = 1 := by
    rw [mul_pair_align, R.mul_comm (R.ofNat (2 ^ 5)) (twoPowNeg 5), twoPowNeg_mul_pow2, twoPowNeg_mul_pow2, R.mul_one]
  rw [h1, R.one_mul] at hinv
  exact hinv

/-! ## Proof of `hQuad` (Exact Linearization + Quadratic Remainder Bound) -/

theorem J0_59_eq_linear_sum (i l : Fin 56) :
    let u0 := embed59 (fun k => R.ofRat (v0_59 k))
    J0_59 i l = twoPowNeg 57 * sumFin (fun w : Fin 52 =>
      if !eqCross i then
        R.ofNat (cNat i.val w.val) *
          ((u0 ⟨w.val + eqJ i, by have := eqJ_le i; omega⟩ * indFree ⟨w.val + eqK i, by have := eqK_le i; omega⟩ l +
            u0 ⟨w.val + eqK i, by have := eqK_le i; omega⟩ * indFree ⟨w.val + eqJ i, by have := eqJ_le i; omega⟩ l) +
           (-(signR (eqJ i + eqK i))) *
            (u0 ⟨59 - (w.val + eqJ i), by omega⟩ * indFree ⟨59 - (w.val + eqK i), by omega⟩ l +
             u0 ⟨59 - (w.val + eqK i), by omega⟩ * indFree ⟨59 - (w.val + eqJ i), by omega⟩ l))
      else
        R.ofNat (cNat i.val w.val) *
          (signR (w.val + eqK i) *
            (u0 ⟨w.val + eqJ i, by have := eqJ_le i; omega⟩ * indFree ⟨59 - (w.val + eqK i), by omega⟩ l +
             u0 ⟨59 - (w.val + eqK i), by omega⟩ * indFree ⟨w.val + eqJ i, by have := eqJ_le i; omega⟩ l))) := by
  intro u0
  have hj := eqJ_le i
  have hk := eqK_le i
  unfold J0_59 J0Acc
  have h81 : twoPowNeg 81 = twoPowNeg 57 * twoPowNeg 24 := twoPowNeg_add 57 24
  rw [h81]
  have hu0 : ∀ p : Fin 60, twoPowNeg 24 * svalToR (u0SVal p.val) = u0 p := fun p => by
    rw [R.mul_comm]; exact (embed59_v0 p).symm
  have hacc_ite : ∀ (P : Prop) [Decidable P] (a : Acc) (x : SVal),
      accToR (if P then accAdd a x else a) = accToR a + if P then svalToR x else 0 := by
    intro P _ a x
    by_cases hP : P
    · simp only [hP, ↓reduceIte, accToR_add]
    · simp only [hP, ↓reduceIte, R.add_zero]
  change twoPowNeg 57 * twoPowNeg 24 * accToR (
    if !eqCross i then
      let acc0 : Acc := (0, 0)
      let acc1 := if eqJ i ≤ colOf l.val ∧ colOf l.val - eqJ i < 52 then
          accAdd acc0 (svalMulNat (cNat i.val (colOf l.val - eqJ i)) (u0SVal (colOf l.val - eqJ i + eqK i))) else acc0
      let acc2 := if eqK i ≤ colOf l.val ∧ colOf l.val - eqK i < 52 then
          accAdd acc1 (svalMulNat (cNat i.val (colOf l.val - eqK i)) (u0SVal (colOf l.val - eqK i + eqJ i))) else acc1
      let sgn : SVal := (!(sgnBool (eqJ i + eqK i)), 1)
      let acc3 := if colOf l.val + eqJ i ≤ 59 ∧ 59 - (colOf l.val + eqJ i) < 52 then
          accAdd acc2 (svalMulNat (cNat i.val (59 - (colOf l.val + eqJ i)))
            (svalMul sgn (u0SVal (59 - (59 - (colOf l.val + eqJ i) + eqK i)))))
        else acc2
      if colOf l.val + eqK i ≤ 59 ∧ 59 - (colOf l.val + eqK i) < 52 then
        accAdd acc3 (svalMulNat (cNat i.val (59 - (colOf l.val + eqK i)))
          (svalMul sgn (u0SVal (59 - (59 - (colOf l.val + eqK i) + eqJ i)))))
      else acc3
    else
      let acc0 : Acc := (0, 0)
      let acc1 := if eqJ i ≤ colOf l.val ∧ colOf l.val - eqJ i < 52 then
          accAdd acc0 (svalMulNat (cNat i.val (colOf l.val - eqJ i))
            (svalMul (sgnBool (colOf l.val - eqJ i + eqK i), 1) (u0SVal (59 - (colOf l.val - eqJ i + eqK i)))))
        else acc0
      if colOf l.val + eqK i ≤ 59 ∧ 59 - (colOf l.val + eqK i) < 52 then
        accAdd acc1 (svalMulNat (cNat i.val (59 - (colOf l.val + eqK i)))
          (svalMul (sgnBool (59 - (colOf l.val + eqK i) + eqK i), 1) (u0SVal (59 - (colOf l.val + eqK i) + eqJ i))))
      else acc1) = _
  rw [R.mul_assoc (twoPowNeg 57)]
  congr 1
  cases hcross : eqCross i with
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    rw [hacc_ite, hacc_ite, hacc_ite, hacc_ite, accToR_zero, R.zero_add]
    rw [R.mul_add, R.mul_add, R.mul_add]
    have hsplit : sumFin (fun w : Fin 52 =>
        R.ofNat (cNat i.val w.val) *
          ((u0 ⟨w.val + eqJ i, by omega⟩ * indFree ⟨w.val + eqK i, by omega⟩ l +
            u0 ⟨w.val + eqK i, by omega⟩ * indFree ⟨w.val + eqJ i, by omega⟩ l) +
           (-(signR (eqJ i + eqK i))) *
            (u0 ⟨59 - (w.val + eqJ i), by omega⟩ * indFree ⟨59 - (w.val + eqK i), by omega⟩ l +
             u0 ⟨59 - (w.val + eqK i), by omega⟩ * indFree ⟨59 - (w.val + eqJ i), by omega⟩ l))) =
        (sumFin (fun w : Fin 52 => (if w.val + eqJ i = colOf l.val then (1 : R) else 0) *
            (R.ofNat (cNat i.val w.val) * u0 ⟨w.val + eqK i, by omega⟩)) +
         sumFin (fun w : Fin 52 => (if w.val + eqK i = colOf l.val then (1 : R) else 0) *
            (R.ofNat (cNat i.val w.val) * u0 ⟨w.val + eqJ i, by omega⟩))) +
        sumFin (fun w : Fin 52 => (if 59 - (w.val + eqJ i) = colOf l.val then (1 : R) else 0) *
            (R.ofNat (cNat i.val w.val) * (-(signR (eqJ i + eqK i)) * u0 ⟨59 - (w.val + eqK i), by omega⟩))) +
        sumFin (fun w : Fin 52 => (if 59 - (w.val + eqK i) = colOf l.val then (1 : R) else 0) *
            (R.ofNat (cNat i.val w.val) * (-(signR (eqJ i + eqK i)) * u0 ⟨59 - (w.val + eqJ i), by omega⟩))) := by
      rw [← sumFin_add, ← sumFin_add, ← sumFin_add]
      apply sumFin_congr; intro w
      unfold indFree
      simp only [R.mul_add]
      have hcomm1 : ∀ (cw x i1 y i2 : R),
          cw * (x * i1) + cw * (y * i2) = i2 * (cw * y) + i1 * (cw * x) := fun cw x i1 y i2 => by
        rw [R.add_comm]
        congr 1
        · rw [R.mul_comm y i2, ← R.mul_assoc, R.mul_comm cw i2, R.mul_assoc]
        · rw [R.mul_comm x i1, ← R.mul_assoc, R.mul_comm cw i1, R.mul_assoc]
      have hcomm2 : ∀ (cw sg x i1 y i2 : R),
          cw * (sg * (x * i1)) + cw * (sg * (y * i2)) =
          i2 * (cw * (sg * y)) + i1 * (cw * (sg * x)) := fun cw sg x i1 y i2 => by
        rw [R.add_comm]
        congr 1
        · rw [R.mul_comm y i2, ← R.mul_assoc sg i2 y, R.mul_comm sg i2, R.mul_assoc i2 sg y,
              ← R.mul_assoc cw i2, R.mul_comm cw i2, R.mul_assoc]
        · rw [R.mul_comm x i1, ← R.mul_assoc sg i1 x, R.mul_comm sg i1, R.mul_assoc i1 sg x,
              ← R.mul_assoc cw i1, R.mul_comm cw i1, R.mul_assoc]
      rw [hcomm1, hcomm2, ← R.add_assoc]
    rw [hsplit]
    rw [sumFin_ite_add (eqJ i) (colOf l.val), sumFin_ite_add (eqK i) (colOf l.val),
        sumFin_ite_sub (eqJ i) (colOf l.val) (by omega), sumFin_ite_sub (eqK i) (colOf l.val) (by omega)]
    congr 1
    · congr 1
      · congr 1
        · split
          · rename_i h
            rw [svalToR_mulNat, ← R.mul_assoc, R.mul_comm (twoPowNeg 24), R.mul_assoc,
                hu0 ⟨colOf l.val - eqJ i + eqK i, by omega⟩]
          · rw [R.mul_zero]
        · split
          · rename_i h
            rw [svalToR_mulNat, ← R.mul_assoc, R.mul_comm (twoPowNeg 24), R.mul_assoc,
                hu0 ⟨colOf l.val - eqK i + eqJ i, by omega⟩]
          · rw [R.mul_zero]
      · split
        · rename_i h
          rw [svalToR_mulNat, svalToR_mul, svalToR_not_sgnBool,
              ← R.mul_assoc, R.mul_comm (twoPowNeg 24), R.mul_assoc,
              ← R.mul_assoc (twoPowNeg 24), R.mul_comm (twoPowNeg 24) (-(signR (eqJ i + eqK i))),
              R.mul_assoc (-(signR (eqJ i + eqK i))),
              hu0 ⟨59 - (59 - (colOf l.val + eqJ i) + eqK i), by omega⟩]
        · rw [R.mul_zero]
    · split
      · rename_i h
        rw [svalToR_mulNat, svalToR_mul, svalToR_not_sgnBool,
            ← R.mul_assoc, R.mul_comm (twoPowNeg 24), R.mul_assoc,
            ← R.mul_assoc (twoPowNeg 24), R.mul_comm (twoPowNeg 24) (-(signR (eqJ i + eqK i))),
            R.mul_assoc (-(signR (eqJ i + eqK i))),
            hu0 ⟨59 - (59 - (colOf l.val + eqK i) + eqJ i), by omega⟩]
      · rw [R.mul_zero]
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [hacc_ite, hacc_ite, accToR_zero, R.zero_add, R.mul_add]
    have hsplit : sumFin (fun w : Fin 52 =>
        R.ofNat (cNat i.val w.val) *
          (signR (w.val + eqK i) *
            (u0 ⟨w.val + eqJ i, by omega⟩ * indFree ⟨59 - (w.val + eqK i), by omega⟩ l +
             u0 ⟨59 - (w.val + eqK i), by omega⟩ * indFree ⟨w.val + eqJ i, by omega⟩ l))) =
        sumFin (fun w : Fin 52 => (if w.val + eqJ i = colOf l.val then (1 : R) else 0) *
            (R.ofNat (cNat i.val w.val) * (signR (w.val + eqK i) * u0 ⟨59 - (w.val + eqK i), by omega⟩))) +
        sumFin (fun w : Fin 52 => (if 59 - (w.val + eqK i) = colOf l.val then (1 : R) else 0) *
            (R.ofNat (cNat i.val w.val) * (signR (w.val + eqK i) * u0 ⟨w.val + eqJ i, by omega⟩))) := by
      rw [← sumFin_add]
      apply sumFin_congr; intro w
      unfold indFree
      simp only [R.mul_add]
      rw [R.add_comm]
      congr 1
      · rw [R.mul_comm (u0 ⟨59 - (w.val + eqK i), _⟩), ← R.mul_assoc (signR _), R.mul_comm (signR _),
            R.mul_assoc _ (signR _), ← R.mul_assoc (R.ofNat _), R.mul_comm (R.ofNat _), R.mul_assoc]
      · rw [R.mul_comm (u0 ⟨w.val + eqJ i, _⟩), ← R.mul_assoc (signR _), R.mul_comm (signR _),
            R.mul_assoc _ (signR _), ← R.mul_assoc (R.ofNat _), R.mul_comm (R.ofNat _), R.mul_assoc]
    rw [hsplit, sumFin_ite_add (eqJ i) (colOf l.val), sumFin_ite_sub (eqK i) (colOf l.val) (by omega)]
    congr 1
    · split
      · rename_i h
        rw [svalToR_mulNat, svalToR_mul, svalToR_sgnBool,
            ← R.mul_assoc, R.mul_comm (twoPowNeg 24), R.mul_assoc,
            ← R.mul_assoc (twoPowNeg 24), R.mul_comm (twoPowNeg 24) (signR (colOf l.val - eqJ i + eqK i)),
            R.mul_assoc (signR (colOf l.val - eqJ i + eqK i)),
            hu0 ⟨59 - (colOf l.val - eqJ i + eqK i), by omega⟩]
      · rw [R.mul_zero]
    · split
      · rename_i h
        rw [svalToR_mulNat, svalToR_mul, svalToR_sgnBool,
            ← R.mul_assoc, R.mul_comm (twoPowNeg 24), R.mul_assoc,
            ← R.mul_assoc (twoPowNeg 24), R.mul_comm (twoPowNeg 24) (signR (59 - (colOf l.val + eqK i) + eqK i)),
            R.mul_assoc (signR (59 - (colOf l.val + eqK i) + eqK i)),
            hu0 ⟨59 - (colOf l.val + eqK i) + eqJ i, by omega⟩]
      · rw [R.mul_zero]

theorem ofNat_qNatAux (i : Nat) : ∀ (m : Nat) (acc : Nat),
    R.ofNat (qNatAux i m acc) = R.ofNat acc + sumFin (fun w : Fin m => R.ofNat (cNat i w.val)) := by
  intro m
  induction m with
  | zero => intro acc; simp [qNatAux, sumFin, R.add_zero]
  | succ k ih =>
    intro acc
    simp only [qNatAux]
    rw [ih (acc + cNat i k), R.ofNat_add]
    change (R.ofNat acc + R.ofNat (cNat i k)) + sumFin (fun w : Fin k => R.ofNat (cNat i w.val)) =
      R.ofNat acc + (sumFin (fun w : Fin k => R.ofNat (cNat i w.val)) + R.ofNat (cNat i k))
    rw [R.add_assoc, R.add_comm (R.ofNat (cNat i k))]

theorem qNat_le_qBound (i : Fin 56) :
    twoPowNeg 57 * R.ofNat (qNat i.val) ≤ R.ofRat (qBound_59 i) := by
  have hle : qNat i.val ≤ qTop i.val * (2 ^ 49) :=
    Nat.le_of_ble_eq_true (of_allRange qTop_ge_qNat_ok i)
  have h1 : twoPowNeg 57 * R.ofNat (qNat i.val) ≤ twoPowNeg 57 * R.ofNat (qTop i.val * (2 ^ 49)) :=
    R.mul_le_mul_of_nonneg_left (R.ofNat_le_iff.mpr hle) (twoPowNeg_nonneg 57)
  have h2 : twoPowNeg 57 * R.ofNat (qTop i.val * (2 ^ 49)) = R.ofRat (qBound_59 i) := by
    unfold qBound_59
    rw [R.ofRat_mul, R.ofNat_mul, show (57 : Nat) = 8 + 49 from rfl, twoPowNeg_add]
    show (twoPowNeg 8 * twoPowNeg 49) * (R.ofNat (qTop i.val) * R.ofNat (2 ^ 49)) =
      R.ofNat (qTop i.val) * twoPowNeg 8
    rw [mul_pair_swap, R.mul_comm (R.ofNat (2 ^ 49)) (twoPowNeg 49), twoPowNeg_mul_pow2, R.mul_one]
  rw [h2] at h1; exact h1

private theorem quad_diff_rearr (c a1 b1 a2 b2 l1 l2 sg : R) :
    c * (a1 + sg * a2) - c * (b1 + sg * b2) - c * (l1 + sg * l2) =
    c * (((a1 - b1) - l1) + sg * ((a2 - b2) - l2)) := by
  rw [← R.mul_sub, ← R.mul_sub]; congr 1
  rw [R.mul_sub sg (a2 - b2) l2, R.mul_sub sg a2 b2]
  simp only [R.sub_eq_add_neg, R.neg_add]
  have h4 : ∀ x1 x2 y1 y2 z1 z2 : R,
      ((x1 + x2) + (-y1 + -y2)) + (-z1 + -z2) = ((x1 + -y1) + -z1) + ((x2 + -y2) + -z2) := by
    intro x1 x2 y1 y2 z1 z2
    have hpair : ∀ p1 p2 q1 q2 : R, (p1 + p2) + (q1 + q2) = (p1 + q1) + (p2 + q2) := by
      intro p1 p2 q1 q2
      rw [R.add_assoc p1 p2, ← R.add_assoc p2 q1, R.add_comm p2 q1, R.add_assoc q1 p2, ← R.add_assoc p1 q1]
    rw [hpair x1 x2 (-y1) (-y2), hpair (x1 + -y1) (x2 + -y2) (-z1) (-z2)]
  exact h4 a1 (sg * a2) b1 (sg * b2) l1 (sg * l2)

theorem hQuad_59 (i : Fin 56) (v w : Fin 56 → R) (η : R)
    (hv : ∀ p, (v p - R.ofRat (v0_59 p)).abs ≤ R.ofRat δ_59)
    (hw : ∀ p, (w p - R.ofRat (v0_59 p)).abs ≤ R.ofRat δ_59)
    (hη : 0 ≤ η) (hvw : ∀ p, (v p - w p).abs ≤ η) :
    ((F59 v i - F59 w i) - sumFin (fun l => J0_59 i l * (v l - w l))).abs ≤
      R.ofRat (2 * δ_59) * R.ofRat (qBound_59 i) * η := by
  let u0 := embed59 (fun k => R.ofRat (v0_59 k))
  let u := embed59 v
  let u' := embed59 w
  have hj := eqJ_le i
  have hk := eqK_le i
  have hδnn : (0 : R) ≤ R.ofRat δ_59 := twoPowNeg_nonneg 14
  have hu : ∀ p : Fin 60, (u p - u0 p).abs ≤ R.ofRat δ_59 := embed59_sub_abs_le hδnn hv
  have hu' : ∀ p : Fin 60, (u' p - u0 p).abs ≤ R.ofRat δ_59 := embed59_sub_abs_le hδnn hw
  have huu' : ∀ p : Fin 60, (u p - u' p).abs ≤ η := embed59_sub_abs_le hη hvw
  have h2δ : R.ofRat δ_59 + R.ofRat δ_59 = R.ofRat (2 * δ_59) := by
    rw [← R.ofRat_add]; congr 1; grind
  have hsign_abs : ∀ m : Nat, (signR m).abs = 1 := fun m => by
    unfold signR
    by_cases h : m % 2 = 0
    · simp only [h, ↓reduceIte]; exact R.abs_of_nonneg (R.ofNat_nonneg 1)
    · simp only [h, ↓reduceIte, R.abs_neg]; exact R.abs_of_nonneg (R.ofNat_nonneg 1)
  have hlin : sumFin (fun l : Fin 56 => J0_59 i l * (v l - w l)) =
      twoPowNeg 57 * sumFin (fun r : Fin 52 =>
        if !eqCross i then
          R.ofNat (cNat i.val r.val) *
            ((u0 ⟨r.val + eqJ i, by omega⟩ * (u ⟨r.val + eqK i, by omega⟩ - u' ⟨r.val + eqK i, by omega⟩) +
              u0 ⟨r.val + eqK i, by omega⟩ * (u ⟨r.val + eqJ i, by omega⟩ - u' ⟨r.val + eqJ i, by omega⟩)) +
             (-(signR (eqJ i + eqK i))) *
              (u0 ⟨59 - (r.val + eqJ i), by omega⟩ * (u ⟨59 - (r.val + eqK i), by omega⟩ - u' ⟨59 - (r.val + eqK i), by omega⟩) +
               u0 ⟨59 - (r.val + eqK i), by omega⟩ * (u ⟨59 - (r.val + eqJ i), by omega⟩ - u' ⟨59 - (r.val + eqJ i), by omega⟩)))
        else
          R.ofNat (cNat i.val r.val) *
            (signR (r.val + eqK i) *
              (u0 ⟨r.val + eqJ i, by omega⟩ * (u ⟨59 - (r.val + eqK i), by omega⟩ - u' ⟨59 - (r.val + eqK i), by omega⟩) +
               u0 ⟨59 - (r.val + eqK i), by omega⟩ * (u ⟨r.val + eqJ i, by omega⟩ - u' ⟨r.val + eqJ i, by omega⟩)))) := by
    have hrew1 : sumFin (fun l : Fin 56 => J0_59 i l * (v l - w l)) =
        twoPowNeg 57 * sumFin (fun l : Fin 56 => sumFin (fun r : Fin 52 =>
          (if !eqCross i then
             R.ofNat (cNat i.val r.val) *
               ((u0 ⟨r.val + eqJ i, by omega⟩ * indFree ⟨r.val + eqK i, by omega⟩ l +
                 u0 ⟨r.val + eqK i, by omega⟩ * indFree ⟨r.val + eqJ i, by omega⟩ l) +
                (-(signR (eqJ i + eqK i))) *
                 (u0 ⟨59 - (r.val + eqJ i), by omega⟩ * indFree ⟨59 - (r.val + eqK i), by omega⟩ l +
                  u0 ⟨59 - (r.val + eqK i), by omega⟩ * indFree ⟨59 - (r.val + eqJ i), by omega⟩ l))
           else
             R.ofNat (cNat i.val r.val) *
               (signR (r.val + eqK i) *
                 (u0 ⟨r.val + eqJ i, by omega⟩ * indFree ⟨59 - (r.val + eqK i), by omega⟩ l +
                  u0 ⟨59 - (r.val + eqK i), by omega⟩ * indFree ⟨r.val + eqJ i, by omega⟩ l))) * (v l - w l))) := by
      rw [← sumFin_mul_left]
      apply sumFin_congr; intro l
      rw [J0_59_eq_linear_sum i l, R.mul_assoc, ← sumFin_mul_right]
    rw [hrew1, sumFin_swap]
    apply congrArg (twoPowNeg 57 * ·)
    apply sumFin_congr; intro r
    cases hcross : eqCross i with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      have hterm : ∀ (c a b s a' b' : R) (p1 p2 p3 p4 : Fin 60),
          sumFin (fun l : Fin 56 =>
            (c * ((a * indFree p1 l + b * indFree p2 l) + s * (a' * indFree p3 l + b' * indFree p4 l))) * (v l - w l)) =
          c * ((a * (u p1 - u' p1) + b * (u p2 - u' p2)) + s * (a' * (u p3 - u' p3) + b' * (u p4 - u' p4))) := by
        intro c a b s a' b' p1 p2 p3 p4
        rw [embed59_sub v w p1, embed59_sub v w p2, embed59_sub v w p3, embed59_sub v w p4]
        simp only [← sumFin_mul_left, ← sumFin_add]
        apply sumFin_congr; intro l
        simp only [R.mul_add, R.add_mul, R.mul_assoc]
      exact hterm _ _ _ _ _ _ _ _ _ _
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hterm : ∀ (c s a b : R) (p1 p2 : Fin 60),
          sumFin (fun l : Fin 56 =>
            (c * (s * (a * indFree p1 l + b * indFree p2 l))) * (v l - w l)) =
          c * (s * (a * (u p1 - u' p1) + b * (u p2 - u' p2))) := by
        intro c s a b p1 p2
        rw [embed59_sub v w p1, embed59_sub v w p2]
        simp only [← sumFin_mul_left, ← sumFin_add]
        apply sumFin_congr; intro l
        simp only [R.mul_add, R.add_mul, R.mul_assoc]
      exact hterm _ _ _ _ _ _
  rw [hlin]
  unfold F59
  rw [← R.mul_sub, ← R.mul_sub, ← sumFin_sub, ← sumFin_sub, R.abs_mul, twoPowNeg_abs]
  have hsum_le :
      (sumFin (fun r : Fin 52 =>
        (if !eqCross i then
           R.ofNat (cNat i.val r.val) *
             (u ⟨r.val + eqJ i, by omega⟩ * u ⟨r.val + eqK i, by omega⟩ +
              (-(signR (eqJ i + eqK i))) * (u ⟨59 - (r.val + eqJ i), by omega⟩ * u ⟨59 - (r.val + eqK i), by omega⟩))
         else
           R.ofNat (cNat i.val r.val) *
             (signR (r.val + eqK i) * (u ⟨r.val + eqJ i, by omega⟩ * u ⟨59 - (r.val + eqK i), by omega⟩))) -
        (if !eqCross i then
           R.ofNat (cNat i.val r.val) *
             (u' ⟨r.val + eqJ i, by omega⟩ * u' ⟨r.val + eqK i, by omega⟩ +
              (-(signR (eqJ i + eqK i))) * (u' ⟨59 - (r.val + eqJ i), by omega⟩ * u' ⟨59 - (r.val + eqK i), by omega⟩))
         else
           R.ofNat (cNat i.val r.val) *
             (signR (r.val + eqK i) * (u' ⟨r.val + eqJ i, by omega⟩ * u' ⟨59 - (r.val + eqK i), by omega⟩))) -
        (if !eqCross i then
           R.ofNat (cNat i.val r.val) *
             ((u0 ⟨r.val + eqJ i, by omega⟩ * (u ⟨r.val + eqK i, by omega⟩ - u' ⟨r.val + eqK i, by omega⟩) +
               u0 ⟨r.val + eqK i, by omega⟩ * (u ⟨r.val + eqJ i, by omega⟩ - u' ⟨r.val + eqJ i, by omega⟩)) +
              (-(signR (eqJ i + eqK i))) *
               (u0 ⟨59 - (r.val + eqJ i), by omega⟩ * (u ⟨59 - (r.val + eqK i), by omega⟩ - u' ⟨59 - (r.val + eqK i), by omega⟩) +
                u0 ⟨59 - (r.val + eqK i), by omega⟩ * (u ⟨59 - (r.val + eqJ i), by omega⟩ - u' ⟨59 - (r.val + eqJ i), by omega⟩)))
         else
           R.ofNat (cNat i.val r.val) *
             (signR (r.val + eqK i) *
               (u0 ⟨r.val + eqJ i, by omega⟩ * (u ⟨59 - (r.val + eqK i), by omega⟩ - u' ⟨59 - (r.val + eqK i), by omega⟩) +
                u0 ⟨59 - (r.val + eqK i), by omega⟩ * (u ⟨r.val + eqJ i, by omega⟩ - u' ⟨r.val + eqJ i, by omega⟩)))))).abs ≤
      R.ofNat (qNat i.val) * (R.ofRat (2 * δ_59) * η) := by
    apply R.le_trans (sumFin_abs_le _)
    have hq_unfold : R.ofNat (qNat i.val) =
        if !eqCross i then
          R.ofNat 2 * sumFin (fun r : Fin 52 => R.ofNat (cNat i.val r.val))
        else
          sumFin (fun r : Fin 52 => R.ofNat (cNat i.val r.val)) := by
      unfold qNat eqCross
      have haux := ofNat_qNatAux i.val 52 0
      rw [show R.ofNat 0 = 0 from rfl, R.zero_add] at haux
      cases hc : (eqSpec i.val).1 with
      | false => simp only [hc, Bool.not_false, ↓reduceIte, R.ofNat_mul, haux]
      | true => simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, haux]
    rw [hq_unfold]
    cases hcross : eqCross i with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      rw [← sumFin_mul_left, ← sumFin_mul_right]
      apply sumFin_le_sumFin; intro r
      rw [quad_diff_rearr, R.abs_mul, R.ofNat_abs]
      have hb1 := prod_diff_rem_bound (hu ⟨r.val + eqJ i, by omega⟩) (hu' ⟨r.val + eqK i, by omega⟩)
                                      (huu' ⟨r.val + eqJ i, by omega⟩) (huu' ⟨r.val + eqK i, by omega⟩) hδnn
      have hb2 := prod_diff_rem_bound (hu ⟨59 - (r.val + eqJ i), by omega⟩) (hu' ⟨59 - (r.val + eqK i), by omega⟩)
                                      (huu' ⟨59 - (r.val + eqJ i), by omega⟩) (huu' ⟨59 - (r.val + eqK i), by omega⟩) hδnn
      rw [h2δ] at hb1 hb2
      have htri : (((u ⟨r.val + eqJ i, by omega⟩ * u ⟨r.val + eqK i, by omega⟩ -
                     u' ⟨r.val + eqJ i, by omega⟩ * u' ⟨r.val + eqK i, by omega⟩) -
                    (u0 ⟨r.val + eqJ i, by omega⟩ * (u ⟨r.val + eqK i, by omega⟩ - u' ⟨r.val + eqK i, by omega⟩) +
                     u0 ⟨r.val + eqK i, by omega⟩ * (u ⟨r.val + eqJ i, by omega⟩ - u' ⟨r.val + eqJ i, by omega⟩))) +
                   -(signR (eqJ i + eqK i)) *
                    ((u ⟨59 - (r.val + eqJ i), by omega⟩ * u ⟨59 - (r.val + eqK i), by omega⟩ -
                      u' ⟨59 - (r.val + eqJ i), by omega⟩ * u' ⟨59 - (r.val + eqK i), by omega⟩) -
                     (u0 ⟨59 - (r.val + eqJ i), by omega⟩ * (u ⟨59 - (r.val + eqK i), by omega⟩ - u' ⟨59 - (r.val + eqK i), by omega⟩) +
                      u0 ⟨59 - (r.val + eqK i), by omega⟩ * (u ⟨59 - (r.val + eqJ i), by omega⟩ - u' ⟨59 - (r.val + eqJ i), by omega⟩)))).abs ≤
          R.ofNat 2 * (R.ofRat (2 * δ_59) * η) := by
        apply R.le_trans (R.abs_add_le _ _)
        rw [R.abs_mul, R.abs_neg, hsign_abs, R.one_mul]
        have h2eq : R.ofNat 2 * (R.ofRat (2 * δ_59) * η) = R.ofRat (2 * δ_59) * η + R.ofRat (2 * δ_59) * η := by
          rw [show R.ofNat 2 = R.ofNat 1 + R.ofNat 1 from R.ofNat_add 1 1,
              show R.ofNat 1 = 1 from rfl, R.add_mul, R.one_mul]
        rw [h2eq]; exact R.add_le_add hb1 hb2
      have hmul := R.mul_le_mul_of_nonneg_left htri (R.ofNat_nonneg (cNat i.val r.val))
      have hre : R.ofNat (cNat i.val r.val) * (R.ofNat 2 * (R.ofRat (2 * δ_59) * η)) =
          R.ofNat 2 * R.ofNat (cNat i.val r.val) * (R.ofRat (2 * δ_59) * η) := by
        rw [← R.mul_assoc, R.mul_comm (R.ofNat (cNat i.val r.val)) (R.ofNat 2)]
      rw [hre] at hmul; exact hmul
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [← sumFin_mul_right]
      apply sumFin_le_sumFin; intro r
      have hrew : ∀ (c sg a b l : R),
          c * (sg * a) - c * (sg * b) - c * (sg * l) = c * (sg * ((a - b) - l)) := fun c sg a b l => by
        rw [← R.mul_sub, ← R.mul_sub, ← R.mul_sub, ← R.mul_sub]
      rw [hrew, R.abs_mul, R.abs_mul, R.ofNat_abs, hsign_abs, R.one_mul]
      have hb := prod_diff_rem_bound (hu ⟨r.val + eqJ i, by omega⟩) (hu' ⟨59 - (r.val + eqK i), by omega⟩)
                                     (huu' ⟨r.val + eqJ i, by omega⟩) (huu' ⟨59 - (r.val + eqK i), by omega⟩) hδnn
      rw [h2δ] at hb
      exact R.mul_le_mul_of_nonneg_left hb (R.ofNat_nonneg (cNat i.val r.val))
  have htot := R.mul_le_mul_of_nonneg_left hsum_le (twoPowNeg_nonneg 57)
  rw [← R.mul_assoc (twoPowNeg 57)] at htot
  have h2δη_nn : (0 : R) ≤ R.ofRat (2 * δ_59) * η :=
    R.mul_nonneg (R.ofRat_le_iff.mpr (by have := twoPowNegRat_pos 14; unfold δ_59; grind)) hη
  have hfin := R.le_trans htot (R.mul_le_mul_of_nonneg_right (qNat_le_qBound i) h2δη_nn)
  rw [← R.mul_assoc, R.mul_comm (R.ofRat (qBound_59 i)) (R.ofRat (2 * δ_59))] at hfin
  exact hfin

/-! ## Proof of `hEps`, `hContr`, and `hRight` from Pure-Kernel Verifications -/

theorem accToR_F0AccAux (i : Fin 56) : ∀ (m : Nat) (hm : m ≤ 52) (acc : Acc),
    twoPowNeg 105 * accToR (F0AccAux i.val m acc) =
    twoPowNeg 105 * accToR acc +
    twoPowNeg 57 * sumFin (fun w : Fin m =>
      let u := embed59 (fun k => R.ofRat (v0_59 k))
      if !eqCross i then
        R.ofNat (cNat i.val w.val) *
          (u ⟨w.val + eqJ i, by have := eqJ_le i; omega⟩ * u ⟨w.val + eqK i, by have := eqK_le i; omega⟩ +
           (-(signR (eqJ i + eqK i))) *
             (u ⟨59 - (w.val + eqJ i), by omega⟩ * u ⟨59 - (w.val + eqK i), by omega⟩))
      else
        R.ofNat (cNat i.val w.val) *
          (signR (w.val + eqK i) *
            (u ⟨w.val + eqJ i, by have := eqJ_le i; omega⟩ * u ⟨59 - (w.val + eqK i), by omega⟩))) := by
  intro m
  have hj := eqJ_le i
  have hk := eqK_le i
  induction m with
  | zero => intro _ acc; simp [F0AccAux, sumFin, R.mul_zero, R.add_zero]
  | succ r ih =>
    intro hr acc
    simp only [F0AccAux]
    rw [ih (by omega)]
    have h105 : twoPowNeg 105 = twoPowNeg 57 * (twoPowNeg 24 * twoPowNeg 24) := by
      rw [show (105 : Nat) = 57 + (24 + 24) from rfl, twoPowNeg_add, twoPowNeg_add]
    change twoPowNeg 105 * accToR _ + twoPowNeg 57 * sumFin _ =
      twoPowNeg 105 * accToR acc + twoPowNeg 57 * (sumFin _ + _)
    rw [R.mul_add (twoPowNeg 57)]
    cases hcross : eqCross i with
    | false =>
      have hcr : (eqSpec i.val).1 = false := hcross
      simp only [hcr, Bool.not_false, ↓reduceIte, accToR_add]
      rw [R.mul_add (twoPowNeg 105), R.mul_add (twoPowNeg 105)]
      have hreadd : ∀ A B C D : R, ((A + B) + C) + D = A + (D + (B + C)) := fun A B C D => by
        rw [R.add_assoc A B C, R.add_assoc A (B + C) D, R.add_comm (B + C) D]
      rw [hreadd]
      apply congrArg (twoPowNeg 105 * accToR acc + ·)
      apply congrArg (twoPowNeg 57 * sumFin _ + ·)
      rw [← R.mul_add, h105, R.mul_assoc (twoPowNeg 57)]
      apply congrArg (twoPowNeg 57 * ·)
      simp only [svalToR_mulNat, svalToR_mul, svalToR_not_sgnBool, embed59_v0]
      show (twoPowNeg 24 * twoPowNeg 24) *
        (R.ofNat (cNat i.val r) * (svalToR (u0SVal (r + eqJ i)) * svalToR (u0SVal (r + eqK i))) +
         R.ofNat (cNat i.val r) * (-(signR (eqJ i + eqK i)) * (svalToR (u0SVal (59 - (r + eqJ i))) * svalToR (u0SVal (59 - (r + eqK i)))))) =
        R.ofNat (cNat i.val r) *
          ((svalToR (u0SVal (r + eqJ i)) * twoPowNeg 24) * (svalToR (u0SVal (r + eqK i)) * twoPowNeg 24) +
           -(signR (eqJ i + eqK i)) * ((svalToR (u0SVal (59 - (r + eqJ i))) * twoPowNeg 24) * (svalToR (u0SVal (59 - (r + eqK i))) * twoPowNeg 24)))
      rw [← R.mul_add (R.ofNat (cNat i.val r)), ← R.mul_assoc,
          R.mul_comm (twoPowNeg 24 * twoPowNeg 24) (R.ofNat (cNat i.val r)), R.mul_assoc]
      congr 1
      rw [R.mul_add]
      congr 1
      · exact mul_pair_swap _ _ _ _
      · rw [← R.mul_assoc, R.mul_comm (twoPowNeg 24 * twoPowNeg 24) (-(signR (eqJ i + eqK i))),
            R.mul_assoc, mul_pair_swap]
    | true =>
      have hcr : (eqSpec i.val).1 = true := hcross
      simp only [hcr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, accToR_add]
      rw [R.mul_add (twoPowNeg 105)]
      have hreadd2 : ∀ A B C : R, (A + B) + C = A + (C + B) := fun A B C => by
        rw [R.add_assoc, R.add_comm B C]
      rw [hreadd2]
      apply congrArg (twoPowNeg 105 * accToR acc + ·)
      apply congrArg (twoPowNeg 57 * sumFin _ + ·)
      rw [h105, R.mul_assoc (twoPowNeg 57)]
      apply congrArg (twoPowNeg 57 * ·)
      simp only [svalToR_mulNat, svalToR_mul, svalToR_sgnBool, embed59_v0]
      show (twoPowNeg 24 * twoPowNeg 24) *
        (R.ofNat (cNat i.val r) * (signR (r + eqK i) * (svalToR (u0SVal (r + eqJ i)) * svalToR (u0SVal (59 - (r + eqK i)))))) =
        R.ofNat (cNat i.val r) *
          (signR (r + eqK i) * ((svalToR (u0SVal (r + eqJ i)) * twoPowNeg 24) * (svalToR (u0SVal (59 - (r + eqK i))) * twoPowNeg 24)))
      rw [← R.mul_assoc, R.mul_comm (twoPowNeg 24 * twoPowNeg 24) (R.ofNat (cNat i.val r)), R.mul_assoc]
      congr 1
      rw [← R.mul_assoc, R.mul_comm (twoPowNeg 24 * twoPowNeg 24) (signR (r + eqK i)),
          R.mul_assoc, mul_pair_swap]

theorem F59_v0_abs_le (i : Fin 56) :
    (F59 (fun k => R.ofRat (v0_59 k)) i).abs ≤ twoPowNeg 23 := by
  have h1 := accToR_F0AccAux i 52 (Nat.le_refl 52) (0, 0)
  rw [accToR_zero, R.mul_zero, R.zero_add] at h1
  have hFeq : F59 (fun k => R.ofRat (v0_59 k)) i = twoPowNeg 105 * accToR (F0Acc i.val) := h1.symm
  rw [hFeq, R.abs_mul, twoPowNeg_abs, accToR_abs]
  have hle : accAbs (F0Acc i.val) ≤ 2 ^ 82 := Nat.le_of_ble_eq_true (F0_bound_all i)
  have h2 := R.mul_le_mul_of_nonneg_left (R.ofNat_le_iff.mpr hle) (twoPowNeg_nonneg 105)
  have hpow : twoPowNeg 105 * R.ofNat (2 ^ 82) = twoPowNeg 23 := by
    rw [show (105 : Nat) = 23 + 82 from rfl, twoPowNeg_add, R.mul_assoc, twoPowNeg_mul_pow2, R.mul_one]
  rw [hpow] at h2; exact h2

theorem M_59_abs_eq (r i : Fin 56) :
    (R.ofRat (M_59 r i)).abs = R.ofNat ((M_rows.getD r.val []).getD i.val (false, 0)).2 * twoPowNeg 8 := by
  unfold M_59
  rw [R.ofRat_mul, R.abs_mul, svalToR_ofRat, svalToR_abs]
  change R.ofNat _ * (twoPowNeg 8).abs = _
  rw [twoPowNeg_abs]

theorem M_59_row_norm_le (r : Fin 56) :
    sumFin (fun i : Fin 56 => (R.ofRat (M_59 r i)).abs) ≤ R.ofNat 128 := by
  have hrew : sumFin (fun i : Fin 56 => (R.ofRat (M_59 r i)).abs) =
      R.ofNat (rowAbsSum (M_rows.getD r.val []) 0) * twoPowNeg 8 := by
    have hsum := ofNat_rowAbsSum (M_rows.getD r.val []) 0
    rw [show R.ofNat 0 = 0 from rfl, R.zero_add] at hsum
    rw [hsum, ← sumFin_mul_right]
    symm
    apply sumFin_cast (M_row_len r)
    intro idx
    exact (M_59_abs_eq r ⟨idx.val, Nat.lt_of_lt_of_eq idx.isLt (M_row_len r)⟩).symm
  rw [hrew]
  have hle : rowAbsSum (M_rows.getD r.val []) 0 ≤ 32768 :=
    Nat.le_of_ble_eq_true (of_allRange M_row_norm_ok r)
  have h1 := R.mul_le_mul_of_nonneg_right (R.ofNat_le_iff.mpr hle) (twoPowNeg_nonneg 8)
  have h32 : R.ofNat 32768 * twoPowNeg 8 = R.ofNat 128 := by
    rw [show (32768 : Nat) = 128 * 2 ^ 8 from rfl, R.ofNat_mul, R.mul_assoc,
        R.mul_comm (R.ofNat (2 ^ 8)) (twoPowNeg 8), twoPowNeg_mul_pow2, R.mul_one]
  rw [h32] at h1; exact h1

theorem M_59_total_norm_le :
    sumFin (fun j : Fin 56 => sumFin (fun k : Fin 56 => (R.ofRat (M_59 j k)).abs)) ≤ R.ofNat 4096 := by
  have hrew : sumFin (fun j : Fin 56 => sumFin (fun k : Fin 56 => (R.ofRat (M_59 j k)).abs)) =
      R.ofNat (totalAbsSum M_rows 0) * twoPowNeg 8 := by
    have htot := ofNat_totalAbsSum M_rows 0
    rw [show R.ofNat 0 = 0 from rfl, R.zero_add] at htot
    rw [htot, ← sumFin_mul_right]
    symm
    apply sumFin_cast M_rows_len
    intro r
    let r' : Fin 56 := ⟨r.val, Nat.lt_of_lt_of_eq r.isLt M_rows_len⟩
    have hsum := ofNat_rowAbsSum (M_rows.getD r.val []) 0
    rw [show R.ofNat 0 = 0 from rfl, R.zero_add] at hsum
    rw [hsum, ← sumFin_mul_right]
    apply sumFin_cast (M_row_len r')
    intro k
    exact (M_59_abs_eq r' ⟨k.val, Nat.lt_of_lt_of_eq k.isLt (M_row_len r')⟩).symm
  rw [hrew]
  have hle : totalAbsSum M_rows 0 ≤ 1048576 := Nat.le_of_ble_eq_true M_total_norm_ok
  have h1 := R.mul_le_mul_of_nonneg_right (R.ofNat_le_iff.mpr hle) (twoPowNeg_nonneg 8)
  have h4096 : R.ofNat 1048576 * twoPowNeg 8 = R.ofNat 4096 := by
    rw [show (1048576 : Nat) = 4096 * 2 ^ 8 from rfl, R.ofNat_mul, R.mul_assoc,
        R.mul_comm (R.ofNat (2 ^ 8)) (twoPowNeg 8), twoPowNeg_mul_pow2, R.mul_one]
  rw [h4096] at h1; exact h1

private theorem twoPowNeg_eq_rat_div (k : Nat) (q : Rat) (hq : q = 1 / ((2 ^ k : Nat) : Rat)) :
    twoPowNeg k = R.ofRat q := by
  unfold twoPowNeg twoPowNegRat; rw [hq]

theorem hEps_59 (r : Fin 56) :
    (sumFin (fun i : Fin 56 => R.ofRat (M_59 r i) * F59 (fun p => R.ofRat (v0_59 p)) i)).abs ≤
      R.ofRat (δ_59 / 2) := by
  apply R.le_trans (sumFin_abs_le _)
  have h1 : sumFin (fun i : Fin 56 => (R.ofRat (M_59 r i) * F59 (fun p => R.ofRat (v0_59 p)) i).abs) ≤
      sumFin (fun i : Fin 56 => (R.ofRat (M_59 r i)).abs) * twoPowNeg 23 := by
    rw [← sumFin_mul_right]
    apply sumFin_le_sumFin; intro i
    rw [R.abs_mul]
    exact R.mul_le_mul_of_nonneg_left (F59_v0_abs_le i) (R.abs_nonneg _)
  have h2 := R.le_trans h1 (R.mul_le_mul_of_nonneg_right (M_59_row_norm_le r) (twoPowNeg_nonneg 23))
  have h16 : R.ofNat 128 * twoPowNeg 23 = twoPowNeg 16 := by
    rw [show (128 : Nat) = 2 ^ 7 from rfl, show (23 : Nat) = 16 + 7 from rfl, twoPowNeg_add,
        R.mul_comm (R.ofNat (2 ^ 7)), R.mul_assoc, R.mul_comm (twoPowNeg 7),
        R.mul_comm (R.ofNat (2 ^ 7)) (twoPowNeg 7), twoPowNeg_mul_pow2, R.mul_one]
  rw [h16] at h2
  apply R.le_trans h2
  have h15 : R.ofRat (δ_59 / 2) = twoPowNeg 15 := by
    unfold δ_59 twoPowNeg twoPowNegRat
    congr 1
    have h215 : ((2 ^ 15 : Nat) : Rat) = ((2 ^ 14 : Nat) : Rat) * 2 := by
      rw [Nat.pow_succ, Rat.natCast_mul]; rfl
    have hne14 : ((2 ^ 14 : Nat) : Rat) ≠ 0 := by have := rat_natCast_pos_of_pos (pow2_pos_nat 14); grind
    have hne15 : ((2 ^ 15 : Nat) : Rat) ≠ 0 := by have := rat_natCast_pos_of_pos (pow2_pos_nat 15); grind
    have hc1 : (1 / ((2 ^ 15 : Nat) : Rat)) * ((2 ^ 15 : Nat) : Rat) = 1 := RatAux.mul_div_cancel hne15
    have hc2 : (1 / ((2 ^ 14 : Nat) : Rat)) * ((2 ^ 14 : Nat) : Rat) = 1 := RatAux.mul_div_cancel hne14
    have hc3 : (((1 / ((2 ^ 14 : Nat) : Rat)) / 2) * 2) = 1 / ((2 ^ 14 : Nat) : Rat) := RatAux.mul_div_cancel (by grind)
    have hprod : ((1 / ((2 ^ 14 : Nat) : Rat)) / 2 - 1 / ((2 ^ 15 : Nat) : Rat)) * ((2 ^ 15 : Nat) : Rat) = 0 := by
      grind
    rcases Rat.mul_eq_zero.mp hprod with h0 | h0
    · grind
    · exact absurd h0 hne15
  rw [h15]
  have hshift := twoPowNeg_shift (show 15 ≤ 16 by omega)
  rw [hshift]
  have h1le2 : R.ofNat 1 ≤ R.ofNat (2 ^ (16 - 15)) := R.ofNat_le_iff.mpr (by decide)
  have hmul := R.mul_le_mul_of_nonneg_left h1le2 (twoPowNeg_nonneg 16)
  rw [show R.ofNat 1 = 1 from rfl, R.mul_one] at hmul
  exact hmul

theorem J0_sub_Jt_abs_le (i l : Fin 56) :
    (J0_59 i l - Jt_59 i l).abs ≤ twoPowNeg 16 := by
  have hrow := of_allRange (J0_diff_all i) l
  have hle : accAbs (accAdd (J0Acc i.val l.val)
      (svalNeg (svalMulNat (2 ^ 66) ((Jt_rows.getD i.val []).getD l.val (false, 0))))) ≤ 2 ^ 65 :=
    Nat.le_of_ble_eq_true hrow
  have hdiff : J0_59 i l - Jt_59 i l =
      twoPowNeg 81 * accToR (accAdd (J0Acc i.val l.val)
        (svalNeg (svalMulNat (2 ^ 66) ((Jt_rows.getD i.val []).getD l.val (false, 0))))) := by
    unfold J0_59 Jt_59
    rw [accToR_add, svalToR_neg, svalToR_mulNat, R.mul_add, R.mul_neg, R.sub_eq_add_neg]
    congr 1; congr 1
    have h15 : twoPowNeg 15 = twoPowNeg 81 * R.ofNat (2 ^ 66) := twoPowNeg_shift (by omega)
    rw [h15, R.mul_comm (svalToR _), R.mul_assoc]
  rw [hdiff, R.abs_mul, twoPowNeg_abs, accToR_abs]
  have h1 := R.mul_le_mul_of_nonneg_left (R.ofNat_le_iff.mpr hle) (twoPowNeg_nonneg 81)
  have h16 : twoPowNeg 81 * R.ofNat (2 ^ 65) = twoPowNeg 16 := by
    rw [show (81 : Nat) = 16 + 65 from rfl, twoPowNeg_add, R.mul_assoc, twoPowNeg_mul_pow2, R.mul_one]
  rw [h16] at h1; exact h1

theorem I_sub_M_Jt_norm_le (r : Fin 56) :
    sumFin (fun k : Fin 56 => (kroneckerR r k - sumFin (fun i : Fin 56 => R.ofRat (M_59 r i) * Jt_59 i k)).abs) ≤
      R.ofRat (1 / 8) := by
  have hble := checkML_all r
  have hrow := ofNat_rowErrNormAux r.val 8388608 56 (M_rows.getD r.val []) (M_row_len r) 0 Jt_cols 0
    (fun j => Jt_col_len ⟨j.val, Nat.lt_of_lt_of_eq j.isLt Jt_cols_len⟩)
  rw [show R.ofNat 0 = 0 from rfl, R.zero_add] at hrow
  have hsum_eq : twoPowNeg 23 * R.ofNat (rowErrNormAux r.val 8388608 (M_rows.getD r.val []) 0 Jt_cols 0) =
      sumFin (fun k : Fin 56 => (kroneckerR r k - sumFin (fun i : Fin 56 => R.ofRat (M_59 r i) * Jt_59 i k)).abs) := by
    rw [hrow, ← sumFin_mul_left]
    apply sumFin_cast Jt_cols_len
    intro k
    let k' : Fin 56 := ⟨k.val, Nat.lt_of_lt_of_eq k.isLt Jt_cols_len⟩
    rw [← twoPowNeg_abs 23, ← R.abs_mul, R.mul_sub]
    congr 1; congr 1
    · unfold kroneckerR
      have hiff : 0 + k.val = r.val ↔ r = (⟨k.val, Nat.lt_of_lt_of_eq k.isLt Jt_cols_len⟩ : Fin 56) := by
        constructor
        · intro heq; exact Fin.ext (by simp; omega)
        · intro heq; have := congrArg Fin.val heq; simp at this; omega
      by_cases hc : r = (⟨k.val, Nat.lt_of_lt_of_eq k.isLt Jt_cols_len⟩ : Fin 56)
      · simp only [hiff.mpr hc, hc, ↓reduceIte]
        rw [show (8388608 : Nat) = 2 ^ 23 from rfl, twoPowNeg_mul_pow2]
      · simp only [show ¬ (0 + k.val = r.val) from fun h => hc (hiff.mp h), hc, ↓reduceIte, R.mul_zero]
    · rw [← sumFin_mul_left]
      apply sumFin_congr; intro i
      unfold M_59 Jt_59
      have htr := Jt_trans i k'
      rw [← htr, R.ofRat_mul, svalToR_ofRat]
      show twoPowNeg 23 * (svalToR _ * svalToR _) =
        (svalToR _ * twoPowNeg 8) * (svalToR _ * twoPowNeg 15)
      rw [show (23 : Nat) = 8 + 15 from rfl, twoPowNeg_add]
      exact mul_pair_swap _ _ _ _
  rw [← hsum_eq]
  have h1 := R.mul_le_mul_of_nonneg_left (R.ofNat_le_iff.mpr hble) (twoPowNeg_nonneg 23)
  have h8 : twoPowNeg 23 * R.ofNat 1048576 = R.ofRat (1 / 8) := by
    rw [show (1048576 : Nat) = 2 ^ 20 from rfl, show (23 : Nat) = 3 + 20 from rfl,
        twoPowNeg_add, R.mul_assoc, twoPowNeg_mul_pow2, R.mul_one]
    exact twoPowNeg_eq_rat_div 3 (1 / 8) (by rw [show (2 ^ 3 : Nat) = 8 from rfl]; rfl)
  rw [h8] at h1; exact h1

theorem I_sub_Jt_M_norm_le (i : Fin 56) :
    sumFin (fun k : Fin 56 => (kroneckerR i k - sumFin (fun j : Fin 56 => Jt_59 i j * R.ofRat (M_59 j k))).abs) ≤
      R.ofRat (1 / 4) := by
  have hble := checkMR_all i
  have hrow := ofNat_rowErrNormAux i.val 8388608 56 (Jt_rows.getD i.val []) (Jt_row_len i) 0 M_cols 0
    (fun j => M_col_len ⟨j.val, Nat.lt_of_lt_of_eq j.isLt M_cols_len⟩)
  rw [show R.ofNat 0 = 0 from rfl, R.zero_add] at hrow
  have hsum_eq : twoPowNeg 23 * R.ofNat (rowErrNormAux i.val 8388608 (Jt_rows.getD i.val []) 0 M_cols 0) =
      sumFin (fun k : Fin 56 => (kroneckerR i k - sumFin (fun j : Fin 56 => Jt_59 i j * R.ofRat (M_59 j k))).abs) := by
    rw [hrow, ← sumFin_mul_left]
    apply sumFin_cast M_cols_len
    intro k
    let k' : Fin 56 := ⟨k.val, Nat.lt_of_lt_of_eq k.isLt M_cols_len⟩
    rw [← twoPowNeg_abs 23, ← R.abs_mul, R.mul_sub]
    congr 1; congr 1
    · unfold kroneckerR
      have hiff : 0 + k.val = i.val ↔ i = (⟨k.val, Nat.lt_of_lt_of_eq k.isLt M_cols_len⟩ : Fin 56) := by
        constructor
        · intro heq; exact Fin.ext (by simp; omega)
        · intro heq; have := congrArg Fin.val heq; simp at this; omega
      by_cases hc : i = (⟨k.val, Nat.lt_of_lt_of_eq k.isLt M_cols_len⟩ : Fin 56)
      · simp only [hiff.mpr hc, hc, ↓reduceIte]
        rw [show (8388608 : Nat) = 2 ^ 23 from rfl, twoPowNeg_mul_pow2]
      · simp only [show ¬ (0 + k.val = i.val) from fun h => hc (hiff.mp h), hc, ↓reduceIte, R.mul_zero]
    · rw [← sumFin_mul_left]
      apply sumFin_congr; intro j
      unfold Jt_59 M_59
      have htr := M_trans j k'
      rw [← htr, R.ofRat_mul, svalToR_ofRat]
      show twoPowNeg 23 * (svalToR _ * svalToR _) =
        (svalToR _ * twoPowNeg 15) * (svalToR _ * twoPowNeg 8)
      rw [show (23 : Nat) = 15 + 8 from rfl, twoPowNeg_add]
      exact mul_pair_swap _ _ _ _
  rw [← hsum_eq]
  have h1 := R.mul_le_mul_of_nonneg_left (R.ofNat_le_iff.mpr hble) (twoPowNeg_nonneg 23)
  have h4 : twoPowNeg 23 * R.ofNat 2097152 = R.ofRat (1 / 4) := by
    rw [show (2097152 : Nat) = 2 ^ 21 from rfl, show (23 : Nat) = 2 + 21 from rfl,
        twoPowNeg_add, R.mul_assoc, twoPowNeg_mul_pow2, R.mul_one]
    exact twoPowNeg_eq_rat_div 2 (1 / 4) (by rw [show (2 ^ 2 : Nat) = 4 from rfl]; rfl)
  rw [h4] at h1; exact h1

private theorem h764_eq : R.ofNat 56 * (R.ofNat 128 * twoPowNeg 16) = R.ofRat (7 / 64) := by
  rw [← R.mul_assoc, ← R.ofNat_mul, show (56 * 128 : Nat) = 7 * 2 ^ 10 from rfl,
      R.ofNat_mul, show (16 : Nat) = 6 + 10 from rfl, twoPowNeg_add,
      mul_pair_align, R.mul_comm (R.ofNat (2 ^ 10)) (twoPowNeg 10), twoPowNeg_mul_pow2, R.mul_one]
  unfold R.ofNat twoPowNeg twoPowNegRat
  rw [← R.ofRat_mul]; congr 1
  rw [show (2 ^ 6 : Nat) = 64 from rfl, show ((7 : Nat) : Rat) = 7 from rfl,
      show ((64 : Nat) : Rat) = 64 from rfl, Rat.div_def, Rat.div_def]; grind

private theorem hContr_59_partA (r : Fin 56) :
    sumFin (fun k : Fin 56 => (kroneckerR r k - sumFin (fun i : Fin 56 => R.ofRat (M_59 r i) * J0_59 i k)).abs) ≤
      R.ofRat (1 / 8) + R.ofRat (7 / 64) := by
  have htri : sumFin (fun k : Fin 56 => (kroneckerR r k - sumFin (fun i : Fin 56 => R.ofRat (M_59 r i) * J0_59 i k)).abs) ≤
      sumFin (fun k : Fin 56 => (kroneckerR r k - sumFin (fun i : Fin 56 => R.ofRat (M_59 r i) * Jt_59 i k)).abs) +
      sumFin (fun k : Fin 56 => (sumFin (fun i : Fin 56 => R.ofRat (M_59 r i) * (J0_59 i k - Jt_59 i k))).abs) := by
    rw [← sumFin_add]
    apply sumFin_le_sumFin; intro k
    have hsub : sumFin (fun i : Fin 56 => R.ofRat (M_59 r i) * (J0_59 i k - Jt_59 i k)) =
        sumFin (fun i : Fin 56 => R.ofRat (M_59 r i) * J0_59 i k) -
        sumFin (fun i : Fin 56 => R.ofRat (M_59 r i) * Jt_59 i k) := by
      rw [← sumFin_sub]; apply sumFin_congr; intro i; rw [R.mul_sub]
    rw [hsub, sub_split_add (kroneckerR r k) (sumFin fun i => R.ofRat (M_59 r i) * J0_59 i k)
                            (sumFin fun i => R.ofRat (M_59 r i) * Jt_59 i k)]
    exact R.le_trans (R.abs_add_le _ _) (by rw [R.abs_neg]; exact R.le_refl _)
  have hdiff : sumFin (fun k : Fin 56 => (sumFin (fun i : Fin 56 => R.ofRat (M_59 r i) * (J0_59 i k - Jt_59 i k))).abs) ≤
      R.ofRat (7 / 64) := by
    have h1 : sumFin (fun k : Fin 56 => (sumFin (fun i : Fin 56 => R.ofRat (M_59 r i) * (J0_59 i k - Jt_59 i k))).abs) ≤
        sumFin (fun _ : Fin 56 => sumFin (fun i : Fin 56 => (R.ofRat (M_59 r i)).abs) * twoPowNeg 16) := by
      apply sumFin_le_sumFin; intro k
      apply R.le_trans (sumFin_abs_le _)
      rw [← sumFin_mul_right]
      apply sumFin_le_sumFin; intro i
      rw [R.abs_mul]
      exact R.mul_le_mul_of_nonneg_left (J0_sub_Jt_abs_le i k) (R.abs_nonneg _)
    have h1' : sumFin (fun k : Fin 56 => (sumFin (fun i : Fin 56 => R.ofRat (M_59 r i) * (J0_59 i k - Jt_59 i k))).abs) ≤
        R.ofNat 56 * (sumFin (fun i : Fin 56 => (R.ofRat (M_59 r i)).abs) * twoPowNeg 16) := by
      rw [sumFin_const] at h1; exact h1
    have h2 : R.ofNat 56 * (sumFin (fun i : Fin 56 => (R.ofRat (M_59 r i)).abs) * twoPowNeg 16) ≤
        R.ofNat 56 * (R.ofNat 128 * twoPowNeg 16) :=
      R.mul_le_mul_of_nonneg_left
        (R.mul_le_mul_of_nonneg_right (M_59_row_norm_le r) (twoPowNeg_nonneg 16))
        (R.ofNat_nonneg 56)
    rw [h764_eq] at h2
    exact R.le_trans h1' h2
  exact R.le_trans htri (R.add_le_add (I_sub_M_Jt_norm_le r) hdiff)

theorem hContr_59 (r : Fin 56) :
    sumFin (fun k : Fin 56 => (kroneckerR r k - sumFin (fun i : Fin 56 => R.ofRat (M_59 r i) * J0_59 i k)).abs) +
    R.ofRat (2 * δ_59) * sumFin (fun i : Fin 56 => R.ofRat (M_59 r i).abs * R.ofRat (qBound_59 i)) ≤
      R.ofRat (1 / 2) := by
  have hPartA := hContr_59_partA r
  have hPartB : R.ofRat (2 * δ_59) * sumFin (fun i : Fin 56 => R.ofRat (M_59 r i).abs * R.ofRat (qBound_59 i)) ≤
      R.ofRat (1 / 8) := by
    have h2δ : R.ofRat (2 * δ_59) = twoPowNeg 13 := by
      unfold δ_59 twoPowNeg twoPowNegRat
      congr 1
      have h14 : ((2 ^ 14 : Nat) : Rat) = ((2 ^ 13 : Nat) : Rat) * 2 := by
        rw [Nat.pow_succ, Rat.natCast_mul]; rfl
      have hne13 : ((2 ^ 13 : Nat) : Rat) ≠ 0 := by have := rat_natCast_pos_of_pos (pow2_pos_nat 13); grind
      have hne14 : ((2 ^ 14 : Nat) : Rat) ≠ 0 := by have := rat_natCast_pos_of_pos (pow2_pos_nat 14); grind
      have hc14 := RatAux.mul_div_cancel (a := (1 : Rat)) hne14
      have hc13 := RatAux.mul_div_cancel (a := (1 : Rat)) hne13
      have hprod : (2 * (1 / ((2 ^ 14 : Nat) : Rat)) - 1 / ((2 ^ 13 : Nat) : Rat)) * ((2 ^ 14 : Nat) : Rat) = 0 := by
        grind
      rcases Rat.mul_eq_zero.mp hprod with h0 | h0
      · grind
      · exact absurd h0 hne14
    have hrew : R.ofRat (2 * δ_59) * sumFin (fun i : Fin 56 => R.ofRat (M_59 r i).abs * R.ofRat (qBound_59 i)) =
        twoPowNeg 29 * R.ofNat (absDotNat (M_rows.getD r.val []) qTopList 0) := by
      have hlen : (M_rows.getD r.val []).length = qTopList.length := by rw [M_row_len r, qTopList_len]
      have hdot := ofNat_absDotNat (M_rows.getD r.val []) qTopList 0 hlen
      rw [show R.ofNat 0 = 0 from rfl, R.zero_add] at hdot
      rw [hdot, ← sumFin_mul_left, ← sumFin_mul_left]
      symm
      apply sumFin_cast (M_row_len r)
      intro i
      let i' : Fin 56 := ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (M_row_len r)⟩
      rw [h2δ, R.ofRat_abs, M_59_abs_eq r i']
      unfold qBound_59
      rw [R.ofRat_mul, show (29 : Nat) = 13 + (8 + 8) from rfl, twoPowNeg_add, twoPowNeg_add]
      show (twoPowNeg 13 * (twoPowNeg 8 * twoPowNeg 8)) * (R.ofNat _ * R.ofNat _) =
        twoPowNeg 13 * ((R.ofNat _ * twoPowNeg 8) * (R.ofNat _ * twoPowNeg 8))
      rw [R.mul_assoc (twoPowNeg 13)]
      congr 1
      exact mul_pair_swap _ _ _ _
    rw [hrew]
    have hle : absDotNat (M_rows.getD r.val []) qTopList 0 ≤ 2 ^ 26 :=
      Nat.le_of_ble_eq_true (of_allRange Mq_bound_ok r)
    have h1 := R.mul_le_mul_of_nonneg_left (R.ofNat_le_iff.mpr hle) (twoPowNeg_nonneg 29)
    have h8 : twoPowNeg 29 * R.ofNat (2 ^ 26) = R.ofRat (1 / 8) := by
      rw [show (29 : Nat) = 3 + 26 from rfl, twoPowNeg_add, R.mul_assoc, twoPowNeg_mul_pow2, R.mul_one]
      exact twoPowNeg_eq_rat_div 3 (1 / 8) (by rw [show (2 ^ 3 : Nat) = 8 from rfl]; rfl)
    rw [h8] at h1; exact h1
  have hsum := R.add_le_add hPartA hPartB
  apply R.le_trans hsum
  rw [← R.ofRat_add, ← R.ofRat_add]
  apply R.ofRat_le_iff.mpr
  have h8 : (1 : Rat) / 8 * 64 = 8 := by
    have := RatAux.mul_div_cancel (a := (1 : Rat)) (b := 8) (by grind); grind
  have h7 : (7 : Rat) / 64 * 64 = 7 := RatAux.mul_div_cancel (by grind)
  have h2 : (1 : Rat) / 2 * 64 = 32 := by
    have := RatAux.mul_div_cancel (a := (1 : Rat)) (b := 2) (by grind); grind
  have hmul : ((1 : Rat) / 8 + 7 / 64 + 1 / 8) * 64 ≤ (1 / 2) * 64 := by grind
  have hdiv := RatAux.rat_div_le_div_of_le_left hmul (by grind : (0 : Rat) < 64)
  rw [RatAux.div_mul_cancel (by grind), RatAux.div_mul_cancel (by grind)] at hdiv
  exact hdiv

theorem hRight_59 : ∃ ρ : Rat, ρ < 1 ∧ ∀ i : Fin 56,
    sumFin (fun k : Fin 56 => (kroneckerR i k - sumFin (fun j : Fin 56 => J0_59 i j * R.ofRat (M_59 j k))).abs) ≤
      R.ofRat ρ := by
  have h516lt : (5 : Rat) / 16 < 1 := by
    have h1 : (5 : Rat) / 16 * 16 = 5 := RatAux.mul_div_cancel (by grind)
    by_cases h : (5 : Rat) / 16 < 1
    · exact h
    · have : (1 : Rat) * 16 ≤ (5 / 16) * 16 := Rat.mul_le_mul_of_nonneg_right (by grind) (by grind)
      grind
  refine ⟨5 / 16, h516lt, fun i => ?_⟩
  have htri : sumFin (fun k : Fin 56 => (kroneckerR i k - sumFin (fun j : Fin 56 => J0_59 i j * R.ofRat (M_59 j k))).abs) ≤
      sumFin (fun k : Fin 56 => (kroneckerR i k - sumFin (fun j : Fin 56 => Jt_59 i j * R.ofRat (M_59 j k))).abs) +
      sumFin (fun k : Fin 56 => (sumFin (fun j : Fin 56 => (J0_59 i j - Jt_59 i j) * R.ofRat (M_59 j k))).abs) := by
    rw [← sumFin_add]
    apply sumFin_le_sumFin; intro k
    have hsub : sumFin (fun j : Fin 56 => (J0_59 i j - Jt_59 i j) * R.ofRat (M_59 j k)) =
        sumFin (fun j : Fin 56 => J0_59 i j * R.ofRat (M_59 j k)) -
        sumFin (fun j : Fin 56 => Jt_59 i j * R.ofRat (M_59 j k)) := by
      rw [← sumFin_sub]; apply sumFin_congr; intro j; rw [R.sub_mul]
    rw [hsub, sub_split_add (kroneckerR i k) (sumFin fun j => J0_59 i j * R.ofRat (M_59 j k))
                            (sumFin fun j => Jt_59 i j * R.ofRat (M_59 j k))]
    exact R.le_trans (R.abs_add_le _ _) (by rw [R.abs_neg]; exact R.le_refl _)
  have hdiff : sumFin (fun k : Fin 56 => (sumFin (fun j : Fin 56 => (J0_59 i j - Jt_59 i j) * R.ofRat (M_59 j k))).abs) ≤
      R.ofRat (1 / 16) := by
    have h1 : sumFin (fun k : Fin 56 => (sumFin (fun j : Fin 56 => (J0_59 i j - Jt_59 i j) * R.ofRat (M_59 j k))).abs) ≤
        twoPowNeg 16 * sumFin (fun j : Fin 56 => sumFin (fun k : Fin 56 => (R.ofRat (M_59 j k)).abs)) := by
      rw [sumFin_swap, ← sumFin_mul_left]
      apply sumFin_le_sumFin; intro k
      apply R.le_trans (sumFin_abs_le _)
      rw [← sumFin_mul_left]
      apply sumFin_le_sumFin; intro j
      rw [R.abs_mul]
      exact R.mul_le_mul_of_nonneg_right (J0_sub_Jt_abs_le i j) (R.abs_nonneg _)
    have h2 := R.mul_le_mul_of_nonneg_left M_59_total_norm_le (twoPowNeg_nonneg 16)
    have h16 : twoPowNeg 16 * R.ofNat 4096 = R.ofRat (1 / 16) := by
      rw [show (4096 : Nat) = 2 ^ 12 from rfl, show (16 : Nat) = 4 + 12 from rfl,
          twoPowNeg_add, R.mul_assoc, twoPowNeg_mul_pow2, R.mul_one]
      exact twoPowNeg_eq_rat_div 4 (1 / 16) (by rw [show (2 ^ 4 : Nat) = 16 from rfl]; rfl)
    rw [h16] at h2
    exact R.le_trans h1 h2
  have hsum := R.le_trans htri (R.add_le_add (I_sub_Jt_M_norm_le i) hdiff)
  rw [← R.ofRat_add] at hsum
  apply R.le_trans hsum
  apply R.ofRat_le_iff.mpr
  have h4 : (1 : Rat) / 4 * 16 = 4 := by
    have := RatAux.mul_div_cancel (a := (1 : Rat)) (b := 4) (by grind); grind
  have h16 : (1 : Rat) / 16 * 16 = 1 := RatAux.mul_div_cancel (by grind)
  have h5 : (5 : Rat) / 16 * 16 = 5 := RatAux.mul_div_cancel (by grind)
  have hmul : ((1 : Rat) / 4 + 1 / 16) * 16 ≤ (5 / 16) * 16 := by grind
  have hdiv := RatAux.rat_div_le_div_of_le_left hmul (by grind : (0 : Rat) < 16)
  rw [RatAux.div_mul_cancel (by grind), RatAux.div_mul_cancel (by grind)] at hdiv
  exact hdiv

/-! ## Master Existence Theorem for Exact `((59, 2, 9))` Kramers Weights -/

/-- There exists an **exact** real vector `a : Fin 60 → R` with `a 59 = 1` such that
`(a, kramersPartner 59 a)` satisfies ALL `2 × 9² = 162` Knill–Laflamme equations
for `n = 59` qubits and `t = 8` deletions (distance `d = 9`). -/
theorem exists_exact_kramers_59 :
    ∃ a : Fin 60 → R,
      a ⟨59, by omega⟩ = 1 ∧
      (∀ j k : Fin 9, klDiag 59 8 (by omega) a (kramersPartner 59 a) j k = 0) ∧
      (∀ j k : Fin 9, klCross 59 8 (by omega) a (kramersPartner 59 a) j k = 0) := by
  obtain ⟨vStar, _, hFStar⟩ := exists_exact_root_of_krawczyk
    F59 J0_59 v0_59 M_59 qBound_59 δ_59 (twoPowNegRat_pos 14)
    hQuad_59 hEps_59 hContr_59 hRight_59
  let a : Fin 60 → R := a59 (embed59 vStar)
  have ha59 : a ⟨59, by omega⟩ = 1 := by
    simp only [a, a59, e59_59_eq, embed59_last, R.mul_one]
    have h0 := twoPowNeg_mul_pow2 0
    rw [show (2 ^ 0 : Nat) = 1 from rfl, show R.ofNat 1 = 1 from rfl, R.mul_one] at h0
    exact h0
  have hKL := kramers_reduction (n := 59) (t := 8) (by omega) rfl rfl a
    (fun j k hjk hsum => klDiag_eq_zero_of_F59_zero hFStar j k hjk hsum)
    (fun j k hsum => klCross_eq_zero_of_F59_zero hFStar j k hsum)
  exact ⟨a, ha59, hKL.1, hKL.2⟩

end PIDeletionCode.Cert59
