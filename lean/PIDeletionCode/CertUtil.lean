import PIDeletionCode.BanachQuadratic
import PIDeletionCode.Kramers

/-!
# Fast Pure-Kernel Signed-Nat Arithmetic & Algebraic Bridges

Provides a pure `Nat`-based signed accumulator representation (`SVal := Bool × Nat`,
`Acc := Nat × Nat`) so all certificate arithmetic executes in Lean 4's kernel using
GMP `Nat` operations (zero `native_decide`, zero `Int`/`Rat` reduction overhead),
together with exact bridge theorems to `R` and `Rat`, plus a fast linear-time
Pascal's triangle table `pascalRow` proven equal to `choose`.
-/

namespace PIDeletionCode

/-! ## Fast Pascal's Triangle Proven Equal to `choose` -/

def nextPascalRowAux : Nat → List Nat → List Nat
  | prev, [] => [prev]
  | prev, x :: xs => (prev + x) :: nextPascalRowAux x xs

def pascalRow : Nat → List Nat
  | 0 => [1]
  | n + 1 => nextPascalRowAux 0 (pascalRow n)

theorem nextPascalRowAux_getD : ∀ (l : List Nat) (prev k : Nat),
    (nextPascalRowAux prev l).getD k 0 =
    match k with
    | 0 => prev + l.getD 0 0
    | k' + 1 =>
      match l with
      | [] => 0
      | x :: xs => (nextPascalRowAux x xs).getD k' 0 := by
  intro l
  induction l with
  | nil =>
    intro prev k
    cases k with
    | zero => simp [nextPascalRowAux]
    | succ k' => simp [nextPascalRowAux]
  | cons x xs ih =>
    intro prev k
    cases k with
    | zero => simp [nextPascalRowAux]
    | succ k' => simp [nextPascalRowAux]

theorem nextPascalRowAux_getD_eq (l : List Nat) (prev k : Nat) :
    (nextPascalRowAux prev l).getD k 0 =
    (match k with | 0 => prev | k' + 1 => l.getD k' 0) + l.getD k 0 := by
  induction l generalizing prev k with
  | nil =>
    cases k with
    | zero => simp [nextPascalRowAux]
    | succ k' => simp [nextPascalRowAux]
  | cons x xs ih =>
    cases k with
    | zero => simp [nextPascalRowAux]
    | succ k' =>
      simp only [nextPascalRowAux, List.getD_cons_succ]
      rw [ih x k']
      cases k' with
      | zero => simp
      | succ k'' => simp

theorem pascalRow_getD (n k : Nat) : (pascalRow n).getD k 0 = choose n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k' => simp [pascalRow, choose]
  | succ m ih =>
    simp only [pascalRow]
    rw [nextPascalRowAux_getD_eq]
    cases k with
    | zero =>
      simp only [Nat.zero_add, ih 0, choose]
    | succ k' =>
      simp only [ih k', ih (k' + 1), choose]

/-! ## Signed Natural Numbers (`SVal`) and Dual-Nat Accumulators (`Acc`) -/

/-- Signed natural number: `(false, m)` represents `+m`, `(true, m)` represents `-m`. -/
abbrev SVal := Bool × Nat

/-- Dual-Nat accumulator `(pos, neg)` representing `pos - neg`. -/
abbrev Acc := Nat × Nat

def svalToR (x : SVal) : R :=
  if x.1 then -(R.ofNat x.2) else R.ofNat x.2

def svalToRat (x : SVal) : Rat :=
  if x.1 then -(x.2 : Rat) else (x.2 : Rat)

def accToR (a : Acc) : R :=
  R.ofNat a.1 - R.ofNat a.2

def accAdd (a : Acc) (x : SVal) : Acc :=
  if x.1 then (a.1, a.2 + x.2) else (a.1 + x.2, a.2)

def svalNeg (x : SVal) : SVal :=
  (!x.1, x.2)

def svalMul (x y : SVal) : SVal :=
  (xor x.1 y.1, x.2 * y.2)

def svalMulNat (c : Nat) (x : SVal) : SVal :=
  (x.1, c * x.2)

def accAbs (a : Acc) : Nat :=
  if a.2 ≤ a.1 then a.1 - a.2 else a.2 - a.1

theorem rat_natCast_le_iff {a b : Nat} : (a : Rat) ≤ (b : Rat) ↔ a ≤ b := by
  constructor
  · intro h
    by_cases hab : a ≤ b
    · exact hab
    · have hgt : b < a := by omega
      have h1 : (b : Rat) < (a : Rat) := by
        have hba : a = b + (a - b) := by omega
        have hpos : (0 : Rat) < ((a - b : Nat) : Rat) := by
          have hsub : a - b = (a - b - 1) + 1 := by omega
          rw [hsub, Rat.natCast_add]
          have hnn : (0 : Rat) ≤ ((a - b - 1 : Nat) : Rat) := by
            induction (a - b - 1) with
            | zero => exact Rat.le_refl
            | succ k ih => rw [Rat.natCast_add]; grind
          grind
        rw [hba, Rat.natCast_add]; grind
      grind
  · intro h
    have hba : b = a + (b - a) := by omega
    have hnn : ∀ k : Nat, (0 : Rat) ≤ (k : Rat) := fun k => by
      induction k with
      | zero => exact Rat.le_refl
      | succ j ih => rw [Rat.natCast_add]; grind
    rw [hba, Rat.natCast_add]
    have := hnn (b - a); grind

theorem rat_natCast_pos_of_pos {a : Nat} (ha : 0 < a) : (0 : Rat) < (a : Rat) := by
  have h1 : (1 : Nat) ≤ a := ha
  have h2 := rat_natCast_le_iff.mpr h1
  have h1r : ((1 : Nat) : Rat) = 1 := rfl
  rw [h1r] at h2; grind

theorem rat_abs_of_nonneg {a : Rat} (h : 0 ≤ a) : a.abs = a :=
  Rat.le_antisymm ((RatAux.abs_le_iff a a).mpr ⟨by grind, Rat.le_refl⟩) (RatAux.le_abs_self a)

theorem R.abs_of_nonneg {a : R} (h : (0 : R) ≤ a) : a.abs = a := by
  apply R.le_antisymm _ (R.le_abs_self a)
  apply R.abs_le_iff.mpr
  refine ⟨?_, R.le_refl a⟩
  have hneg : -a ≤ (0 : R) := by
    have := R.add_le_add_right h (-a)
    rw [R.zero_add, R.add_neg_cancel] at this; exact this
  exact R.le_trans hneg h

theorem R.ofNat_sub {a b : Nat} (h : b ≤ a) :
    R.ofNat (a - b) = R.ofNat a - R.ofNat b := by
  have heq : a = (a - b) + b := by omega
  have h1 : R.ofNat a = R.ofNat (a - b) + R.ofNat b := by
    conv => lhs; rw [heq]
    exact R.ofNat_add (a - b) b
  rw [h1, R.sub_eq_add_neg, R.add_assoc, R.add_neg_cancel, R.add_zero]

theorem R.ofNat_nonneg (a : Nat) : (0 : R) ≤ R.ofNat a := by
  rw [R.zero_def, R.ofNat]
  have h0 : ((0 : Nat) : Rat) = 0 := rfl
  rw [← h0]
  exact R.ofRat_le_iff.mpr (rat_natCast_le_iff.mpr (Nat.zero_le a))

theorem R.ofNat_le_iff {a b : Nat} : R.ofNat a ≤ R.ofNat b ↔ a ≤ b := by
  simp only [R.ofNat, R.ofRat_le_iff, rat_natCast_le_iff]

theorem R.ofNat_abs (a : Nat) : (R.ofNat a).abs = R.ofNat a :=
  R.abs_of_nonneg (R.ofNat_nonneg a)

theorem svalToR_ofRat (x : SVal) : R.ofRat (svalToRat x) = svalToR x := by
  unfold svalToRat svalToR
  cases x.1 with
  | false => rfl
  | true => simp [R.ofRat_neg, R.ofNat]

theorem svalToRat_abs (x : SVal) : (svalToRat x).abs = (x.2 : Rat) := by
  unfold svalToRat
  have hnn : (0 : Rat) ≤ (x.2 : Rat) := by
    have h0 : ((0 : Nat) : Rat) = 0 := rfl
    rw [← h0]; exact rat_natCast_le_iff.mpr (Nat.zero_le x.2)
  cases x.1 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact rat_abs_of_nonneg hnn
  | true =>
    simp only [↓reduceIte]
    rw [RatAux.abs_neg]
    exact rat_abs_of_nonneg hnn

theorem svalToR_abs (x : SVal) : (svalToR x).abs = R.ofNat x.2 := by
  unfold svalToR
  cases x.1 with
  | false => exact R.ofNat_abs x.2
  | true => simp [R.abs_neg, R.ofNat_abs]

theorem svalToR_neg (x : SVal) : svalToR (svalNeg x) = -(svalToR x) := by
  unfold svalToR svalNeg
  cases x.1 with
  | false => simp
  | true => simp [R.neg_neg]

theorem svalToR_mul (x y : SVal) : svalToR (svalMul x y) = svalToR x * svalToR y := by
  unfold svalToR svalMul
  cases x.1 <;> cases y.1 <;>
    simp [R.ofNat_mul, R.neg_mul, R.mul_neg, R.neg_neg]

theorem svalToR_mulNat (c : Nat) (x : SVal) :
    svalToR (svalMulNat c x) = R.ofNat c * svalToR x := by
  unfold svalToR svalMulNat
  cases x.1 with
  | false => simp [R.ofNat_mul]
  | true => simp [R.ofNat_mul, R.mul_neg]

theorem accToR_zero : accToR (0, 0) = 0 := by
  unfold accToR; exact R.sub_self _

theorem accToR_add (a : Acc) (x : SVal) : accToR (accAdd a x) = accToR a + svalToR x := by
  unfold accAdd accToR svalToR
  cases x.1 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, R.ofNat_add, R.sub_eq_add_neg]
    rw [R.add_assoc (R.ofNat a.1), R.add_comm (R.ofNat x.2) (-R.ofNat a.2), ← R.add_assoc]
  | true =>
    simp only [↓reduceIte, R.ofNat_add, R.sub_eq_add_neg, R.neg_add, R.add_assoc]

theorem accToR_abs (a : Acc) : (accToR a).abs = R.ofNat (accAbs a) := by
  unfold accToR accAbs
  by_cases h : a.2 ≤ a.1
  · simp only [h, ↓reduceIte]
    rw [← R.ofNat_sub h, R.ofNat_abs]
  · simp only [h, ↓reduceIte]
    have hle : a.1 ≤ a.2 := by omega
    rw [← R.abs_neg, R.neg_sub, ← R.ofNat_sub hle, R.ofNat_abs]

/-! ## Dyadic Negative Powers of Two `twoPowNeg k = 2^{-k}` -/

def twoPowNegRat (k : Nat) : Rat :=
  1 / ((2 ^ k : Nat) : Rat)

def twoPowNeg (k : Nat) : R :=
  R.ofRat (twoPowNegRat k)

theorem pow2_pos_nat (k : Nat) : 0 < 2 ^ k := by
  induction k with
  | zero => decide
  | succ j ih => simp only [Nat.pow_succ]; omega

theorem twoPowNegRat_pos (k : Nat) : (0 : Rat) < twoPowNegRat k := by
  unfold twoPowNegRat
  exact RatAux.div_pos (by grind) (rat_natCast_pos_of_pos (pow2_pos_nat k))

theorem twoPowNeg_nonneg (k : Nat) : (0 : R) ≤ twoPowNeg k :=
  R.ofRat_le_iff.mpr (Rat.le_of_lt (twoPowNegRat_pos k))

theorem twoPowNeg_pos (k : Nat) : (0 : R) < twoPowNeg k :=
  R.ofRat_lt_iff.mpr (twoPowNegRat_pos k)

theorem twoPowNeg_abs (k : Nat) : (twoPowNeg k).abs = twoPowNeg k :=
  R.abs_of_nonneg (twoPowNeg_nonneg k)

theorem twoPowNegRat_mul_pow2 (k : Nat) :
    twoPowNegRat k * ((2 ^ k : Nat) : Rat) = 1 := by
  unfold twoPowNegRat
  have hpos := rat_natCast_pos_of_pos (pow2_pos_nat k)
  exact RatAux.mul_div_cancel (by grind)

theorem twoPowNeg_mul_pow2 (k : Nat) :
    twoPowNeg k * R.ofNat (2 ^ k) = 1 := by
  unfold twoPowNeg R.ofNat
  rw [← R.ofRat_mul, twoPowNegRat_mul_pow2, R.ofRat_one]

theorem twoPowNegRat_add (a b : Nat) :
    twoPowNegRat (a + b) = twoPowNegRat a * twoPowNegRat b := by
  have ha : ((2 ^ a : Nat) : Rat) ≠ 0 := by have := rat_natCast_pos_of_pos (pow2_pos_nat a); grind
  have hb : ((2 ^ b : Nat) : Rat) ≠ 0 := by have := rat_natCast_pos_of_pos (pow2_pos_nat b); grind
  have hab : ((2 ^ (a + b) : Nat) : Rat) = ((2 ^ a : Nat) : Rat) * ((2 ^ b : Nat) : Rat) := by
    rw [Nat.pow_add, Rat.natCast_mul]
  have hprod : (twoPowNegRat a * twoPowNegRat b) * ((2 ^ (a + b) : Nat) : Rat) = 1 := by
    rw [hab]
    have h1 := twoPowNegRat_mul_pow2 a
    have h2 := twoPowNegRat_mul_pow2 b
    grind
  have h1 := twoPowNegRat_mul_pow2 (a + b)
  have habne : ((2 ^ (a + b) : Nat) : Rat) ≠ 0 := by
    have := rat_natCast_pos_of_pos (pow2_pos_nat (a + b)); grind
  have heq : (twoPowNegRat (a + b) - twoPowNegRat a * twoPowNegRat b) * ((2 ^ (a + b) : Nat) : Rat) = 0 := by
    grind
  have := Rat.mul_eq_zero.mp heq
  rcases this with h0 | h0
  · grind
  · exact absurd h0 habne

theorem twoPowNeg_add (a b : Nat) :
    twoPowNeg (a + b) = twoPowNeg a * twoPowNeg b := by
  unfold twoPowNeg; rw [twoPowNegRat_add, R.ofRat_mul]

theorem twoPowNeg_shift {a b : Nat} (h : a ≤ b) :
    twoPowNeg a = twoPowNeg b * R.ofNat (2 ^ (b - a)) := by
  have hba : a + (b - a) = b := by omega
  calc twoPowNeg a = twoPowNeg a * 1 := (R.mul_one _).symm
    _ = twoPowNeg a * (twoPowNeg (b - a) * R.ofNat (2 ^ (b - a))) := by rw [twoPowNeg_mul_pow2]
    _ = (twoPowNeg a * twoPowNeg (b - a)) * R.ofNat (2 ^ (b - a)) := (R.mul_assoc _ _ _).symm
    _ = twoPowNeg (a + (b - a)) * R.ofNat (2 ^ (b - a)) := by rw [← twoPowNeg_add]
    _ = twoPowNeg b * R.ofNat (2 ^ (b - a)) := by rw [hba]

/-! ## Fast List Dot Product and Range Quantification -/

def allRange : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | k + 1, p => allRange k p && p k

theorem of_allRange {n : Nat} {p : Nat → Bool} (h : allRange n p = true) :
    ∀ i : Fin n, p i.val = true := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ k ih =>
    simp only [allRange, Bool.and_eq_true] at h
    intro i
    by_cases hi : i.val < k
    · exact ih h.1 ⟨i.val, hi⟩
    · have heq : i.val = k := by have := i.isLt; omega
      rw [heq]; exact h.2

/-- Accumulate `∑_{i < k} f i` using pure `Nat` pairs (no `Fin.castSucc` overhead). -/
def sumNatAcc : Nat → (Nat → SVal) → Acc
  | 0, _ => (0, 0)
  | k + 1, f => accAdd (sumNatAcc k f) (f k)

theorem accToR_sumNatAcc {n : Nat} (f : Nat → SVal) :
    accToR (sumNatAcc n f) = sumFin (fun i : Fin n => svalToR (f i.val)) := by
  induction n with
  | zero => exact accToR_zero
  | succ k ih =>
    simp only [sumNatAcc]
    rw [accToR_add, ih]
    rfl

def sumNatFun : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | k + 1, f => sumNatFun k f + f k

theorem ofNat_sumNatFun {n : Nat} (f : Nat → Nat) :
    R.ofNat (sumNatFun n f) = sumFin (fun i : Fin n => R.ofNat (f i.val)) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumNatFun, R.ofNat_add, ih]
    rfl

/-- Fast lockstep list dot product into a dual-Nat accumulator `Acc`. -/
def dotListAux : List SVal → List SVal → Acc → Acc
  | x :: xs, y :: ys, acc => dotListAux xs ys (accAdd acc (svalMul x y))
  | _, _, acc => acc

theorem accToR_dotListAux : ∀ (xs ys : List SVal) (acc : Acc),
    xs.length = ys.length →
    accToR (dotListAux xs ys acc) =
    accToR acc + sumFin (fun i : Fin xs.length =>
      svalToR (xs.getD i.val (false, 0)) * svalToR (ys.getD i.val (false, 0))) := by
  intro xs
  induction xs with
  | nil =>
    intro ys acc hlen
    cases ys with
    | nil => simp [dotListAux, sumFin, R.add_zero]
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    intro ys acc hlen
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons] at hlen
      have hlen' : xs.length = ys.length := by omega
      simp only [dotListAux]
      rw [ih ys (accAdd acc (svalMul x y)) hlen', accToR_add, svalToR_mul]
      -- Peel off index 0 from `sumFin` on `xs.length + 1`!
      have hpeel : ∀ (k : Nat) (g : Fin (k + 1) → R),
          sumFin g = g ⟨0, Nat.zero_lt_succ k⟩ + sumFin (fun i : Fin k => g ⟨i.val + 1, by omega⟩) := by
        intro k
        induction k with
        | zero => intro g; change 0 + g ⟨0, _⟩ = g ⟨0, _⟩ + 0; rw [R.zero_add, R.add_zero]
        | succ m ihm =>
          intro g
          change sumFin (fun i : Fin (m + 1) => g i.castSucc) + g (Fin.last (m + 1)) =
            g ⟨0, _⟩ + (sumFin (fun i : Fin m => g ⟨i.val + 1, by omega⟩) + g (Fin.last (m + 1)))
          rw [ihm (fun i => g i.castSucc), R.add_assoc]
          rfl
      rw [hpeel xs.length]
      simp only [List.getD_cons_zero, List.getD_cons_succ, R.add_assoc]

theorem accToR_dotList {n : Nat} (xs ys : List SVal) (acc : Acc)
    (hx : xs.length = n) (hy : ys.length = n) :
    accToR (dotListAux xs ys acc) =
    accToR acc + sumFin (fun i : Fin n =>
      svalToR (xs.getD i.val (false, 0)) * svalToR (ys.getD i.val (false, 0))) := by
  subst hx
  exact accToR_dotListAux xs ys acc hy.symm

/-- Compute `∑_{k=0}^{n-1} |δ_{rowIdx, k} * diagScale - dot(row, cols[k])|` in pure `Nat`! -/
def rowErrNormAux (rowIdx diagScale : Nat) (row : List SVal) :
    Nat → List (List SVal) → Nat → Nat
  | _, [], acc => acc
  | k, col :: rest, acc =>
    let init : Acc := if k == rowIdx then (diagScale, 0) else (0, 0)
    -- We want `diag - dot`, so negate the dot product by swapping `(pos, neg)` or negating row!
    -- Even faster: `accAbs (dotListAux row col (if k == rowIdx then (0, diagScale) else (0, 0)))`
    -- because `|dot - diag| = |diag - dot|`!
    let init' : Acc := if k == rowIdx then (0, diagScale) else (0, 0)
    let diff := accAbs (dotListAux row col init')
    let _ := init
    rowErrNormAux rowIdx diagScale row (k + 1) rest (acc + diff)

theorem ofNat_rowErrNormAux (rowIdx diagScale n : Nat) (row : List SVal)
    (hrow : row.length = n) :
    ∀ (k : Nat) (cols : List (List SVal)) (acc : Nat),
      (∀ j : Fin cols.length, (cols.getD j.val []).length = n) →
      R.ofNat (rowErrNormAux rowIdx diagScale row k cols acc) =
      R.ofNat acc + sumFin (fun j : Fin cols.length =>
        ((if k + j.val = rowIdx then R.ofNat diagScale else 0) -
          sumFin (fun i : Fin n =>
            svalToR (row.getD i.val (false, 0)) *
            svalToR ((cols.getD j.val []).getD i.val (false, 0)))).abs) := by
  intro k cols
  induction cols generalizing k with
  | nil =>
    intro acc _
    simp [rowErrNormAux, sumFin, R.add_zero]
  | cons col rest ih =>
    intro acc hcols
    simp only [rowErrNormAux]
    have hcol : col.length = n := hcols ⟨0, by simp⟩
    have hrest : ∀ j : Fin rest.length, (rest.getD j.val []).length = n := fun j =>
      hcols ⟨j.val + 1, by simp⟩
    rw [ih (k + 1) (acc + accAbs (dotListAux row col (if (k == rowIdx) = true then (0, diagScale) else (0, 0)))) hrest]
    rw [R.ofNat_add, ← accToR_abs, accToR_dotList row col _ hrow hcol]
    -- Peel index 0 from RHS `sumFin`
    have hpeel : ∀ (m : Nat) (g : Fin (m + 1) → R),
        sumFin g = g ⟨0, Nat.zero_lt_succ m⟩ + sumFin (fun j : Fin m => g ⟨j.val + 1, by omega⟩) := by
      intro m
      induction m with
      | zero => intro g; change 0 + g ⟨0, _⟩ = g ⟨0, _⟩ + 0; rw [R.zero_add, R.add_zero]
      | succ r ihr =>
        intro g
        change sumFin (fun j : Fin (r + 1) => g j.castSucc) + g (Fin.last (r + 1)) =
          g ⟨0, _⟩ + (sumFin (fun j : Fin r => g ⟨j.val + 1, by omega⟩) + g (Fin.last (r + 1)))
        rw [ihr (fun j => g j.castSucc), R.add_assoc]
        rfl
    rw [hpeel rest.length]
    simp only [List.getD_cons_zero, List.getD_cons_succ, R.add_assoc]
    congr 1
    congr 1
    · -- Match head term: `|(0 - diag) + dot| = |diag - dot|`
      have hterm : accToR (if (k == rowIdx) = true then (0, diagScale) else (0, 0)) +
          sumFin (fun i : Fin n => svalToR (row.getD i.val (false, 0)) * svalToR (col.getD i.val (false, 0))) =
          -((if k + 0 = rowIdx then R.ofNat diagScale else 0) -
            sumFin (fun i : Fin n => svalToR (row.getD i.val (false, 0)) * svalToR (col.getD i.val (false, 0)))) := by
        rw [R.neg_sub]
        by_cases hkr : k = rowIdx
        · subst hkr
          simp only [beq_self_eq_true, ↓reduceIte, Nat.add_zero, accToR, R.ofNat]
          rw [show R.ofRat ((0 : Nat) : Rat) = 0 from rfl, R.sub_eq_add_neg, R.zero_add, R.add_comm]
          rfl
        · have hb : (k == rowIdx) = false := beq_false_of_ne hkr
          have hne : ¬ (k + 0 = rowIdx) := by omega
          simp only [hb, Bool.false_eq_true, ↓reduceIte, hne, accToR_zero, R.zero_add,
                     R.sub_eq_add_neg, R.neg_zero, R.add_zero]
      rw [hterm, R.abs_neg]
    · apply sumFin_congr; intro j
      have hidx : k + 1 + j.val = k + (j.val + 1) := by omega
      rw [hidx]

/-- Helper for closed-form sparse Jacobian summation over `w : Fin m`. -/
theorem sumFin_ite_add {m : Nat} (j c : Nat) (f : Fin m → R) :
    sumFin (fun w : Fin m => (if w.val + j = c then (1 : R) else 0) * f w) =
    if h : j ≤ c ∧ c - j < m then f ⟨c - j, h.2⟩ else 0 := by
  split
  · rename_i h
    have hrew : (fun w : Fin m => (if w.val + j = c then (1 : R) else 0) * f w) =
        (fun w : Fin m => kroneckerR ⟨c - j, h.2⟩ w * f w) := by
      funext w
      unfold kroneckerR
      by_cases hw : w.val + j = c
      · have heq : (⟨c - j, h.2⟩ : Fin m) = w := Fin.ext (by simp; omega)
        simp only [hw, heq, ↓reduceIte]
      · have hne : (⟨c - j, h.2⟩ : Fin m) ≠ w := fun eq => by
          have := congrArg Fin.val eq; simp at this; omega
        simp only [hw, hne, ↓reduceIte]
    rw [hrew, sumFin_kronecker_mul]
  · rename_i h
    have hz : sumFin (fun w : Fin m => (if w.val + j = c then (1 : R) else 0) * f w) =
        sumFin (fun _ : Fin m => (0 : R)) := by
      apply sumFin_congr; intro w
      have hne : w.val + j ≠ c := by omega
      simp only [hne, ↓reduceIte, R.zero_mul]
    rw [hz, sumFin_zero]

/-- Helper for closed-form sparse Jacobian summation over `w : Fin m` with reversed index `n - w - j = c`. -/
theorem sumFin_ite_sub {m n : Nat} (j c : Nat) (hmn : m + j ≤ n + 1) (f : Fin m → R) :
    sumFin (fun w : Fin m => (if n - (w.val + j) = c then (1 : R) else 0) * f w) =
    if h : c + j ≤ n ∧ n - (c + j) < m then f ⟨n - (c + j), h.2⟩ else 0 := by
  split
  · rename_i h
    have hrew : (fun w : Fin m => (if n - (w.val + j) = c then (1 : R) else 0) * f w) =
        (fun w : Fin m => kroneckerR ⟨n - (c + j), h.2⟩ w * f w) := by
      funext w
      unfold kroneckerR
      by_cases hw : n - (w.val + j) = c
      · have hw_le : w.val + j ≤ n := by have := w.isLt; omega
        have heq : (⟨n - (c + j), h.2⟩ : Fin m) = w := Fin.ext (by simp; omega)
        simp only [hw, heq, ↓reduceIte]
      · have hw_le : w.val + j ≤ n := by have := w.isLt; omega
        have hne : (⟨n - (c + j), h.2⟩ : Fin m) ≠ w := fun eq => by
          have := congrArg Fin.val eq; simp at this; omega
        simp only [hw, hne, ↓reduceIte]
    rw [hrew, sumFin_kronecker_mul]
  · rename_i h
    have hz : sumFin (fun w : Fin m => (if n - (w.val + j) = c then (1 : R) else 0) * f w) =
        sumFin (fun _ : Fin m => (0 : R)) := by
      apply sumFin_congr; intro w
      have hw_le : w.val + j ≤ n := by have := w.isLt; omega
      have hne : n - (w.val + j) ≠ c := by omega
      simp only [hne, ↓reduceIte, R.zero_mul]
    rw [hz, sumFin_zero]

end PIDeletionCode
