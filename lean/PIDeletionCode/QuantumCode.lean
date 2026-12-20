import PIDeletionCode.Real

/-!
# Complex Numbers, Finite Sums, Binomial Coefficients, and Qubit PI Quantum Codes

Formalizes the full `2^n`-dimensional Hilbert space `(ℂ²)^⊗n` over Cauchy reals `R`,
permutation-invariant states, arbitrary-position `s`-qubit deletion Kraus operators,
arbitrary `t`-qubit linear operators (including all weight-`≤ t` Pauli errors),
and proves the exact reduction from full Hilbert-space Knill–Laflamme conditions
to the `(t+1)²` binomial polynomial equations.
-/

namespace PIDeletionCode

/-! ## Complex Numbers over `R` -/

structure C where
  re : R
  im : R

namespace C

def ofReal (x : R) : C := ⟨x, 0⟩
def zero : C := ⟨0, 0⟩
def one : C := ⟨1, 0⟩

instance : Zero C := ⟨zero⟩
instance : One C := ⟨one⟩

def add (z w : C) : C := ⟨z.re + w.re, z.im + w.im⟩
def neg (z : C) : C := ⟨-z.re, -z.im⟩
def sub (z w : C) : C := ⟨z.re - w.re, z.im - w.im⟩
def mul (z w : C) : C := ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
def conj (z : C) : C := ⟨z.re, -z.im⟩

instance : Add C := ⟨add⟩
instance : Neg C := ⟨neg⟩
instance : Sub C := ⟨sub⟩
instance : Mul C := ⟨mul⟩

@[ext]
theorem ext {z w : C} (hre : z.re = w.re) (him : z.im = w.im) : z = w := by
  cases z; cases w; simp only [mk.injEq]; exact ⟨hre, him⟩

theorem add_comm (z w : C) : z + w = w + z :=
  ext (R.add_comm _ _) (R.add_comm _ _)

theorem add_assoc (a b c : C) : a + b + c = a + (b + c) :=
  ext (R.add_assoc _ _ _) (R.add_assoc _ _ _)

theorem zero_add (z : C) : 0 + z = z :=
  ext (R.zero_add _) (R.zero_add _)

theorem add_zero (z : C) : z + 0 = z :=
  ext (R.add_zero _) (R.add_zero _)

theorem mul_comm (z w : C) : z * w = w * z := by
  apply ext
  · show z.re * w.re - z.im * w.im = w.re * z.re - w.im * z.im
    rw [R.mul_comm z.re w.re, R.mul_comm z.im w.im]
  · show z.re * w.im + z.im * w.re = w.re * z.im + w.im * z.re
    rw [R.mul_comm z.re w.im, R.mul_comm z.im w.re, R.add_comm]

theorem mul_zero (z : C) : z * 0 = 0 := by
  apply ext
  · show z.re * 0 - z.im * 0 = 0
    rw [R.mul_zero, R.mul_zero, R.sub_self]
  · show z.re * 0 + z.im * 0 = 0
    rw [R.mul_zero, R.mul_zero, R.add_zero]

theorem zero_mul (z : C) : 0 * z = 0 := by rw [mul_comm, mul_zero]

theorem one_mul (z : C) : 1 * z = z := by
  apply ext
  · show 1 * z.re - 0 * z.im = z.re
    rw [R.one_mul, R.zero_mul, R.sub_eq_add_neg, R.neg_zero, R.add_zero]
  · show 1 * z.im + 0 * z.re = z.im
    rw [R.one_mul, R.zero_mul, R.add_zero]

theorem mul_one (z : C) : z * 1 = z := by rw [mul_comm, one_mul]

theorem mul_add (a b c : C) : a * (b + c) = a * b + a * c := by
  apply ext
  · show a.re * (b.re + c.re) - a.im * (b.im + c.im) =
        (a.re * b.re - a.im * b.im) + (a.re * c.re - a.im * c.im)
    rw [R.mul_add, R.mul_add, R.sub_eq_add_neg, R.neg_add, R.sub_eq_add_neg, R.sub_eq_add_neg]
    rw [R.add_assoc, ← R.add_assoc (a.re * c.re), R.add_comm (a.re * c.re) (-(a.im * b.im)),
        R.add_assoc, ← R.add_assoc]
  · show a.re * (b.im + c.im) + a.im * (b.re + c.re) =
        (a.re * b.im + a.im * b.re) + (a.re * c.im + a.im * c.re)
    rw [R.mul_add, R.mul_add]
    rw [R.add_assoc, ← R.add_assoc (a.re * c.im), R.add_comm (a.re * c.im) (a.im * b.re),
        R.add_assoc, ← R.add_assoc]

theorem add_mul (a b c : C) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, mul_add, mul_comm c a, mul_comm c b]

theorem mul_assoc (a b c : C) : a * b * c = a * (b * c) := by
  apply ext
  · show (a.re * b.re - a.im * b.im) * c.re - (a.re * b.im + a.im * b.re) * c.im =
        a.re * (b.re * c.re - b.im * c.im) - a.im * (b.re * c.im + b.im * c.re)
    rw [R.sub_mul, R.add_mul, R.mul_sub, R.mul_add]
    simp only [R.mul_assoc, R.sub_eq_add_neg, R.neg_add]
    rw [R.add_assoc (a.re * (b.re * c.re)), R.add_assoc (a.re * (b.re * c.re))]
    congr 1
    rw [← R.add_assoc (-(a.im * (b.im * c.re))), R.add_comm (-(a.im * (b.im * c.re))) (-(a.re * (b.im * c.im))),
        R.add_assoc]
    congr 1
    rw [R.add_comm]
  · show (a.re * b.re - a.im * b.im) * c.im + (a.re * b.im + a.im * b.re) * c.re =
        a.re * (b.re * c.im + b.im * c.re) + a.im * (b.re * c.re - b.im * c.im)
    rw [R.sub_mul, R.add_mul, R.mul_add, R.mul_sub]
    simp only [R.mul_assoc, R.sub_eq_add_neg]
    rw [R.add_assoc (a.re * (b.re * c.im)), R.add_assoc (a.re * (b.re * c.im))]
    congr 1
    rw [← R.add_assoc (-(a.im * (b.im * c.im))), R.add_comm (-(a.im * (b.im * c.im))) (a.re * (b.im * c.re)),
        R.add_assoc]
    congr 1
    rw [R.add_comm]

theorem ofReal_zero : ofReal 0 = 0 := rfl
theorem ofReal_one : ofReal 1 = 1 := rfl

theorem ofReal_add (x y : R) : ofReal (x + y) = ofReal x + ofReal y := by
  apply ext
  · rfl
  · show (0 : R) = 0 + 0; rw [R.add_zero]

theorem ofReal_mul (x y : R) : ofReal (x * y) = ofReal x * ofReal y := by
  apply ext
  · show x * y = x * y - 0 * 0
    rw [R.mul_zero, R.sub_eq_add_neg, R.neg_zero, R.add_zero]
  · show (0 : R) = x * 0 + 0 * y
    rw [R.mul_zero, R.zero_mul, R.add_zero]

theorem ofReal_conj (x : R) : (ofReal x).conj = ofReal x := by
  apply ext
  · rfl
  · exact R.neg_zero

theorem conj_add (z w : C) : (z + w).conj = z.conj + w.conj :=
  ext rfl (R.neg_add _ _)

theorem conj_mul (z w : C) : (z * w).conj = z.conj * w.conj := by
  apply ext
  · show z.re * w.re - z.im * w.im = z.re * w.re - (-z.im) * (-w.im)
    rw [R.neg_mul, R.mul_neg, R.neg_neg]
  · show -(z.re * w.im + z.im * w.re) = z.re * (-w.im) + (-z.im) * w.re
    rw [R.neg_add, R.mul_neg, R.neg_mul]

end C

/-! ## Finite Sums over `Fin N` -/

def sumFin : {N : Nat} → (Fin N → R) → R
  | 0, _ => 0
  | _ + 1, f => sumFin (fun i => f i.castSucc) + f (Fin.last _)

def sumFinC : {N : Nat} → (Fin N → C) → C
  | 0, _ => 0
  | _ + 1, f => sumFinC (fun i => f i.castSucc) + f (Fin.last _)

theorem sumFin_congr {N : Nat} {f g : Fin N → R} (h : ∀ i, f i = g i) :
    sumFin f = sumFin g := by
  induction N with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin]
    rw [ih (fun i => h i.castSucc), h (Fin.last k)]

theorem sumFinC_congr {N : Nat} {f g : Fin N → C} (h : ∀ i, f i = g i) :
    sumFinC f = sumFinC g := by
  induction N with
  | zero => rfl
  | succ k ih =>
    simp only [sumFinC]
    rw [ih (fun i => h i.castSucc), h (Fin.last k)]

theorem sumFin_zero (N : Nat) : sumFin (fun _ : Fin N => (0 : R)) = 0 := by
  induction N with
  | zero => rfl
  | succ k ih => simp only [sumFin, ih, R.add_zero]

theorem sumFinC_zero (N : Nat) : sumFinC (fun _ : Fin N => (0 : C)) = 0 := by
  induction N with
  | zero => rfl
  | succ k ih => simp only [sumFinC, ih, C.add_zero]

theorem sumFin_add {N : Nat} (f g : Fin N → R) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g := by
  induction N with
  | zero => simp only [sumFin, R.add_zero]
  | succ k ih =>
    simp only [sumFin, ih]
    rw [R.add_assoc, ← R.add_assoc (sumFin fun i => g i.castSucc),
        R.add_comm (sumFin fun i => g i.castSucc) (f (Fin.last k)),
        R.add_assoc, ← R.add_assoc]

theorem sumFinC_add {N : Nat} (f g : Fin N → C) :
    sumFinC (fun i => f i + g i) = sumFinC f + sumFinC g := by
  induction N with
  | zero => simp only [sumFinC, C.add_zero]
  | succ k ih =>
    simp only [sumFinC, ih]
    rw [C.add_assoc, ← C.add_assoc (sumFinC fun i => g i.castSucc),
        C.add_comm (sumFinC fun i => g i.castSucc) (f (Fin.last k)),
        C.add_assoc, ← C.add_assoc]

theorem sumFin_neg {N : Nat} (f : Fin N → R) :
    sumFin (fun i => -f i) = -sumFin f := by
  induction N with
  | zero => simp only [sumFin, R.neg_zero]
  | succ k ih => simp only [sumFin, ih, R.neg_add]

theorem sumFin_sub {N : Nat} (f g : Fin N → R) :
    sumFin (fun i => f i - g i) = sumFin f - sumFin g := by
  simp only [R.sub_eq_add_neg, sumFin_add, sumFin_neg]

theorem sumFin_mul_left {N : Nat} (c : R) (f : Fin N → R) :
    sumFin (fun i => c * f i) = c * sumFin f := by
  induction N with
  | zero => simp only [sumFin, R.mul_zero]
  | succ k ih => simp only [sumFin, ih, R.mul_add]

theorem sumFin_mul_right {N : Nat} (f : Fin N → R) (c : R) :
    sumFin (fun i => f i * c) = sumFin f * c := by
  induction N with
  | zero => simp only [sumFin, R.zero_mul]
  | succ k ih => simp only [sumFin, ih, R.add_mul]

theorem sumFinC_mul_left {N : Nat} (c : C) (f : Fin N → C) :
    sumFinC (fun i => c * f i) = c * sumFinC f := by
  induction N with
  | zero => simp only [sumFinC, C.mul_zero]
  | succ k ih => simp only [sumFinC, ih, C.mul_add]

theorem sumFinC_ofReal {N : Nat} (f : Fin N → R) :
    sumFinC (fun i => C.ofReal (f i)) = C.ofReal (sumFin f) := by
  induction N with
  | zero => rfl
  | succ k ih => simp only [sumFinC, sumFin, ih, C.ofReal_add]

theorem sumFin_succ_front {N : Nat} (f : Fin (N + 1) → R) :
    sumFin f = f ⟨0, Nat.zero_lt_succ N⟩ + sumFin (fun i : Fin N => f i.succ) := by
  induction N with
  | zero =>
    simp only [sumFin, R.zero_add, R.add_zero]; rfl
  | succ k ih =>
    change sumFin (fun i : Fin (k + 1) => f i.castSucc) + f (Fin.last (k + 1)) =
      f ⟨0, Nat.zero_lt_succ (k + 1)⟩ + (sumFin (fun i : Fin k => f i.castSucc.succ) + f (Fin.last k).succ)
    rw [ih (fun i => f i.castSucc), R.add_assoc]
    have h0 : (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)).castSucc = ⟨0, Nat.zero_lt_succ (k + 1)⟩ := Fin.ext rfl
    have hL : (Fin.last k).succ = Fin.last (k + 1) := Fin.ext rfl
    rw [h0, hL]
    congr 1

theorem sumFinC_succ_front {N : Nat} (f : Fin (N + 1) → C) :
    sumFinC f = f ⟨0, Nat.zero_lt_succ N⟩ + sumFinC (fun i : Fin N => f i.succ) := by
  induction N with
  | zero =>
    simp only [sumFinC, C.zero_add, C.add_zero]; rfl
  | succ k ih =>
    change sumFinC (fun i : Fin (k + 1) => f i.castSucc) + f (Fin.last (k + 1)) =
      f ⟨0, Nat.zero_lt_succ (k + 1)⟩ + (sumFinC (fun i : Fin k => f i.castSucc.succ) + f (Fin.last k).succ)
    rw [ih (fun i => f i.castSucc), C.add_assoc]
    have h0 : (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)).castSucc = ⟨0, Nat.zero_lt_succ (k + 1)⟩ := Fin.ext rfl
    have hL : (Fin.last k).succ = Fin.last (k + 1) := Fin.ext rfl
    rw [h0, hL]
    congr 1

theorem sumFin_rev {N : Nat} (f : Fin N → R) :
    sumFin (fun i : Fin N => f ⟨N - 1 - i.val, by omega⟩) = sumFin f := by
  induction N with
  | zero => rfl
  | succ k ih =>
    rw [sumFin_succ_front]
    change f ⟨k + 1 - 1 - 0, by omega⟩ + sumFin (fun i : Fin k => f ⟨k + 1 - 1 - i.succ.val, by omega⟩) =
      sumFin (fun i : Fin k => f i.castSucc) + f (Fin.last k)
    have h0 : (⟨k + 1 - 1 - 0, by omega⟩ : Fin (k + 1)) = Fin.last k := by
      apply Fin.ext; simp [Fin.last]
    rw [h0, R.add_comm]
    congr 1
    have hstep : (fun i : Fin k => f ⟨k + 1 - 1 - i.succ.val, by omega⟩) =
        (fun i : Fin k => (fun j : Fin k => f j.castSucc) ⟨k - 1 - i.val, by omega⟩) := by
      funext i; congr 1; apply Fin.ext; simp [Fin.castSucc, Fin.succ]; omega
    rw [hstep]
    exact ih (fun j => f j.castSucc)

theorem sumFin_swap {M N : Nat} (f : Fin M → Fin N → R) :
    sumFin (fun i => sumFin (fun j => f i j)) = sumFin (fun j => sumFin (fun i => f i j)) := by
  induction M with
  | zero => simp only [sumFin, sumFin_zero]
  | succ k ih => simp only [sumFin, ih, sumFin_add]

theorem sumFin_nonneg {N : Nat} {f : Fin N → R} (h : ∀ i, (0 : R) ≤ f i) :
    (0 : R) ≤ sumFin f := by
  induction N with
  | zero => exact R.le_refl 0
  | succ k ih =>
    simp only [sumFin]
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h (Fin.last k)
    have := R.add_le_add h1 h2
    rw [R.add_zero] at this; exact this

theorem sumFin_le_sumFin {N : Nat} {f g : Fin N → R} (h : ∀ i, f i ≤ g i) :
    sumFin f ≤ sumFin g := by
  induction N with
  | zero => exact R.le_refl 0
  | succ k ih =>
    simp only [sumFin]
    exact R.add_le_add (ih (fun i => h i.castSucc)) (h (Fin.last k))

theorem sumFin_abs_le {N : Nat} (f : Fin N → R) :
    (sumFin f).abs ≤ sumFin (fun i => (f i).abs) := by
  induction N with
  | zero => simp only [sumFin, R.abs_zero]; exact R.le_refl 0
  | succ k ih =>
    simp only [sumFin]
    exact R.le_trans (R.abs_add_le _ _) (R.add_le_add_right (ih (fun i => f i.castSucc)) _)

theorem le_sumFin_of_nonneg {N : Nat} {f : Fin N → R} (h : ∀ i, (0 : R) ≤ f i) (j : Fin N) :
    f j ≤ sumFin f := by
  induction N with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    simp only [sumFin]
    by_cases hj : j.val < k
    · have h1 := ih (fun i => h i.castSucc) ⟨j.val, hj⟩
      have h2 := h (Fin.last k)
      have h3 := R.add_le_add h1 h2
      rw [R.add_zero] at h3
      have hjeq : (⟨j.val, hj⟩ : Fin k).castSucc = j := Fin.ext rfl
      rw [hjeq] at h3; exact h3
    · have hjlast : j = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
      subst hjlast
      have h1 := sumFin_nonneg (fun i : Fin k => h i.castSucc)
      have h2 := R.add_le_add_right h1 (f (Fin.last k))
      rw [R.zero_add] at h2; exact h2

def sumFinRat : {N : Nat} → (Fin N → Rat) → Rat
  | 0, _ => 0
  | _ + 1, f => sumFinRat (fun i => f i.castSucc) + f (Fin.last _)

theorem sumFin_ofRat {N : Nat} (f : Fin N → Rat) :
    sumFin (fun i => R.ofRat (f i)) = R.ofRat (sumFinRat f) := by
  induction N with
  | zero => exact R.ofRat_zero.symm
  | succ k ih => simp only [sumFin, sumFinRat, ih, R.ofRat_add]

/-! ## Binomial Coefficients -/

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by cases n <;> rfl

theorem choose_eq_zero_of_lt {n k : Nat} (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero => cases k with | zero => omega | succ j => rfl
  | succ m ih =>
    cases k with
    | zero => omega
    | succ j =>
      simp only [choose]
      rw [ih (by omega), ih (by omega)]

theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [choose, ih, choose_eq_zero_of_lt (Nat.lt_succ_self k)]

theorem choose_symm (n k : Nat) (hk : k ≤ n) : choose n (n - k) = choose n k := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst this; rfl
  | succ m ih =>
    by_cases hk0 : k = 0
    · subst hk0; simp [choose_self, choose_zero_right]
    · by_cases hkm : k = m + 1
      · subst hkm; simp [choose_self, choose_zero_right]
      · have h1 : m + 1 - k = (m - k) + 1 := by omega
        have h2 : k = (k - 1) + 1 := by omega
        rw [h1]
        have h3 : choose (m + 1) k = choose (m + 1) ((k - 1) + 1) := by rw [← h2]
        rw [h3]
        simp only [choose]
        have ha := ih (k - 1) (by omega)
        have hb := ih k (by omega)
        have h4 : m - (k - 1) = (m - k) + 1 := by omega
        have h5 : k - 1 + 1 = k := by omega
        rw [h4] at ha
        rw [h5]
        omega

/-! ## Full `2^n`-Dimensional Qubit Hilbert Space `(ℂ²)^⊗n` -/

abbrev Bitstring (n : Nat) := Fin n → Bool
abbrev State (n : Nat) := Bitstring n → C

def snocBit {n : Nat} (x : Bitstring n) (b : Bool) : Bitstring (n + 1) :=
  fun i => if h : i.val < n then x ⟨i.val, h⟩ else b

def initBits {n : Nat} (x : Bitstring (n + 1)) : Bitstring n :=
  fun i => x i.castSucc

theorem snocBit_init_last {n : Nat} (x : Bitstring (n + 1)) :
    snocBit (initBits x) (x (Fin.last n)) = x := by
  funext i
  simp only [snocBit, initBits]
  split
  · rfl
  · congr 1; apply Fin.ext; simp [Fin.last]; omega

def sumBits : (n : Nat) → (Bitstring n → C) → C
  | 0, f => f (fun i => Fin.elim0 i)
  | n + 1, f => sumBits n (fun x => f (snocBit x false)) + sumBits n (fun x => f (snocBit x true))

def inner (n : Nat) (ψ φ : State n) : C :=
  sumBits n (fun x => (ψ x).conj * φ x)

theorem sumBits_congr {n : Nat} {f g : Bitstring n → C} (h : ∀ x, f x = g x) :
    sumBits n f = sumBits n g := by
  induction n with
  | zero => exact h _
  | succ k ih =>
    simp only [sumBits]
    rw [ih (fun x => h _), ih (fun x => h _)]

theorem sumBits_zero (n : Nat) : sumBits n (fun _ => (0 : C)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumBits, ih, C.add_zero]

theorem sumBits_add {n : Nat} (f g : Bitstring n → C) :
    sumBits n (fun x => f x + g x) = sumBits n f + sumBits n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumBits, ih]
    rw [C.add_assoc, ← C.add_assoc (sumBits k fun x => g (snocBit x false)),
        C.add_comm (sumBits k fun x => g (snocBit x false)) (sumBits k fun x => f (snocBit x true)),
        C.add_assoc, ← C.add_assoc]

theorem sumBits_mul_left {n : Nat} (c : C) (f : Bitstring n → C) :
    sumBits n (fun x => c * f x) = c * sumBits n f := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumBits, ih, C.mul_add]

theorem sumBits_mul_right {n : Nat} (f : Bitstring n → C) (c : C) :
    sumBits n (fun x => f x * c) = sumBits n f * c := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumBits, ih, C.add_mul]

theorem sumBits_swap {m n : Nat} (f : Bitstring m → Bitstring n → C) :
    sumBits m (fun x => sumBits n (fun y => f x y)) =
    sumBits n (fun y => sumBits m (fun x => f x y)) := by
  induction m with
  | zero => rfl
  | succ k ih => simp only [sumBits, ih, sumBits_add]

/-! ### Hamming Weight and Exact Binomial Collapse -/

def weight : {n : Nat} → Bitstring n → Nat
  | 0, _ => 0
  | _ + 1, x => weight (initBits x) + if x (Fin.last _) then 1 else 0

theorem weight_le {n : Nat} (x : Bitstring n) : weight x ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [weight]
    have := ih (initBits x)
    split <;> omega

theorem weight_snoc {n : Nat} (x : Bitstring n) (b : Bool) :
    weight (snocBit x b) = weight x + if b then 1 else 0 := by
  simp only [weight]
  have h1 : initBits (snocBit x b) = x := by
    funext i; simp [initBits, snocBit, Fin.castSucc, i.isLt]
  have h2 : snocBit x b (Fin.last n) = b := by
    simp [snocBit, Fin.last]
  rw [h1, h2]

theorem sumBits_weight {n : Nat} (g : Fin (n + 1) → C) :
    sumBits n (fun x => g ⟨weight x, Nat.lt_succ_of_le (weight_le x)⟩) =
    sumFinC (fun w : Fin (n + 1) => C.ofReal (R.ofNat (choose n w.val)) * g w) := by
  induction n with
  | zero =>
    simp only [sumBits, sumFinC, C.zero_add]
    have h1 : R.ofNat (choose 0 (Fin.last 0).val) = 1 := rfl
    rw [h1, C.ofReal_one, C.one_mul]
    congr 1
  | succ k ih =>
    simp only [sumBits]
    have hF : sumBits k (fun x => g ⟨weight (snocBit x false), Nat.lt_succ_of_le (weight_le _)⟩) =
        sumFinC (fun w : Fin (k + 1) => C.ofReal (R.ofNat (choose k w.val)) * g w.castSucc) := by
      rw [← ih (fun w => g w.castSucc)]
      apply sumBits_congr; intro x
      congr 1; apply Fin.ext; simp [weight_snoc, Fin.castSucc]
    have hT : sumBits k (fun x => g ⟨weight (snocBit x true), Nat.lt_succ_of_le (weight_le _)⟩) =
        sumFinC (fun w : Fin (k + 1) => C.ofReal (R.ofNat (choose k w.val)) * g w.succ) := by
      rw [← ih (fun w => g w.succ)]
      apply sumBits_congr; intro x
      congr 1; apply Fin.ext; simp [weight_snoc, Fin.succ]
    rw [hF, hT]
    rw [sumFinC_succ_front (fun w : Fin (k + 1) => C.ofReal (R.ofNat (choose k w.val)) * g w.castSucc)]
    change (C.ofReal (R.ofNat (choose k 0)) * g ((⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)).castSucc) +
            sumFinC (fun i : Fin k => C.ofReal (R.ofNat (choose k i.succ.val)) * g i.succ.castSucc)) +
           (sumFinC (fun i : Fin k => C.ofReal (R.ofNat (choose k i.castSucc.val)) * g i.castSucc.succ) +
            C.ofReal (R.ofNat (choose k (Fin.last k).val)) * g (Fin.last k).succ) =
           sumFinC (fun w : Fin (k + 1) => C.ofReal (R.ofNat (choose (k + 1) w.val)) * g w.castSucc) +
           C.ofReal (R.ofNat (choose (k + 1) (Fin.last (k + 1)).val)) * g (Fin.last (k + 1))
    rw [sumFinC_succ_front (fun w : Fin (k + 1) => C.ofReal (R.ofNat (choose (k + 1) w.val)) * g w.castSucc)]
    rw [C.add_assoc, ← C.add_assoc (sumFinC fun i : Fin k => C.ofReal (R.ofNat (choose k i.succ.val)) * g i.succ.castSucc)]
    rw [← C.add_assoc]
    congr 1
    · congr 1
      · simp [choose_zero_right]
      · rw [← sumFinC_add]
        apply sumFinC_congr; intro i
        have hgi : (i.succ : Fin (k + 1)).castSucc = (i.castSucc : Fin (k + 1)).succ := by
          apply Fin.ext; simp [Fin.succ, Fin.castSucc]
        rw [hgi, ← C.add_mul, ← C.ofReal_add, ← R.ofNat_add]
        congr 3
        have hv1 : i.succ.val = i.val + 1 := rfl
        have hv2 : i.castSucc.val = i.val := rfl
        rw [hv1, hv2]; simp only [choose]; omega
    · have hfl : (Fin.last k).succ = Fin.last (k + 1) := Fin.ext rfl
      have hv1 : (Fin.last k).val = k := rfl
      have hv2 : (Fin.last (k + 1)).val = k + 1 := rfl
      rw [hfl, hv1, hv2, choose_self, choose_self]

/-! ### Permutations and Permutation Invariance -/

structure Perm (n : Nat) where
  toFun : Fin n → Fin n
  invFun : Fin n → Fin n
  left_inv : ∀ i, invFun (toFun i) = i
  right_inv : ∀ i, toFun (invFun i) = i

def Perm.id (n : Nat) : Perm n := ⟨fun i => i, fun i => i, fun _ => rfl, fun _ => rfl⟩

def Perm.swap {n : Nat} (a b : Fin n) : Perm n where
  toFun i := if i = a then b else if i = b then a else i
  invFun i := if i = a then b else if i = b then a else i
  left_inv i := by
    by_cases ha : i = a
    · rw [ha]; simp only [↓reduceIte]; by_cases hab : b = a <;> simp [hab]
    · by_cases hb : i = b
      · rw [hb]; simp
      · simp [ha, hb]
  right_inv i := by
    by_cases ha : i = a
    · rw [ha]; simp only [↓reduceIte]; by_cases hab : b = a <;> simp [hab]
    · by_cases hb : i = b
      · rw [hb]; simp
      · simp [ha, hb]

def Perm.comp {n : Nat} (p q : Perm n) : Perm n where
  toFun i := p.toFun (q.toFun i)
  invFun i := q.invFun (p.invFun i)
  left_inv i := by rw [p.left_inv, q.left_inv]
  right_inv i := by rw [q.right_inv, p.right_inv]

/-- Count of `true` bits equals a Nat sum over `Fin n`, making permutation invariance immediate. -/
def sumNatFin : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => sumNatFin (fun i => f i.castSucc) + f (Fin.last _)

theorem weight_eq_sumNatFin {n : Nat} (x : Bitstring n) :
    weight x = sumNatFin (fun i => if x i then 1 else 0) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [weight, sumNatFin, ih]
    rfl

theorem sumNatFin_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    sumNatFin f = sumNatFin g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumNatFin, ih (fun i => h i.castSucc), h (Fin.last k)]

private theorem sumNatFin_replace {m : Nat} (g : Fin m → Nat) (idx : Fin m) (v : Nat) :
    sumNatFin (fun i => if i = idx then v else g i) + g idx = sumNatFin g + v := by
  induction m with
  | zero => exact Fin.elim0 idx
  | succ j ih =>
    change sumNatFin (fun i : Fin j => if i.castSucc = idx then v else g i.castSucc) +
        (if Fin.last j = idx then v else g (Fin.last j)) + g idx =
      sumNatFin (fun i : Fin j => g i.castSucc) + g (Fin.last j) + v
    by_cases hidx : idx = Fin.last j
    · rw [hidx]
      have hne : ∀ i : Fin j, i.castSucc ≠ Fin.last j := fun i h => by
        have := congrArg Fin.val h; simp [Fin.castSucc, Fin.last] at this; omega
      have h1 : sumNatFin (fun i : Fin j => if i.castSucc = Fin.last j then v else g i.castSucc) =
          sumNatFin (fun i : Fin j => g i.castSucc) :=
        sumNatFin_congr fun i => by simp [hne i]
      rw [h1]; simp; omega
    · have hlt : idx.val < j := by
        have := idx.isLt; have : idx.val ≠ j := fun h => hidx (Fin.ext h); omega
      let idx' : Fin j := ⟨idx.val, hlt⟩
      have hlast : Fin.last j ≠ idx := fun h => hidx h.symm
      have h1 : sumNatFin (fun i : Fin j => if i.castSucc = idx then v else g i.castSucc) =
          sumNatFin (fun i : Fin j => if i = idx' then v else g i.castSucc) :=
        sumNatFin_congr fun i => by
          have heq : i.castSucc = idx ↔ i = idx' := by
            constructor
            · intro h; apply Fin.ext; have := congrArg Fin.val h; simp [Fin.castSucc, idx'] at this ⊢; exact this
            · intro h; apply Fin.ext; have := congrArg Fin.val h; simp [Fin.castSucc, idx'] at this ⊢; exact this
          by_cases hc : i = idx'
          · rw [hc]; simp [show idx'.castSucc = idx from Fin.ext rfl]
          · simp [show i.castSucc ≠ idx from fun h => hc (heq.mp h), hc]
      have h2 := ih (fun i => g i.castSucc) idx'
      have hidx_eq : idx'.castSucc = idx := Fin.ext rfl
      rw [hidx_eq] at h2
      rw [h1]; simp only [hlast, ↓reduceIte]
      omega

private theorem sumNatFin_swap_last {k : Nat} (f : Fin (k + 1) → Nat) (b : Fin (k + 1)) :
    sumNatFin (fun i => f ((Perm.swap (Fin.last k) b).toFun i)) = sumNatFin f := by
  by_cases hb : b = Fin.last k
  · rw [hb]
    apply sumNatFin_congr; intro i; simp only [Perm.swap]
    by_cases hi : i = Fin.last k <;> simp [hi]
  · have hblt : b.val < k := by
      have := b.isLt; have : b.val ≠ k := fun h => hb (Fin.ext h); omega
    let b' : Fin k := ⟨b.val, hblt⟩
    change sumNatFin (fun i : Fin k => f ((Perm.swap (Fin.last k) b).toFun i.castSucc)) +
        f ((Perm.swap (Fin.last k) b).toFun (Fin.last k)) =
      sumNatFin (fun i : Fin k => f i.castSucc) + f (Fin.last k)
    have hlast_sw : (Perm.swap (Fin.last k) b).toFun (Fin.last k) = b := by simp [Perm.swap]
    rw [hlast_sw]
    have hbody : (fun i : Fin k => f ((Perm.swap (Fin.last k) b).toFun i.castSucc)) =
        (fun i : Fin k => if i = b' then f (Fin.last k) else f i.castSucc) := by
      funext i
      have hne : i.castSucc ≠ Fin.last k := fun h => by
        have := congrArg Fin.val h; simp [Fin.castSucc, Fin.last] at this; omega
      have heqb : i.castSucc = b ↔ i = b' := by
        constructor
        · intro h; apply Fin.ext; have := congrArg Fin.val h; simp [Fin.castSucc, b'] at this ⊢; exact this
        · intro h; apply Fin.ext; have := congrArg Fin.val h; simp [Fin.castSucc, b'] at this ⊢; exact this
      simp only [Perm.swap, hne, ↓reduceIte]
      by_cases hc : i = b'
      · rw [hc]; simp [show b'.castSucc = b from Fin.ext rfl]
      · simp [show i.castSucc ≠ b from fun h => hc (heqb.mp h), hc]
    rw [hbody]
    have hrep := sumNatFin_replace (fun i : Fin k => f i.castSucc) b' (f (Fin.last k))
    have hb'eq : b'.castSucc = b := Fin.ext rfl
    rw [hb'eq] at hrep
    exact hrep

theorem sumNatFin_swap {n : Nat} (f : Fin n → Nat) (a b : Fin n) :
    sumNatFin (fun i => f ((Perm.swap a b).toFun i)) = sumNatFin f := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ k ih =>
    by_cases ha : a = Fin.last k
    · rw [ha]; exact sumNatFin_swap_last f b
    · by_cases hb : b = Fin.last k
      · rw [hb]
        have hsym : (fun i => f ((Perm.swap a (Fin.last k)).toFun i)) =
            (fun i => f ((Perm.swap (Fin.last k) a).toFun i)) := by
          funext i; simp only [Perm.swap]
          by_cases h1 : i = a
          · rw [h1]; simp [ha]
          · by_cases h2 : i = Fin.last k
            · rw [h2]; simp [Ne.symm ha]
            · simp [h1, h2]
        rw [hsym]; exact sumNatFin_swap_last f a
      · have halt : a.val < k := by
          have := a.isLt; have : a.val ≠ k := fun h => ha (Fin.ext h); omega
        have hblt : b.val < k := by
          have := b.isLt; have : b.val ≠ k := fun h => hb (Fin.ext h); omega
        let a' : Fin k := ⟨a.val, halt⟩
        let b' : Fin k := ⟨b.val, hblt⟩
        change sumNatFin (fun i : Fin k => f ((Perm.swap a b).toFun i.castSucc)) +
            f ((Perm.swap a b).toFun (Fin.last k)) =
          sumNatFin (fun i : Fin k => f i.castSucc) + f (Fin.last k)
        have hlast_fix : (Perm.swap a b).toFun (Fin.last k) = Fin.last k := by
          have h1 : Fin.last k ≠ a := fun h => ha h.symm
          have h2 : Fin.last k ≠ b := fun h => hb h.symm
          simp [Perm.swap, h1, h2]
        rw [hlast_fix]
        congr 1
        have hbody : (fun i : Fin k => f ((Perm.swap a b).toFun i.castSucc)) =
            (fun i : Fin k => (fun j : Fin k => f j.castSucc) ((Perm.swap a' b').toFun i)) := by
          funext i
          have heqa : i.castSucc = a ↔ i = a' := by
            constructor
            · intro h; apply Fin.ext; have := congrArg Fin.val h; simp [Fin.castSucc, a'] at this ⊢; exact this
            · intro h; apply Fin.ext; have := congrArg Fin.val h; simp [Fin.castSucc, a'] at this ⊢; exact this
          have heqb : i.castSucc = b ↔ i = b' := by
            constructor
            · intro h; apply Fin.ext; have := congrArg Fin.val h; simp [Fin.castSucc, b'] at this ⊢; exact this
            · intro h; apply Fin.ext; have := congrArg Fin.val h; simp [Fin.castSucc, b'] at this ⊢; exact this
          simp only [Perm.swap]
          by_cases c1 : i = a'
          · rw [c1]; simp [show a'.castSucc = a from Fin.ext rfl, show b'.castSucc = b from Fin.ext rfl]
          · simp only [show i.castSucc ≠ a from fun h => c1 (heqa.mp h), c1, ↓reduceIte]
            by_cases c2 : i = b'
            · rw [c2]; simp [show b'.castSucc = b from Fin.ext rfl, show a'.castSucc = a from Fin.ext rfl]
            · simp only [show i.castSucc ≠ b from fun h => c2 (heqb.mp h), c2, ↓reduceIte]
        rw [hbody]
        exact ih (fun j => f j.castSucc) a' b'

theorem sumNatFin_comp_perm {n : Nat} (π : Perm n) (f : Fin n → Nat) :
    sumNatFin (fun i => f (π.toFun i)) = sumNatFin f := by
  induction n with
  | zero => rfl
  | succ k ih =>
    let σ := Perm.swap (π.toFun (Fin.last k)) (Fin.last k)
    let τ := Perm.comp σ π
    have hτlast : τ.toFun (Fin.last k) = Fin.last k := by
      simp [τ, σ, Perm.comp, Perm.swap]
    have hτinv_last : τ.invFun (Fin.last k) = Fin.last k := by
      have := congrArg τ.invFun hτlast
      rw [τ.left_inv] at this; exact this.symm
    have hτlt : ∀ i : Fin k, (τ.toFun i.castSucc).val < k := fun i => by
      have hlt := (τ.toFun i.castSucc).isLt
      have hne : τ.toFun i.castSucc ≠ Fin.last k := fun h => by
        have h1 := congrArg τ.invFun h
        rw [τ.left_inv, hτinv_last] at h1
        have h2 := congrArg Fin.val h1
        simp [Fin.castSucc, Fin.last] at h2; omega
      have : (τ.toFun i.castSucc).val ≠ k := fun h => hne (Fin.ext h)
      omega
    have hτinv_lt : ∀ i : Fin k, (τ.invFun i.castSucc).val < k := fun i => by
      have hlt := (τ.invFun i.castSucc).isLt
      have hne : τ.invFun i.castSucc ≠ Fin.last k := fun h => by
        have h1 := congrArg τ.toFun h
        rw [τ.right_inv, hτlast] at h1
        have h2 := congrArg Fin.val h1
        simp [Fin.castSucc, Fin.last] at h2; omega
      have : (τ.invFun i.castSucc).val ≠ k := fun h => hne (Fin.ext h)
      omega
    let τ' : Perm k := {
      toFun := fun i => ⟨(τ.toFun i.castSucc).val, hτlt i⟩
      invFun := fun i => ⟨(τ.invFun i.castSucc).val, hτinv_lt i⟩
      left_inv := fun i => by
        apply Fin.ext
        have hcast : (⟨(τ.toFun i.castSucc).val, hτlt i⟩ : Fin k).castSucc = τ.toFun i.castSucc :=
          Fin.ext rfl
        show (τ.invFun (⟨(τ.toFun i.castSucc).val, hτlt i⟩ : Fin k).castSucc).val = i.val
        rw [hcast, τ.left_inv]; rfl
      right_inv := fun i => by
        apply Fin.ext
        have hcast : (⟨(τ.invFun i.castSucc).val, hτinv_lt i⟩ : Fin k).castSucc = τ.invFun i.castSucc :=
          Fin.ext rfl
        show (τ.toFun (⟨(τ.invFun i.castSucc).val, hτinv_lt i⟩ : Fin k).castSucc).val = i.val
        rw [hcast, τ.right_inv]; rfl
    }
    have hrew : (fun i => f (π.toFun i)) = (fun i => f (σ.toFun (τ.toFun i))) := by
      funext i
      have hσ : σ.toFun (σ.toFun (π.toFun i)) = π.toFun i := σ.left_inv (π.toFun i)
      exact (congrArg f hσ).symm
    rw [hrew]
    let g : Fin (k + 1) → Nat := fun j => f (σ.toFun j)
    have hstep : sumNatFin (fun i => g (τ.toFun i)) = sumNatFin g := by
      change sumNatFin (fun i : Fin k => g (τ.toFun i.castSucc)) + g (τ.toFun (Fin.last k)) =
        sumNatFin (fun i : Fin k => g i.castSucc) + g (Fin.last k)
      rw [hτlast]
      congr 1
      have hbody : (fun i : Fin k => g (τ.toFun i.castSucc)) =
          (fun i : Fin k => (fun j : Fin k => g j.castSucc) (τ'.toFun i)) := by
        funext i; congr 1
      rw [hbody]
      exact ih τ' (fun j => g j.castSucc)
    rw [hstep]
    exact sumNatFin_swap f (π.toFun (Fin.last k)) (Fin.last k)

theorem weight_comp_perm {n : Nat} (π : Perm n) (x : Bitstring n) :
    weight (fun i => x (π.toFun i)) = weight x := by
  rw [weight_eq_sumNatFin, weight_eq_sumNatFin]
  exact sumNatFin_comp_perm π (fun i => if x i then 1 else 0)

def permState {n : Nat} (π : Perm n) (ψ : State n) : State n :=
  fun x => ψ (fun i => x (π.toFun i))

def IsPermInvariant {n : Nat} (ψ : State n) : Prop :=
  ∀ π : Perm n, permState π ψ = ψ

/-- State constructed from computational-basis weights `a : Fin (n + 1) → R`. -/
def symState {n : Nat} (a : Fin (n + 1) → R) : State n :=
  fun x => C.ofReal (a ⟨weight x, Nat.lt_succ_of_le (weight_le x)⟩)

theorem symState_permInvariant {n : Nat} (a : Fin (n + 1) → R) :
    IsPermInvariant (symState a) := fun π => by
  funext x
  simp only [permState, symState]
  congr 2; apply Fin.ext; exact weight_comp_perm π x

/-! ### Bitstring Splitting, Deletion Kraus Operators, and Arbitrary `t`-Qubit Operators -/

def appendBits (m s : Nat) (z : Bitstring m) (y : Bitstring s) : Bitstring (m + s) :=
  fun i => if h : i.val < m then z ⟨i.val, h⟩ else y ⟨i.val - m, by omega⟩

def castState {m n : Nat} (h : m = n) (ψ : State m) : State n :=
  fun x => ψ (fun i => x ⟨i.val, by omega⟩)

theorem weight_appendBits {m s : Nat} (z : Bitstring m) (y : Bitstring s) :
    weight (appendBits m s z y) = weight z + weight y := by
  induction s with
  | zero =>
    simp only [weight, Nat.add_zero]
    congr 1; funext i; simp [appendBits]
  | succ k ih =>
    have hsnoc : appendBits m (k + 1) z y =
        snocBit (appendBits m k z (initBits y)) (y (Fin.last k)) := by
      funext i
      simp only [appendBits, snocBit, initBits, Fin.castSucc, Fin.last]
      by_cases h1 : i.val < m
      · have h2 : i.val < m + k := by omega
        simp [h1, h2]
      · by_cases h2 : i.val < m + k
        · simp [h1, h2]
        · have heq : i.val - m = k := by omega
          simp [h1, h2, heq]
    rw [hsnoc, weight_snoc, ih (initBits y)]
    simp only [weight]; omega

theorem sumBits_split {m s : Nat} (f : Bitstring (m + s) → C) :
    sumBits (m + s) f = sumBits s (fun y => sumBits m (fun z => f (appendBits m s z y))) := by
  induction s with
  | zero =>
    simp only [sumBits]
    apply sumBits_congr; intro z
    congr 1; funext i; simp [appendBits]
  | succ k ih =>
    simp only [sumBits]
    have hrew : ∀ b : Bool,
        sumBits (m + k) (fun x => f (snocBit x b)) =
        sumBits k (fun y => sumBits m (fun z => f (appendBits m (k + 1) z (snocBit y b)))) := by
      intro b
      rw [ih (fun x => f (snocBit x b))]
      apply sumBits_congr; intro y
      apply sumBits_congr; intro z
      congr 1; funext i
      simp only [snocBit, appendBits]
      by_cases h1 : i.val < m
      · have h2 : i.val < m + k := by omega
        simp [h1, h2]
      · by_cases h2 : i.val < m + k
        · have h3 : i.val - m < k := by omega
          simp [h1, h2, h3]
        · have h3 : ¬ (i.val - m < k) := by omega
          simp [h1, h2, h3]
    change sumBits (m + k) (fun x => f (snocBit x false)) + sumBits (m + k) (fun x => f (snocBit x true)) =
      sumBits k (fun y => sumBits m (fun z => f (appendBits m (k + 1) z (snocBit y false)))) +
      sumBits k (fun y => sumBits m (fun z => f (appendBits m (k + 1) z (snocBit y true))))
    rw [hrew false, hrew true]

/-- Arbitrary-position `s`-qubit deletion Kraus operator `K_{π, y} : (ℂ²)^⊗n → (ℂ²)^⊗(n-s)`.
The permutation `π` selects which `s` physical qubits are deleted (mapping them to the last
`s` positions), and `y : Bitstring s` is the measurement outcome on the deleted qubits. -/
def delKraus {n s : Nat} (hs : s ≤ n) (π : Perm n) (y : Bitstring s) (ψ : State n) :
    State (n - s) :=
  fun z => (permState π ψ) (fun i => appendBits (n - s) s z y ⟨i.val, by omega⟩)

/-- Arbitrary linear operator `E` supported on an arbitrary `t`-qubit subset (selected by `π`),
tensored with the identity on the remaining `n - t` qubits. This encompasses all `n`-qubit
Pauli strings of weight `≤ t` and all `t`-qubit error Kraus products. -/
def applyOp {n t : Nat} (ht : t ≤ n) (π : Perm n) (E : Bitstring t → Bitstring t → C)
    (ψ : State n) : State n :=
  fun x =>
    let x' : Bitstring (n - t + t) := fun i => x (π.invFun ⟨i.val, by omega⟩)
    let z : Bitstring (n - t) := fun i => x' ⟨i.val, by omega⟩
    let y : Bitstring t := fun i => x' ⟨n - t + i.val, by omega⟩
    sumBits t (fun y' =>
      E y y' * ψ (fun i => appendBits (n - t) t z y' ⟨(π.toFun i).val, by omega⟩))

theorem sumBits_comp_perm {n : Nat} (π : Perm n) (f : Bitstring n → C) :
    sumBits n (fun x => f (fun i => x (π.toFun i))) = sumBits n f := by
  -- Prove via swap generators just like `sumNatFin_comp_perm`!
  -- First, swapping any two coordinates in `Bitstring n` preserves `sumBits n`.
  have hswap : ∀ {m : Nat} (a b : Fin m) (g : Bitstring m → C),
      sumBits m (fun x => g (fun i => x ((Perm.swap a b).toFun i))) = sumBits m g := by
    intro m a b g
    induction m with
    | zero => exact Fin.elim0 a
    | succ k ih =>
      by_cases hlast : a = Fin.last k ∧ b = Fin.last k
      · apply sumBits_congr; intro x; congr 1; funext i
        rcases hlast with ⟨ha', hb'⟩; rw [ha', hb']; simp only [Perm.swap]
        by_cases hi : i = Fin.last k <;> simp [hi]
      · by_cases ha : a ≠ Fin.last k ∧ b ≠ Fin.last k
        · rcases ha with ⟨ha', hb'⟩
          let a' : Fin k := ⟨a.val, by have := a.isLt; have : a.val ≠ k := fun h => ha' (Fin.ext h); omega⟩
          let b' : Fin k := ⟨b.val, by have := b.isLt; have : b.val ≠ k := fun h => hb' (Fin.ext h); omega⟩
          simp only [sumBits]
          have hstep : ∀ c : Bool,
              sumBits k (fun x => g (fun i => snocBit x c ((Perm.swap a b).toFun i))) =
              sumBits k (fun x => g (snocBit x c)) := by
            intro c
            have heq : (fun x : Bitstring k => g (fun i => snocBit x c ((Perm.swap a b).toFun i))) =
                (fun x : Bitstring k => (fun y => g (snocBit y c)) (fun j => x ((Perm.swap a' b').toFun j))) := by
              funext x; congr 1; funext i
              simp only [snocBit, Perm.swap]
              by_cases hilt : i.val < k
              · have heqa : i = a ↔ (⟨i.val, hilt⟩ : Fin k) = a' := by
                  constructor
                  · intro h; apply Fin.ext; have := congrArg Fin.val h; simp [a'] at this ⊢; exact this
                  · intro h; apply Fin.ext; have := congrArg Fin.val h; simp [a'] at this ⊢; exact this
                have heqb : i = b ↔ (⟨i.val, hilt⟩ : Fin k) = b' := by
                  constructor
                  · intro h; apply Fin.ext; have := congrArg Fin.val h; simp [b'] at this ⊢; exact this
                  · intro h; apply Fin.ext; have := congrArg Fin.val h; simp [b'] at this ⊢; exact this
                simp only [hilt, ↓reduceDIte]
                by_cases c1 : (⟨i.val, hilt⟩ : Fin k) = a'
                · have hca : i = a := heqa.mpr c1
                  have hlt : b.val < k := b'.isLt
                  simp only [hca, ↓reduceIte, hlt, ↓reduceDIte]
                  have haa : (⟨a.val, a'.isLt⟩ : Fin k) = a' := Fin.ext rfl
                  simp only [haa, ↓reduceIte]; rfl
                · simp only [show i ≠ a from fun h => c1 (heqa.mp h), c1, ↓reduceIte]
                  by_cases c2 : (⟨i.val, hilt⟩ : Fin k) = b'
                  · have hcb : i = b := heqb.mpr c2
                    have hlt : a.val < k := a'.isLt
                    simp only [hcb, ↓reduceIte, hlt, ↓reduceDIte]
                    simp only [show (⟨b.val, by omega⟩ : Fin k) = b' from Fin.ext rfl, ↓reduceIte]; rfl
                  · simp only [show i ≠ b from fun h => c2 (heqb.mp h), c2, ↓reduceIte, hilt, ↓reduceDIte]
              · have hil : i = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
                rw [hil]
                have h1 : Fin.last k ≠ a := fun h => ha' h.symm
                have h2 : Fin.last k ≠ b := fun h => hb' h.symm
                have hnl : ¬ (Fin.last k).val < k := by simp [Fin.last]
                simp [h1, h2]
            rw [heq]
            exact ih a' b' (fun y => g (snocBit y c))
          rw [hstep false, hstep true]
        · have hsym : ∀ (c : Fin k) (h : Bitstring (k + 1) → C),
              sumBits (k + 1) (fun x => h (fun i => x ((Perm.swap c.castSucc (Fin.last k)).toFun i))) =
              sumBits (k + 1) h := by
            intro c h
            cases k with
            | zero => exact Fin.elim0 c
            | succ j =>
              have hadj : ∀ (h0 : Bitstring (j + 2) → C),
                  sumBits (j + 2) (fun x => h0 (fun i => x ((Perm.swap (Fin.last j).castSucc (Fin.last (j + 1))).toFun i))) =
                  sumBits (j + 2) h0 := by
                intro h0
                change (sumBits j (fun x => h0 (fun i => snocBit (snocBit x false) false ((Perm.swap (Fin.last j).castSucc (Fin.last (j + 1))).toFun i))) +
                        sumBits j (fun x => h0 (fun i => snocBit (snocBit x true) false ((Perm.swap (Fin.last j).castSucc (Fin.last (j + 1))).toFun i)))) +
                       (sumBits j (fun x => h0 (fun i => snocBit (snocBit x false) true ((Perm.swap (Fin.last j).castSucc (Fin.last (j + 1))).toFun i))) +
                        sumBits j (fun x => h0 (fun i => snocBit (snocBit x true) true ((Perm.swap (Fin.last j).castSucc (Fin.last (j + 1))).toFun i)))) =
                       (sumBits j (fun x => h0 (snocBit (snocBit x false) false)) +
                        sumBits j (fun x => h0 (snocBit (snocBit x true) false))) +
                       (sumBits j (fun x => h0 (snocBit (snocBit x false) true)) +
                        sumBits j (fun x => h0 (snocBit (snocBit x true) true)))
                have hsw : ∀ b1 b2 : Bool,
                    (fun x : Bitstring j => h0 (fun i => snocBit (snocBit x b1) b2
                      ((Perm.swap (Fin.last j).castSucc (Fin.last (j + 1))).toFun i))) =
                    (fun x : Bitstring j => h0 (snocBit (snocBit x b2) b1)) := by
                  intro b1 b2; funext x; congr 1; funext i
                  simp only [snocBit, Perm.swap]
                  by_cases h1 : i.val < j
                  · have h2 : i.val < j + 1 := by omega
                    have hne1 : i ≠ (Fin.last j).castSucc := fun eq => by
                      have := congrArg Fin.val eq; simp [Fin.last, Fin.castSucc] at this; omega
                    have hne2 : i ≠ Fin.last (j + 1) := fun eq => by
                      have := congrArg Fin.val eq; simp [Fin.last] at this; omega
                    simp [h1, h2, hne1, hne2]
                  · by_cases h2 : i.val < j + 1
                    · have heq : i = (Fin.last j).castSucc := Fin.ext (by simp [Fin.last, Fin.castSucc]; omega)
                      rw [heq]; simp [Fin.last, Fin.castSucc]
                    · have heq : i = Fin.last (j + 1) := Fin.ext (by simp [Fin.last]; omega)
                      have hne1 : Fin.last (j + 1) ≠ (Fin.last j).castSucc := fun eq => by
                        have := congrArg Fin.val eq; simp [Fin.last, Fin.castSucc] at this
                      rw [heq]; simp [Fin.last, Fin.castSucc]
                rw [hsw false false, hsw true false, hsw false true, hsw true true]
                rw [C.add_assoc, ← C.add_assoc (sumBits j fun x => h0 (snocBit (snocBit x false) true)),
                    C.add_comm (sumBits j fun x => h0 (snocBit (snocBit x false) true))
                               (sumBits j fun x => h0 (snocBit (snocBit x true) false)),
                    C.add_assoc, ← C.add_assoc]
              let s := Perm.swap c (Fin.last j)
              let s' := Perm.swap c.castSucc (Fin.last j).castSucc
              have hconj : ∀ i : Fin (j + 2),
                  (Perm.swap c.castSucc (Fin.last (j + 1))).toFun i =
                  s'.toFun ((Perm.swap (Fin.last j).castSucc (Fin.last (j + 1))).toFun (s'.toFun i)) := by
                intro i
                by_cases hcj : c = Fin.last j
                · simp only [s', Perm.swap, hcj]
                  have hself : ∀ u : Fin (j + 2), (if u = (Fin.last j).castSucc then (Fin.last j).castSucc
                      else if u = (Fin.last j).castSucc then (Fin.last j).castSucc else u) = u := fun u => by
                    by_cases hu : u = (Fin.last j).castSucc <;> simp [hu]
                  rw [hself i]
                  exact (hself _).symm
                · have hne_c_last : c.castSucc ≠ Fin.last (j + 1) := fun h => by
                    have := congrArg Fin.val h; simp [Fin.castSucc, Fin.last] at this; omega
                  have hne_j_last : (Fin.last j).castSucc ≠ Fin.last (j + 1) := fun h => by
                    have := congrArg Fin.val h; simp [Fin.castSucc, Fin.last] at this
                  have hne_c_j : c.castSucc ≠ (Fin.last j).castSucc := fun h => hcj (Fin.ext (by
                    have := congrArg Fin.val h; simp [Fin.castSucc] at this; exact this))
                  simp only [s', Perm.swap]
                  by_cases h1 : i = c.castSucc
                  · rw [h1]; simp [hne_c_last.symm, hne_j_last.symm]
                  · by_cases h2 : i = (Fin.last j).castSucc
                    · rw [h2]; simp [hne_c_j.symm, hne_j_last, hne_c_last, hne_c_j]
                    · by_cases h3 : i = Fin.last (j + 1)
                      · rw [h3]; simp [hne_c_last.symm, hne_j_last.symm, hne_c_j.symm]
                      · simp [h1, h2, h3]
              have hstep1 : ∀ (h1 : Bitstring (j + 2) → C),
                  sumBits (j + 2) (fun x => h1 (fun i => x (s'.toFun i))) = sumBits (j + 2) h1 := by
                intro h1
                change sumBits (j + 1) (fun x => h1 (fun i => snocBit x false (s'.toFun i))) +
                       sumBits (j + 1) (fun x => h1 (fun i => snocBit x true (s'.toFun i))) =
                       sumBits (j + 1) (fun x => h1 (snocBit x false)) +
                       sumBits (j + 1) (fun x => h1 (snocBit x true))
                have hbit : ∀ b : Bool,
                    sumBits (j + 1) (fun x => h1 (fun i => snocBit x b (s'.toFun i))) =
                    sumBits (j + 1) (fun x => h1 (snocBit x b)) := by
                  intro b
                  have heq : (fun x : Bitstring (j + 1) => h1 (fun i => snocBit x b (s'.toFun i))) =
                      (fun x => (fun y => h1 (snocBit y b)) (fun l => x (s.toFun l))) := by
                    funext x; congr 1; funext i
                    simp only [snocBit, s', s, Perm.swap]
                    by_cases hilt : i.val < j + 1
                    · have heqc : i = c.castSucc ↔ (⟨i.val, hilt⟩ : Fin (j + 1)) = c := by
                        constructor
                        · intro eq; apply Fin.ext; have := congrArg Fin.val eq; simp [Fin.castSucc] at this ⊢; exact this
                        · intro eq; apply Fin.ext; have := congrArg Fin.val eq; simp [Fin.castSucc] at this ⊢; exact this
                      have heqj : i = (Fin.last j).castSucc ↔ (⟨i.val, hilt⟩ : Fin (j + 1)) = Fin.last j := by
                        constructor
                        · intro eq; apply Fin.ext; have := congrArg Fin.val eq; simp [Fin.castSucc, Fin.last] at this ⊢; exact this
                        · intro eq; apply Fin.ext; have := congrArg Fin.val eq; simp [Fin.castSucc, Fin.last] at this ⊢; exact this
                      simp only [hilt, ↓reduceDIte]
                      by_cases c1 : (⟨i.val, hilt⟩ : Fin (j + 1)) = c
                      · have hcc : i = c.castSucc := heqc.mpr c1
                        have hjlt : ((Fin.last j).castSucc : Fin (j + 2)).val < j + 1 := by simp [Fin.castSucc, Fin.last]
                        simp only [hcc, ↓reduceIte, hjlt, ↓reduceDIte]
                        simp only [show (⟨c.castSucc.val, c.isLt⟩ : Fin (j + 1)) = c from Fin.ext rfl, ↓reduceIte]; rfl
                      · simp only [show i ≠ c.castSucc from fun h => c1 (heqc.mp h), c1, ↓reduceIte]
                        by_cases c2 : (⟨i.val, hilt⟩ : Fin (j + 1)) = Fin.last j
                        · have hcj : i = (Fin.last j).castSucc := heqj.mpr c2
                          have hclt : (c.castSucc : Fin (j + 2)).val < j + 1 := c.isLt
                          simp only [hcj, ↓reduceIte, hclt, ↓reduceDIte]
                          simp only [show (⟨(Fin.last j).castSucc.val, by simp [Fin.castSucc, Fin.last]⟩ : Fin (j + 1)) = Fin.last j from Fin.ext rfl, ↓reduceIte]; rfl
                        · simp only [show i ≠ (Fin.last j).castSucc from fun h => c2 (heqj.mp h), c2, ↓reduceIte, hilt, ↓reduceDIte]
                    · have hil : i = Fin.last (j + 1) := Fin.ext (by simp [Fin.last]; omega)
                      rw [hil]
                      have hne1 : Fin.last (j + 1) ≠ c.castSucc := fun eq => by
                        have := congrArg Fin.val eq; simp [Fin.last, Fin.castSucc] at this; omega
                      have hne2 : Fin.last (j + 1) ≠ (Fin.last j).castSucc := fun eq => by
                        have := congrArg Fin.val eq; simp [Fin.last, Fin.castSucc] at this
                      have hnl : ¬ (Fin.last (j + 1)).val < j + 1 := by simp [Fin.last]
                      simp [hne1, hne2]
                  rw [heq]
                  exact ih c (Fin.last j) (fun y => h1 (snocBit y b))
                rw [hbit false, hbit true]
              have hrew : (fun x : Bitstring (j + 2) => h (fun i => x ((Perm.swap c.castSucc (Fin.last (j + 1))).toFun i))) =
                  (fun x => (fun y => (fun z => h (fun i => z (s'.toFun i)))
                    (fun i => y ((Perm.swap (Fin.last j).castSucc (Fin.last (j + 1))).toFun i)))
                    (fun i => x (s'.toFun i))) := by
                funext x; congr 1; funext i; rw [hconj i]
              rw [hrew]
              rw [hstep1 (fun y => (fun z => h (fun i => z (s'.toFun i)))
                (fun i => y ((Perm.swap (Fin.last j).castSucc (Fin.last (j + 1))).toFun i)))]
              rw [hadj (fun z => h (fun i => z (s'.toFun i)))]
              exact hstep1 h
          by_cases ha_last : a = Fin.last k
          · rw [ha_last]
            have hblt : b.val < k := by
              have hne : b ≠ Fin.last k := fun hb => hlast ⟨ha_last, hb⟩
              have := b.isLt; have : b.val ≠ k := fun h => hne (Fin.ext h); omega
            let b' : Fin k := ⟨b.val, hblt⟩
            have hsw : (fun x : Bitstring (k + 1) => g (fun i => x ((Perm.swap (Fin.last k) b).toFun i))) =
                (fun x => g (fun i => x ((Perm.swap b'.castSucc (Fin.last k)).toFun i))) := by
              funext x; congr 1; funext i
              have hb'eq : b'.castSucc = b := Fin.ext rfl
              rw [hb'eq]; simp only [Perm.swap]
              have hne : b ≠ Fin.last k := fun hb => hlast ⟨ha_last, hb⟩
              by_cases h1 : i = Fin.last k
              · rw [h1]; simp [hne.symm]
              · by_cases h2 : i = b
                · rw [h2]; simp [hne]
                · simp [h1, h2]
            rw [hsw]; exact hsym b' g
          · have hb_last : b = Fin.last k := by
              apply Classical.byContradiction; intro hnb; exact ha ⟨ha_last, hnb⟩
            rw [hb_last]
            have halt : a.val < k := by
              have := a.isLt; have : a.val ≠ k := fun h => ha_last (Fin.ext h); omega
            let a' : Fin k := ⟨a.val, halt⟩
            have ha'eq : a'.castSucc = a := Fin.ext rfl
            rw [← ha'eq]; exact hsym a' g
  induction n with
  | zero =>
    simp only [sumBits]; congr 1
  | succ k ih =>
    let σ := Perm.swap (π.toFun (Fin.last k)) (Fin.last k)
    let τ := Perm.comp σ π
    have hτlast : τ.toFun (Fin.last k) = Fin.last k := by simp [τ, σ, Perm.comp, Perm.swap]
    have hτinv_last : τ.invFun (Fin.last k) = Fin.last k := by
      have := congrArg τ.invFun hτlast; rw [τ.left_inv] at this; exact this.symm
    have hτlt : ∀ i : Fin k, (τ.toFun i.castSucc).val < k := fun i => by
      have hlt := (τ.toFun i.castSucc).isLt
      have hne : τ.toFun i.castSucc ≠ Fin.last k := fun h => by
        have h1 := congrArg τ.invFun h; rw [τ.left_inv, hτinv_last] at h1
        have h2 := congrArg Fin.val h1; simp [Fin.castSucc, Fin.last] at h2; omega
      have : (τ.toFun i.castSucc).val ≠ k := fun h => hne (Fin.ext h); omega
    have hτinv_lt : ∀ i : Fin k, (τ.invFun i.castSucc).val < k := fun i => by
      have hlt := (τ.invFun i.castSucc).isLt
      have hne : τ.invFun i.castSucc ≠ Fin.last k := fun h => by
        have h1 := congrArg τ.toFun h; rw [τ.right_inv, hτlast] at h1
        have h2 := congrArg Fin.val h1; simp [Fin.castSucc, Fin.last] at h2; omega
      have : (τ.invFun i.castSucc).val ≠ k := fun h => hne (Fin.ext h); omega
    let τ' : Perm k := {
      toFun := fun i => ⟨(τ.toFun i.castSucc).val, hτlt i⟩
      invFun := fun i => ⟨(τ.invFun i.castSucc).val, hτinv_lt i⟩
      left_inv := fun i => by
        apply Fin.ext
        have hcast : (⟨(τ.toFun i.castSucc).val, hτlt i⟩ : Fin k).castSucc = τ.toFun i.castSucc := Fin.ext rfl
        show (τ.invFun (⟨(τ.toFun i.castSucc).val, hτlt i⟩ : Fin k).castSucc).val = i.val
        rw [hcast, τ.left_inv]; rfl
      right_inv := fun i => by
        apply Fin.ext
        have hcast : (⟨(τ.invFun i.castSucc).val, hτinv_lt i⟩ : Fin k).castSucc = τ.invFun i.castSucc := Fin.ext rfl
        show (τ.toFun (⟨(τ.invFun i.castSucc).val, hτinv_lt i⟩ : Fin k).castSucc).val = i.val
        rw [hcast, τ.right_inv]; rfl
    }
    have hrew : (fun x : Bitstring (k + 1) => f (fun i => x (π.toFun i))) =
        (fun x => (fun y => f (fun i => y (τ.toFun i))) (fun j => x (σ.toFun j))) := by
      funext x; congr 1; funext i
      have hσ : σ.toFun (σ.toFun (π.toFun i)) = π.toFun i := σ.left_inv (π.toFun i)
      exact (congrArg x hσ).symm
    rw [hrew, hswap (π.toFun (Fin.last k)) (Fin.last k) (fun y => f (fun i => y (τ.toFun i)))]
    change sumBits k (fun x => f (fun i => snocBit x false (τ.toFun i))) +
           sumBits k (fun x => f (fun i => snocBit x true (τ.toFun i))) =
           sumBits k (fun x => f (snocBit x false)) +
           sumBits k (fun x => f (snocBit x true))
    have hbit : ∀ b : Bool,
        sumBits k (fun x => f (fun i => snocBit x b (τ.toFun i))) =
        sumBits k (fun x => f (snocBit x b)) := by
      intro b
      have heq : (fun x : Bitstring k => f (fun i => snocBit x b (τ.toFun i))) =
          (fun x => (fun y => f (snocBit y b)) (fun j => x (τ'.toFun j))) := by
        funext x; congr 1; funext i
        by_cases hilt : i.val < k
        · let i' : Fin k := ⟨i.val, hilt⟩
          have hi' : i'.castSucc = i := Fin.ext rfl
          have hlt' : i'.castSucc.val < k := i'.isLt
          rw [← hi']; simp only [snocBit, hτlt i', hlt', ↓reduceDIte]; rfl
        · have hil : i = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
          rw [hil, hτlast]; simp only [snocBit]
          have hnl : ¬ (Fin.last k).val < k := by simp [Fin.last]
          simp only [hnl, ↓reduceDIte]
      rw [heq]
      exact ih τ' (fun y => f (snocBit y b))
    rw [hbit false, hbit true]

/-! ## Binomial Polynomial Form of the Knill–Laflamme Conditions -/

/-- Diagonal Knill–Laflamme difference form `D_{j,k}` for `s` deletions on `n` qubits. -/
def klDiag (n s : Nat) (hs : s ≤ n) (a b : Fin (n + 1) → R) (j k : Fin (s + 1)) : R :=
  sumFin (fun w : Fin (n - s + 1) =>
    R.ofNat (choose (n - s) w.val) *
      (a ⟨w.val + j.val, by omega⟩ * a ⟨w.val + k.val, by omega⟩ -
       b ⟨w.val + j.val, by omega⟩ * b ⟨w.val + k.val, by omega⟩))

/-- Off-diagonal Knill–Laflamme cross form `C_{j,k}` for `s` deletions on `n` qubits. -/
def klCross (n s : Nat) (hs : s ≤ n) (a b : Fin (n + 1) → R) (j k : Fin (s + 1)) : R :=
  sumFin (fun w : Fin (n - s + 1) =>
    R.ofNat (choose (n - s) w.val) *
      (a ⟨w.val + j.val, by omega⟩ * b ⟨w.val + k.val, by omega⟩))

/-- Exact deletion inner product in terms of binomial sum. -/
theorem inner_delKraus_symState {n s : Nat} (hs : s ≤ n) (π : Perm n)
    (y y' : Bitstring s) (a b : Fin (n + 1) → R) :
    inner (n - s) (delKraus hs π y (symState a)) (delKraus hs π y' (symState b)) =
    C.ofReal (sumFin (fun w : Fin (n - s + 1) =>
      R.ofNat (choose (n - s) w.val) *
        (a ⟨w.val + weight y, by have := weight_le y; omega⟩ *
         b ⟨w.val + weight y', by have := weight_le y'; omega⟩))) := by
  unfold inner
  have hrew : (fun z : Bitstring (n - s) =>
      (delKraus hs π y (symState a) z).conj * delKraus hs π y' (symState b) z) =
      (fun z => C.ofReal (
        a ⟨weight z + weight y, by have := weight_le z; have := weight_le y; omega⟩ *
        b ⟨weight z + weight y', by have := weight_le z; have := weight_le y'; omega⟩)) := by
    funext z
    unfold delKraus
    rw [symState_permInvariant a π, symState_permInvariant b π]
    simp only [symState, C.ofReal_conj, ← C.ofReal_mul]
    have hwa : weight (fun i : Fin n => appendBits (n - s) s z y ⟨i.val, by omega⟩) =
        weight z + weight y := by
      have hcast : ∀ (m₁ m₂ : Nat) (heq : m₁ = m₂) (u : Bitstring m₁),
          weight (fun i : Fin m₂ => u ⟨i.val, by omega⟩) = weight u := by
        intro m₁ m₂ heq; subst heq; intro u; rfl
      rw [hcast (n - s + s) n (by omega) (appendBits (n - s) s z y)]
      exact weight_appendBits z y
    have hwb : weight (fun i : Fin n => appendBits (n - s) s z y' ⟨i.val, by omega⟩) =
        weight z + weight y' := by
      have hcast : ∀ (m₁ m₂ : Nat) (heq : m₁ = m₂) (u : Bitstring m₁),
          weight (fun i : Fin m₂ => u ⟨i.val, by omega⟩) = weight u := by
        intro m₁ m₂ heq; subst heq; intro u; rfl
      rw [hcast (n - s + s) n (by omega) (appendBits (n - s) s z y')]
      exact weight_appendBits z y'
    congr 1
    have ha_arg : (⟨weight (fun i : Fin n => appendBits (n - s) s z y ⟨i.val, by omega⟩),
        Nat.lt_succ_of_le (weight_le _)⟩ : Fin (n + 1)) =
        ⟨weight z + weight y, by have := weight_le z; have := weight_le y; omega⟩ := Fin.ext hwa
    have hb_arg : (⟨weight (fun i : Fin n => appendBits (n - s) s z y' ⟨i.val, by omega⟩),
        Nat.lt_succ_of_le (weight_le _)⟩ : Fin (n + 1)) =
        ⟨weight z + weight y', by have := weight_le z; have := weight_le y'; omega⟩ := Fin.ext hwb
    rw [ha_arg, hb_arg]
  rw [hrew]
  let g : Fin (n - s + 1) → C := fun w =>
    C.ofReal (a ⟨w.val + weight y, by have := weight_le y; omega⟩ *
              b ⟨w.val + weight y', by have := weight_le y'; omega⟩)
  have h1 := sumBits_weight (n := n - s) g
  rw [h1, ← sumFinC_ofReal]
  apply sumFinC_congr; intro w
  simp only [g, C.ofReal_mul]

theorem sumFin_cast {M N : Nat} (h : M = N) (f : Fin M → R) :
    sumFin f = sumFin (fun i : Fin N => f ⟨i.val, by omega⟩) := by
  subst h; rfl

theorem sumFin_binom_pascal (M : Nat) (f : Fin (M + 2) → R) :
    sumFin (fun w : Fin (M + 2) => R.ofNat (choose (M + 1) w.val) * f w) =
    sumFin (fun w : Fin (M + 1) => R.ofNat (choose M w.val) * f w.castSucc) +
    sumFin (fun w : Fin (M + 1) => R.ofNat (choose M w.val) * f w.succ) := by
  rw [sumFin_succ_front (fun w : Fin (M + 1) => R.ofNat (choose M w.val) * f w.castSucc)]
  change sumFin (fun w : Fin (M + 1) => R.ofNat (choose (M + 1) w.val) * f w.castSucc) +
         R.ofNat (choose (M + 1) (Fin.last (M + 1)).val) * f (Fin.last (M + 1)) =
         (R.ofNat (choose M 0) * f ((⟨0, Nat.zero_lt_succ M⟩ : Fin (M + 1)).castSucc) +
          sumFin (fun i : Fin M => R.ofNat (choose M i.succ.val) * f i.succ.castSucc)) +
         (sumFin (fun i : Fin M => R.ofNat (choose M i.castSucc.val) * f i.castSucc.succ) +
          R.ofNat (choose M (Fin.last M).val) * f (Fin.last M).succ)
  rw [sumFin_succ_front (fun w : Fin (M + 1) => R.ofNat (choose (M + 1) w.val) * f w.castSucc)]
  symm
  rw [R.add_assoc, ← R.add_assoc (sumFin fun i : Fin M => R.ofNat (choose M i.succ.val) * f i.succ.castSucc)]
  rw [← R.add_assoc]
  congr 1
  · congr 1
    · simp [choose_zero_right]
    · rw [← sumFin_add]
      apply sumFin_congr; intro i
      have hfi : (i.succ : Fin (M + 1)).castSucc = (i.castSucc : Fin (M + 1)).succ := by
        apply Fin.ext; simp [Fin.succ, Fin.castSucc]
      rw [hfi, ← R.add_mul, ← R.ofNat_add]
      congr 2
      have hv1 : i.succ.val = i.val + 1 := rfl
      have hv2 : i.castSucc.val = i.val := rfl
      rw [hv1, hv2]; simp only [choose]; omega
  · have hfl : (Fin.last M).succ = Fin.last (M + 1) := Fin.ext rfl
    have hv1 : (Fin.last M).val = M := rfl
    have hv2 : (Fin.last (M + 1)).val = M + 1 := rfl
    rw [hfl, hv1, hv2, choose_self, choose_self]

/-- Downward Pascal reduction: if `s+1`-deletion KL conditions hold, then `s`-deletion KL
conditions also hold! -/
theorem binom_sum_pascal_step {n s : Nat} (hs : s + 1 ≤ n) (a b : Fin (n + 1) → R)
    (j k : Fin (s + 1)) :
    sumFin (fun w : Fin (n - s + 1) =>
      R.ofNat (choose (n - s) w.val) * (a ⟨w.val + j.val, by omega⟩ * b ⟨w.val + k.val, by omega⟩)) =
    sumFin (fun w : Fin (n - (s + 1) + 1) =>
      R.ofNat (choose (n - (s + 1)) w.val) * (a ⟨w.val + j.val, by omega⟩ * b ⟨w.val + k.val, by omega⟩)) +
    sumFin (fun w : Fin (n - (s + 1) + 1) =>
      R.ofNat (choose (n - (s + 1)) w.val) * (a ⟨w.val + (j.val + 1), by omega⟩ * b ⟨w.val + (k.val + 1), by omega⟩)) := by
  let m := n - (s + 1)
  have hms : n - s = m + 1 := by omega
  let f : Fin (m + 2) → R := fun w => a ⟨w.val + j.val, by omega⟩ * b ⟨w.val + k.val, by omega⟩
  rw [sumFin_cast (show n - s + 1 = m + 2 by omega)]
  have hL : sumFin (fun i : Fin (m + 2) =>
      R.ofNat (choose (n - s) i.val) * (a ⟨i.val + j.val, by omega⟩ * b ⟨i.val + k.val, by omega⟩)) =
      sumFin (fun w : Fin (m + 2) => R.ofNat (choose (m + 1) w.val) * f w) := by
    apply sumFin_congr; intro w; rw [hms]
  rw [hL, sumFin_binom_pascal m f]
  congr 1
  apply sumFin_congr; intro w
  simp only [f]
  have h1 : (⟨w.succ.val + j.val, by omega⟩ : Fin (n + 1)) = ⟨w.val + (j.val + 1), by omega⟩ := by
    apply Fin.ext; show w.val + 1 + j.val = w.val + (j.val + 1); omega
  have h2 : (⟨w.succ.val + k.val, by omega⟩ : Fin (n + 1)) = ⟨w.val + (k.val + 1), by omega⟩ := by
    apply Fin.ext; show w.val + 1 + k.val = w.val + (k.val + 1); omega
  rw [h1, h2]

theorem kl_downward {n t : Nat} (ht : t ≤ n) (a b : Fin (n + 1) → R)
    (hD : ∀ j k : Fin (t + 1), klDiag n t ht a b j k = 0)
    (hC : ∀ j k : Fin (t + 1), klCross n t ht a b j k = 0) :
    ∀ (s : Nat) (hs : s ≤ t),
      (∀ j k : Fin (s + 1), klDiag n s (Nat.le_trans hs ht) a b j k = 0) ∧
      (∀ j k : Fin (s + 1), klCross n s (Nat.le_trans hs ht) a b j k = 0) := by
  intro s hs
  suffices h : ∀ d : Nat, ∀ s : Nat, (hsd : s + d = t) →
      (∀ j k : Fin (s + 1), klDiag n s (by omega) a b j k = 0) ∧
      (∀ j k : Fin (s + 1), klCross n s (by omega) a b j k = 0) from
    h (t - s) s (by omega)
  intro d
  induction d with
  | zero =>
    intro s hs0
    have hst : s = t := by omega
    subst hst; exact ⟨hD, hC⟩
  | succ r ih =>
    intro s hsr
    obtain ⟨ihD, ihC⟩ := ih (s + 1) (by omega)
    constructor
    · intro j k
      have hsplit : klDiag n s (by omega) a b j k =
          sumFin (fun w : Fin (n - s + 1) => R.ofNat (choose (n - s) w.val) * (a ⟨w.val + j.val, by omega⟩ * a ⟨w.val + k.val, by omega⟩)) -
          sumFin (fun w : Fin (n - s + 1) => R.ofNat (choose (n - s) w.val) * (b ⟨w.val + j.val, by omega⟩ * b ⟨w.val + k.val, by omega⟩)) := by
        unfold klDiag; rw [← sumFin_sub]; apply sumFin_congr; intro w; rw [R.mul_sub]
      rw [hsplit]
      rw [binom_sum_pascal_step (by omega) a a j k, binom_sum_pascal_step (by omega) b b j k]
      have h1 := ihD ⟨j.val, by omega⟩ ⟨k.val, by omega⟩
      have h2 := ihD ⟨j.val + 1, by omega⟩ ⟨k.val + 1, by omega⟩
      have hsub1 : sumFin (fun w : Fin (n - (s + 1) + 1) => R.ofNat (choose (n - (s + 1)) w.val) * (a ⟨w.val + j.val, by omega⟩ * a ⟨w.val + k.val, by omega⟩)) -
          sumFin (fun w : Fin (n - (s + 1) + 1) => R.ofNat (choose (n - (s + 1)) w.val) * (b ⟨w.val + j.val, by omega⟩ * b ⟨w.val + k.val, by omega⟩)) = 0 := by
        rw [← sumFin_sub]
        rw [show (sumFin fun w : Fin (n - (s + 1) + 1) => _) = klDiag n (s + 1) (by omega) a b ⟨j.val, by omega⟩ ⟨k.val, by omega⟩ by
          unfold klDiag; apply sumFin_congr; intro w; rw [← R.mul_sub]]
        exact h1
      have hsub2 : sumFin (fun w : Fin (n - (s + 1) + 1) => R.ofNat (choose (n - (s + 1)) w.val) * (a ⟨w.val + (j.val + 1), by omega⟩ * a ⟨w.val + (k.val + 1), by omega⟩)) -
          sumFin (fun w : Fin (n - (s + 1) + 1) => R.ofNat (choose (n - (s + 1)) w.val) * (b ⟨w.val + (j.val + 1), by omega⟩ * b ⟨w.val + (k.val + 1), by omega⟩)) = 0 := by
        rw [← sumFin_sub]
        rw [show (sumFin fun w : Fin (n - (s + 1) + 1) => _) = klDiag n (s + 1) (by omega) a b ⟨j.val + 1, by omega⟩ ⟨k.val + 1, by omega⟩ by
          unfold klDiag; apply sumFin_congr; intro w; rw [← R.mul_sub]]
        exact h2
      have hrearr : ∀ p q u v : R, (p + q) - (u + v) = (p - u) + (q - v) := fun p q u v => by
        simp only [R.sub_eq_add_neg, R.neg_add]
        rw [R.add_assoc, ← R.add_assoc q, R.add_comm q (-u), R.add_assoc, ← R.add_assoc]
      rw [hrearr, hsub1, hsub2, R.add_zero]
    · intro j k
      unfold klCross
      rw [binom_sum_pascal_step (by omega) a b j k]
      have h1 := ihC ⟨j.val, by omega⟩ ⟨k.val, by omega⟩
      have h2 := ihC ⟨j.val + 1, by omega⟩ ⟨k.val + 1, by omega⟩
      unfold klCross at h1 h2
      rw [h1, h2, R.add_zero]

/-- **Main Bridge Theorem (Hilbert-Space Knill–Laflamme Equivalence)**:
Given real computational-basis weights `a, b : Fin (n + 1) → R` with positive norm
and satisfying the `(t+1)²` binomial KL equations `klDiag = 0` and `klCross = 0`,
there exist normalized, orthogonal, permutation-invariant quantum codewords
`ψ₀, ψ₁ : State n` in `(ℂ²)^⊗n` that satisfy:
1. Exact permutation invariance under all `π ∈ S_n`,
2. Exact orthonormality `⟨ψ₀|ψ₀⟩ = 1`, `⟨ψ₁|ψ₁⟩ = 1`, `⟨ψ₀|ψ₁⟩ = 0`,
3. Exact Knill–Laflamme conditions for **all `s`-qubit deletions (`0 ≤ s ≤ t`)** at arbitrary positions,
4. Exact Knill–Laflamme conditions for **all linear operators `E` acting on arbitrary `t`-qubit subsets**
   (hence quantum distance `d ≥ t + 1`). -/
theorem pi_code_of_binom_kl {n t : Nat} (ht : t ≤ n) (a b : Fin (n + 1) → R)
    (hpos : (0 : R) < sumFin (fun w : Fin (n + 1) => R.ofNat (choose n w.val) * (a w * a w)))
    (hD : ∀ j k : Fin (t + 1), klDiag n t ht a b j k = 0)
    (hC : ∀ j k : Fin (t + 1), klCross n t ht a b j k = 0) :
    ∃ ψ₀ ψ₁ : State n,
      IsPermInvariant ψ₀ ∧ IsPermInvariant ψ₁ ∧
      inner n ψ₀ ψ₀ = 1 ∧ inner n ψ₁ ψ₁ = 1 ∧ inner n ψ₀ ψ₁ = 0 ∧
      (∀ (s : Nat) (hs : s ≤ t) (π : Perm n) (y y' : Bitstring s),
        inner (n - s) (delKraus (Nat.le_trans hs ht) π y ψ₀) (delKraus (Nat.le_trans hs ht) π y' ψ₀) =
        inner (n - s) (delKraus (Nat.le_trans hs ht) π y ψ₁) (delKraus (Nat.le_trans hs ht) π y' ψ₁) ∧
        inner (n - s) (delKraus (Nat.le_trans hs ht) π y ψ₀) (delKraus (Nat.le_trans hs ht) π y' ψ₁) = 0) ∧
      (∀ (π : Perm n) (E : Bitstring t → Bitstring t → C),
        inner n ψ₀ (applyOp ht π E ψ₀) = inner n ψ₁ (applyOp ht π E ψ₁) ∧
        inner n ψ₀ (applyOp ht π E ψ₁) = 0) := by
  let N := sumFin (fun w : Fin (n + 1) => R.ofNat (choose n w.val) * (a w * a w))
  obtain ⟨r, hrpos, hrr⟩ := R.exists_sqrt_of_pos hpos
  obtain ⟨invr, _, hrinv⟩ := R.exists_inv_of_pos hrpos
  let a' : Fin (n + 1) → R := fun w => invr * a w
  let b' : Fin (n + 1) → R := fun w => invr * b w
  have hinv2 : invr * invr * N = 1 := by
    have hcomm : invr * invr * (r * r) = (r * invr) * (r * invr) := by
      calc invr * invr * (r * r)
          = invr * (invr * (r * r)) := R.mul_assoc _ _ _
        _ = invr * ((invr * r) * r) := by rw [← R.mul_assoc invr r r]
        _ = invr * ((r * invr) * r) := by rw [R.mul_comm invr r]
        _ = (invr * (r * invr)) * r := (R.mul_assoc _ _ _).symm
        _ = ((r * invr) * invr) * r := by rw [R.mul_comm invr (r * invr)]
        _ = (r * invr) * (invr * r) := R.mul_assoc _ _ _
        _ = (r * invr) * (r * invr) := by rw [R.mul_comm invr r]
    calc invr * invr * N = invr * invr * (r * r) := by change invr * invr * (sumFin _) = _; rw [← hrr]
      _ = (r * invr) * (r * invr) := hcomm
      _ = 1 * 1 := by rw [hrinv]
      _ = 1 := R.mul_one 1
  have hmul4 : ∀ c p q : R, c * ((invr * p) * (invr * q)) = (invr * invr) * (c * (p * q)) := fun c p q => by
    calc c * ((invr * p) * (invr * q))
        = c * (invr * (p * (invr * q))) := by rw [R.mul_assoc invr p]
      _ = c * (invr * ((invr * q) * p)) := by rw [R.mul_comm p (invr * q)]
      _ = c * (invr * (invr * (q * p))) := by rw [R.mul_assoc invr q p]
      _ = c * ((invr * invr) * (p * q)) := by rw [← R.mul_assoc invr invr, R.mul_comm q p]
      _ = (c * (invr * invr)) * (p * q) := (R.mul_assoc _ _ _).symm
      _ = ((invr * invr) * c) * (p * q) := by rw [R.mul_comm c (invr * invr)]
      _ = (invr * invr) * (c * (p * q)) := R.mul_assoc _ _ _
  have hD' : ∀ j k : Fin (t + 1), klDiag n t ht a' b' j k = 0 := fun j k => by
    have h1 : klDiag n t ht a' b' j k = (invr * invr) * klDiag n t ht a b j k := by
      unfold klDiag; rw [← sumFin_mul_left]
      apply sumFin_congr; intro w; simp only [a', b']
      rw [R.mul_sub, R.mul_sub, R.mul_sub, hmul4, hmul4]
    rw [h1, hD j k, R.mul_zero]
  have hC' : ∀ j k : Fin (t + 1), klCross n t ht a' b' j k = 0 := fun j k => by
    have h1 : klCross n t ht a' b' j k = (invr * invr) * klCross n t ht a b j k := by
      unfold klCross; rw [← sumFin_mul_left]
      apply sumFin_congr; intro w; simp only [a', b']; exact hmul4 _ _ _
    rw [h1, hC j k, R.mul_zero]
  have hdown := kl_downward ht a' b' hD' hC'
  let ψ₀ := symState a'
  let ψ₁ := symState b'
  -- Helper for deletion KL for any s ≤ t
  have hdel : ∀ (s : Nat) (hs : s ≤ t) (π : Perm n) (y y' : Bitstring s),
      inner (n - s) (delKraus (Nat.le_trans hs ht) π y ψ₀) (delKraus (Nat.le_trans hs ht) π y' ψ₀) =
      inner (n - s) (delKraus (Nat.le_trans hs ht) π y ψ₁) (delKraus (Nat.le_trans hs ht) π y' ψ₁) ∧
      inner (n - s) (delKraus (Nat.le_trans hs ht) π y ψ₀) (delKraus (Nat.le_trans hs ht) π y' ψ₁) = 0 := by
    intro s hs π y y'
    obtain ⟨hDs, hCs⟩ := hdown s hs
    rw [inner_delKraus_symState, inner_delKraus_symState, inner_delKraus_symState]
    constructor
    · congr 1
      apply R.sub_eq_zero_iff.mp
      rw [← sumFin_sub]
      have h0 := hDs ⟨weight y, Nat.lt_succ_of_le (weight_le y)⟩ ⟨weight y', Nat.lt_succ_of_le (weight_le y')⟩
      unfold klDiag at h0
      rw [← h0]; apply sumFin_congr; intro w; rw [R.mul_sub]
    · rw [← C.ofReal_zero]; congr 1
      exact hCs ⟨weight y, Nat.lt_succ_of_le (weight_le y)⟩ ⟨weight y', Nat.lt_succ_of_le (weight_le y')⟩
  -- Norm of ψ₀ is 1
  have hnorm0 : inner n ψ₀ ψ₀ = 1 := by
    unfold inner
    have hrew : (fun x : Bitstring n => (ψ₀ x).conj * ψ₀ x) =
        (fun x => C.ofReal (a' ⟨weight x, Nat.lt_succ_of_le (weight_le x)⟩ * a' ⟨weight x, Nat.lt_succ_of_le (weight_le x)⟩)) := by
      funext x; simp only [ψ₀, symState, C.ofReal_conj, ← C.ofReal_mul]
    rw [hrew, sumBits_weight (fun w => C.ofReal (a' w * a' w))]
    have hval : sumFin (fun w : Fin (n + 1) => R.ofNat (choose n w.val) * (a' w * a' w)) = 1 := by
      have hmul : sumFin (fun w : Fin (n + 1) => R.ofNat (choose n w.val) * (a' w * a' w)) = (invr * invr) * N := by
        show sumFin (fun w : Fin (n + 1) => R.ofNat (choose n w.val) * (a' w * a' w)) =
          (invr * invr) * sumFin (fun w : Fin (n + 1) => R.ofNat (choose n w.val) * (a w * a w))
        rw [← sumFin_mul_left]
        apply sumFin_congr; intro w; simp only [a']; exact hmul4 _ _ _
      rw [hmul, hinv2]
    rw [← C.ofReal_one, ← hval, ← sumFinC_ofReal]
    apply sumFinC_congr; intro w; rw [← C.ofReal_mul]
  -- Norm of ψ₁ is 1 and ⟨ψ₀|ψ₁⟩ = 0 follow from s = 0 in hdel!
  have h0_eq : ∀ u v : State n,
      inner (n - 0) (delKraus (Nat.zero_le n) (Perm.id n) (fun i => Fin.elim0 i) u)
                    (delKraus (Nat.zero_le n) (Perm.id n) (fun i => Fin.elim0 i) v) = inner n u v := by
    intro u v
    unfold inner
    apply sumBits_congr; intro z
    have hdel_id : ∀ w : State n, delKraus (Nat.zero_le n) (Perm.id n) (fun i => Fin.elim0 i) w z = w z := fun w => by
      simp only [delKraus, permState, Perm.id]
      congr 1; funext i; simp [appendBits]
    rw [hdel_id u, hdel_id v]
  obtain ⟨h11, h01⟩ := hdel 0 (Nat.zero_le t) (Perm.id n) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  rw [h0_eq ψ₀ ψ₀, h0_eq ψ₁ ψ₁] at h11
  rw [h0_eq ψ₀ ψ₁] at h01
  have hnorm1 : inner n ψ₁ ψ₁ = 1 := by rw [← h11, hnorm0]
  -- Arbitrary t-qubit operator KL condition!
  have hop : ∀ (π : Perm n) (E : Bitstring t → Bitstring t → C),
      inner n ψ₀ (applyOp ht π E ψ₀) = inner n ψ₁ (applyOp ht π E ψ₁) ∧
      inner n ψ₀ (applyOp ht π E ψ₁) = 0 := by
    intro π E
    -- Helper: expand `inner n u (applyOp ht π E v)` in terms of `inner (n-t) (delKraus y u) (delKraus y' v)`
    have hexpand : ∀ (u v : State n), IsPermInvariant u → IsPermInvariant v →
        inner n u (applyOp ht π E v) =
        sumBits t (fun y => sumBits t (fun y' =>
          E y y' * inner (n - t) (delKraus ht π y u) (delKraus ht π y' v))) := by
      intro u v hu hv
      unfold inner applyOp
      -- Change variable `x ↦ x ∘ π` via `sumBits_comp_perm`
      rw [← sumBits_comp_perm π]
      -- Transport `sumBits n` to `sumBits (n - t + t)` and split!
      have hcastSum : ∀ (m₁ m₂ : Nat) (heq : m₁ = m₂) (f : Bitstring m₁ → C),
          sumBits m₁ f = sumBits m₂ (fun x => f (fun i => x ⟨i.val, by omega⟩)) := by
        intro m₁ m₂ heq; subst heq; intro f; rfl
      rw [hcastSum n (n - t + t) (by omega)]
      rw [sumBits_split]
      apply sumBits_congr; intro y
      -- Pull out `sumBits t (fun y' => ...)` from `sumBits (n - t)`
      have hinner : sumBits (n - t) (fun z =>
          (u (fun i => appendBits (n - t) t z y ⟨(π.toFun i).val, by omega⟩)).conj *
          sumBits t (fun y' =>
            E (fun i => (fun j : Fin (n - t + t) => appendBits (n - t) t z y ⟨(π.toFun (π.invFun ⟨j.val, by omega⟩)).val, by omega⟩) ⟨n - t + i.val, by omega⟩) y' *
            v (fun i => appendBits (n - t) t
              (fun j => (fun l : Fin (n - t + t) => appendBits (n - t) t z y ⟨(π.toFun (π.invFun ⟨l.val, by omega⟩)).val, by omega⟩) ⟨j.val, by omega⟩)
              y' ⟨(π.toFun i).val, by omega⟩))) =
        sumBits (n - t) (fun z => sumBits t (fun y' =>
          E y y' * ((delKraus ht π y u z).conj * delKraus ht π y' v z))) := by
        apply sumBits_congr; intro z
        rw [← sumBits_mul_left]
        apply sumBits_congr; intro y'
        have hy_eq : (fun i : Fin t =>
            appendBits (n - t) t z y ⟨(π.toFun (π.invFun ⟨n - t + i.val, by omega⟩)).val, by omega⟩) = y := by
          funext i
          have hidx : (⟨(π.toFun (π.invFun ⟨n - t + i.val, by omega⟩)).val, by omega⟩ : Fin (n - t + t)) =
              ⟨n - t + i.val, by omega⟩ := by
            apply Fin.ext; simp only [π.right_inv]
          rw [hidx]; simp only [appendBits]
          have hnot : ¬ (n - t + i.val < n - t) := by omega
          simp only [hnot, ↓reduceDIte]
          congr 1; apply Fin.ext; show n - t + i.val - (n - t) = i.val; omega
        have hz_eq : (fun j : Fin (n - t) =>
            appendBits (n - t) t z y ⟨(π.toFun (π.invFun ⟨j.val, by omega⟩)).val, by omega⟩) = z := by
          funext j
          have hidx : (⟨(π.toFun (π.invFun ⟨j.val, by omega⟩)).val, by omega⟩ : Fin (n - t + t)) =
              ⟨j.val, by omega⟩ := by
            apply Fin.ext; simp only [π.right_inv]
          rw [hidx]; simp only [appendBits, j.isLt, ↓reduceDIte]
        rw [hy_eq, hz_eq]
        have hu' : u (fun i => appendBits (n - t) t z y ⟨(π.toFun i).val, by omega⟩) = delKraus ht π y u z := rfl
        have hv' : v (fun i => appendBits (n - t) t z y' ⟨(π.toFun i).val, by omega⟩) = delKraus ht π y' v z := rfl
        rw [hu', hv']
        rw [← C.mul_assoc, C.mul_comm (delKraus ht π y u z).conj (E y y'), C.mul_assoc]
      rw [hinner, sumBits_swap]
      apply sumBits_congr; intro y'
      rw [sumBits_mul_left]
    rw [hexpand ψ₀ ψ₀ (symState_permInvariant a') (symState_permInvariant a'),
        hexpand ψ₁ ψ₁ (symState_permInvariant b') (symState_permInvariant b'),
        hexpand ψ₀ ψ₁ (symState_permInvariant a') (symState_permInvariant b')]
    constructor
    · apply sumBits_congr; intro y; apply sumBits_congr; intro y'
      rw [(hdel t (Nat.le_refl t) π y y').1]
    · have h0 : sumBits t (fun y => sumBits t (fun y' =>
          E y y' * inner (n - t) (delKraus ht π y ψ₀) (delKraus ht π y' ψ₁))) =
          sumBits t (fun _ => (0 : C)) := by
        apply sumBits_congr; intro y
        have h1 : sumBits t (fun y' => E y y' * inner (n - t) (delKraus ht π y ψ₀) (delKraus ht π y' ψ₁)) =
            sumBits t (fun _ => (0 : C)) := by
          apply sumBits_congr; intro y'
          rw [(hdel t (Nat.le_refl t) π y y').2, C.mul_zero]
        rw [h1, sumBits_zero]
      rw [h0, sumBits_zero]
  exact ⟨ψ₀, ψ₁, symState_permInvariant a', symState_permInvariant b', hnorm0, hnorm1, h01, hdel, hop⟩

end PIDeletionCode
