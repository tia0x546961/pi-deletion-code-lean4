import Init.Data.Rat

/-!
# Self-Contained Cauchy Real Numbers

Constructs `Real` as the Cauchy completion of `Rat` using only Lean 4's `Init`
library (standard axioms `propext`, `Classical.choice`, `Quot.sound` only).
Provides commutative ordered field operations, square roots of positive reals,
and Cauchy completeness (including geometric contraction limits).
-/

namespace PIDeletionCode

/-! ## Helper Lemmas on `Rat` -/

namespace RatAux

theorem abs_nonneg (a : Rat) : 0 ≤ a.abs := by
  unfold Rat.abs; split <;> grind

theorem abs_neg (a : Rat) : (-a).abs = a.abs := by
  unfold Rat.abs; split <;> split <;> grind

theorem abs_sub_comm (a b : Rat) : (a - b).abs = (b - a).abs := by
  unfold Rat.abs; split <;> split <;> grind

theorem abs_add_le (a b : Rat) : (a + b).abs ≤ a.abs + b.abs := by
  unfold Rat.abs; split <;> split <;> split <;> grind

theorem abs_sub_le (a b c : Rat) : (a - c).abs ≤ (a - b).abs + (b - c).abs := by
  unfold Rat.abs; split <;> split <;> split <;> grind

theorem abs_abs_sub_le (a b : Rat) : (a.abs - b.abs).abs ≤ (a - b).abs := by
  unfold Rat.abs
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · simp only [ha, hb, ↓reduceIte]; split <;> grind
  · simp only [ha, hb, ↓reduceIte]; split <;> split <;> grind
  · simp only [ha, hb, ↓reduceIte]; split <;> split <;> grind
  · simp only [ha, hb, ↓reduceIte]; split <;> split <;> grind

theorem abs_le_iff (a b : Rat) : a.abs ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  unfold Rat.abs; split <;> grind

theorem le_abs_self (a : Rat) : a ≤ a.abs := by
  unfold Rat.abs; split <;> grind

theorem neg_le_abs_self (a : Rat) : -a ≤ a.abs := by
  unfold Rat.abs; split <;> grind

theorem abs_zero : (0 : Rat).abs = 0 := by
  unfold Rat.abs; grind

theorem abs_eq_zero_iff (a : Rat) : a.abs = 0 ↔ a = 0 := by
  unfold Rat.abs; split <;> grind

theorem mul_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  have := Rat.mul_le_mul_of_nonneg_left hb ha
  grind

theorem mul_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  have h1 := Rat.mul_lt_mul_of_pos_left hb ha
  grind

theorem abs_mul (a b : Rat) : (a * b).abs = a.abs * b.abs := by
  unfold Rat.abs
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · have hab : 0 ≤ a * b := mul_nonneg ha hb
    simp [ha, hb, hab]
  · have hbn : 0 ≤ -b := by grind
    have hab : a * b ≤ 0 := by
      have := mul_nonneg ha hbn
      grind
    by_cases hz : a * b = 0
    · simp [ha, hb, hz]; grind
    · have hnot : ¬ (0 ≤ a * b) := by grind
      simp [ha, hb, hnot]; grind
  · have han : 0 ≤ -a := by grind
    have hab : a * b ≤ 0 := by
      have := mul_nonneg han hb
      grind
    by_cases hz : a * b = 0
    · simp [ha, hb, hz]; grind
    · have hnot : ¬ (0 ≤ a * b) := by grind
      simp [ha, hb, hnot]; grind
  · have han : 0 ≤ -a := by grind
    have hbn : 0 ≤ -b := by grind
    have hab : 0 ≤ a * b := by
      have := mul_nonneg han hbn
      grind
    simp [ha, hb, hab]; grind

theorem inv_pos {a : Rat} (ha : 0 < a) : 0 < a⁻¹ := by
  have hne : a ≠ 0 := by grind
  have hmul : a * a⁻¹ = 1 := Rat.mul_inv_cancel a hne
  by_cases h : 0 < a⁻¹
  · exact h
  · have hle : a⁻¹ ≤ 0 := by grind
    have h1 : a * a⁻¹ ≤ a * 0 := Rat.mul_le_mul_of_nonneg_left hle (by grind)
    grind

theorem div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Rat.div_def]
  exact mul_pos ha (inv_pos hb)

theorem div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [Rat.div_def]
  exact mul_nonneg ha (by have := inv_pos hb; grind)

theorem half_pos {a : Rat} (ha : 0 < a) : 0 < a / 2 :=
  div_pos ha (by grind)

theorem half_add_half (a : Rat) : a / 2 + a / 2 = a := by
  have h2 : (2 : Rat) ≠ 0 := by grind
  have hinv : (2 : Rat) * (2 : Rat)⁻¹ = 1 := Rat.mul_inv_cancel 2 h2
  rw [Rat.div_def]
  calc a * (2 : Rat)⁻¹ + a * (2 : Rat)⁻¹
      = a * ((2 : Rat) * (2 : Rat)⁻¹) := by grind
    _ = a * 1 := by rw [hinv]
    _ = a := by grind

theorem mul_div_cancel {a b : Rat} (hb : b ≠ 0) : (a / b) * b = a := by
  rw [Rat.div_def]
  have h := Rat.mul_inv_cancel b hb
  calc a * b⁻¹ * b = a * (b * b⁻¹) := by grind
    _ = a * 1 := by rw [h]
    _ = a := by grind

theorem div_mul_cancel {a b : Rat} (hb : b ≠ 0) : (a * b) / b = a := by
  rw [Rat.div_def]
  have h := Rat.mul_inv_cancel b hb
  calc a * b * b⁻¹ = a * (b * b⁻¹) := by grind
    _ = a * 1 := by rw [h]
    _ = a := by grind

theorem ofNat_cast (n : Nat) : ((n : Int) : Rat) = (n : Rat) := rfl

theorem nat_le_rat (m n : Nat) (h : m ≤ n) : (m : Rat) ≤ (n : Rat) := by
  induction h with
  | refl => exact Rat.le_refl
  | @step k _ ih =>
    have h1 : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by simp [Rat.natCast_add]
    grind

theorem rat_le_of_int_le (a b : Int) (h : a ≤ b) : (a : Rat) ≤ (b : Rat) := by
  have : (0 : Int) ≤ b - a := by omega
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le this
  have hba : (b : Rat) - (a : Rat) = (k : Rat) := by
    have h1 : b = a + (k : Int) := by omega
    rw [h1, Rat.intCast_add]
    have h2 : ((k : Int) : Rat) = (k : Rat) := rfl
    grind
  have hk0 : (0 : Rat) ≤ (k : Rat) := nat_le_rat 0 k (Nat.zero_le k)
  grind

theorem exists_nat_gt (q : Rat) : ∃ N : Nat, q < (N : Rat) := by
  let N : Nat := q.ceil.toNat + 1
  refine ⟨N, ?_⟩
  have h1 : q ≤ (q.ceil : Rat) := Rat.le_ceil
  have h2 : q.ceil ≤ (q.ceil.toNat : Int) := by omega
  have h3 : (q.ceil : Rat) ≤ ((q.ceil.toNat : Int) : Rat) := rat_le_of_int_le _ _ h2
  have h4 : ((q.ceil.toNat : Int) : Rat) = (q.ceil.toNat : Rat) := rfl
  have h5 : (N : Rat) = (q.ceil.toNat : Rat) + 1 := by simp [N, Rat.natCast_add]
  grind

theorem nat_le_two_pow (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
    have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
      rw [Nat.pow_succ]; omega
    omega

theorem pow_two_pos (n : Nat) : (0 : Rat) < ((2 ^ n : Nat) : Rat) := by
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h2 := nat_le_rat 1 (2 ^ n) h1
  grind

def halfPow : Nat → Rat
  | 0 => 1
  | n + 1 => halfPow n / 2

theorem halfPow_pos (n : Nat) : 0 < halfPow n := by
  induction n with
  | zero => simp [halfPow]; grind
  | succ k ih => exact half_pos ih

theorem halfPow_mul_two_pow (n : Nat) : halfPow n * ((2 ^ n : Nat) : Rat) = 1 := by
  induction n with
  | zero => simp [halfPow]
  | succ k ih =>
    simp only [halfPow, Nat.pow_succ, Rat.natCast_mul]
    have h2 : (2 : Rat) ≠ 0 := by grind
    calc (halfPow k / 2) * (((2 ^ k : Nat) : Rat) * 2)
        = ((halfPow k / 2) * 2) * ((2 ^ k : Nat) : Rat) := by grind
      _ = halfPow k * ((2 ^ k : Nat) : Rat) := by rw [mul_div_cancel h2]
      _ = 1 := ih

theorem halfPow_le_of_le {m n : Nat} (h : m ≤ n) : halfPow n ≤ halfPow m := by
  induction h with
  | refl => exact Rat.le_refl
  | @step k _ ih =>
    have hp := halfPow_pos k
    have hhalf : halfPow k / 2 + halfPow k / 2 = halfPow k := half_add_half (halfPow k)
    have hle : halfPow k / 2 ≤ halfPow k := by
      have := half_pos hp; grind
    exact Rat.le_trans hle ih

theorem exists_halfPow_lt {ε : Rat} (hε : 0 < ε) : ∃ N : Nat, halfPow N < ε := by
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
  refine ⟨M, ?_⟩
  have h1 : (M : Rat) < ((2 ^ M : Nat) : Rat) := by
    have hlt := nat_le_two_pow M
    have hle := nat_le_rat (M + 1) (2 ^ M) hlt
    rw [Rat.natCast_add] at hle; grind
  have h2 : 1 / ε < ((2 ^ M : Nat) : Rat) := by grind
  have h3 := Rat.mul_lt_mul_of_pos_right h2 hε
  rw [mul_div_cancel (by grind)] at h3
  have hp := halfPow_pos M
  have h4 := Rat.mul_lt_mul_of_pos_left h3 hp
  have h5 : halfPow M * (((2 ^ M : Nat) : Rat) * ε) = ε := by
    calc halfPow M * (((2 ^ M : Nat) : Rat) * ε)
        = (halfPow M * ((2 ^ M : Nat) : Rat)) * ε := by grind
      _ = 1 * ε := by rw [halfPow_mul_two_pow]
      _ = ε := by grind
  rw [h5] at h4
  grind

theorem rat_div_le_div_of_le_left {a b c : Rat} (hab : a ≤ b) (hc : 0 < c) :
    a / c ≤ b / c := by
  rw [Rat.div_def, Rat.div_def]
  have hi := inv_pos hc
  exact Rat.mul_le_mul_of_nonneg_right hab (by grind)

theorem inv_le_inv_of_le {a b : Rat} (ha : 0 < a) (hab : a ≤ b) : b⁻¹ ≤ a⁻¹ := by
  have hb : 0 < b := by grind
  have hia := inv_pos ha
  have hib := inv_pos hb
  have h1 : a * a⁻¹ = 1 := Rat.mul_inv_cancel a (by grind)
  have h2 : b * b⁻¹ = 1 := Rat.mul_inv_cancel b (by grind)
  have h3 : a * b⁻¹ ≤ b * b⁻¹ := Rat.mul_le_mul_of_nonneg_right hab (by grind)
  rw [h2] at h3
  have h4 := Rat.mul_le_mul_of_nonneg_left h3 (by grind : 0 ≤ a⁻¹)
  have hL : a⁻¹ * (a * b⁻¹) = b⁻¹ := by
    calc a⁻¹ * (a * b⁻¹) = (a * a⁻¹) * b⁻¹ := by grind
      _ = 1 * b⁻¹ := by rw [h1]
      _ = b⁻¹ := by grind
  rw [hL] at h4; grind

end RatAux

/-! ## Cauchy Sequences of Rationals -/

def IsCauchy (f : Nat → Rat) : Prop :=
  ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → (f m - f n).abs ≤ ε

structure CSeq where
  seq : Nat → Rat
  cauchy : IsCauchy seq

namespace CSeq

def Equiv (a b : CSeq) : Prop :=
  ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → (a.seq n - b.seq n).abs ≤ ε

theorem equiv_refl (a : CSeq) : Equiv a a := fun ε hε =>
  ⟨0, fun n _ => by rw [Rat.sub_self, RatAux.abs_zero]; grind⟩

theorem equiv_symm {a b : CSeq} (h : Equiv a b) : Equiv b a := fun ε hε => by
  obtain ⟨N, hN⟩ := h ε hε
  exact ⟨N, fun n hn => by rw [RatAux.abs_sub_comm]; exact hN n hn⟩

theorem equiv_trans {a b c : CSeq} (hab : Equiv a b) (hbc : Equiv b c) : Equiv a c :=
  fun ε hε => by
    have hε2 := RatAux.half_pos hε
    obtain ⟨N1, hN1⟩ := hab (ε / 2) hε2
    obtain ⟨N2, hN2⟩ := hbc (ε / 2) hε2
    refine ⟨max N1 N2, fun n hn => ?_⟩
    have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
    have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
    have ht := RatAux.abs_sub_le (a.seq n) (b.seq n) (c.seq n)
    have hh := RatAux.half_add_half ε
    grind

instance instSetoid : Setoid CSeq where
  r := Equiv
  iseqv := ⟨equiv_refl, equiv_symm, equiv_trans⟩

theorem bounded (a : CSeq) : ∃ B : Rat, 0 < B ∧ ∀ n : Nat, (a.seq n).abs ≤ B := by
  obtain ⟨N, hN⟩ := a.cauchy 1 (by grind)
  -- Bound the first N+1 terms inductively
  suffices hfin : ∀ k : Nat, ∃ M : Rat, 0 ≤ M ∧ ∀ i, i ≤ k → (a.seq i).abs ≤ M by
    obtain ⟨M, hM0, hM⟩ := hfin N
    refine ⟨M + 1, by grind, fun n => ?_⟩
    by_cases hn : n ≤ N
    · have := hM n hn; grind
    · have hge : N ≤ n := by omega
      have h1 := hN n N hge (Nat.le_refl N)
      have h2 := hM N (Nat.le_refl N)
      have h3 := RatAux.abs_sub_le (a.seq n) (a.seq N) 0
      grind
  intro k
  induction k with
  | zero =>
    refine ⟨(a.seq 0).abs, RatAux.abs_nonneg _, fun i hi => ?_⟩
    have : i = 0 := by omega
    subst this; exact Rat.le_refl
  | succ j ih =>
    obtain ⟨M, hM0, hM⟩ := ih
    refine ⟨M + (a.seq (j + 1)).abs, by have := RatAux.abs_nonneg (a.seq (j + 1)); grind, fun i hi => ?_⟩
    by_cases hij : i ≤ j
    · have := hM i hij; have := RatAux.abs_nonneg (a.seq (j + 1)); grind
    · have : i = j + 1 := by omega
      subst this; grind

def const (q : Rat) : CSeq where
  seq := fun _ => q
  cauchy := fun ε hε => ⟨0, fun _ _ _ _ => by rw [Rat.sub_self, RatAux.abs_zero]; grind⟩

def add (a b : CSeq) : CSeq where
  seq := fun n => a.seq n + b.seq n
  cauchy := fun ε hε => by
    have hε2 := RatAux.half_pos hε
    obtain ⟨N1, hN1⟩ := a.cauchy (ε / 2) hε2
    obtain ⟨N2, hN2⟩ := b.cauchy (ε / 2) hε2
    refine ⟨max N1 N2, fun m n hm hn => ?_⟩
    have h1 := hN1 m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)
    have h2 := hN2 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
    have hrew : (a.seq m + b.seq m) - (a.seq n + b.seq n) = (a.seq m - a.seq n) + (b.seq m - b.seq n) := by grind
    rw [hrew]
    have ht := RatAux.abs_add_le (a.seq m - a.seq n) (b.seq m - b.seq n)
    have hh := RatAux.half_add_half ε
    grind

def neg (a : CSeq) : CSeq where
  seq := fun n => -(a.seq n)
  cauchy := fun ε hε => by
    obtain ⟨N, hN⟩ := a.cauchy ε hε
    refine ⟨N, fun m n hm hn => ?_⟩
    have hrew : -a.seq m - -a.seq n = -(a.seq m - a.seq n) := by grind
    rw [hrew, RatAux.abs_neg]
    exact hN m n hm hn

def abs (a : CSeq) : CSeq where
  seq := fun n => (a.seq n).abs
  cauchy := fun ε hε => by
    obtain ⟨N, hN⟩ := a.cauchy ε hε
    refine ⟨N, fun m n hm hn => ?_⟩
    exact Rat.le_trans (RatAux.abs_abs_sub_le (a.seq m) (a.seq n)) (hN m n hm hn)

def mul (a b : CSeq) : CSeq where
  seq := fun n => a.seq n * b.seq n
  cauchy := fun ε hε => by
    obtain ⟨Ba, hBa, hBaB⟩ := bounded a
    obtain ⟨Bb, hBb, hBbB⟩ := bounded b
    have hεa := RatAux.div_pos (RatAux.half_pos hε) hBb
    have hεb := RatAux.div_pos (RatAux.half_pos hε) hBa
    obtain ⟨N1, hN1⟩ := a.cauchy ((ε / 2) / Bb) hεa
    obtain ⟨N2, hN2⟩ := b.cauchy ((ε / 2) / Ba) hεb
    refine ⟨max N1 N2, fun m n hm hn => ?_⟩
    have h1 := hN1 m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)
    have h2 := hN2 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
    have hrew : a.seq m * b.seq m - a.seq n * b.seq n =
        (a.seq m - a.seq n) * b.seq m + a.seq n * (b.seq m - b.seq n) := by grind
    rw [hrew]
    have ht := RatAux.abs_add_le ((a.seq m - a.seq n) * b.seq m) (a.seq n * (b.seq m - b.seq n))
    rw [RatAux.abs_mul, RatAux.abs_mul] at ht
    have hm1 : (a.seq m - a.seq n).abs * (b.seq m).abs ≤ ((ε / 2) / Bb) * Bb := by
      have hle1 := Rat.mul_le_mul_of_nonneg_right h1 (RatAux.abs_nonneg (b.seq m))
      have hle2 := Rat.mul_le_mul_of_nonneg_left (hBbB m) (Rat.le_of_lt hεa)
      exact Rat.le_trans hle1 hle2
    rw [RatAux.mul_div_cancel (by grind)] at hm1
    have hm2 : (a.seq n).abs * (b.seq m - b.seq n).abs ≤ Ba * ((ε / 2) / Ba) := by
      have hle1 := Rat.mul_le_mul_of_nonneg_left h2 (RatAux.abs_nonneg (a.seq n))
      have hle2 := Rat.mul_le_mul_of_nonneg_right (hBaB n) (Rat.le_of_lt hεb)
      exact Rat.le_trans hle1 hle2
    have hm2' : Ba * ((ε / 2) / Ba) = ε / 2 := by
      rw [Rat.mul_comm, RatAux.mul_div_cancel (by grind)]
    have hh := RatAux.half_add_half ε
    grind

theorem add_resp {a₁ a₂ b₁ b₂ : CSeq} (ha : Equiv a₁ a₂) (hb : Equiv b₁ b₂) :
    Equiv (add a₁ b₁) (add a₂ b₂) := fun ε hε => by
  have hε2 := RatAux.half_pos hε
  obtain ⟨N1, hN1⟩ := ha (ε / 2) hε2
  obtain ⟨N2, hN2⟩ := hb (ε / 2) hε2
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hrew : (a₁.seq n + b₁.seq n) - (a₂.seq n + b₂.seq n) = (a₁.seq n - a₂.seq n) + (b₁.seq n - b₂.seq n) := by grind
  simp only [add]; rw [hrew]
  have ht := RatAux.abs_add_le (a₁.seq n - a₂.seq n) (b₁.seq n - b₂.seq n)
  have hh := RatAux.half_add_half ε
  grind

theorem neg_resp {a₁ a₂ : CSeq} (ha : Equiv a₁ a₂) : Equiv (neg a₁) (neg a₂) := fun ε hε => by
  obtain ⟨N, hN⟩ := ha ε hε
  refine ⟨N, fun n hn => ?_⟩
  simp only [neg]
  have hrew : -a₁.seq n - -a₂.seq n = -(a₁.seq n - a₂.seq n) := by grind
  rw [hrew, RatAux.abs_neg]
  exact hN n hn

theorem abs_resp {a₁ a₂ : CSeq} (ha : Equiv a₁ a₂) : Equiv (abs a₁) (abs a₂) := fun ε hε => by
  obtain ⟨N, hN⟩ := ha ε hε
  refine ⟨N, fun n hn => ?_⟩
  simp only [abs]
  exact Rat.le_trans (RatAux.abs_abs_sub_le (a₁.seq n) (a₂.seq n)) (hN n hn)

theorem mul_resp {a₁ a₂ b₁ b₂ : CSeq} (ha : Equiv a₁ a₂) (hb : Equiv b₁ b₂) :
    Equiv (mul a₁ b₁) (mul a₂ b₂) := fun ε hε => by
  obtain ⟨Ba, hBa, hBaB⟩ := bounded a₂
  obtain ⟨Bb, hBb, hBbB⟩ := bounded b₁
  have hεa := RatAux.div_pos (RatAux.half_pos hε) hBb
  have hεb := RatAux.div_pos (RatAux.half_pos hε) hBa
  obtain ⟨N1, hN1⟩ := ha ((ε / 2) / Bb) hεa
  obtain ⟨N2, hN2⟩ := hb ((ε / 2) / Ba) hεb
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  simp only [mul]
  have hrew : a₁.seq n * b₁.seq n - a₂.seq n * b₂.seq n =
      (a₁.seq n - a₂.seq n) * b₁.seq n + a₂.seq n * (b₁.seq n - b₂.seq n) := by grind
  rw [hrew]
  have ht := RatAux.abs_add_le ((a₁.seq n - a₂.seq n) * b₁.seq n) (a₂.seq n * (b₁.seq n - b₂.seq n))
  rw [RatAux.abs_mul, RatAux.abs_mul] at ht
  have hm1 : (a₁.seq n - a₂.seq n).abs * (b₁.seq n).abs ≤ ((ε / 2) / Bb) * Bb := by
    have hle1 := Rat.mul_le_mul_of_nonneg_right h1 (RatAux.abs_nonneg (b₁.seq n))
    have hle2 := Rat.mul_le_mul_of_nonneg_left (hBbB n) (Rat.le_of_lt hεa)
    exact Rat.le_trans hle1 hle2
  rw [RatAux.mul_div_cancel (by grind)] at hm1
  have hm2 : (a₂.seq n).abs * (b₁.seq n - b₂.seq n).abs ≤ Ba * ((ε / 2) / Ba) := by
    have hle1 := Rat.mul_le_mul_of_nonneg_left h2 (RatAux.abs_nonneg (a₂.seq n))
    have hle2 := Rat.mul_le_mul_of_nonneg_right (hBaB n) (Rat.le_of_lt hεb)
    exact Rat.le_trans hle1 hle2
  have hm2' : Ba * ((ε / 2) / Ba) = ε / 2 := by
    rw [Rat.mul_comm, RatAux.mul_div_cancel (by grind)]
  have hh := RatAux.half_add_half ε
  grind

def Le (a b : CSeq) : Prop :=
  ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → a.seq n ≤ b.seq n + ε

theorem le_resp {a₁ a₂ b₁ b₂ : CSeq} (ha : Equiv a₁ a₂) (hb : Equiv b₁ b₂) :
    Le a₁ b₁ ↔ Le a₂ b₂ := by
  suffices h : ∀ {x₁ x₂ y₁ y₂ : CSeq}, Equiv x₁ x₂ → Equiv y₁ y₂ → Le x₁ y₁ → Le x₂ y₂ from
    ⟨h ha hb, h (equiv_symm ha) (equiv_symm hb)⟩
  intro x₁ x₂ y₁ y₂ hx hy hle ε hε
  have hε3 : 0 < ε / 3 := RatAux.div_pos hε (by grind)
  obtain ⟨N1, hN1⟩ := hx (ε / 3) hε3
  obtain ⟨N2, hN2⟩ := hy (ε / 3) hε3
  obtain ⟨N3, hN3⟩ := hle (ε / 3) hε3
  refine ⟨max (max N1 N2) N3, fun n hn => ?_⟩
  have h1 := (RatAux.abs_le_iff _ _).mp (hN1 n (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) hn))
  have h2 := (RatAux.abs_le_iff _ _).mp (hN2 n (Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) hn))
  have h3 := hN3 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hsum : ε / 3 + ε / 3 + ε / 3 = ε := by
    have h3nz : (3 : Rat) ≠ 0 := by grind
    have hmul : (ε / 3) * 3 = ε := RatAux.mul_div_cancel h3nz
    grind
  grind

end CSeq

/-! ## The Real Number Type `R` -/

def R : Type := Quotient CSeq.instSetoid

namespace R

def mk (a : CSeq) : R := Quotient.mk CSeq.instSetoid a
def ofRat (q : Rat) : R := mk (CSeq.const q)
def ofInt (z : Int) : R := ofRat (z : Rat)
def ofNat (n : Nat) : R := ofRat (n : Rat)

instance : Zero R := ⟨ofRat 0⟩
instance : One R := ⟨ofRat 1⟩
instance (n : Nat) : OfNat R n := ⟨ofNat n⟩

theorem zero_def : (0 : R) = ofRat 0 := rfl

theorem one_def : (1 : R) = ofRat 1 := rfl

def add : R → R → R :=
  Quotient.lift₂ (fun a b => mk (CSeq.add a b))
    (fun _ _ _ _ ha hb => Quotient.sound (CSeq.add_resp ha hb))

def neg : R → R :=
  Quotient.lift (fun a => mk (CSeq.neg a))
    (fun _ _ ha => Quotient.sound (CSeq.neg_resp ha))

def mul : R → R → R :=
  Quotient.lift₂ (fun a b => mk (CSeq.mul a b))
    (fun _ _ _ _ ha hb => Quotient.sound (CSeq.mul_resp ha hb))

def abs : R → R :=
  Quotient.lift (fun a => mk (CSeq.abs a))
    (fun _ _ ha => Quotient.sound (CSeq.abs_resp ha))

instance : Add R := ⟨add⟩
instance : Neg R := ⟨neg⟩
instance : Sub R := ⟨fun a b => add a (neg b)⟩
instance : Mul R := ⟨mul⟩

def le : R → R → Prop :=
  Quotient.lift₂ CSeq.Le (fun _ _ _ _ ha hb => propext (CSeq.le_resp ha hb))

instance : LE R := ⟨le⟩
instance : LT R := ⟨fun a b => a ≤ b ∧ a ≠ b⟩

theorem eq_iff_equiv {a b : CSeq} : mk a = mk b ↔ CSeq.Equiv a b :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

/-! ### Commutative Ring Axioms -/

theorem add_comm (a b : R) : a + b = b + a := by
  refine Quotient.inductionOn₂ a b fun x y => Quotient.sound fun ε hε => ⟨0, fun n _ => ?_⟩
  simp only [CSeq.add]; rw [Rat.add_comm, Rat.sub_self, RatAux.abs_zero]; grind

theorem add_assoc (a b c : R) : a + b + c = a + (b + c) := by
  refine Quotient.inductionOn₃ a b c fun x y z => Quotient.sound fun ε hε => ⟨0, fun n _ => ?_⟩
  simp only [CSeq.add]; rw [Rat.add_assoc, Rat.sub_self, RatAux.abs_zero]; grind

theorem zero_add (a : R) : 0 + a = a := by
  rw [zero_def]
  refine Quotient.inductionOn a fun x => Quotient.sound fun ε hε => ⟨0, fun n _ => ?_⟩
  simp only [CSeq.add, CSeq.const]; rw [Rat.zero_add, Rat.sub_self, RatAux.abs_zero]; grind

theorem add_zero (a : R) : a + 0 = a := by
  rw [add_comm, zero_add]

theorem add_neg_cancel (a : R) : a + (-a) = 0 := by
  rw [zero_def]
  refine Quotient.inductionOn a fun x => Quotient.sound fun ε hε => ⟨0, fun n _ => ?_⟩
  simp only [CSeq.add, CSeq.neg, CSeq.const]
  have : x.seq n + -x.seq n - 0 = 0 := by grind
  rw [this, RatAux.abs_zero]; grind

theorem neg_add_cancel (a : R) : (-a) + a = 0 := by
  rw [add_comm, add_neg_cancel]

theorem sub_eq_add_neg (a b : R) : a - b = a + (-b) := rfl

theorem sub_self (a : R) : a - a = 0 := add_neg_cancel a

theorem neg_zero : -(0 : R) = 0 := by
  have h := add_neg_cancel (0 : R)
  rw [zero_add] at h; exact h

theorem neg_neg (a : R) : -(-a) = a := by
  have h1 : (-(-a)) + (-a) = 0 := neg_add_cancel (-a)
  have h2 : a + (-a) = 0 := add_neg_cancel a
  calc -(-a) = -(-a) + 0 := (add_zero _).symm
    _ = -(-a) + (-a + a) := by rw [neg_add_cancel]
    _ = (-(-a) + (-a)) + a := (add_assoc _ _ _).symm
    _ = 0 + a := by rw [h1]
    _ = a := zero_add a

theorem neg_add (a b : R) : -(a + b) = -a + -b := by
  refine Quotient.inductionOn₂ a b fun x y => Quotient.sound fun ε hε => ⟨0, fun n _ => ?_⟩
  simp only [CSeq.add, CSeq.neg]
  have : -(x.seq n + y.seq n) - (-x.seq n + -y.seq n) = 0 := by grind
  rw [this, RatAux.abs_zero]; grind

theorem mul_comm (a b : R) : a * b = b * a := by
  refine Quotient.inductionOn₂ a b fun x y => Quotient.sound fun ε hε => ⟨0, fun n _ => ?_⟩
  simp only [CSeq.mul]; rw [Rat.mul_comm, Rat.sub_self, RatAux.abs_zero]; grind

theorem mul_assoc (a b c : R) : a * b * c = a * (b * c) := by
  refine Quotient.inductionOn₃ a b c fun x y z => Quotient.sound fun ε hε => ⟨0, fun n _ => ?_⟩
  simp only [CSeq.mul]; rw [Rat.mul_assoc, Rat.sub_self, RatAux.abs_zero]; grind

theorem one_mul (a : R) : 1 * a = a := by
  rw [one_def]
  refine Quotient.inductionOn a fun x => Quotient.sound fun ε hε => ⟨0, fun n _ => ?_⟩
  simp only [CSeq.mul, CSeq.const]; rw [Rat.one_mul, Rat.sub_self, RatAux.abs_zero]; grind

theorem mul_one (a : R) : a * 1 = a := by
  rw [mul_comm, one_mul]

theorem zero_mul (a : R) : 0 * a = 0 := by
  rw [zero_def]
  refine Quotient.inductionOn a fun x => Quotient.sound fun ε hε => ⟨0, fun n _ => ?_⟩
  simp only [CSeq.mul, CSeq.const]; rw [Rat.zero_mul, Rat.sub_self, RatAux.abs_zero]; grind

theorem mul_zero (a : R) : a * 0 = 0 := by
  rw [mul_comm, zero_mul]

theorem mul_add (a b c : R) : a * (b + c) = a * b + a * c := by
  refine Quotient.inductionOn₃ a b c fun x y z => Quotient.sound fun ε hε => ⟨0, fun n _ => ?_⟩
  simp only [CSeq.mul, CSeq.add]; rw [Rat.mul_add, Rat.sub_self, RatAux.abs_zero]; grind

theorem add_mul (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, mul_add, mul_comm c a, mul_comm c b]

theorem mul_neg (a b : R) : a * (-b) = -(a * b) := by
  have h : a * b + a * (-b) = 0 := by rw [← mul_add, add_neg_cancel, mul_zero]
  calc a * (-b) = 0 + a * (-b) := (zero_add _).symm
    _ = (-(a * b) + a * b) + a * (-b) := by rw [neg_add_cancel]
    _ = -(a * b) + (a * b + a * (-b)) := add_assoc _ _ _
    _ = -(a * b) + 0 := by rw [h]
    _ = -(a * b) := add_zero _

theorem neg_mul (a b : R) : (-a) * b = -(a * b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem mul_sub (a b c : R) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, mul_add, mul_neg, ← sub_eq_add_neg]

theorem sub_mul (a b c : R) : (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg, add_mul, neg_mul, ← sub_eq_add_neg]

theorem neg_sub (a b : R) : -(a - b) = b - a := by
  rw [sub_eq_add_neg, neg_add, neg_neg, add_comm, ← sub_eq_add_neg]

theorem sub_add_cancel (a b : R) : (a - b) + b = a := by
  rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]

theorem add_sub_cancel (a b : R) : (a + b) - b = a := by
  rw [sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero]

/-! ### Homomorphism `ofRat` -/

theorem ofRat_zero : ofRat 0 = 0 := zero_def.symm
theorem ofRat_one : ofRat 1 = 1 := one_def.symm

theorem ofRat_add (p q : Rat) : ofRat (p + q) = ofRat p + ofRat q :=
  Quotient.sound fun ε hε => ⟨0, fun _ _ => by simp only [CSeq.const, CSeq.add]; rw [Rat.sub_self, RatAux.abs_zero]; grind⟩

theorem ofRat_neg (p : Rat) : ofRat (-p) = -(ofRat p) :=
  Quotient.sound fun ε hε => ⟨0, fun _ _ => by simp only [CSeq.const, CSeq.neg]; rw [Rat.sub_self, RatAux.abs_zero]; grind⟩

theorem ofRat_sub (p q : Rat) : ofRat (p - q) = ofRat p - ofRat q := by
  have : p - q = p + (-q) := by grind
  rw [this, ofRat_add, ofRat_neg, ← sub_eq_add_neg]

theorem ofRat_mul (p q : Rat) : ofRat (p * q) = ofRat p * ofRat q :=
  Quotient.sound fun ε hε => ⟨0, fun _ _ => by simp only [CSeq.const, CSeq.mul]; rw [Rat.sub_self, RatAux.abs_zero]; grind⟩

theorem ofRat_abs (p : Rat) : ofRat p.abs = abs (ofRat p) :=
  Quotient.sound fun ε hε => ⟨0, fun _ _ => by simp only [CSeq.const, CSeq.abs]; rw [Rat.sub_self, RatAux.abs_zero]; grind⟩

theorem ofRat_le_iff {p q : Rat} : ofRat p ≤ ofRat q ↔ p ≤ q := by
  constructor
  · intro h
    by_cases hpq : p ≤ q
    · exact hpq
    · have hpos : 0 < (p - q) / 2 := RatAux.half_pos (by grind)
      obtain ⟨N, hN⟩ := h ((p - q) / 2) hpos
      have h0 := hN N (Nat.le_refl N)
      simp only [CSeq.const] at h0
      have hh := RatAux.half_add_half (p - q)
      grind
  · intro hpq ε hε
    exact ⟨0, fun _ _ => by simp only [CSeq.const]; grind⟩

theorem ofRat_lt_iff {p q : Rat} : ofRat p < ofRat q ↔ p < q := by
  constructor
  · rintro ⟨hle, hne⟩
    have hpq := ofRat_le_iff.mp hle
    by_cases h : p = q
    · subst h; exact absurd rfl hne
    · grind
  · intro hlt
    refine ⟨ofRat_le_iff.mpr (Rat.le_of_lt hlt), fun heq => ?_⟩
    have hqp : ofRat q ≤ ofRat p := by rw [← heq]; exact ofRat_le_iff.mpr Rat.le_refl
    have := ofRat_le_iff.mp hqp
    grind

theorem ofNat_add (m n : Nat) : ofNat (m + n) = ofNat m + ofNat n := by
  simp only [ofNat, Rat.natCast_add, ofRat_add]

theorem ofNat_mul (m n : Nat) : ofNat (m * n) = ofNat m * ofNat n := by
  simp only [ofNat, Rat.natCast_mul, ofRat_mul]

/-! ### Order and Absolute Value Laws -/

theorem le_refl (a : R) : a ≤ a := by
  refine Quotient.inductionOn a fun x ε hε => ⟨0, fun n _ => by grind⟩

theorem le_trans {a b c : R} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  revert hab hbc
  refine Quotient.inductionOn₃ a b c fun x y z hab hbc ε hε => ?_
  have hε2 := RatAux.half_pos hε
  obtain ⟨N1, hN1⟩ := hab (ε / 2) hε2
  obtain ⟨N2, hN2⟩ := hbc (ε / 2) hε2
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hh := RatAux.half_add_half ε
  grind

theorem le_antisymm {a b : R} (hab : a ≤ b) (hba : b ≤ a) : a = b := by
  revert hab hba
  refine Quotient.inductionOn₂ a b fun x y hab hba => Quotient.sound fun ε hε => ?_
  obtain ⟨N1, hN1⟩ := hab ε hε
  obtain ⟨N2, hN2⟩ := hba ε hε
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  exact (RatAux.abs_le_iff _ _).mpr ⟨by grind, by grind⟩

theorem add_le_add_left {a b : R} (h : a ≤ b) (c : R) : c + a ≤ c + b := by
  revert h
  refine Quotient.inductionOn₃ a b c fun x y z h ε hε => ?_
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, fun n hn => ?_⟩
  simp only [CSeq.add]
  have := hN n hn; grind

theorem add_le_add_right {a b : R} (h : a ≤ b) (c : R) : a + c ≤ b + c := by
  rw [add_comm a c, add_comm b c]
  exact add_le_add_left h c

theorem add_le_add {a b c d : R} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)

theorem neg_le_neg {a b : R} (h : a ≤ b) : -b ≤ -a := by
  have h1 := add_le_add_left h (-a + -b)
  have hL : (-a + -b) + a = -b := by
    calc (-a + -b) + a = (-b + -a) + a := by rw [add_comm (-a) (-b)]
      _ = -b + (-a + a) := add_assoc _ _ _
      _ = -b + 0 := by rw [neg_add_cancel]
      _ = -b := add_zero _
  have hR : (-a + -b) + b = -a := by
    calc (-a + -b) + b = -a + (-b + b) := add_assoc _ _ _
      _ = -a + 0 := by rw [neg_add_cancel]
      _ = -a := add_zero _
  rw [hL, hR] at h1; exact h1

theorem sub_nonneg_iff {a b : R} : 0 ≤ b - a ↔ a ≤ b := by
  constructor
  · intro h
    have h1 := add_le_add_right h a
    rw [zero_add, sub_add_cancel] at h1; exact h1
  · intro h
    have h1 := add_le_add_right h (-a)
    rw [add_neg_cancel, ← sub_eq_add_neg] at h1; exact h1

theorem mul_nonneg {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  revert ha hb
  refine Quotient.inductionOn₂ a b fun x y ha hb ε hε => ?_
  obtain ⟨Bx, hBx, hBxB⟩ := CSeq.bounded x
  obtain ⟨By, hBy, hByB⟩ := CSeq.bounded y
  -- Choose δ > 0 small enough that δ * By + Bx * δ + δ * δ ≤ ε;
  -- specifically δ = min(1, ε / (2 * (Bx + By + 1)))
  let S : Rat := Bx + By + 1
  have hS : 0 < S := by grind
  let δ : Rat := if 1 ≤ ε / (2 * S) then 1 else ε / (2 * S)
  have hδpos : 0 < δ := by
    dsimp only [δ]; split
    · grind
    · exact RatAux.div_pos hε (by grind)
  have hδ1 : δ ≤ 1 := by dsimp only [δ]; split <;> grind
  have hδS : δ * (2 * S) ≤ ε := by
    dsimp only [δ]; split
    · rename_i hle
      have h1 := Rat.mul_le_mul_of_nonneg_right hle (by grind : 0 ≤ 2 * S)
      rw [RatAux.mul_div_cancel (by grind)] at h1; grind
    · rw [RatAux.mul_div_cancel (by grind)]; exact Rat.le_refl
  obtain ⟨N1, hN1⟩ := ha δ hδpos
  obtain ⟨N2, hN2⟩ := hb δ hδpos
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have hx := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have hy := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  simp only [CSeq.const, CSeq.mul] at hx hy ⊢
  have hx' : 0 ≤ x.seq n + δ := by grind
  have hy' : 0 ≤ y.seq n + δ := by grind
  have hp : 0 ≤ (x.seq n + δ) * (y.seq n + δ) := RatAux.mul_nonneg hx' hy'
  have hbx : x.seq n ≤ Bx := Rat.le_trans (RatAux.le_abs_self _) (hBxB n)
  have hby : y.seq n ≤ By := Rat.le_trans (RatAux.le_abs_self _) (hByB n)
  have hexp : (x.seq n + δ) * (y.seq n + δ) = x.seq n * y.seq n + δ * (x.seq n + y.seq n + δ) := by grind
  have hbound : δ * (x.seq n + y.seq n + δ) ≤ δ * (2 * S) := by
    have hinner : x.seq n + y.seq n + δ ≤ 2 * S := by grind
    exact Rat.mul_le_mul_of_nonneg_left hinner (by grind)
  grind

theorem mul_le_mul_of_nonneg_left {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  have h1 : 0 ≤ b - a := sub_nonneg_iff.mpr h
  have h2 : 0 ≤ c * (b - a) := mul_nonneg hc h1
  rw [mul_sub] at h2
  exact sub_nonneg_iff.mp h2

theorem mul_le_mul_of_nonneg_right {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact mul_le_mul_of_nonneg_left h hc

theorem abs_nonneg (a : R) : 0 ≤ abs a := by
  refine Quotient.inductionOn a fun x ε hε => ⟨0, fun n _ => ?_⟩
  simp only [CSeq.const, CSeq.abs]
  have := RatAux.abs_nonneg (x.seq n); grind

theorem abs_zero : abs (0 : R) = 0 := by
  rw [← ofRat_zero, ← ofRat_abs, RatAux.abs_zero]

theorem abs_neg (a : R) : abs (-a) = abs a := by
  refine Quotient.inductionOn a fun x => Quotient.sound fun ε hε => ⟨0, fun n _ => ?_⟩
  simp only [CSeq.abs, CSeq.neg, RatAux.abs_neg, Rat.sub_self, RatAux.abs_zero]; grind

theorem abs_sub_comm (a b : R) : abs (a - b) = abs (b - a) := by
  rw [← neg_sub a b, abs_neg]

theorem abs_add_le (a b : R) : abs (a + b) ≤ abs a + abs b := by
  refine Quotient.inductionOn₂ a b fun x y ε hε => ⟨0, fun n _ => ?_⟩
  simp only [CSeq.abs, CSeq.add]
  have := RatAux.abs_add_le (x.seq n) (y.seq n); grind

theorem abs_sub_le (a b c : R) : abs (a - c) ≤ abs (a - b) + abs (b - c) := by
  have h : a - c = (a - b) + (b - c) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
    calc a + -c = (a + 0) + -c := by rw [add_zero]
      _ = (a + (-b + b)) + -c := by rw [neg_add_cancel]
      _ = ((a + -b) + b) + -c := by rw [← add_assoc]
      _ = (a + -b) + (b + -c) := add_assoc _ _ _
  rw [h]; exact abs_add_le _ _

theorem abs_mul (a b : R) : abs (a * b) = abs a * abs b := by
  refine Quotient.inductionOn₂ a b fun x y => Quotient.sound fun ε hε => ⟨0, fun n _ => ?_⟩
  simp only [CSeq.abs, CSeq.mul, RatAux.abs_mul, Rat.sub_self, RatAux.abs_zero]; grind

theorem le_abs_self (a : R) : a ≤ abs a := by
  refine Quotient.inductionOn a fun x ε hε => ⟨0, fun n _ => ?_⟩
  simp only [CSeq.abs]; have := RatAux.le_abs_self (x.seq n); grind

theorem neg_le_abs_self (a : R) : -a ≤ abs a := by
  rw [← abs_neg]; exact le_abs_self (-a)

theorem abs_le_iff {a b : R} : abs a ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  constructor
  · intro h
    refine ⟨?_, le_trans (le_abs_self a) h⟩
    have h1 := neg_le_neg (le_trans (neg_le_abs_self a) h)
    rw [neg_neg] at h1; exact h1
  · rintro ⟨h1, h2⟩
    revert h1 h2
    refine Quotient.inductionOn₂ a b fun x y h1 h2 ε hε => ?_
    obtain ⟨N1, hN1⟩ := h1 ε hε
    obtain ⟨N2, hN2⟩ := h2 ε hε
    refine ⟨max N1 N2, fun n hn => ?_⟩
    have p1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
    have p2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
    simp only [CSeq.neg, CSeq.abs] at p1 p2 ⊢
    exact (RatAux.abs_le_iff (x.seq n) (y.seq n + ε)).mpr ⟨by grind, by grind⟩

theorem abs_eq_zero_iff {a : R} : abs a = 0 ↔ a = 0 := by
  constructor
  · intro h
    have hle : abs a ≤ 0 := by rw [h]; exact le_refl 0
    have ⟨h1, h2⟩ := abs_le_iff.mp hle
    rw [neg_zero] at h1
    exact le_antisymm h2 h1
  · intro h; subst h; exact abs_zero

theorem eq_zero_of_abs_le_forall_pos {a : R}
    (h : ∀ ε : Rat, 0 < ε → abs a ≤ ofRat ε) : a = 0 := by
  apply abs_eq_zero_iff.mp
  apply le_antisymm _ (abs_nonneg a)
  revert h
  refine Quotient.inductionOn a fun x h ε hε => ?_
  have hε2 := RatAux.half_pos hε
  obtain ⟨N, hN⟩ := h (ε / 2) hε2 (ε / 2) hε2
  refine ⟨N, fun n hn => ?_⟩
  have hn' := hN n hn
  simp only [CSeq.abs, CSeq.const] at hn' ⊢
  have hh := RatAux.half_add_half ε
  grind

theorem le_of_forall_pos_le_add {a b : R}
    (h : ∀ ε : Rat, 0 < ε → a ≤ b + ofRat ε) : a ≤ b := by
  revert h
  refine Quotient.inductionOn₂ a b fun x y h ε hε => ?_
  have hε2 := RatAux.half_pos hε
  obtain ⟨N, hN⟩ := h (ε / 2) hε2 (ε / 2) hε2
  refine ⟨N, fun n hn => ?_⟩
  have hn' := hN n hn
  simp only [CSeq.add, CSeq.const] at hn'
  have hh := RatAux.half_add_half ε
  grind

theorem sq_nonneg (a : R) : 0 ≤ a * a := by
  refine Quotient.inductionOn a fun x ε hε => ⟨0, fun n _ => ?_⟩
  simp only [CSeq.const, CSeq.mul]
  have hsq : 0 ≤ x.seq n * x.seq n := by
    by_cases h : 0 ≤ x.seq n
    · exact RatAux.mul_nonneg h h
    · have hn : 0 ≤ -(x.seq n) := by grind
      have := RatAux.mul_nonneg hn hn; grind
  grind

/-! ### Positivity Witness and Inverses / Square Roots -/

theorem pos_iff_exists_rat (x : CSeq) :
    (0 : R) < mk x ↔ ∃ δ : Rat, 0 < δ ∧ ∃ N : Nat, ∀ n, N ≤ n → δ ≤ x.seq n := by
  constructor
  · rintro ⟨hle, hne⟩
    -- Since mk (const 0) ≠ mk x, there exists ε₀ > 0 s.t. infinitely often |x n| > ε₀
    have hnot : ¬ CSeq.Equiv (CSeq.const 0) x := fun heq => hne (Quotient.sound heq)
    -- Use classical choice to extract witness ε₀ > 0
    have hex : ∃ ε₀ : Rat, 0 < ε₀ ∧ ∀ N, ∃ n, N ≤ n ∧ ε₀ < (x.seq n).abs := by
      apply Classical.byContradiction
      intro hcontra
      apply hnot
      intro ε hε
      have h1 : ¬ (0 < ε ∧ ∀ N, ∃ n, N ≤ n ∧ ε < (x.seq n).abs) := fun h => hcontra ⟨ε, h⟩
      have h2 : ¬ ∀ N, ∃ n, N ≤ n ∧ ε < (x.seq n).abs := fun h => h1 ⟨hε, h⟩
      have h3 : ∃ N, ¬ ∃ n, N ≤ n ∧ ε < (x.seq n).abs := Classical.not_forall.mp h2
      obtain ⟨N, hN⟩ := h3
      refine ⟨N, fun n hn => ?_⟩
      simp only [CSeq.const]
      have h4 : ¬ (ε < (x.seq n).abs) := fun hlt => hN ⟨n, hn, hlt⟩
      have hrew : (0 - x.seq n).abs = (x.seq n).abs := by
        have : (0 : Rat) - x.seq n = -(x.seq n) := by grind
        rw [this, RatAux.abs_neg]
      rw [hrew]; grind
    obtain ⟨ε₀, hε₀, hinf⟩ := hex
    have hε4 : 0 < ε₀ / 4 := RatAux.div_pos hε₀ (by grind)
    obtain ⟨N1, hN1⟩ := x.cauchy (ε₀ / 4) hε4
    obtain ⟨N2, hN2⟩ := hle (ε₀ / 4) hε4
    obtain ⟨m, hm, hmgt⟩ := hinf (max N1 N2)
    have hge1 : N1 ≤ m := Nat.le_trans (Nat.le_max_left _ _) hm
    have hge2 : N2 ≤ m := Nat.le_trans (Nat.le_max_right _ _) hm
    have hxm_low := hN2 m hge2
    simp only [CSeq.const] at hxm_low
    have h4 : ε₀ / 4 + ε₀ / 4 + ε₀ / 4 + ε₀ / 4 = ε₀ := by
      have := RatAux.mul_div_cancel (a := ε₀) (b := 4) (by grind); grind
    have hxm_pos : ε₀ < x.seq m := by
      unfold Rat.abs at hmgt; split at hmgt <;> grind
    refine ⟨ε₀ / 4, hε4, N1, fun n hn => ?_⟩
    have hc := (RatAux.abs_le_iff _ _).mp (hN1 n m hn hge1)
    grind
  · rintro ⟨δ, hδ, N, hN⟩
    refine ⟨?_, ?_⟩
    · intro ε hε
      refine ⟨N, fun n hn => ?_⟩
      simp only [CSeq.const]; have := hN n hn; grind
    · intro heq
      have hev := Quotient.exact heq
      have hδ2 := RatAux.half_pos hδ
      obtain ⟨M, hM⟩ := hev (δ / 2) hδ2
      let k := max N M
      have h1 := hN k (Nat.le_max_left _ _)
      have h2 := (RatAux.abs_le_iff _ _).mp (hM k (Nat.le_max_right _ _))
      simp only [CSeq.const] at h2
      have hh := RatAux.half_add_half δ
      grind

theorem exists_inv_of_pos {a : R} (ha : (0 : R) < a) : ∃ b : R, 0 < b ∧ a * b = 1 := by
  revert ha
  refine Quotient.inductionOn a fun x hx => ?_
  obtain ⟨δ, hδ, N, hN⟩ := (pos_iff_exists_rat x).mp hx
  let invSeq : Nat → Rat := fun n => if n < N then 1 else (x.seq n)⁻¹
  have hcauchy : IsCauchy invSeq := fun ε hε => by
    have hδ2 : 0 < δ * δ := RatAux.mul_pos hδ hδ
    obtain ⟨M, hM⟩ := x.cauchy (ε * (δ * δ)) (RatAux.mul_pos hε hδ2)
    refine ⟨max N M, fun m n hm hn => ?_⟩
    have hmN : N ≤ m := Nat.le_trans (Nat.le_max_left _ _) hm
    have hnN : N ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
    have hnotm : ¬ m < N := by omega
    have hnotn : ¬ n < N := by omega
    simp only [invSeq, hnotm, hnotn, ↓reduceIte]
    have hxm : δ ≤ x.seq m := hN m hmN
    have hxn : δ ≤ x.seq n := hN n hnN
    have hxm0 : x.seq m ≠ 0 := by grind
    have hxn0 : x.seq n ≠ 0 := by grind
    have hdiff : (x.seq m)⁻¹ - (x.seq n)⁻¹ = (x.seq n - x.seq m) * ((x.seq m)⁻¹ * (x.seq n)⁻¹) := by
      have c1 := Rat.mul_inv_cancel (x.seq m) hxm0
      have c2 := Rat.mul_inv_cancel (x.seq n) hxn0
      calc (x.seq m)⁻¹ - (x.seq n)⁻¹
          = (x.seq m)⁻¹ * (x.seq n * (x.seq n)⁻¹) - (x.seq m * (x.seq m)⁻¹) * (x.seq n)⁻¹ := by
              rw [c1, c2]; grind
        _ = (x.seq n - x.seq m) * ((x.seq m)⁻¹ * (x.seq n)⁻¹) := by grind
    rw [hdiff, RatAux.abs_mul, RatAux.abs_mul]
    have him : ((x.seq m)⁻¹).abs = (x.seq m)⁻¹ := by
      have hp := RatAux.inv_pos (by grind : 0 < x.seq m)
      unfold Rat.abs; grind
    have hin : ((x.seq n)⁻¹).abs = (x.seq n)⁻¹ := by
      have hp := RatAux.inv_pos (by grind : 0 < x.seq n)
      unfold Rat.abs; grind
    rw [him, hin]
    have hle_m : (x.seq m)⁻¹ ≤ δ⁻¹ := RatAux.inv_le_inv_of_le hδ hxm
    have hle_n : (x.seq n)⁻¹ ≤ δ⁻¹ := RatAux.inv_le_inv_of_le hδ hxn
    have hprod : (x.seq m)⁻¹ * (x.seq n)⁻¹ ≤ δ⁻¹ * δ⁻¹ := by
      have h1 := Rat.mul_le_mul_of_nonneg_right hle_m (Rat.le_of_lt (RatAux.inv_pos (by grind : 0 < x.seq n)))
      have h2 := Rat.mul_le_mul_of_nonneg_left hle_n (Rat.le_of_lt (RatAux.inv_pos hδ))
      exact Rat.le_trans h1 h2
    have hdist : (x.seq n - x.seq m).abs ≤ ε * (δ * δ) :=
      hM n m (Nat.le_trans (Nat.le_max_right _ _) hn) (Nat.le_trans (Nat.le_max_right _ _) hm)
    have htot := Rat.mul_le_mul_of_nonneg_right hdist (RatAux.mul_nonneg (Rat.le_of_lt (RatAux.inv_pos (by grind : 0 < x.seq m))) (Rat.le_of_lt (RatAux.inv_pos (by grind : 0 < x.seq n))))
    have htot2 := Rat.mul_le_mul_of_nonneg_left hprod (Rat.le_of_lt (RatAux.mul_pos hε hδ2))
    have hcancel : ε * (δ * δ) * (δ⁻¹ * δ⁻¹) = ε := by
      have c := Rat.mul_inv_cancel δ (by grind)
      calc ε * (δ * δ) * (δ⁻¹ * δ⁻¹) = ε * ((δ * δ⁻¹) * (δ * δ⁻¹)) := by grind
        _ = ε * (1 * 1) := by rw [c]
        _ = ε := by grind
    exact Rat.le_trans (Rat.le_trans htot htot2) (by rw [hcancel]; exact Rat.le_refl)
  let y : CSeq := ⟨invSeq, hcauchy⟩
  refine ⟨mk y, ?_, ?_⟩
  · -- Show 0 < mk y
    obtain ⟨B, hB, hBB⟩ := CSeq.bounded x
    apply (pos_iff_exists_rat y).mpr
    refine ⟨B⁻¹, RatAux.inv_pos hB, N, fun n hn => ?_⟩
    have hnot : ¬ n < N := by omega
    simp only [y, invSeq, hnot, ↓reduceIte]
    have hxB : x.seq n ≤ B := Rat.le_trans (RatAux.le_abs_self _) (hBB n)
    exact RatAux.inv_le_inv_of_le (by have := hN n hn; grind) hxB
  · -- Show mk x * mk y = 1
    rw [one_def]
    apply Quotient.sound
    intro ε hε
    refine ⟨N, fun n hn => ?_⟩
    have hnot : ¬ n < N := by omega
    simp only [CSeq.mul, CSeq.const, y, invSeq, hnot, ↓reduceIte]
    have hxm : x.seq n ≠ 0 := by have := hN n hn; grind
    rw [Rat.mul_inv_cancel (x.seq n) hxm, Rat.sub_self, RatAux.abs_zero]; grind

/-! ### Completeness of `R` -/

theorem exists_rat_approx (a : R) (ε : Rat) (hε : 0 < ε) :
    ∃ q : Rat, abs (a - ofRat q) ≤ ofRat ε := by
  revert hε
  refine Quotient.inductionOn a fun x hε => ?_
  obtain ⟨N, hN⟩ := x.cauchy ε hε
  refine ⟨x.seq N, ?_⟩
  intro δ hδ
  refine ⟨N, fun n hn => ?_⟩
  simp only [CSeq.abs, CSeq.add, CSeq.neg, CSeq.const]
  have h1 := hN n N hn (Nat.le_refl N)
  have hrew : x.seq n + -x.seq N = x.seq n - x.seq N := by grind
  rw [hrew]; grind

theorem exists_limit_of_cauchy (f : Nat → R)
    (hf : ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ m n, N ≤ m → N ≤ n → abs (f m - f n) ≤ ofRat ε) :
    ∃ L : R, ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ k, N ≤ k → abs (L - f k) ≤ ofRat ε := by
  have happrox : ∀ k : Nat, ∃ q : Rat, abs (f k - ofRat q) ≤ ofRat (RatAux.halfPow (k + 1)) :=
    fun k => exists_rat_approx (f k) (RatAux.halfPow (k + 1)) (RatAux.halfPow_pos (k + 1))
  let q : Nat → Rat := fun k => Classical.choose (happrox k)
  have hq : ∀ k : Nat, abs (f k - ofRat (q k)) ≤ ofRat (RatAux.halfPow (k + 1)) :=
    fun k => Classical.choose_spec (happrox k)
  have hqc : IsCauchy q := fun ε hε => by
    have hε3 : 0 < ε / 3 := RatAux.div_pos hε (by grind)
    obtain ⟨N1, hN1⟩ := hf (ε / 3) hε3
    obtain ⟨N2, hN2⟩ := RatAux.exists_halfPow_lt hε3
    refine ⟨max N1 N2, fun m n hm hn => ?_⟩
    have hm1 := Nat.le_trans (Nat.le_max_left _ _) hm
    have hn1 := Nat.le_trans (Nat.le_max_left _ _) hn
    have hm2 := Nat.le_trans (Nat.le_max_right _ _) hm
    have hn2 := Nat.le_trans (Nat.le_max_right _ _) hn
    have h1 := hN1 m n hm1 hn1
    have h2 := hq m
    have h3 := hq n
    have hpm : RatAux.halfPow (m + 1) ≤ ε / 3 :=
      Rat.le_trans (RatAux.halfPow_le_of_le (m := N2) (n := m + 1) (by omega)) (Rat.le_of_lt hN2)
    have hpn : RatAux.halfPow (n + 1) ≤ ε / 3 :=
      Rat.le_trans (RatAux.halfPow_le_of_le (m := N2) (n := n + 1) (by omega)) (Rat.le_of_lt hN2)
    have htri : abs (ofRat (q m) - ofRat (q n)) ≤
        abs (ofRat (q m) - f m) + (abs (f m - f n) + abs (f n - ofRat (q n))) :=
      le_trans (abs_sub_le (ofRat (q m)) (f m) (ofRat (q n)))
        (add_le_add_left (abs_sub_le (f m) (f n) (ofRat (q n))) _)
    rw [abs_sub_comm (ofRat (q m)) (f m)] at htri
    have hsum : abs (ofRat (q m) - ofRat (q n)) ≤ ofRat (ε / 3) + (ofRat (ε / 3) + ofRat (ε / 3)) :=
      le_trans htri (add_le_add (le_trans h2 (ofRat_le_iff.mpr hpm))
        (add_le_add h1 (le_trans h3 (ofRat_le_iff.mpr hpn))))
    rw [← ofRat_sub, ← ofRat_abs, ← ofRat_add, ← ofRat_add] at hsum
    have hqle := ofRat_le_iff.mp hsum
    have h3eq : ε / 3 + (ε / 3 + ε / 3) = ε := by
      have := RatAux.mul_div_cancel (a := ε) (b := 3) (by grind); grind
    grind
  let L : R := mk ⟨q, hqc⟩
  refine ⟨L, fun ε hε => ?_⟩
  have hε2 := RatAux.half_pos hε
  obtain ⟨N1, hN1⟩ := hqc (ε / 2) hε2
  obtain ⟨N2, hN2⟩ := RatAux.exists_halfPow_lt hε2
  refine ⟨max N1 N2, fun k hk => ?_⟩
  have hk1 := Nat.le_trans (Nat.le_max_left _ _) hk
  have hk2 := Nat.le_trans (Nat.le_max_right _ _) hk
  have hLq : abs (L - ofRat (q k)) ≤ ofRat (ε / 2) := by
    intro δ hδ
    refine ⟨N1, fun n hn => ?_⟩
    simp only [CSeq.abs, CSeq.add, CSeq.neg, CSeq.const]
    have h1 := hN1 n k hn hk1
    have hrew : q n + -q k = q n - q k := by grind
    rw [hrew]; grind
  have hfk : abs (ofRat (q k) - f k) ≤ ofRat (ε / 2) := by
    rw [abs_sub_comm]
    have hp : RatAux.halfPow (k + 1) ≤ ε / 2 :=
      Rat.le_trans (RatAux.halfPow_le_of_le (m := N2) (n := k + 1) (by omega)) (Rat.le_of_lt hN2)
    exact le_trans (hq k) (ofRat_le_iff.mpr hp)
  have htri := abs_sub_le L (ofRat (q k)) (f k)
  have htot := le_trans htri (add_le_add hLq hfk)
  rw [← ofRat_add, RatAux.half_add_half] at htot
  exact htot

/-! ### Square Root of Positive Reals via Bisection -/

private noncomputable def sqrtStep (a : R) (p : Rat × Rat) : Rat × Rat :=
  let mid := (p.1 + p.2) / 2
  @ite (Rat × Rat) (ofRat (mid * mid) ≤ a) (Classical.propDecidable _) (mid, p.2) (p.1, mid)

private noncomputable def sqrtSeq (a : R) (B : Rat) : Nat → Rat × Rat
  | 0 => (0, B)
  | k + 1 => sqrtStep a (sqrtSeq a B k)

theorem sub_eq_zero_iff {a b : R} : a - b = 0 ↔ a = b := by
  constructor
  · intro h
    calc a = (a - b) + b := (sub_add_cancel a b).symm
      _ = 0 + b := by rw [h]
      _ = b := zero_add b
  · intro h; subst h; exact sub_self a

theorem exists_sqrt_of_pos {a : R} (ha : (0 : R) < a) : ∃ y : R, 0 < y ∧ y * y = a := by
  -- Find an upper bound B : Rat with 1 ≤ B and a ≤ ofRat B
  have hexB : ∃ B : Rat, 1 ≤ B ∧ a ≤ ofRat B := by
    revert ha
    refine Quotient.inductionOn a fun x _ => ?_
    obtain ⟨M, hMpos, hMB⟩ := CSeq.bounded x
    let B : Rat := if 1 ≤ M then M else 1
    refine ⟨B, by dsimp only [B]; split <;> grind, fun ε hε => ⟨0, fun n _ => ?_⟩⟩
    simp only [CSeq.const]
    have h1 := Rat.le_trans (RatAux.le_abs_self (x.seq n)) (hMB n)
    have h2 : M ≤ B := by dsimp only [B]; split <;> grind
    grind
  obtain ⟨B, hB1, haB⟩ := hexB
  have haB2 : a ≤ ofRat (B * B) := by
    apply le_trans haB
    apply ofRat_le_iff.mpr
    have := Rat.mul_le_mul_of_nonneg_left hB1 (by grind : 0 ≤ B)
    grind
  have hinv : ∀ k : Nat,
      0 ≤ (sqrtSeq a B k).1 ∧ (sqrtSeq a B k).1 ≤ (sqrtSeq a B k).2 ∧
      (sqrtSeq a B k).2 - (sqrtSeq a B k).1 = B * RatAux.halfPow k ∧
      ofRat ((sqrtSeq a B k).1 * (sqrtSeq a B k).1) ≤ a ∧ a ≤ ofRat ((sqrtSeq a B k).2 * (sqrtSeq a B k).2) := by
    intro k
    induction k with
    | zero =>
      simp only [sqrtSeq, RatAux.halfPow]
      refine ⟨Rat.le_refl, by grind, by grind, ?_, haB2⟩
      have h0 : (0 : Rat) * 0 = 0 := by grind
      rw [h0, ofRat_zero]; exact ha.1
    | succ j ih =>
      obtain ⟨h0, hle, hgap, hlo, hhi⟩ := ih
      simp only [sqrtSeq, sqrtStep]
      let mid := ((sqrtSeq a B j).1 + (sqrtSeq a B j).2) / 2
      have hmid_lo : (sqrtSeq a B j).1 ≤ mid := by
        have hh := RatAux.half_add_half ((sqrtSeq a B j).1 + (sqrtSeq a B j).2)
        grind
      have hmid_hi : mid ≤ (sqrtSeq a B j).2 := by
        have hh := RatAux.half_add_half ((sqrtSeq a B j).1 + (sqrtSeq a B j).2)
        grind
      have hhalf_gap : (sqrtSeq a B j).2 - mid = ((sqrtSeq a B j).2 - (sqrtSeq a B j).1) / 2 := by
        have hh1 := RatAux.half_add_half ((sqrtSeq a B j).1 + (sqrtSeq a B j).2)
        have hh2 := RatAux.half_add_half ((sqrtSeq a B j).2 - (sqrtSeq a B j).1)
        grind
      have hhalf_gap2 : mid - (sqrtSeq a B j).1 = ((sqrtSeq a B j).2 - (sqrtSeq a B j).1) / 2 := by
        have hh1 := RatAux.half_add_half ((sqrtSeq a B j).1 + (sqrtSeq a B j).2)
        have hh2 := RatAux.half_add_half ((sqrtSeq a B j).2 - (sqrtSeq a B j).1)
        grind
      have hgap_succ : ((sqrtSeq a B j).2 - (sqrtSeq a B j).1) / 2 = B * RatAux.halfPow (j + 1) := by
        rw [hgap, RatAux.halfPow, Rat.div_def, Rat.div_def, Rat.mul_assoc]
      by_cases hc : ofRat (mid * mid) ≤ a
      · simp only [mid] at hc ⊢
        simp only [hc, ↓reduceIte]
        exact ⟨Rat.le_trans h0 hmid_lo, hmid_hi, by rw [hhalf_gap, hgap_succ], trivial, hhi⟩
      · simp only [mid] at hc ⊢
        simp only [hc, ↓reduceIte]
        have hge : a ≤ ofRat (mid * mid) := by
          let q : Rat := mid * mid
          have hnot_q : ¬ (ofRat q ≤ a) := hc
          revert hnot_q
          refine Quotient.inductionOn a fun x hnot => ?_
          intro δ hδ
          have hex : ∃ ε₀ : Rat, 0 < ε₀ ∧ ∀ N, ∃ n, N ≤ n ∧ x.seq n + ε₀ < q := by
            apply Classical.byContradiction
            intro hcon
            apply hnot
            intro ε hε
            have h1 : ¬ ∀ N, ∃ n, N ≤ n ∧ x.seq n + ε < q :=
              fun h => hcon ⟨ε, hε, h⟩
            obtain ⟨N, hN⟩ := Classical.not_forall.mp h1
            refine ⟨N, fun n hn => ?_⟩
            simp only [CSeq.const]
            have h2 : ¬ (x.seq n + ε < q) := fun hlt => hN ⟨n, hn, hlt⟩
            grind
          obtain ⟨ε₀, hε₀, hinf⟩ := hex
          obtain ⟨N1, hN1⟩ := x.cauchy (δ / 2) (RatAux.half_pos hδ)
          obtain ⟨m, hm, hmlt⟩ := hinf N1
          refine ⟨N1, fun n hn => ?_⟩
          simp only [CSeq.const]
          have hnm := (RatAux.abs_le_iff _ _).mp (hN1 n m hn hm)
          have hh := RatAux.half_add_half δ
          grind
        exact ⟨h0, hmid_lo, by rw [hhalf_gap2, hgap_succ], hlo, hge⟩
  have hmono : ∀ m n, m ≤ n → (sqrtSeq a B m).1 ≤ (sqrtSeq a B n).1 ∧ (sqrtSeq a B n).2 ≤ (sqrtSeq a B m).2 := by
    intro m n hmn
    induction hmn with
    | refl => exact ⟨Rat.le_refl, Rat.le_refl⟩
    | @step k _ ih =>
      obtain ⟨hlo_m, hhi_m⟩ := ih
      obtain ⟨_, h12, _, _, _⟩ := hinv k
      simp only [sqrtSeq, sqrtStep]
      have hmid_lo : (sqrtSeq a B k).1 ≤ ((sqrtSeq a B k).1 + (sqrtSeq a B k).2) / 2 := by
        have := RatAux.half_add_half ((sqrtSeq a B k).1 + (sqrtSeq a B k).2); grind
      have hmid_hi : ((sqrtSeq a B k).1 + (sqrtSeq a B k).2) / 2 ≤ (sqrtSeq a B k).2 := by
        have := RatAux.half_add_half ((sqrtSeq a B k).1 + (sqrtSeq a B k).2); grind
      split
      · exact ⟨Rat.le_trans hlo_m hmid_lo, hhi_m⟩
      · exact ⟨hlo_m, Rat.le_trans hmid_hi hhi_m⟩
  have hlo_c : IsCauchy (fun k => (sqrtSeq a B k).1) := fun ε hε => by
    have hεB := RatAux.div_pos hε (by grind : 0 < B)
    obtain ⟨N, hN⟩ := RatAux.exists_halfPow_lt hεB
    refine ⟨N, fun m n hm hn => ?_⟩
    have hBound : ∀ k, N ≤ k → (sqrtSeq a B N).1 ≤ (sqrtSeq a B k).1 ∧ (sqrtSeq a B k).1 ≤ (sqrtSeq a B N).2 := by
      intro k hk
      exact ⟨(hmono N k hk).1, Rat.le_trans (hinv k).2.1 (hmono N k hk).2⟩
    have hm' := hBound m hm
    have hn' := hBound n hn
    have hgapN := (hinv N).2.2.1
    have hlt := Rat.mul_lt_mul_of_pos_left hN (by grind : 0 < B)
    have hmul : B * (ε / B) = ε := by rw [Rat.mul_comm, RatAux.mul_div_cancel (by grind)]
    rw [hmul] at hlt
    exact (RatAux.abs_le_iff _ _).mpr ⟨by grind, by grind⟩
  let y : R := mk ⟨fun k => (sqrtSeq a B k).1, hlo_c⟩
  have hyy : y * y = a := by
    apply sub_eq_zero_iff.mp
    apply eq_zero_of_abs_le_forall_pos
    intro ε hε
    have hε2B := RatAux.div_pos hε (RatAux.mul_pos (RatAux.mul_pos (by grind : (0 : Rat) < 2) (by grind : 0 < B)) (by grind : 0 < B))
    obtain ⟨N, hN⟩ := RatAux.exists_halfPow_lt hε2B
    have hlo_le_y : ofRat (sqrtSeq a B N).1 ≤ y := fun δ hδ =>
      ⟨N, fun k hk => by simp only [CSeq.const]; have := (hmono N k hk).1; grind⟩
    have hy_le_hi : y ≤ ofRat (sqrtSeq a B N).2 := fun δ hδ =>
      ⟨N, fun k hk => by
        simp only [CSeq.const]
        have := Rat.le_trans (hinv k).2.1 (hmono N k hk).2; grind⟩
    have hlo0 : (0 : R) ≤ ofRat (sqrtSeq a B N).1 := ofRat_le_iff.mpr (hinv N).1
    have hy0 : (0 : R) ≤ y := le_trans hlo0 hlo_le_y
    have hhi0 : (0 : R) ≤ ofRat (sqrtSeq a B N).2 := le_trans hy0 hy_le_hi
    have hy2_lo : ofRat ((sqrtSeq a B N).1 * (sqrtSeq a B N).1) ≤ y * y := by
      rw [ofRat_mul]
      exact le_trans (mul_le_mul_of_nonneg_left hlo_le_y hlo0) (mul_le_mul_of_nonneg_right hlo_le_y hy0)
    have hy2_hi : y * y ≤ ofRat ((sqrtSeq a B N).2 * (sqrtSeq a B N).2) := by
      rw [ofRat_mul]
      exact le_trans (mul_le_mul_of_nonneg_left hy_le_hi hy0) (mul_le_mul_of_nonneg_right hy_le_hi hhi0)
    have ha_lo := (hinv N).2.2.2.1
    have ha_hi := (hinv N).2.2.2.2
    have hdiff : (sqrtSeq a B N).2 * (sqrtSeq a B N).2 - (sqrtSeq a B N).1 * (sqrtSeq a B N).1 ≤ ε := by
      have hhiB : (sqrtSeq a B N).2 ≤ B := (hmono 0 N (Nat.zero_le N)).2
      have hlo_hi : (sqrtSeq a B N).1 + (sqrtSeq a B N).2 ≤ 2 * B := by
        have := (hinv N).2.1; grind
      have hgap := (hinv N).2.2.1
      have hfac : (sqrtSeq a B N).2 * (sqrtSeq a B N).2 - (sqrtSeq a B N).1 * (sqrtSeq a B N).1 =
          ((sqrtSeq a B N).1 + (sqrtSeq a B N).2) * ((sqrtSeq a B N).2 - (sqrtSeq a B N).1) := by grind
      rw [hfac, hgap]
      have hB0 : (0 : Rat) ≤ B := by grind
      have h1 := Rat.mul_le_mul_of_nonneg_right hlo_hi (RatAux.mul_nonneg hB0 (Rat.le_of_lt (RatAux.halfPow_pos N)))
      have h2B2pos : 0 < 2 * B * B := RatAux.mul_pos (RatAux.mul_pos (by grind : (0 : Rat) < 2) (by grind : 0 < B)) (by grind : 0 < B)
      have h2 := Rat.mul_lt_mul_of_pos_left hN h2B2pos
      have h3 : (2 * B * B) * (ε / (2 * B * B)) = ε := by
        have hne : (2 * B * B) ≠ 0 := fun heq => by
          rw [heq] at h2B2pos; grind
        rw [Rat.mul_comm, RatAux.mul_div_cancel hne]
      rw [h3] at h2
      have h4 : 2 * B * (B * RatAux.halfPow N) = 2 * B * B * RatAux.halfPow N := by grind
      have h5 : ((sqrtSeq a B N).1 + (sqrtSeq a B N).2) * (B * RatAux.halfPow N) ≤ 2 * B * B * RatAux.halfPow N := by
        rw [← h4]; exact h1
      exact Rat.le_trans h5 (Rat.le_of_lt h2)
    apply abs_le_iff.mpr
    constructor
    · have h1 : a - y * y ≤ ofRat ((sqrtSeq a B N).2 * (sqrtSeq a B N).2) - ofRat ((sqrtSeq a B N).1 * (sqrtSeq a B N).1) :=
        add_le_add ha_hi (neg_le_neg hy2_lo)
      rw [← ofRat_sub] at h1
      have h2 : a - y * y ≤ ofRat ε := le_trans h1 (ofRat_le_iff.mpr hdiff)
      have h3 := neg_le_neg h2
      rw [neg_sub] at h3; exact h3
    · have h1 : y * y - a ≤ ofRat ((sqrtSeq a B N).2 * (sqrtSeq a B N).2) - ofRat ((sqrtSeq a B N).1 * (sqrtSeq a B N).1) :=
        add_le_add hy2_hi (neg_le_neg ha_lo)
      rw [← ofRat_sub] at h1
      exact le_trans h1 (ofRat_le_iff.mpr hdiff)
  refine ⟨y, ?_, hyy⟩
  have hy0 : (0 : R) ≤ y := by
    rw [zero_def]
    intro δ hδ
    exact ⟨0, fun k _ => by simp only [CSeq.const]; have := (hinv k).1; grind⟩
  refine ⟨hy0, fun heq => ?_⟩
  have ha0 : a = 0 := by rw [← hyy, ← heq, mul_zero]
  exact ha.2 ha0.symm

end R

end PIDeletionCode
