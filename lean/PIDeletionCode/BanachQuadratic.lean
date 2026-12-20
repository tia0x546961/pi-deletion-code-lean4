import PIDeletionCode.QuantumCode

/-!
# Pure-Algebraic Krawczyk / Banach Fixed-Point Theorem for Quadratic Systems

Proves exact root existence over `R` for any `N`-dimensional quadratic system
`F : (Fin N → R) → (Fin N → R)` given rational Krawczyk / Banach certification bounds:
- residual bound `‖M F(v₀)‖_∞ ≤ δ / 2`,
- contraction bound `‖I - M J₀‖_∞ + 2 δ ‖|M| q‖_∞ ≤ 1 / 2`,
- right-inverse invertibility bound `‖I - J₀ M‖_∞ ≤ ρ < 1`.

Requires no calculus, Fréchet derivatives, or determinant theory—only elementary
algebra, geometric Cauchy sequences, and completeness of `R`.
-/

namespace PIDeletionCode

/-! ## Auxiliary Order and Finite-Maximum Helpers on `R` -/

theorem R.le_total (a b : R) : a ≤ b ∨ b ≤ a := by
  by_cases h : a ≤ b
  · exact Or.inl h
  · right
    revert h
    refine Quotient.inductionOn₂ a b fun x y hnot => ?_
    intro δ hδ
    have hex : ∃ ε₀ : Rat, 0 < ε₀ ∧ ∀ N, ∃ n, N ≤ n ∧ y.seq n + ε₀ < x.seq n := by
      apply Classical.byContradiction
      intro hcon
      apply hnot
      intro ε hε
      have h1 : ¬ ∀ N, ∃ n, N ≤ n ∧ y.seq n + ε < x.seq n := fun h => hcon ⟨ε, hε, h⟩
      obtain ⟨N, hN⟩ := Classical.not_forall.mp h1
      refine ⟨N, fun n hn => ?_⟩
      have h2 : ¬ (y.seq n + ε < x.seq n) := fun hlt => hN ⟨n, hn, hlt⟩
      grind
    obtain ⟨ε₀, hε₀, hinf⟩ := hex
    have hδ4 : 0 < δ / 4 := RatAux.div_pos hδ (by grind)
    obtain ⟨Nx, hNx⟩ := x.cauchy (δ / 4) hδ4
    obtain ⟨Ny, hNy⟩ := y.cauchy (δ / 4) hδ4
    obtain ⟨m, hm, hmlt⟩ := hinf (max Nx Ny)
    have hmx := Nat.le_trans (Nat.le_max_left _ _) hm
    have hmy := Nat.le_trans (Nat.le_max_right _ _) hm
    refine ⟨max Nx Ny, fun n hn => ?_⟩
    have hnx := (RatAux.abs_le_iff _ _).mp (hNx n m (Nat.le_trans (Nat.le_max_left _ _) hn) hmx)
    have hny := (RatAux.abs_le_iff _ _).mp (hNy n m (Nat.le_trans (Nat.le_max_right _ _) hn) hmy)
    have h4 : δ / 4 + δ / 4 + δ / 4 + δ / 4 = δ := by
      have := RatAux.mul_div_cancel (a := δ) (b := 4) (by grind); grind
    grind

theorem exists_fin_max {N : Nat} (f : Fin N → R) (hnn : ∀ i, (0 : R) ≤ f i) :
    ∃ M : R, 0 ≤ M ∧ (∀ i, f i ≤ M) ∧ (M = 0 ∨ ∃ i, M = f i) := by
  induction N with
  | zero => exact ⟨0, R.le_refl 0, fun i => Fin.elim0 i, Or.inl rfl⟩
  | succ k ih =>
    obtain ⟨M, hM0, hMle, hMw⟩ := ih (fun i => f i.castSucc) (fun i => hnn i.castSucc)
    let x := f (Fin.last k)
    rcases R.le_total M x with hle | hge
    · refine ⟨x, hnn (Fin.last k), ?_, Or.inr ⟨Fin.last k, rfl⟩⟩
      intro i
      by_cases hi : i.val < k
      · have heq : (⟨i.val, hi⟩ : Fin k).castSucc = i := Fin.ext rfl
        rw [← heq]; exact R.le_trans (hMle ⟨i.val, hi⟩) hle
      · have hil : i = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
        rw [hil]; exact R.le_refl _
    · refine ⟨M, hM0, ?_, ?_⟩
      · intro i
        by_cases hi : i.val < k
        · have heq : (⟨i.val, hi⟩ : Fin k).castSucc = i := Fin.ext rfl
          rw [← heq]; exact hMle ⟨i.val, hi⟩
        · have hil : i = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
          rw [hil]; exact hge
      · rcases hMw with rfl | ⟨j, hj⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨j.castSucc, hj⟩

/-- Kronecker delta `δ_{i, j}` in `R`. -/
def kroneckerR {N : Nat} (i j : Fin N) : R :=
  if i = j then 1 else 0

theorem sumFin_kronecker_mul {N : Nat} (i : Fin N) (v : Fin N → R) :
    sumFin (fun k : Fin N => kroneckerR i k * v k) = v i := by
  induction N with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    change sumFin (fun k : Fin m => kroneckerR i k.castSucc * v k.castSucc) +
        kroneckerR i (Fin.last m) * v (Fin.last m) = v i
    by_cases hi : i = Fin.last m
    · rw [hi]
      have hne : ∀ k : Fin m, (Fin.last m : Fin (m + 1)) ≠ k.castSucc := fun k h => by
        have := congrArg Fin.val h; simp [Fin.last, Fin.castSucc] at this; omega
      have h0 : sumFin (fun k : Fin m => kroneckerR (Fin.last m) k.castSucc * v k.castSucc) = 0 := by
        rw [← sumFin_zero m]
        apply sumFin_congr; intro k
        simp only [kroneckerR, hne k, ↓reduceIte, R.zero_mul]
      rw [h0, R.zero_add]
      simp only [kroneckerR, ↓reduceIte, R.one_mul]
    · have hilt : i.val < m := by
        have := i.isLt; have : i.val ≠ m := fun h => hi (Fin.ext h); omega
      let i' : Fin m := ⟨i.val, hilt⟩
      have hlast : kroneckerR i (Fin.last m) = 0 := by simp [kroneckerR, hi]
      rw [hlast, R.zero_mul, R.add_zero]
      have hbody : sumFin (fun k : Fin m => kroneckerR i k.castSucc * v k.castSucc) =
          sumFin (fun k : Fin m => kroneckerR i' k * v k.castSucc) := by
        apply sumFin_congr; intro k
        have heq : i = k.castSucc ↔ i' = k := by
          constructor
          · intro h; apply Fin.ext; have := congrArg Fin.val h; simp [i', Fin.castSucc] at this ⊢; exact this
          · intro h; apply Fin.ext; have := congrArg Fin.val h; simp [i', Fin.castSucc] at this ⊢; exact this
        unfold kroneckerR
        by_cases hc : i' = k
        · simp only [heq.mpr hc, hc, ↓reduceIte]
        · simp only [show i ≠ k.castSucc from fun h => hc (heq.mp h), hc, ↓reduceIte]
      rw [hbody, ih i' (fun k => v k.castSucc)]
      congr 1

theorem eq_zero_of_pos_mul_le_zero {c x : R} (hc : 0 < c) (hx : 0 ≤ x) (hcx : c * x ≤ 0) :
    x = 0 := by
  obtain ⟨invc, hinvc_pos, hcinv⟩ := R.exists_inv_of_pos hc
  have h1 := R.mul_le_mul_of_nonneg_left hcx hinvc_pos.1
  rw [R.mul_zero, ← R.mul_assoc, R.mul_comm invc c, hcinv, R.one_mul] at h1
  exact R.le_antisymm h1 hx

/-! ## Product Difference Identity (No Calculus Required) -/

/-- Exact algebraic quadratic expansion of a single product `u_p * u_q - u'_p * u'_q`
around base point `(u0_p, u0_q)`. -/
theorem prod_diff_identity (u0p u0q up uq up' uq' : R) :
    (up * uq - up' * uq') - (u0p * (uq - uq') + u0q * (up - up')) =
    (up - u0p) * (uq - uq') + (uq' - u0q) * (up - up') := by
  simp only [R.mul_sub, R.sub_mul]
  simp only [R.sub_eq_add_neg, R.neg_add, R.neg_neg]
  -- Reduce to a purely additive identity of 6 signed terms
  have h1 : up * uq + -(up' * uq') + (-(u0p * uq) + u0p * uq' + (-(u0q * up) + u0q * up')) =
      (up * uq + -(up * uq') + -(u0p * uq) + u0p * uq') +
      (uq' * up + -(uq' * up') + -(u0q * up) + u0q * up') := by
    have hc : up * uq' = uq' * up := R.mul_comm up uq'
    have hd : up' * uq' = uq' * up' := R.mul_comm up' uq'
    rw [hc, hd]
    -- Use repeated associativity/commutativity to cancel `-(uq' * up) + uq' * up`
    have hcancel : ∀ a b c d e f g : R,
        (a + -g + c + d) + (g + b + e + f) = a + b + (c + d + (e + f)) := fun a b c d e f g => by
      calc (a + -g + c + d) + (g + b + e + f)
          = ((a + -g) + (c + d)) + ((g + b) + (e + f)) := by
              rw [R.add_assoc (a + -g) c d, R.add_assoc (g + b) e f]
        _ = ((a + -g) + (g + b)) + ((c + d) + (e + f)) := by
              rw [R.add_assoc (a + -g), ← R.add_assoc (c + d), R.add_comm (c + d) (g + b),
                  R.add_assoc (g + b), ← R.add_assoc (a + -g)]
        _ = (a + b) + ((c + d) + (e + f)) := by
              congr 1
              calc (a + -g) + (g + b) = a + (-g + (g + b)) := R.add_assoc _ _ _
                _ = a + ((-g + g) + b) := by rw [← R.add_assoc (-g) g b]
                _ = a + (0 + b) := by rw [R.neg_add_cancel]
                _ = a + b := by rw [R.zero_add]
    rw [hcancel]
  rw [h1]
  simp only [R.add_assoc]
  have hsw : ∀ a b c : R, a + (b + c) = b + (a + c) := fun a b c => by
    rw [← R.add_assoc, R.add_comm a b, R.add_assoc]
  rw [hsw (-(up * uq')) (-(u0p * uq)), hsw (-(uq' * up')) (-(u0q * up))]

/-- Absolute value bound for a single product difference when both points lie in `B_∞(u0, δ)`
and are at `ℓ_∞`-distance at most `η`. -/
theorem prod_diff_rem_bound {u0p u0q up uq up' uq' δ η : R}
    (hp : (up - u0p).abs ≤ δ) (hq' : (uq' - u0q).abs ≤ δ)
    (hdp : (up - up').abs ≤ η) (hdq : (uq - uq').abs ≤ η) (hδ : 0 ≤ δ) :
    ((up * uq - up' * uq') - (u0p * (uq - uq') + u0q * (up - up'))).abs ≤
      (δ + δ) * η := by
  rw [prod_diff_identity]
  have h1 := R.abs_add_le ((up - u0p) * (uq - uq')) ((uq' - u0q) * (up - up'))
  rw [R.abs_mul, R.abs_mul] at h1
  have hm1 : (up - u0p).abs * (uq - uq').abs ≤ δ * η :=
    R.le_trans (R.mul_le_mul_of_nonneg_right hp (R.abs_nonneg _))
               (R.mul_le_mul_of_nonneg_left hdq hδ)
  have hm2 : (uq' - u0q).abs * (up - up').abs ≤ δ * η :=
    R.le_trans (R.mul_le_mul_of_nonneg_right hq' (R.abs_nonneg _))
               (R.mul_le_mul_of_nonneg_left hdp hδ)
  rw [R.add_mul]
  exact R.le_trans h1 (R.add_le_add hm1 hm2)

/-! ## Krawczyk / Banach Fixed-Point Theorem -/

/-- Picard iteration `x_{k+1} = T(x_k)` starting from `v0`. -/
def picardSeq {α : Type} (T : α → α) (v0 : α) : Nat → α
  | 0 => v0
  | k + 1 => T (picardSeq T v0 k)

/-- **Main Exact Existence Theorem (Krawczyk / Banach Fixed-Point):**
If a map `F : (Fin N → R) → (Fin N → R)` satisfies the quadratic remainder bound `hQuad`
around `v0` on the closed `ℓ_∞`-ball `B(v0, δ)` with Jacobian `J0`, and the three
Krawczyk inequalities `hEps`, `hContr`, `hRight` hold for rational preconditioner `M`,
then there exists an **exact real root** `v* : Fin N → R` with `∀ i, F v* i = 0`
and `∀ p, |v* p - ofRat (v0 p)| ≤ ofRat δ`. -/
theorem exists_exact_root_of_krawczyk {N : Nat}
    (F : (Fin N → R) → (Fin N → R))
    (J0 : Fin N → Fin N → R)
    (v0 : Fin N → Rat)
    (M : Fin N → Fin N → Rat)
    (qBound : Fin N → Rat)
    (δ : Rat) (hδ : 0 < δ)
    (hQuad : ∀ (i : Fin N) (v w : Fin N → R) (η : R),
      (∀ p, (v p - R.ofRat (v0 p)).abs ≤ R.ofRat δ) →
      (∀ p, (w p - R.ofRat (v0 p)).abs ≤ R.ofRat δ) →
      0 ≤ η → (∀ p, (v p - w p).abs ≤ η) →
      ((F v i - F w i) - sumFin (fun k => J0 i k * (v k - w k))).abs ≤
        R.ofRat (2 * δ) * R.ofRat (qBound i) * η)
    (hEps : ∀ r : Fin N,
      (sumFin (fun i => R.ofRat (M r i) * F (fun p => R.ofRat (v0 p)) i)).abs ≤ R.ofRat (δ / 2))
    (hContr : ∀ r : Fin N,
      sumFin (fun k => (kroneckerR r k - sumFin (fun i => R.ofRat (M r i) * J0 i k)).abs) +
      R.ofRat (2 * δ) * sumFin (fun i => R.ofRat (M r i).abs * R.ofRat (qBound i)) ≤ R.ofRat (1 / 2))
    (hRight : ∃ ρ : Rat, ρ < 1 ∧ ∀ i : Fin N,
      sumFin (fun k => (kroneckerR i k - sumFin (fun j => J0 i j * R.ofRat (M j k))).abs) ≤ R.ofRat ρ) :
    ∃ v : Fin N → R, (∀ p, (v p - R.ofRat (v0 p)).abs ≤ R.ofRat δ) ∧ ∀ i, F v i = 0 := by
  let v0R : Fin N → R := fun p => R.ofRat (v0 p)
  let T : (Fin N → R) → (Fin N → R) := fun v r => v r - sumFin (fun i => R.ofRat (M r i) * F v i)
  -- Step 1: Contraction estimate on `B_∞(v0, δ)`
  have hT_contr : ∀ (v w : Fin N → R) (η : R),
      (∀ p, (v p - v0R p).abs ≤ R.ofRat δ) →
      (∀ p, (w p - v0R p).abs ≤ R.ofRat δ) →
      0 ≤ η → (∀ p, (v p - w p).abs ≤ η) →
      ∀ r : Fin N, (T v r - T w r).abs ≤ R.ofRat (1 / 2) * η := by
    intro v w η hv hw hη hvw r
    -- Rewrite `T v r - T w r = ∑_k (δ_{r,k} - (M J0)_{r,k})(v_k - w_k) - ∑_i M_{r,i} rem_i`
    let rem : Fin N → R := fun i => (F v i - F w i) - sumFin (fun k => J0 i k * (v k - w k))
    have hsplit : T v r - T w r =
        sumFin (fun k => (kroneckerR r k - sumFin (fun i => R.ofRat (M r i) * J0 i k)) * (v k - w k)) -
        sumFin (fun i => R.ofRat (M r i) * rem i) := by
      have hsubT : T v r - T w r = (v r - w r) - sumFin (fun i => R.ofRat (M r i) * (F v i - F w i)) := by
        simp only [T]
        have hsum : sumFin (fun i => R.ofRat (M r i) * (F v i - F w i)) =
            sumFin (fun i => R.ofRat (M r i) * F v i) - sumFin (fun i => R.ofRat (M r i) * F w i) := by
          rw [← sumFin_sub]; apply sumFin_congr; intro i; rw [R.mul_sub]
        rw [hsum]
        simp only [R.sub_eq_add_neg, R.neg_add, R.neg_neg]
        rw [R.add_assoc (v r), ← R.add_assoc (-sumFin fun i => R.ofRat (M r i) * F v i),
            R.add_comm (-sumFin fun i => R.ofRat (M r i) * F v i) (-w r),
            R.add_assoc (-w r), ← R.add_assoc (v r)]
      rw [hsubT]
      have hvr : v r - w r = sumFin (fun k => kroneckerR r k * (v k - w k)) :=
        (sumFin_kronecker_mul r (fun k => v k - w k)).symm
      have hMlin : sumFin (fun i => R.ofRat (M r i) * (F v i - F w i)) =
          sumFin (fun k => sumFin (fun i => R.ofRat (M r i) * J0 i k) * (v k - w k)) +
          sumFin (fun i => R.ofRat (M r i) * rem i) := by
        have hF : ∀ i, F v i - F w i = sumFin (fun k => J0 i k * (v k - w k)) + rem i := fun i => by
          simp only [rem, R.sub_eq_add_neg]
          rw [R.add_comm (sumFin _), R.add_assoc, R.neg_add_cancel, R.add_zero]
        have h1 : sumFin (fun i => R.ofRat (M r i) * (F v i - F w i)) =
            sumFin (fun i => R.ofRat (M r i) * sumFin (fun k => J0 i k * (v k - w k))) +
            sumFin (fun i => R.ofRat (M r i) * rem i) := by
          rw [← sumFin_add]; apply sumFin_congr; intro i; rw [hF i, R.mul_add]
        rw [h1]; congr 1
        have h2 : sumFin (fun i => R.ofRat (M r i) * sumFin (fun k => J0 i k * (v k - w k))) =
            sumFin (fun i => sumFin (fun k => R.ofRat (M r i) * J0 i k * (v k - w k))) := by
          apply sumFin_congr; intro i; rw [← sumFin_mul_left]
          apply sumFin_congr; intro k; rw [R.mul_assoc]
        rw [h2, sumFin_swap]
        apply sumFin_congr; intro k; rw [sumFin_mul_right]
      rw [hvr, hMlin]
      have hsub1 : sumFin (fun k => kroneckerR r k * (v k - w k)) -
          (sumFin (fun k => sumFin (fun i => R.ofRat (M r i) * J0 i k) * (v k - w k)) +
           sumFin (fun i => R.ofRat (M r i) * rem i)) =
          (sumFin (fun k => kroneckerR r k * (v k - w k)) -
           sumFin (fun k => sumFin (fun i => R.ofRat (M r i) * J0 i k) * (v k - w k))) -
          sumFin (fun i => R.ofRat (M r i) * rem i) := by
        simp only [R.sub_eq_add_neg, R.neg_add, R.add_assoc]
      rw [hsub1]; congr 1
      rw [← sumFin_sub]; apply sumFin_congr; intro k; rw [R.sub_mul]
    rw [hsplit]
    have htri : (sumFin (fun k => (kroneckerR r k - sumFin (fun i => R.ofRat (M r i) * J0 i k)) * (v k - w k)) -
        sumFin (fun i => R.ofRat (M r i) * rem i)).abs ≤
        (sumFin (fun k => (kroneckerR r k - sumFin (fun i => R.ofRat (M r i) * J0 i k)) * (v k - w k))).abs +
        (sumFin (fun i => R.ofRat (M r i) * rem i)).abs := by
      rw [R.sub_eq_add_neg]
      exact R.le_trans (R.abs_add_le _ _) (by rw [R.abs_neg]; exact R.le_refl _)
    have hpart1 : (sumFin (fun k => (kroneckerR r k - sumFin (fun i => R.ofRat (M r i) * J0 i k)) * (v k - w k))).abs ≤
        sumFin (fun k => (kroneckerR r k - sumFin (fun i => R.ofRat (M r i) * J0 i k)).abs) * η := by
      apply R.le_trans (sumFin_abs_le _)
      rw [← sumFin_mul_right]
      apply sumFin_le_sumFin; intro k
      rw [R.abs_mul]
      exact R.mul_le_mul_of_nonneg_left (hvw k) (R.abs_nonneg _)
    have hpart2 : (sumFin (fun i => R.ofRat (M r i) * rem i)).abs ≤
        (R.ofRat (2 * δ) * sumFin (fun i => R.ofRat (M r i).abs * R.ofRat (qBound i))) * η := by
      apply R.le_trans (sumFin_abs_le _)
      rw [← sumFin_mul_left, ← sumFin_mul_right]
      apply sumFin_le_sumFin; intro i
      rw [R.abs_mul, ← R.ofRat_abs]
      have hqi := hQuad i v w η hv hw hη hvw
      have h1 := R.mul_le_mul_of_nonneg_left hqi (R.ofRat_le_iff.mpr (RatAux.abs_nonneg (M r i)))
      have hrearr : R.ofRat (M r i).abs * (R.ofRat (2 * δ) * R.ofRat (qBound i) * η) =
          R.ofRat (2 * δ) * (R.ofRat (M r i).abs * R.ofRat (qBound i)) * η := by
        rw [← R.mul_assoc, ← R.mul_assoc, ← R.mul_assoc (R.ofRat (2 * δ))]
        congr 1
        rw [R.mul_comm (R.ofRat (M r i).abs) (R.ofRat (2 * δ)), R.mul_assoc]
      rw [hrearr] at h1; exact h1
    have htot := R.le_trans htri (R.add_le_add hpart1 hpart2)
    rw [← R.add_mul] at htot
    exact R.le_trans htot (R.mul_le_mul_of_nonneg_right (hContr r) hη)
  -- Step 2: Self-map `T : B(v0, δ) → B(v0, δ)`
  have hT_self : ∀ v : Fin N → R,
      (∀ p, (v p - v0R p).abs ≤ R.ofRat δ) →
      ∀ r : Fin N, (T v r - v0R r).abs ≤ R.ofRat δ := by
    intro v hv r
    have hv0 : ∀ p, (v0R p - v0R p).abs ≤ R.ofRat δ := fun p => by
      rw [R.sub_self, R.abs_zero]; exact R.ofRat_le_iff.mpr (Rat.le_of_lt hδ)
    have h1 := hT_contr v v0R (R.ofRat δ) hv hv0 (R.ofRat_le_iff.mpr (Rat.le_of_lt hδ)) hv r
    have h2 : (T v0R r - v0R r).abs ≤ R.ofRat (δ / 2) := by
      simp only [T]
      have hrew : v0R r - sumFin (fun i => R.ofRat (M r i) * F v0R i) - v0R r =
          -(sumFin (fun i => R.ofRat (M r i) * F v0R i)) := by
        simp only [R.sub_eq_add_neg]
        rw [R.add_comm (v0R r), R.add_assoc, R.add_neg_cancel, R.add_zero]
      rw [hrew, R.abs_neg]
      exact hEps r
    have htri := R.abs_sub_le (T v r) (T v0R r) (v0R r)
    have hmul : R.ofRat (1 / 2) * R.ofRat δ = R.ofRat (δ / 2) := by
      rw [← R.ofRat_mul]; congr 1
      rw [Rat.div_def, Rat.div_def]; grind
    rw [hmul] at h1
    have hsum := R.le_trans htri (R.add_le_add h1 h2)
    rw [← R.ofRat_add, RatAux.half_add_half] at hsum
    exact hsum
  -- Step 3: Picard iteration `seq k`
  let seq : Nat → Fin N → R := picardSeq T v0R
  have hseq_ball : ∀ k p, (seq k p - v0R p).abs ≤ R.ofRat δ := by
    intro k
    induction k with
    | zero => intro p; simp only [seq, picardSeq, R.sub_self, R.abs_zero]; exact R.ofRat_le_iff.mpr (Rat.le_of_lt hδ)
    | succ j ih => intro p; exact hT_self (seq j) ih p
  have hseq_step : ∀ k p, (seq (k + 1) p - seq k p).abs ≤ R.ofRat (RatAux.halfPow k * (δ / 2)) := by
    intro k
    induction k with
    | zero =>
      intro p
      simp only [seq, picardSeq, RatAux.halfPow, Rat.one_mul]
      simp only [T]
      have hrew : v0R p - sumFin (fun i => R.ofRat (M p i) * F v0R i) - v0R p =
          -(sumFin (fun i => R.ofRat (M p i) * F v0R i)) := by
        simp only [R.sub_eq_add_neg]
        rw [R.add_comm (v0R p), R.add_assoc, R.add_neg_cancel, R.add_zero]
      rw [hrew, R.abs_neg]; exact hEps p
    | succ j ih =>
      intro p
      have hnn : (0 : R) ≤ R.ofRat (RatAux.halfPow j * (δ / 2)) :=
        R.ofRat_le_iff.mpr (RatAux.mul_nonneg (Rat.le_of_lt (RatAux.halfPow_pos j))
                                              (Rat.le_of_lt (RatAux.half_pos hδ)))
      have hc := hT_contr (seq (j + 1)) (seq j) (R.ofRat (RatAux.halfPow j * (δ / 2)))
                    (hseq_ball (j + 1)) (hseq_ball j) hnn ih p
      have hrew : R.ofRat (1 / 2) * R.ofRat (RatAux.halfPow j * (δ / 2)) =
          R.ofRat (RatAux.halfPow (j + 1) * (δ / 2)) := by
        rw [← R.ofRat_mul]; congr 1
        simp only [RatAux.halfPow, Rat.div_def]; grind
      rw [hrew] at hc; exact hc
  -- Step 4: Telescoping geometric bound `|seq (m + d) p - seq m p| ≤ (halfPow m - halfPow (m + d)) * δ`
  have htele : ∀ m d p, (seq (m + d) p - seq m p).abs ≤ R.ofRat (RatAux.halfPow m * δ) := by
    intro m d p
    suffices h : (seq (m + d) p - seq m p).abs ≤ R.ofRat ((RatAux.halfPow m - RatAux.halfPow (m + d)) * δ) by
      apply R.le_trans h
      apply R.ofRat_le_iff.mpr
      have hpos := RatAux.halfPow_pos (m + d)
      exact Rat.mul_le_mul_of_nonneg_right (by grind) (Rat.le_of_lt hδ)
    induction d with
    | zero =>
      simp only [Nat.add_zero, R.sub_self, R.abs_zero]
      have hz : (RatAux.halfPow m - RatAux.halfPow m) * δ = 0 := by grind
      rw [hz, R.ofRat_zero]; exact R.le_refl 0
    | succ r ih =>
      have htri := R.abs_sub_le (seq (m + (r + 1)) p) (seq (m + r) p) (seq m p)
      have hst := hseq_step (m + r) p
      have hsum := R.le_trans htri (R.add_le_add hst ih)
      rw [← R.ofRat_add] at hsum
      have halg : RatAux.halfPow (m + r) * (δ / 2) + (RatAux.halfPow m - RatAux.halfPow (m + r)) * δ =
          (RatAux.halfPow m - RatAux.halfPow (m + (r + 1))) * δ := by
        have hhalf : RatAux.halfPow (m + r) - RatAux.halfPow (m + (r + 1)) = RatAux.halfPow (m + r) / 2 := by
          have : m + (r + 1) = (m + r) + 1 := by omega
          rw [this]; simp only [RatAux.halfPow]
          have hh := RatAux.half_add_half (RatAux.halfPow (m + r)); grind
        have h1 : RatAux.halfPow (m + r) * (δ / 2) = (RatAux.halfPow (m + r) / 2) * δ := by
          simp only [Rat.div_def]; grind
        rw [h1, ← hhalf]; grind
      rw [halg] at hsum; exact hsum
  -- Step 5: Coordinatewise Cauchy limit `v* : Fin N → R`
  have hcauchy_coord : ∀ p : Fin N, ∃ L : R,
      ∀ ε : Rat, 0 < ε → ∃ K : Nat, ∀ k, K ≤ k → (L - seq k p).abs ≤ R.ofRat ε := by
    intro p
    apply R.exists_limit_of_cauchy (fun k => seq k p)
    intro ε hε
    obtain ⟨K, hK⟩ := RatAux.exists_halfPow_lt (RatAux.div_pos hε hδ)
    refine ⟨K, fun m n hm hn => ?_⟩
    have hKδ : RatAux.halfPow K * δ ≤ ε := by
      have h1 := Rat.mul_lt_mul_of_pos_right hK hδ
      rw [RatAux.mul_div_cancel (by grind)] at h1; exact Rat.le_of_lt h1
    by_cases hmn : m ≤ n
    · have heq : n = m + (n - m) := by omega
      rw [heq, R.abs_sub_comm]
      apply R.le_trans (htele m (n - m) p)
      apply R.ofRat_le_iff.mpr
      exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (RatAux.halfPow_le_of_le hm) (Rat.le_of_lt hδ)) hKδ
    · have hnm : n ≤ m := by omega
      have heq : m = n + (m - n) := by omega
      rw [heq]
      apply R.le_trans (htele n (m - n) p)
      apply R.ofRat_le_iff.mpr
      exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (RatAux.halfPow_le_of_le hn) (Rat.le_of_lt hδ)) hKδ
  let vStar : Fin N → R := fun p => Classical.choose (hcauchy_coord p)
  have hvStar_lim : ∀ p ε, 0 < ε → ∃ K, ∀ k, K ≤ k → (vStar p - seq k p).abs ≤ R.ofRat ε :=
    fun p => Classical.choose_spec (hcauchy_coord p)
  -- Uniform convergence across all `N` coordinates!
  have hvStar_unif : ∀ ε : Rat, 0 < ε → ∃ K : Nat, ∀ k, K ≤ k → ∀ p : Fin N, (vStar p - seq k p).abs ≤ R.ofRat ε := by
    intro ε hε
    -- Prove uniform bound by induction on `m ≤ N`
    have hsub : ∀ m : Nat, m ≤ N → ∃ K : Nat, ∀ k, K ≤ k → ∀ (p : Fin N), p.val < m → (vStar p - seq k p).abs ≤ R.ofRat ε := by
      intro m hm
      induction m with
      | zero => exact ⟨0, fun _ _ p hp => by omega⟩
      | succ j ih =>
        obtain ⟨K1, hK1⟩ := ih (by omega)
        obtain ⟨K2, hK2⟩ := hvStar_lim ⟨j, by omega⟩ ε hε
        refine ⟨max K1 K2, fun k hk p hp => ?_⟩
        by_cases hpj : p.val < j
        · exact hK1 k (Nat.le_trans (Nat.le_max_left _ _) hk) p hpj
        · have hpeq : p = ⟨j, by omega⟩ := Fin.ext (by simp; omega)
          rw [hpeq]; exact hK2 k (Nat.le_trans (Nat.le_max_right _ _) hk)
    obtain ⟨K, hK⟩ := hsub N (Nat.le_refl N)
    exact ⟨K, fun k hk p => hK k hk p p.isLt⟩
  -- Step 6: `vStar ∈ B_∞(v0, δ)`
  have hvStar_ball : ∀ p, (vStar p - v0R p).abs ≤ R.ofRat δ := fun p => by
    apply R.le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨K, hK⟩ := hvStar_lim p ε hε
    have h1 := R.abs_sub_le (vStar p) (seq K p) (v0R p)
    have h2 := hK K (Nat.le_refl K)
    have h3 := hseq_ball K p
    rw [R.add_comm (R.ofRat δ) (R.ofRat ε)]
    exact R.le_trans h1 (R.add_le_add h2 h3)
  -- Step 7: `T vStar = vStar`, hence `M F(vStar) = 0`
  have hMF_zero : ∀ r : Fin N, sumFin (fun i => R.ofRat (M r i) * F vStar i) = 0 := by
    intro r
    have hfix : T vStar r - vStar r = 0 := by
      apply R.eq_zero_of_abs_le_forall_pos
      intro ε hε
      have hε2 := RatAux.half_pos hε
      obtain ⟨K, hK⟩ := hvStar_unif (ε / 2) hε2
      have htri := R.abs_sub_le (T vStar r) (seq (K + 1) r) (vStar r)
      have h1 : (T vStar r - seq (K + 1) r).abs ≤ R.ofRat (1 / 2) * R.ofRat (ε / 2) :=
        hT_contr vStar (seq K) (R.ofRat (ε / 2)) hvStar_ball (hseq_ball K)
          (R.ofRat_le_iff.mpr (Rat.le_of_lt hε2)) (hK K (Nat.le_refl K)) r
      have h1' : R.ofRat (1 / 2) * R.ofRat (ε / 2) ≤ R.ofRat (ε / 2) := by
        rw [← R.ofRat_mul]; apply R.ofRat_le_iff.mpr
        have hhalf : (1 : Rat) / 2 ≤ 1 := by
          have := RatAux.half_add_half (1 : Rat); have := RatAux.half_pos (by grind : (0 : Rat) < 1); grind
        have := Rat.mul_le_mul_of_nonneg_right hhalf (Rat.le_of_lt hε2); grind
      have h2 : (seq (K + 1) r - vStar r).abs ≤ R.ofRat (ε / 2) := by
        rw [R.abs_sub_comm]; exact hK (K + 1) (Nat.le_succ K) r
      have htot := R.le_trans htri (R.add_le_add (R.le_trans h1 h1') h2)
      rw [← R.ofRat_add, RatAux.half_add_half] at htot
      exact htot
    simp only [T] at hfix
    have hrew : vStar r - sumFin (fun i => R.ofRat (M r i) * F vStar i) - vStar r =
        -(sumFin (fun i => R.ofRat (M r i) * F vStar i)) := by
      simp only [R.sub_eq_add_neg]
      rw [R.add_comm (vStar r), R.add_assoc, R.add_neg_cancel, R.add_zero]
    rw [hrew] at hfix
    have := congrArg (fun z => -z) hfix
    rw [R.neg_neg, R.neg_zero] at this; exact this
  -- Step 8: Deduce `F vStar = 0` using `‖I - J0 M‖_∞ ≤ ρ < 1`
  obtain ⟨ρ, hρ_lt, hρ⟩ := hRight
  let y : Fin N → R := F vStar
  obtain ⟨Y, hY0, hYle, hYw⟩ := exists_fin_max (fun i => (y i).abs) (fun i => R.abs_nonneg (y i))
  have hY_zero : Y = 0 := by
    rcases hYw with rfl | ⟨i0, hi0⟩
    · rfl
    · -- Express `y i0 = ∑_k (δ_{i0,k} - (J0 M)_{i0,k}) * y k` since `M y = 0`!
      have hy_id : y i0 = sumFin (fun k => (kroneckerR i0 k - sumFin (fun j => J0 i0 j * R.ofRat (M j k))) * y k) := by
        have hJMy : sumFin (fun j => J0 i0 j * sumFin (fun k => R.ofRat (M j k) * y k)) = 0 := by
          rw [← sumFin_zero N]; apply sumFin_congr; intro j; rw [hMF_zero j, R.mul_zero]
        have hswap : sumFin (fun k => sumFin (fun j => J0 i0 j * R.ofRat (M j k)) * y k) = 0 := by
          rw [← hJMy]
          have h1 : sumFin (fun j => J0 i0 j * sumFin (fun k => R.ofRat (M j k) * y k)) =
              sumFin (fun j => sumFin (fun k => J0 i0 j * R.ofRat (M j k) * y k)) := by
            apply sumFin_congr; intro j; rw [← sumFin_mul_left]
            apply sumFin_congr; intro k; rw [R.mul_assoc]
          rw [h1, sumFin_swap]
          apply sumFin_congr; intro k; rw [sumFin_mul_right]
        have hdiff : sumFin (fun k => (kroneckerR i0 k - sumFin (fun j => J0 i0 j * R.ofRat (M j k))) * y k) =
            sumFin (fun k => kroneckerR i0 k * y k) -
            sumFin (fun k => sumFin (fun j => J0 i0 j * R.ofRat (M j k)) * y k) := by
          rw [← sumFin_sub]; apply sumFin_congr; intro k; rw [R.sub_mul]
        rw [hdiff, sumFin_kronecker_mul, hswap, R.sub_eq_add_neg, R.neg_zero, R.add_zero]
      have hY_le : Y ≤ R.ofRat ρ * Y := by
        have h1 : sumFin (fun k => ((kroneckerR i0 k - sumFin (fun j => J0 i0 j * R.ofRat (M j k))) * y k).abs) ≤
            sumFin (fun k => (kroneckerR i0 k - sumFin (fun j => J0 i0 j * R.ofRat (M j k))).abs) * Y := by
          rw [← sumFin_mul_right]
          apply sumFin_le_sumFin; intro k
          rw [R.abs_mul]
          exact R.mul_le_mul_of_nonneg_left (hYle k) (R.abs_nonneg _)
        have h2 : (y i0).abs ≤ R.ofRat ρ * Y := by
          rw [hy_id]
          exact R.le_trans (sumFin_abs_le _) (R.le_trans h1 (R.mul_le_mul_of_nonneg_right (hρ i0) hY0))
        rw [← hi0] at h2; exact h2
      have hpos_1ρ : (0 : R) < R.ofRat (1 - ρ) := R.ofRat_lt_iff.mpr (by grind)
      have hle0 : R.ofRat (1 - ρ) * Y ≤ 0 := by
        rw [R.ofRat_sub, R.ofRat_one, R.sub_mul, R.one_mul]
        have h1 := R.add_le_add_right hY_le (-(R.ofRat ρ * Y))
        rw [R.add_neg_cancel, ← R.sub_eq_add_neg] at h1; exact h1
      exact eq_zero_of_pos_mul_le_zero hpos_1ρ hY0 hle0
  refine ⟨vStar, hvStar_ball, fun i => ?_⟩
  apply R.abs_eq_zero_iff.mp
  apply R.le_antisymm _ (R.abs_nonneg _)
  have := hYle i
  rw [hY_zero] at this; exact this

end PIDeletionCode
