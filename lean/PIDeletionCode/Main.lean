import PIDeletionCode.Certificate59

/-!
# Main Theorem: Disproof of Bond et al. Conjecture 3.1 (arXiv:2603.10981)

Combines:
1. `exists_exact_kramers_59` (exact real Kramers root for `n = 59, t = 8` certified via
   the pure-algebraic Krawczyk/Banach theorem and pure-kernel `Nat` arithmetic),
2. `kramers_reduction` (general Wigner time-reversal selection rule for all odd `n` and
   even `t = 2m ≤ n`),
3. `pi_code_of_binom_kl` (exact Hilbert-space equivalence in `(ℂ²)^⊗59` for all `s ≤ 8`
   deletions at arbitrary positions and all arbitrary 8-qubit linear operators).

Concludes the existence of an exact `((59, 2, 9))` qubit permutation-invariant quantum
error-correcting code, strictly violating the conjectured lower bound
`n(d) ≥ (3d² + 1) / 4` (since `4 × 59 = 236 < 244 = 3 × 9² + 1`, i.e., `59 < 61`).
-/

namespace PIDeletionCode

private theorem R.mul_self_nonneg (x : R) : (0 : R) ≤ x * x := by
  rcases R.le_total 0 x with h | h
  · exact R.mul_nonneg h h
  · have hneg : (0 : R) ≤ -x := by
      have h1 := R.add_le_add_right h (-x)
      rw [R.zero_add, R.add_neg_cancel] at h1; exact h1
    have hsq := R.mul_nonneg hneg hneg
    rw [R.neg_mul, R.mul_neg, R.neg_neg] at hsq
    exact hsq

private theorem sumFin_succ_eq {N : Nat} (f : Fin (N + 1) → R) :
    sumFin f = sumFin (fun i : Fin N => f i.castSucc) + f (Fin.last N) := rfl

private theorem choose_self_eq (n : Nat) : choose n n = 1 := by
  have := choose_symm n n (Nat.le_refl n)
  simp only [Nat.sub_self, choose] at this
  exact this.symm

/-- **Existence of an Exact `((59, 2, 9))` Qubit Permutation-Invariant Quantum Code.** -/
theorem exists_pi_code_59_2_9 :
    ∃ ψ₀ ψ₁ : State 59,
      IsPermInvariant ψ₀ ∧ IsPermInvariant ψ₁ ∧
      inner 59 ψ₀ ψ₀ = 1 ∧ inner 59 ψ₁ ψ₁ = 1 ∧ inner 59 ψ₀ ψ₁ = 0 ∧
      (∀ (s : Nat) (hs : s ≤ 8) (π : Perm 59) (y y' : Bitstring s),
        inner (59 - s) (delKraus (Nat.le_trans hs (by omega)) π y ψ₀)
                       (delKraus (Nat.le_trans hs (by omega)) π y' ψ₀) =
        inner (59 - s) (delKraus (Nat.le_trans hs (by omega)) π y ψ₁)
                       (delKraus (Nat.le_trans hs (by omega)) π y' ψ₁) ∧
        inner (59 - s) (delKraus (Nat.le_trans hs (by omega)) π y ψ₀)
                       (delKraus (Nat.le_trans hs (by omega)) π y' ψ₁) = 0) ∧
      (∀ (π : Perm 59) (E : Bitstring 8 → Bitstring 8 → C),
        inner 59 ψ₀ (applyOp (by omega) π E ψ₀) = inner 59 ψ₁ (applyOp (by omega) π E ψ₁) ∧
        inner 59 ψ₀ (applyOp (by omega) π E ψ₁) = 0) := by
  obtain ⟨a, ha59, hD, hC⟩ := Cert59.exists_exact_kramers_59
  have hpos : (0 : R) < sumFin (fun w : Fin 60 => R.ofNat (choose 59 w.val) * (a w * a w)) := by
    have hrest : (0 : R) ≤ sumFin (fun w : Fin 59 =>
        R.ofNat (choose 59 w.castSucc.val) * (a w.castSucc * a w.castSucc)) :=
      sumFin_nonneg (fun w => R.mul_nonneg (R.ofNat_nonneg _) (R.mul_self_nonneg _))
    have hlast : R.ofNat (choose 59 (Fin.last 59).val) * (a (Fin.last 59) * a (Fin.last 59)) = 1 := by
      have hval : (Fin.last 59).val = 59 := rfl
      have hfin : (Fin.last 59 : Fin 60) = ⟨59, by omega⟩ := rfl
      rw [hval, hfin, choose_self_eq 59, ha59, R.mul_one, show R.ofNat 1 = 1 from rfl, R.mul_one]
    have h1le : (1 : R) ≤ sumFin (fun w : Fin 60 => R.ofNat (choose 59 w.val) * (a w * a w)) := by
      rw [sumFin_succ_eq (fun w : Fin 60 => R.ofNat (choose 59 w.val) * (a w * a w))]
      rw [hlast]
      have hadd := R.add_le_add_right hrest (1 : R)
      rw [R.zero_add] at hadd; exact hadd
    have h01 : (0 : R) < 1 := R.ofRat_lt_iff.mpr (by grind)
    exact ⟨R.le_trans h01.1 h1le, fun heq => h01.2 (R.le_antisymm h01.1 (by rw [heq]; exact h1le))⟩
  exact pi_code_of_binom_kl (n := 59) (t := 8) (by omega) a (kramersPartner 59 a) hpos hD hC

/-- **Refutation of Conjecture 3.1 of Bond et al. (arXiv:2603.10981):**
Conjecture 3.1 asserts that every qubit permutation-invariant code encoding 1 logical qubit
into `n` physical qubits with distance `d` (correcting `t = d - 1` deletion errors) satisfies
`n ≥ (3d² + 1) / 4`, i.e., `4 * n ≥ 3 * d² + 1` (equivalently `d ≤ √(12n - 3) / 3`).
We exhibit an exact counterexample at `n = 59, d = 9` (`4 * 59 = 236 < 244 = 3 * 9² + 1`). -/
theorem disproof_bond_et_al_conjecture_3_1 :
    ∃ (n d : Nat) (ht : d - 1 ≤ n) (ψ₀ ψ₁ : State n),
      4 * n < 3 * d * d + 1 ∧
      n = 59 ∧ d = 9 ∧
      IsPermInvariant ψ₀ ∧ IsPermInvariant ψ₁ ∧
      inner n ψ₀ ψ₀ = 1 ∧ inner n ψ₁ ψ₁ = 1 ∧ inner n ψ₀ ψ₁ = 0 ∧
      (∀ (s : Nat) (hs : s ≤ d - 1) (π : Perm n) (y y' : Bitstring s),
        inner (n - s) (delKraus (Nat.le_trans hs ht) π y ψ₀)
                       (delKraus (Nat.le_trans hs ht) π y' ψ₀) =
        inner (n - s) (delKraus (Nat.le_trans hs ht) π y ψ₁)
                       (delKraus (Nat.le_trans hs ht) π y' ψ₁) ∧
        inner (n - s) (delKraus (Nat.le_trans hs ht) π y ψ₀)
                       (delKraus (Nat.le_trans hs ht) π y' ψ₁) = 0) ∧
      (∀ (π : Perm n) (E : Bitstring (d - 1) → Bitstring (d - 1) → C),
        inner n ψ₀ (applyOp ht π E ψ₀) = inner n ψ₁ (applyOp ht π E ψ₁) ∧
        inner n ψ₀ (applyOp ht π E ψ₁) = 0) := by
  obtain ⟨ψ₀, ψ₁, hpi0, hpi1, hn0, hn1, h01, hdel, hop⟩ := exists_pi_code_59_2_9
  exact ⟨59, 9, by omega, ψ₀, ψ₁, by omega, rfl, rfl, hpi0, hpi1, hn0, hn1, h01, hdel, hop⟩

end PIDeletionCode
