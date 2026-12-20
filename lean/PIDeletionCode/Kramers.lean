import PIDeletionCode.QuantumCode

/-!
# Wigner Time-Reversal (Kramers Doublet) Selection Rule

Proves in full generality for **every odd block length `n`** and **every even
deletion threshold `t = 2m ≤ n`** (i.e. odd code distance `d = 2m + 1`) that
taking the Kramers partner `b_r = (-1)^r a_{n - r}` reduces the `2(t + 1)²`
Knill–Laflamme equations to precisely `m(m + 1) + m(2m + 1) = 3m² + 2m`
equations:
- `D_{j,k} = 0` for `0 ≤ j ≤ k ≤ t` with `j + k < t` (`m(m + 1)` equations),
- `C_{j,k} = 0` for `0 ≤ j, k ≤ t` with `j + k < t` (`m(2m + 1)` equations).
All remaining equations—including all anti-diagonal (`j + k = t`) equations,
corresponding to the even-rank spherical tensors—vanish identically.
-/

namespace PIDeletionCode

def signR (k : Nat) : R :=
  if k % 2 = 0 then 1 else -1

theorem signR_even {k : Nat} (h : k % 2 = 0) : signR k = 1 := by
  simp [signR, h]

theorem signR_odd {k : Nat} (h : k % 2 = 1) : signR k = -1 := by
  simp [signR, h]

theorem signR_add (p q : Nat) : signR (p + q) = signR p * signR q := by
  unfold signR
  by_cases hp : p % 2 = 0 <;> by_cases hq : q % 2 = 0
  · have hpq : (p + q) % 2 = 0 := by omega
    simp only [hp, hq, hpq, ↓reduceIte, R.one_mul]
  · have hpq : (p + q) % 2 ≠ 0 := by omega
    simp only [hp, hq, hpq, ↓reduceIte, R.one_mul]
  · have hpq : (p + q) % 2 ≠ 0 := by omega
    simp only [hp, hq, hpq, ↓reduceIte, R.mul_one]
  · have hpq : (p + q) % 2 = 0 := by omega
    simp only [hp, hq, hpq, ↓reduceIte]
    rw [R.neg_mul, R.mul_neg, R.neg_neg, R.one_mul]

theorem signR_mul_self (k : Nat) : signR k * signR k = 1 := by
  rw [← signR_add]
  exact signR_even (by omega)

theorem signR_mul_eq_zero_iff (k : Nat) (x : R) : signR k * x = 0 ↔ x = 0 := by
  unfold signR
  by_cases hk : k % 2 = 0
  · simp only [hk, ↓reduceIte, R.one_mul]
  · simp only [hk, ↓reduceIte, R.neg_mul, R.one_mul]
    constructor
    · intro h
      have h1 := congrArg (fun z => -z) h
      rw [R.neg_neg, R.neg_zero] at h1; exact h1
    · intro h; rw [h, R.neg_zero]

theorem eq_zero_of_eq_neg {x : R} (h : x = -x) : x = 0 := by
  have h1 : x + x = 0 := by
    calc x + x = x + (-x) := congrArg (x + ·) h
      _ = 0 := R.add_neg_cancel x
  have h2 : R.ofRat 2 * x = 0 := by
    have h11 : R.ofRat 2 = (1 : R) + 1 := by
      rw [R.one_def, ← R.ofRat_add]; congr 1; grind
    rw [h11, R.add_mul, R.one_mul]; exact h1
  have hhalf : R.ofRat (1 / 2) * (R.ofRat 2 * x) = x := by
    rw [← R.mul_assoc, ← R.ofRat_mul]
    have hq : ((1 : Rat) / 2) * 2 = 1 := RatAux.mul_div_cancel (by grind)
    rw [hq, R.ofRat_one, R.one_mul]
  rw [← hhalf, h2, R.mul_zero]

/-- The Kramers time-reversal partner of a real weight vector `a : Fin (n + 1) → R`. -/
def kramersPartner (n : Nat) (a : Fin (n + 1) → R) : Fin (n + 1) → R :=
  fun r => signR r.val * a ⟨n - r.val, by omega⟩

/-- Symmetry `D_{k,j} = D_{j,k}`. -/
theorem kramers_klDiag_sym {n t : Nat} (ht : t ≤ n) (a b : Fin (n + 1) → R)
    (j k : Fin (t + 1)) :
    klDiag n t ht a b k j = klDiag n t ht a b j k := by
  unfold klDiag
  apply sumFin_congr; intro w
  congr 1; congr 1
  · exact R.mul_comm _ _
  · exact R.mul_comm _ _

/-- Kramers anti-symmetry of `D_{j,k}`:
`D_{t-j, t-k} = -(-1)^{j+k} D_{j,k}` for all `n, t` (with `t ≤ n`). -/
theorem kramers_klDiag_anti {n t : Nat} (ht : t ≤ n) (a : Fin (n + 1) → R)
    (j k : Fin (t + 1)) :
    klDiag n t ht a (kramersPartner n a) ⟨t - j.val, by omega⟩ ⟨t - k.val, by omega⟩ =
    -(signR (j.val + k.val) * klDiag n t ht a (kramersPartner n a) j k) := by
  unfold klDiag
  rw [← sumFin_rev]
  rw [← sumFin_mul_left, ← sumFin_neg]
  apply sumFin_congr; intro w
  have hcho : choose (n - t) (n - t + 1 - 1 - w.val) = choose (n - t) w.val := by
    have h1 : n - t + 1 - 1 - w.val = n - t - w.val := by omega
    rw [h1]; exact choose_symm (n - t) w.val (by omega)
  rw [hcho]
  simp only [kramersPartner]
  -- Index equalities under `w' = n - t - w`:
  -- `w' + (t - j) = n - (w + j)` and `n - (w' + (t - j)) = w + j`!
  have hi1 : (⟨n - t + 1 - 1 - w.val + (t - j.val), by omega⟩ : Fin (n + 1)) =
      ⟨n - (w.val + j.val), by omega⟩ := Fin.ext (by simp; omega)
  have hi2 : (⟨n - t + 1 - 1 - w.val + (t - k.val), by omega⟩ : Fin (n + 1)) =
      ⟨n - (w.val + k.val), by omega⟩ := Fin.ext (by simp; omega)
  have hi3 : (⟨n - (n - t + 1 - 1 - w.val + (t - j.val)), by omega⟩ : Fin (n + 1)) =
      ⟨w.val + j.val, by omega⟩ := Fin.ext (by simp; omega)
  have hi4 : (⟨n - (n - t + 1 - 1 - w.val + (t - k.val)), by omega⟩ : Fin (n + 1)) =
      ⟨w.val + k.val, by omega⟩ := Fin.ext (by simp; omega)
  rw [hi3, hi4, hi1, hi2]
  -- Simplify sign factors:
  -- `signR (n - t - w + (t - j)) * signR (n - t - w + (t - k)) = signR (j + k)` (parity of `2n - 2w - j - k` = `j + k`)
  have hsg1 : signR (n - t + 1 - 1 - w.val + (t - j.val)) * signR (n - t + 1 - 1 - w.val + (t - k.val)) =
      signR (j.val + k.val) := by
    rw [← signR_add]
    have hpar : ((n - t + 1 - 1 - w.val + (t - j.val)) + (n - t + 1 - 1 - w.val + (t - k.val))) % 2 =
        (j.val + k.val) % 2 := by omega
    unfold signR; rw [hpar]
  have hsg2 : signR (w.val + j.val) * signR (w.val + k.val) = signR (j.val + k.val) := by
    rw [← signR_add]
    have hpar : ((w.val + j.val) + (w.val + k.val)) % 2 = (j.val + k.val) % 2 := by omega
    unfold signR; rw [hpar]
  -- Let A1 = a(n-w-j) * a(n-w-k), A0 = a(w+j) * a(w+k), s = signR (j+k), c = choose(n-t, w)
  have hrearr : ∀ (s1 s2 x y : R), (s1 * x) * (s2 * y) = (s1 * s2) * (x * y) := fun s1 s2 x y => by
    calc (s1 * x) * (s2 * y) = s1 * (x * (s2 * y)) := R.mul_assoc _ _ _
      _ = s1 * ((s2 * y) * x) := by rw [R.mul_comm x (s2 * y)]
      _ = s1 * (s2 * (y * x)) := by rw [R.mul_assoc s2 y x]
      _ = (s1 * s2) * (x * y) := by rw [← R.mul_assoc s1 s2, R.mul_comm y x]
  rw [hrearr (signR (n - t + 1 - 1 - w.val + (t - j.val))) (signR (n - t + 1 - 1 - w.val + (t - k.val))),
      hrearr (signR (w.val + j.val)) (signR (w.val + k.val)), hsg1, hsg2]
  let A0 := a ⟨w.val + j.val, by omega⟩ * a ⟨w.val + k.val, by omega⟩
  let A1 := a ⟨n - (w.val + j.val), by omega⟩ * a ⟨n - (w.val + k.val), by omega⟩
  let s := signR (j.val + k.val)
  let c := R.ofNat (choose (n - t) w.val)
  have hs2 : s * s = 1 := signR_mul_self (j.val + k.val)
  show c * (A1 - s * A0) = -(s * (c * (A0 - s * A1)))
  calc c * (A1 - s * A0)
      = c * ((s * s) * A1 - s * A0) := by rw [hs2, R.one_mul]
    _ = c * (s * (s * A1 - A0)) := by rw [R.mul_assoc s s A1, ← R.mul_sub]
    _ = c * (s * (-(A0 - s * A1))) := by rw [R.neg_sub]
    _ = -(s * (c * (A0 - s * A1))) := by
        rw [R.mul_neg, R.mul_neg, ← R.mul_assoc c s, R.mul_comm c s, R.mul_assoc s c]

/-- Kramers anti-symmetry of `C_{j,k}` for **odd `n`** and **even `t`**:
`C_{t-k, t-j} = -(-1)^{j+k} C_{j,k}`. -/
theorem kramers_klCross_anti {n t : Nat} (ht : t ≤ n) (hn : n % 2 = 1) (ht_even : t % 2 = 0)
    (a : Fin (n + 1) → R) (j k : Fin (t + 1)) :
    klCross n t ht a (kramersPartner n a) ⟨t - k.val, by omega⟩ ⟨t - j.val, by omega⟩ =
    -(signR (j.val + k.val) * klCross n t ht a (kramersPartner n a) j k) := by
  unfold klCross
  rw [← sumFin_rev]
  rw [← sumFin_mul_left, ← sumFin_neg]
  apply sumFin_congr; intro w
  have hcho : choose (n - t) (n - t + 1 - 1 - w.val) = choose (n - t) w.val := by
    have h1 : n - t + 1 - 1 - w.val = n - t - w.val := by omega
    rw [h1]; exact choose_symm (n - t) w.val (by omega)
  rw [hcho]
  simp only [kramersPartner]
  have hi1 : (⟨n - t + 1 - 1 - w.val + (t - k.val), by omega⟩ : Fin (n + 1)) =
      ⟨n - (w.val + k.val), by omega⟩ := Fin.ext (by simp; omega)
  have hi2 : (⟨n - (n - t + 1 - 1 - w.val + (t - j.val)), by omega⟩ : Fin (n + 1)) =
      ⟨w.val + j.val, by omega⟩ := Fin.ext (by simp; omega)
  rw [hi1, hi2]
  -- Check sign relation: since `n` is odd and `t` is even, `n - w - j` has parity `1 + w + j`,
  -- while `w + k + (j + k)` has parity `w + j`; so `signR (n - w - j) = - (signR (j+k) * signR (w+k))`!
  have hsg : signR (n - t + 1 - 1 - w.val + (t - j.val)) =
      -(signR (j.val + k.val) * signR (w.val + k.val)) := by
    rw [← signR_add]
    have hpar : (n - t + 1 - 1 - w.val + (t - j.val)) % 2 ≠ (j.val + k.val + (w.val + k.val)) % 2 := by
      omega
    unfold signR
    by_cases h1 : (n - t + 1 - 1 - w.val + (t - j.val)) % 2 = 0
    · have h2 : (j.val + k.val + (w.val + k.val)) % 2 ≠ 0 := by omega
      simp only [h1, h2, ↓reduceIte, R.neg_neg]
    · have h2 : (j.val + k.val + (w.val + k.val)) % 2 = 0 := by omega
      simp only [h1, h2, ↓reduceIte]
  rw [hsg]
  let A0 := a ⟨w.val + j.val, by omega⟩
  let A1 := a ⟨n - (w.val + k.val), by omega⟩
  let s1 := signR (j.val + k.val)
  let s2 := signR (w.val + k.val)
  let c := R.ofNat (choose (n - t) w.val)
  show c * (A1 * (-(s1 * s2) * A0)) = -(s1 * (c * (A0 * (s2 * A1))))
  calc c * (A1 * (-(s1 * s2) * A0))
      = -(c * (A1 * ((s1 * s2) * A0))) := by rw [R.neg_mul, R.mul_neg, R.mul_neg]
    _ = -(c * (s1 * (A0 * (s2 * A1)))) := by
        congr 2
        calc A1 * ((s1 * s2) * A0)
            = A1 * (s1 * (s2 * A0)) := by rw [R.mul_assoc s1 s2 A0]
          _ = (A1 * s1) * (s2 * A0) := (R.mul_assoc _ _ _).symm
          _ = (s1 * A1) * (s2 * A0) := by rw [R.mul_comm A1 s1]
          _ = s1 * (A1 * (s2 * A0)) := R.mul_assoc _ _ _
          _ = s1 * (A0 * (s2 * A1)) := by
              congr 1
              calc A1 * (s2 * A0) = (A1 * s2) * A0 := (R.mul_assoc _ _ _).symm
                _ = A0 * (s2 * A1) := by rw [R.mul_comm (A1 * s2) A0, R.mul_comm A1 s2]
    _ = -(s1 * (c * (A0 * (s2 * A1)))) := by
        rw [← R.mul_assoc c s1, R.mul_comm c s1, R.mul_assoc s1 c]

/-- **Kramers Selection Rule Reduction Theorem (All Odd `n`, All Even `t = 2m ≤ n`):**
To satisfy ALL `2(t + 1)²` Knill–Laflamme equations for a Kramers doublet
`(a, kramersPartner n a)`, it is **necessary and sufficient** to check only the
`m(m + 1) + m(2m + 1) = 3m² + 2m` reduced equations with `j + k < t` (and `j ≤ k` for `D`). -/
theorem kramers_reduction {n t : Nat} (ht : t ≤ n) (hn : n % 2 = 1) (ht_even : t % 2 = 0)
    (a : Fin (n + 1) → R)
    (hD_red : ∀ j k : Fin (t + 1), j.val ≤ k.val → j.val + k.val < t →
      klDiag n t ht a (kramersPartner n a) j k = 0)
    (hC_red : ∀ j k : Fin (t + 1), j.val + k.val < t →
      klCross n t ht a (kramersPartner n a) j k = 0) :
    (∀ j k : Fin (t + 1), klDiag n t ht a (kramersPartner n a) j k = 0) ∧
    (∀ j k : Fin (t + 1), klCross n t ht a (kramersPartner n a) j k = 0) := by
  have hD_lt : ∀ j k : Fin (t + 1), j.val + k.val < t →
      klDiag n t ht a (kramersPartner n a) j k = 0 := fun j k hlt => by
    by_cases hjk : j.val ≤ k.val
    · exact hD_red j k hjk hlt
    · rw [kramers_klDiag_sym]; exact hD_red k j (by omega) (by omega)
  constructor
  · intro j k
    by_cases hlt : j.val + k.val < t
    · exact hD_lt j k hlt
    · by_cases heq : j.val + k.val = t
      · have hanti := kramers_klDiag_anti ht a j k
        have hpar : (j.val + k.val) % 2 = 0 := by omega
        rw [signR_even hpar, R.one_mul] at hanti
        have hj' : (⟨t - j.val, by omega⟩ : Fin (t + 1)) = k := Fin.ext (by simp; omega)
        have hk' : (⟨t - k.val, by omega⟩ : Fin (t + 1)) = j := Fin.ext (by simp; omega)
        rw [hj', hk', kramers_klDiag_sym] at hanti
        exact eq_zero_of_eq_neg hanti
      · -- `j.val + k.val > t`, so `(t - j) + (t - k) < t`!
        let j' : Fin (t + 1) := ⟨t - j.val, by omega⟩
        let k' : Fin (t + 1) := ⟨t - k.val, by omega⟩
        have hanti := kramers_klDiag_anti ht a j' k'
        have hj'' : (⟨t - j'.val, by omega⟩ : Fin (t + 1)) = j := Fin.ext (by simp [j']; omega)
        have hk'' : (⟨t - k'.val, by omega⟩ : Fin (t + 1)) = k := Fin.ext (by simp [k']; omega)
        rw [hj'', hk'', hD_lt j' k' (by simp [j', k']; omega), R.mul_zero, R.neg_zero] at hanti
        exact hanti
  · intro j k
    by_cases hlt : j.val + k.val < t
    · exact hC_red j k hlt
    · by_cases heq : j.val + k.val = t
      · have hanti := kramers_klCross_anti ht hn ht_even a j k
        have hpar : (j.val + k.val) % 2 = 0 := by omega
        rw [signR_even hpar, R.one_mul] at hanti
        have hk' : (⟨t - k.val, by omega⟩ : Fin (t + 1)) = j := Fin.ext (by simp; omega)
        have hj' : (⟨t - j.val, by omega⟩ : Fin (t + 1)) = k := Fin.ext (by simp; omega)
        rw [hk', hj'] at hanti
        exact eq_zero_of_eq_neg hanti
      · -- `j.val + k.val > t`, so `(t - k) + (t - j) < t`!
        let j' : Fin (t + 1) := ⟨t - k.val, by omega⟩
        let k' : Fin (t + 1) := ⟨t - j.val, by omega⟩
        have hanti := kramers_klCross_anti ht hn ht_even a j' k'
        have hj'' : (⟨t - k'.val, by omega⟩ : Fin (t + 1)) = j := Fin.ext (by simp [k']; omega)
        have hk'' : (⟨t - j'.val, by omega⟩ : Fin (t + 1)) = k := Fin.ext (by simp [j']; omega)
        rw [hj'', hk'', hC_red j' k' (by simp [j', k']; omega), R.mul_zero, R.neg_zero] at hanti
        exact hanti

end PIDeletionCode
