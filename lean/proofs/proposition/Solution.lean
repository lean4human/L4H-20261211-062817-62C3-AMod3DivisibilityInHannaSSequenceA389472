import Target
import Mathlib.Data.Nat.Choose.Lucas

open PowerSeries

private lemma hanna_coeff_substitution_power (k d : ℕ) :
    coeff d (((X : PowerSeries ℤ) ^ 2 + X ^ 3) ^ k) =
      if 2 * k ≤ d then (k.choose (d - 2 * k) : ℤ) else 0 := by
  have hfactor : (X : PowerSeries ℤ) ^ 2 + X ^ 3 = X ^ 2 * (1 + X) := by ring
  rw [hfactor, mul_pow, ← pow_mul, coeff_X_pow_mul']
  have hbinomial (j : ℕ) : coeff j ((1 + (X : PowerSeries ℤ)) ^ k) = (k.choose j : ℤ) := by
    simpa only [← Polynomial.coeff_coe, Polynomial.coe_add, Polynomial.coe_one,
      Polynomial.coe_X, Polynomial.coe_pow] using Polynomial.coeff_one_add_X_pow ℤ k j
  rw [hbinomial]

private lemma three_dvd_choose_of_low_digit {k j : ℕ} (h : k % 3 < j % 3) :
    (3 : ℤ) ∣ (k.choose j : ℤ) := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hl := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 3) (n := k) (k := j)
  rw [Nat.choose_eq_zero_of_lt h, zero_mul, Nat.modEq_zero_iff_dvd] at hl
  exact_mod_cast hl

theorem wishpool_solution : wishpool_target_prop := by
  intro A _ _ heq n hn
  let q : PowerSeries ℤ := X ^ 2 + X ^ 3
  have hq : HasSubst q := HasSubst.of_constantCoeff_zero' (by simp [q])
  have hrec (m : ℕ) (hm : 0 < m) :
      coeff m A = finsum (fun k : ℕ => coeff k A * coeff (m + 2) (q ^ k)) := by
    have h := congrArg (coeff (m + 2)) heq
    change coeff (m + 2) (A.subst q) = coeff (m + 2) (X ^ 2 * (1 + A)) at h
    rw [coeff_X_pow_mul, map_add, coeff_one, ite_eq_right hm.ne'] at h
    simpa only [zero_add, coeff_subst' hq, zsmul_eq_mul, Int.cast_id] using h.symm
  have hdiv (m : ℕ) : 5 ≤ m → m % 3 = 2 → (3 : ℤ) ∣ coeff m A := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm hmod
      rw [hrec _ (by omega)]
      apply finsum_induction (fun z : ℤ => (3 : ℤ) ∣ z) (dvd_zero _)
      · exact fun _ _ hx hy => dvd_add hx hy
      · intro k
        change (3 : ℤ) ∣ coeff k A * coeff (m + 2) (((X : PowerSeries ℤ) ^ 2 + X ^ 3) ^ k)
        rw [hanna_coeff_substitution_power]
        by_cases hk : 2 * k ≤ m + 2
        · rw [ite_eq_left hk]
          by_cases hkmod : k % 3 = 2
          · by_cases hk5 : 5 ≤ k
            · exact dvd_mul_of_dvd_left (ih k (by omega) hk5 hkmod) _
            · have hsmall : k < m + 2 - 2 * k := by omega
              rw [Nat.choose_eq_zero_of_lt hsmall, Nat.cast_zero, mul_zero]
              exact dvd_zero _
          · apply dvd_mul_of_dvd_right
            apply three_dvd_choose_of_low_digit
            omega
        · simp [hk]
  exact hdiv (3 * n - 1) (by omega) (by omega)
