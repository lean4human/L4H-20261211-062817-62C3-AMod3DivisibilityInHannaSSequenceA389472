import Mathlib

open PowerSeries

-- note.tex, eq:def: A(q(x)) = x^2 (1 + A(x)) with q(x) = x^2 + x^3,
-- normalized by a_0 = 0 and the initial condition a_2 = 1.
def wishpool_target_prop : Prop :=
  ∀ A : PowerSeries ℤ, constantCoeff A = 0 → coeff 2 A = 1 →
    A.subst ((X : PowerSeries ℤ) ^ 2 + X ^ 3) = X ^ 2 * (1 + A) →
    ∀ n : ℕ, 1 < n → (3 : ℤ) ∣ coeff (3 * n - 1) A
