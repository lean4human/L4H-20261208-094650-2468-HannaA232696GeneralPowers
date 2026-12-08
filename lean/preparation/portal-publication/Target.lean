import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse

open PowerSeries

/-- The normalized rational formal-series equation from OEIS A232696. -/
def hannaA232696IsSolution (A : PowerSeries ℚ) : Prop :=
  constantCoeff A = 1 ∧
    derivative (R := ℚ) A = A.subst (X * (derivative (R := ℚ) A)⁻¹)

/-- The congruence used in the OEIS EXAMPLE on sums of residues,
with `n` the coefficient index and `k` the exponent of 2. -/
def wishpool_target_prop : Prop :=
  ∀ A : PowerSeries ℚ, hannaA232696IsSolution A →
    ∃ a : ℕ → ℤ,
      (∀ n : ℕ, (n.factorial : ℚ) * coeff n A = (a n : ℚ)) ∧
      ∀ k n : ℕ, 1 < k → 8 * k - 6 ≤ n → (2 : ℤ) ^ k ∣ a n
