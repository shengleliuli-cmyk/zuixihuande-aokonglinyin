import Mathlib

/-!
# H12χ: exponent bookkeeping for the BHP short-interval mean-value lemmas

This file formalizes only the real-variable inequalities appearing in the
parameter calculation for BHP Lemmas 3 and 4.  It does not formalize the
Dirichlet-polynomial mean values or any analytic estimate.
-/

namespace H12Chi.BHPExponentEnvelope

/-- The auxiliary exponent used by BHP. -/
def alphaPrime (theta alpha : ℝ) : ℝ := max alpha (1 - theta)

/-- The exponent on the right side of BHP's short-factor calculation
in Lemma 3. -/
noncomputable def lemma3Gamma (theta a b1 b2 epsilon : ℝ) : ℝ :=
  a / 2
    + (max (2 * b1 + b2) (1 - theta)) / 4
    + (1 - theta) / 4
    + max 0 (b2 / 2 - (1 - theta) / 8)
    - epsilon / 25


/-- The exponent on the right side of BHP Lemma 4's short-factor calculation. -/
noncomputable def lemma4Gamma (theta a b2 epsilon : ℝ) : ℝ :=
  a / 2 + (1 - theta) / 2 - epsilon / 10
    + (max 0 (4 * b2 - (1 - theta) / 2)) / 4

/-- The lower bound built into the definition of `alphaPrime`. -/
theorem one_sub_theta_le_alphaPrime (theta alpha : ℝ) :
    1 - theta ≤ alphaPrime theta alpha := by
  exact le_max_right _ _

/-- In the BHP range, `alphaPrime` is at most `theta`. -/
theorem alphaPrime_le_theta
    {theta alpha : ℝ}
    (hhalf : (1 : ℝ) / 2 ≤ theta)
    (halpha : alpha ≤ theta) :
    alphaPrime theta alpha ≤ theta := by
  unfold alphaPrime
  apply max_le_iff.mpr
  constructor
  · exact halpha
  · linarith

/-- BHP Lemma 3's four parameter inequalities imply its claimed exponent
saving.  The two maxima are handled separately, matching the four cases in
the elementary proof. -/
theorem lemma3Gamma_le
    {theta alpha b1 b2 epsilon : ℝ}
    (hhalf : (1 : ℝ) / 2 ≤ theta)
    (halpha : alpha ≤ theta)
    (hb1 : b1 + b2 / 2 ≤ (1 + theta) / 2 - alphaPrime theta alpha)
    (hb2 : b2 ≤ (1 + 3 * theta) / 4 - alphaPrime theta alpha)
    (hb3 : b1 + 3 * b2 / 2 ≤ (3 + theta) / 4 - alphaPrime theta alpha) :
    lemma3Gamma theta (alphaPrime theta alpha) b1 b2 epsilon
      ≤ (1 : ℝ) / 2 - epsilon / 25 := by
  have haHi : alphaPrime theta alpha ≤ theta :=
    alphaPrime_le_theta hhalf halpha
  unfold lemma3Gamma
  by_cases hA : 2 * b1 + b2 ≤ 1 - theta
  · have hAeq : max (2 * b1 + b2) (1 - theta) = 1 - theta :=
      max_eq_right hA
    by_cases hB : b2 / 2 - (1 - theta) / 8 ≤ 0
    · have hBeq : max 0 (b2 / 2 - (1 - theta) / 8) = 0 :=
        max_eq_left hB
      rw [hAeq, hBeq]
      linarith
    · have hBpos : 0 < b2 / 2 - (1 - theta) / 8 :=
        lt_of_not_ge hB
      have hBeq : max 0 (b2 / 2 - (1 - theta) / 8) =
          b2 / 2 - (1 - theta) / 8 :=
        max_eq_right (le_of_lt hBpos)
      rw [hAeq, hBeq]
      linarith
  · have hApos : 1 - theta < 2 * b1 + b2 :=
      lt_of_not_ge hA
    have hAeq : max (2 * b1 + b2) (1 - theta) = 2 * b1 + b2 :=
      max_eq_left (le_of_lt hApos)
    by_cases hB : b2 / 2 - (1 - theta) / 8 ≤ 0
    · have hBeq : max 0 (b2 / 2 - (1 - theta) / 8) = 0 :=
        max_eq_left hB
      rw [hAeq, hBeq]
      linarith
    · have hBpos : 0 < b2 / 2 - (1 - theta) / 8 :=
        lt_of_not_ge hB
      have hBeq : max 0 (b2 / 2 - (1 - theta) / 8) =
          b2 / 2 - (1 - theta) / 8 :=
        max_eq_right (le_of_lt hBpos)
      rw [hAeq, hBeq]
      linarith


/-- BHP Lemma 4's parameter inequality gives its stated exponent saving. -/
theorem lemma4Gamma_le
    {theta alpha b2 epsilon : ℝ}
    (hhalf : (1 : ℝ) / 2 ≤ theta)
    (halpha : alpha ≤ theta)
    (hb2 : b2 ≤ (1 + 3 * theta) / 8 - alphaPrime theta alpha / 2) :
    lemma4Gamma theta (alphaPrime theta alpha) b2 epsilon
      ≤ (1 : ℝ) / 2 - epsilon / 10 := by
  have haHi : alphaPrime theta alpha ≤ theta :=
    alphaPrime_le_theta hhalf halpha
  unfold lemma4Gamma
  by_cases hB : 4 * b2 - (1 - theta) / 2 ≤ 0
  · have hBeq : max 0 (4 * b2 - (1 - theta) / 2) = 0 :=
      max_eq_left hB
    rw [hBeq]
    linarith
  · have hBpos : 0 < 4 * b2 - (1 - theta) / 2 :=
      lt_of_not_ge hB
    have hBeq : max 0 (4 * b2 - (1 - theta) / 2) =
        4 * b2 - (1 - theta) / 2 :=
      max_eq_right (le_of_lt hBpos)
    rw [hBeq]
    linarith

/-- The total length exponent of the two right-hand polynomials is bounded
using BHP's third parameter inequality. -/
theorem beta_sum_le_five_theta
    {theta a b1 b2 : ℝ}
    (haLo : 1 - theta ≤ a)
    (hb2nonneg : 0 ≤ b2)
    (hb3 : b1 + 3 * b2 / 2 ≤ (3 + theta) / 4 - a) :
    b1 + b2 ≤ (5 * theta - 1) / 4 := by
  calc
    b1 + b2 ≤ b1 + 3 * b2 / 2 := by linarith
    _ ≤ (3 + theta) / 4 - a := hb3
    _ ≤ (3 + theta) / 4 - (1 - theta) := by linarith
    _ = (5 * theta - 1) / 4 := by ring

/-- On the BHP range `theta ≤ 0.535`, the product `N₁N₂` is separated
from the complementary exponent `1-theta` by at least `37/800`. -/
theorem beta_sum_le_complement_with_margin
    {theta a b1 b2 : ℝ}
    (haLo : 1 - theta ≤ a)
    (hb2nonneg : 0 ≤ b2)
    (hb3 : b1 + 3 * b2 / 2 ≤ (3 + theta) / 4 - a)
    (htheta : theta ≤ (107 : ℝ) / 200) :
    b1 + b2 ≤ 1 - theta - (37 : ℝ) / 800 := by
  have hsum := beta_sum_le_five_theta haLo hb2nonneg hb3
  linarith

/-- If `U ≤ x^(1-theta-epsilon/2)`, `M ≤ x^theta`, and
`N₁N₂ ≤ x^(1-theta-37/800)`, then the product of the two second-moment
length factors saves a fixed power.  This lemma records the exponent part
of the long-zeta-factor argument. -/
theorem long_factor_second_moment_exponent
    {theta epsilon alpha betaSum : ℝ}
    (hhalf : (1 : ℝ) / 2 ≤ theta)
    (heps : 0 ≤ epsilon)
    (halpha : alpha ≤ theta)
    (hbeta : betaSum ≤ 1 - theta - (37 : ℝ) / 800) :
    max (1 - theta - epsilon / 2) alpha
      + max (1 - theta - epsilon / 2) betaSum
      ≤ 1 - min (epsilon / 2) ((37 : ℝ) / 800) := by
  have hdelta1 : min (epsilon / 2) ((37 : ℝ) / 800) ≤ epsilon / 2 :=
    min_le_left _ _
  have hdelta2 : min (epsilon / 2) ((37 : ℝ) / 800) ≤ (37 : ℝ) / 800 :=
    min_le_right _ _
  have hU_le_theta : 1 - theta - epsilon / 2 ≤ theta := by
    linarith
  have hfirst : max (1 - theta - epsilon / 2) alpha ≤ theta :=
    max_le_iff.mpr ⟨hU_le_theta, halpha⟩
  have hU_le_second :
      1 - theta - epsilon / 2 ≤
        1 - theta - min (epsilon / 2) ((37 : ℝ) / 800) := by
    linarith
  have hbeta_le_second :
      betaSum ≤ 1 - theta - min (epsilon / 2) ((37 : ℝ) / 800) := by
    linarith
  have hsecond :
      max (1 - theta - epsilon / 2) betaSum ≤
        1 - theta - min (epsilon / 2) ((37 : ℝ) / 800) :=
    max_le_iff.mpr ⟨hU_le_second, hbeta_le_second⟩
  linarith

end H12Chi.BHPExponentEnvelope
