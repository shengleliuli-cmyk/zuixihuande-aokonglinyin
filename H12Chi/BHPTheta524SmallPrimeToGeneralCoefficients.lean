import Mathlib

/-!
H12chi / BHP: exponent comparison between BHP's type-(2.4) range
and the coefficient-free exponent hypotheses appearing in the
Alweiss--Luo character mean-value framework.

This module proves only a real-exponent implication.  It does NOT
prove that AL Lemmas 5.4--5.8 extend to arbitrary divisor-bounded
coefficients; that is an analytic proof obligation discussed separately.

Notation:
  delta  : short-interval exponent;
  theta  : character-modulus exponent in the AL parameterization;
  alpha  : log-length exponent of the first Dirichlet polynomial;
  beta   : log-length exponent of the second one.

BHP uses alpha'_B = max(alpha, 1-delta), whereas AL uses
alpha'_AL = max(alpha, theta + 1-delta).  The extra theta terms in
AL's beta bounds compensate for this shift.
-/

namespace H12Chi.BHPTheta524SmallPrimeToGeneralCoefficients

noncomputable section

def bhpAlphaPrime (delta alpha : ℝ) : ℝ := max alpha (1 - delta)

def alAlphaPrime (delta theta alpha : ℝ) : ℝ :=
  max alpha (theta + (1 - delta))

def bhpBetaOne (delta alpha : ℝ) : ℝ :=
  (3 * delta + 1 - 4 * bhpAlphaPrime delta alpha) / 2

def bhpBetaTwo (delta alpha : ℝ) : ℝ :=
  (3 + delta - 4 * bhpAlphaPrime delta alpha) / 5

def alBetaOne (delta theta alpha : ℝ) : ℝ :=
  (3 * delta + 1 - 4 * alAlphaPrime delta theta alpha) / 2 + 2 * theta

def alBetaTwo (delta theta alpha : ℝ) : ℝ :=
  (3 + delta - 4 * alAlphaPrime delta theta alpha) / 5 + (6 / 5 : ℝ) * theta

def bhpBetaCap (delta alpha : ℝ) : ℝ :=
  min (bhpBetaOne delta alpha) (bhpBetaTwo delta alpha)

def alBetaCap (delta theta alpha : ℝ) : ℝ :=
  min (alBetaOne delta theta alpha) (alBetaTwo delta theta alpha)

/-- The AL shifted alpha-prime is never smaller than the BHP one. -/
lemma bhpAlphaPrime_le_alAlphaPrime
    (delta theta alpha : ℝ) (hθ : 0 ≤ theta) :
    bhpAlphaPrime delta alpha ≤ alAlphaPrime delta theta alpha := by
  unfold bhpAlphaPrime alAlphaPrime
  apply max_le
  · exact le_max_left _ _
  · have hright : 1 - delta ≤ theta + (1 - delta) := by linarith
    exact le_trans hright (le_max_right _ _)

/-- The AL shifted alpha-prime increases by at most theta. -/
lemma alAlphaPrime_le_bhpAlphaPrime_add_theta
    (delta theta alpha : ℝ) (hθ : 0 ≤ theta) :
    alAlphaPrime delta theta alpha ≤ bhpAlphaPrime delta alpha + theta := by
  unfold bhpAlphaPrime alAlphaPrime
  apply max_le
  · have hleft : alpha ≤ max alpha (1 - delta) := le_max_left _ _
    linarith
  · have hright : 1 - delta ≤ max alpha (1 - delta) := le_max_right _ _
    linarith

/-- BHP's first beta cap is no larger than AL's first cap. -/
lemma bhpBetaOne_le_alBetaOne
    (delta theta alpha : ℝ) (hθ : 0 ≤ theta) :
    bhpBetaOne delta alpha ≤ alBetaOne delta theta alpha := by
  have hshift := alAlphaPrime_le_bhpAlphaPrime_add_theta delta theta alpha hθ
  unfold bhpBetaOne alBetaOne
  linarith

/-- BHP's second beta cap is no larger than AL's second cap. -/
lemma bhpBetaTwo_le_alBetaTwo
    (delta theta alpha : ℝ) (hθ : 0 ≤ theta) :
    bhpBetaTwo delta alpha ≤ alBetaTwo delta theta alpha := by
  have hshift := alAlphaPrime_le_bhpAlphaPrime_add_theta delta theta alpha hθ
  unfold bhpBetaTwo alBetaTwo
  linarith

/-- The minimum of the two BHP caps is bounded by the AL minimum. -/
lemma bhpBetaCap_le_alBetaCap
    (delta theta alpha : ℝ) (hθ : 0 ≤ theta) :
    bhpBetaCap delta alpha ≤ alBetaCap delta theta alpha := by
  unfold bhpBetaCap alBetaCap
  exact min_le_min
    (bhpBetaOne_le_alBetaOne delta theta alpha hθ)
    (bhpBetaTwo_le_alBetaTwo delta theta alpha hθ)

/-- BHP's alpha-length hypothesis implies AL's alpha-length hypothesis. -/
lemma bhpAlpha_bound_implies_al
    (delta theta alpha eps : ℝ)
    (hθ : 0 ≤ theta)
    (hα : alpha ≤ delta - eps) :
    alpha ≤ delta + theta - eps := by
  linarith

/-- BHP's beta hypothesis implies the corresponding AL beta hypothesis.
The same epsilon margin is retained. -/
lemma bhpBeta_bound_implies_al
    (delta theta alpha beta eps : ℝ)
    (hθ : 0 ≤ theta)
    (hβ : beta ≤ bhpBetaCap delta alpha - 2 * eps) :
    beta ≤ alBetaCap delta theta alpha - 2 * eps := by
  have hcap := bhpBetaCap_le_alBetaCap delta theta alpha hθ
  linarith

end
end H12Chi.BHPTheta524SmallPrimeToGeneralCoefficients
