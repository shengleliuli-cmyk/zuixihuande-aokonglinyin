import Mathlib

/-!
H12χ / BHP: parameter bridge for a character version of BHP 2001 Lemma 9.

This file formalizes only the real-exponent margins needed to place the
BHP 2001 g=5 decomposition inside the parameter range of the character
Theorem 4 of Baker--Harman--Pintz (1997), after making the same Case 2(ii)
modification as BHP 2001 Lemma 9.

The Buchstab parameter is `theta` in (0.524, 0.535].  The analytic
parameter is shifted to `vartheta = theta + 0.001`, and the character
Theorem 4 error margin is `epsChar = 0.001`.

The module DOES NOT formalize either analytic theorem, the exceptional
character set, the pointwise prime-polynomial estimate, Perron's formula,
or the complete H12χ assertion.  It certifies the numerical implications
conditional on the analytic hypotheses supplied by those papers.
-/

namespace H12Chi.BHPTheta524CharacterLemma9Bridge

noncomputable section

def kappa : ℝ := 1 / 1000
def epsChar : ℝ := 1 / 1000
def etaQT : ℝ := 1 / 500

def analyticTheta (theta : ℝ) : ℝ := theta + kappa

def middleCap (theta : ℝ) : ℝ := (36 * theta - 17) / 19

def gammaFive (vartheta : ℝ) : ℝ :=
  min (4 * vartheta - 2)
    (min ((36 * vartheta - 17) / 19) ((120 * vartheta - 61) / 19))

def printedNu (theta alpha : ℝ) (h : ℕ) : ℝ :=
  min (2 * (theta - alpha) / (2 * (h : ℝ) - 1)) (middleCap theta)

/-- The shifted analytic parameter remains inside the BHP character
    theorem's admissible interval.  The lower margin is deliberately
    much smaller than the actual gap. -/
theorem analytic_theta_range
    {theta : ℝ}
    (hlo : (131 / 250 : ℝ) < theta)
    (hhi : theta ≤ (107 / 200 : ℝ)) :
    (1 / 2 + epsChar) < analyticTheta theta ∧
      analyticTheta theta < (7 / 12 : ℝ) := by
  constructor
  · unfold analyticTheta epsChar kappa
    nlinarith
  · unfold analyticTheta kappa
    nlinarith

/-- The g=5 middle cap at the Buchstab parameter is strictly below
    every g=5 cap at the shifted character-theorem parameter, with the
    required epsilon margin. -/
theorem middle_cap_with_margin_le_shifted_first
    {theta : ℝ}
    (hlo : (131 / 250 : ℝ) < theta) :
    middleCap theta + epsChar < 4 * analyticTheta theta - 2 := by
  unfold middleCap epsChar analyticTheta kappa
  nlinarith

theorem middle_cap_with_margin_le_shifted_second
    (theta : ℝ) :
    middleCap theta + epsChar <
      (36 * analyticTheta theta - 17) / 19 := by
  unfold middleCap epsChar analyticTheta kappa
  linarith

theorem middle_cap_with_margin_le_shifted_third
    {theta : ℝ}
    (hlo : (131 / 250 : ℝ) < theta) :
    middleCap theta + epsChar <
      (120 * analyticTheta theta - 61) / 19 := by
  unfold middleCap epsChar analyticTheta kappa
  nlinarith

/-- Hence the full g=5 minimum has a strict margin over the printed
    BHP 2001 middle cutoff throughout 0.524 < theta <= 0.535. -/
theorem middle_cap_with_margin_le_gammaFive
    {theta : ℝ}
    (hlo : (131 / 250 : ℝ) < theta) :
    middleCap theta + epsChar < gammaFive (analyticTheta theta) := by
  unfold gammaFive
  exact lt_min
    (middle_cap_with_margin_le_shifted_first hlo)
    (lt_min
      (middle_cap_with_margin_le_shifted_second theta)
      (middle_cap_with_margin_le_shifted_third hlo))

/-- Any Buchstab cutoff printed in BHP Lemma 12 is below the shifted
    g=5 analytic cap, with room for the character theorem's epsilon. -/
theorem printed_nu_with_margin_le_gammaFive
    {theta alpha : ℝ} {h : ℕ}
    (hlo : (131 / 250 : ℝ) < theta) :
    printedNu theta alpha h + epsChar < gammaFive (analyticTheta theta) := by
  have hmiddle : middleCap theta + epsChar <
      gammaFive (analyticTheta theta) :=
    middle_cap_with_margin_le_gammaFive hlo
  unfold printedNu
  exact lt_of_le_of_lt (add_le_add_left (min_le_right _ _) epsChar) hmiddle

/-- BHP Lemma 11's ratio bound is strictly inside the shifted
    character Theorem 4 condition. -/
theorem ratio_with_character_margin
    (theta : ℝ) :
    2 * theta - 1 < 2 * analyticTheta theta - 1 - epsChar := by
  unfold analyticTheta kappa epsChar
  linarith

/-- A qT exponent with 0.002 of slack meets the shifted analytic
    parameter qT <= X^(1-vartheta) condition. -/
theorem qt_exponent_transfer
    (theta : ℝ) :
    1 - theta - etaQT ≤ 1 - analyticTheta theta := by
  unfold etaQT analyticTheta kappa
  linarith

/-- Combined analytic parameter certificate: the shifted parameter is
    admissible, the ratio condition has strict room, and both the g=5
    cutoff and qT exponent transfer retain a positive margin. -/
theorem character_lemma9_parameter_certificate
    {theta alpha : ℝ} {h : ℕ}
    (hlo : (131 / 250 : ℝ) < theta)
    (hhi : theta ≤ (107 / 200 : ℝ)) :
    (1 / 2 + epsChar) < analyticTheta theta ∧
    analyticTheta theta < (7 / 12 : ℝ) ∧
    2 * theta - 1 < 2 * analyticTheta theta - 1 - epsChar ∧
    printedNu theta alpha h + epsChar < gammaFive (analyticTheta theta) ∧
    1 - theta - etaQT ≤ 1 - analyticTheta theta := by
  refine ⟨(analytic_theta_range hlo hhi).1,
    (analytic_theta_range hlo hhi).2,
    ratio_with_character_margin theta,
    printed_nu_with_margin_le_gammaFive hlo,
    qt_exponent_transfer theta⟩

end
end H12Chi.BHPTheta524CharacterLemma9Bridge
