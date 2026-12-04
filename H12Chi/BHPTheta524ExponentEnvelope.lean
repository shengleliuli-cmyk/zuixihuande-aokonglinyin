import Mathlib

/-!
H12χ / BHP: rational-exponent checks for the lower endpoint
0.524 < θ ≤ 0.535.

This file formalizes only the algebraic envelope appearing in BHP
Lemmas 9--12.  It does NOT formalize the analytic mean-value estimate
for primitive Dirichlet characters.
-/

namespace H12Chi.BHPTheta524ExponentEnvelope

noncomputable section

def intervalLower (θ : ℝ) (h : ℕ) : ℝ :=
  (1 / 2 : ℝ) - 2 * (h : ℝ) * (θ - 1 / 2)

def intervalUpper (θ : ℝ) (h : ℕ) : ℝ :=
  (1 / 2 : ℝ) - 2 * ((h : ℝ) - 1) * (θ - 1 / 2)

def alphaStar (θ α : ℝ) (h : ℕ) : ℝ :=
  max
    ((2 * (h : ℝ) * (1 - θ) - α) / (2 * (h : ℝ) - 1))
    ((2 * ((h : ℝ) - 1) * θ + α) / (2 * (h : ℝ) - 1))

def nuCap (θ α : ℝ) (h : ℕ) : ℝ :=
  min
    (2 * (θ - α) / (2 * (h : ℝ) - 1))
    ((36 * θ - 17) / 19)

/-- The BHP Lemma 9 spacing margin is positive throughout its θ-range. -/
theorem spacing_margin
    {θ : ℝ}
    (hθ : (131 / 250 : ℝ) < θ) :
    (6 / 125 : ℝ) < 2 * θ - 1 := by
  linarith

/-- The full BHP interval 0.524 < θ ≤ 0.535 lies inside the
    character Theorem 4 range with the fixed choice ε = 0.02.
    This checks only the numerical parameter window, not the analytic theorem. -/
theorem theta_window_fits_character_theorem4
    {θ : ℝ}
    (hθlo : (131 / 250 : ℝ) < θ)
    (hθhi : θ ≤ (107 / 200 : ℝ)) :
    (1 / 2 + 1 / 50 : ℝ) < θ ∧ θ < (7 / 12 : ℝ) := by
  constructor <;> nlinarith

/-- For g = 5 in BHP Lemma 9, the first exponent bound exceeds 0.096. -/
theorem lemma9_g5_first_margin
    {θ : ℝ}
    (hθ : (131 / 250 : ℝ) < θ) :
    (12 / 125 : ℝ) < 4 * θ - 2 := by
  linarith

/-- For g = 5 in BHP Lemma 9, the second exponent bound exceeds 0.096. -/
theorem lemma9_g5_second_margin
    {θ : ℝ}
    (hθ : (131 / 250 : ℝ) < θ) :
    (12 / 125 : ℝ) < (36 * θ - 17) / 19 := by
  nlinarith

/-- For g = 5 in BHP Lemma 9, the third exponent bound exceeds 0.096. -/
theorem lemma9_g5_third_margin
    {θ : ℝ}
    (hθ : (131 / 250 : ℝ) < θ) :
    (12 / 125 : ℝ) < (120 * θ - 61) / 19 := by
  nlinarith

/-- The minimum of the three BHP Lemma 9 bounds for g = 5 is > 0.096. -/
theorem lemma9_g5_min_margin
    {θ : ℝ}
    (hθ : (131 / 250 : ℝ) < θ) :
    (12 / 125 : ℝ) <
      min (4 * θ - 2)
        (min ((36 * θ - 17) / 19) ((120 * θ - 61) / 19)) := by
  exact lt_min (lemma9_g5_first_margin hθ)
    (lt_min (lemma9_g5_second_margin hθ) (lemma9_g5_third_margin hθ))

/-- On the BHP interval I_h, alphaStar is at most 1/2. -/
theorem alphaStar_le_half
    {θ α : ℝ} {h : ℕ}
    (hh : 1 ≤ h)
    (hαlo : intervalLower θ h ≤ α)
    (hαhi : α < intervalUpper θ h) :
    alphaStar θ α h ≤ (1 / 2 : ℝ) := by
  have hhR : (1 : ℝ) ≤ (h : ℝ) := by
    exact_mod_cast hh
  have hden : 0 < 2 * (h : ℝ) - 1 := by
    nlinarith
  have hfirst :
      (2 * (h : ℝ) * (1 - θ) - α) / (2 * (h : ℝ) - 1)
        ≤ (1 / 2 : ℝ) := by
    apply (div_le_iff₀ hden).2
    dsimp [intervalLower] at hαlo
    nlinarith
  have hsecond :
      (2 * ((h : ℝ) - 1) * θ + α) / (2 * (h : ℝ) - 1)
        ≤ (1 / 2 : ℝ) := by
    apply (div_le_iff₀ hden).2
    dsimp [intervalUpper] at hαhi
    nlinarith
  unfold alphaStar
  exact max_le hfirst hsecond

/-- The second branch in BHP's nu(alpha) is at least 2θ - 1 for θ ≤ 1. -/
theorem nu_second_branch_lower
    {θ : ℝ}
    (hθ : θ ≤ 1) :
    2 * θ - 1 ≤ (36 * θ - 17) / 19 := by
  nlinarith

/-- BHP's Buchstab threshold satisfies nu(alpha) ≥ 2θ - 1 on I_h. -/
theorem nuCap_lower_bound
    {θ α : ℝ} {h : ℕ}
    (hh : 1 ≤ h)
    (hθ : (1 / 2 : ℝ) < θ)
    (hθle : θ ≤ 1)
    (hαhi : α < intervalUpper θ h) :
    2 * θ - 1 ≤ nuCap θ α h := by
  have hhR : (1 : ℝ) ≤ (h : ℝ) := by
    exact_mod_cast hh
  have hden : 0 < 2 * (h : ℝ) - 1 := by
    nlinarith
  have hfirst :
      2 * θ - 1 ≤ 2 * (θ - α) / (2 * (h : ℝ) - 1) := by
    apply (le_div_iff₀ hden).2
    dsimp [intervalUpper] at hαhi
    nlinarith
  have hsecond := nu_second_branch_lower hθle
  unfold nuCap
  exact le_min hfirst hsecond

/-- If α ≥ 0 and α lies in I_h, then the Buchstab index is at most 11
    throughout θ > 0.524. -/
theorem buchstab_index_le_eleven
    {θ α : ℝ} {h : ℕ}
    (hh : 1 ≤ h)
    (hθ : (131 / 250 : ℝ) < θ)
    (hαnonneg : 0 ≤ α)
    (hαhi : α < intervalUpper θ h) :
    h ≤ 11 := by
  have hhR : (1 : ℝ) ≤ (h : ℝ) := by
    exact_mod_cast hh
  have hdelta : (6 / 125 : ℝ) < 2 * (θ - 1 / 2) := by
    linarith
  have hupperpos : 0 < intervalUpper θ h :=
    lt_of_le_of_lt hαnonneg hαhi
  have hmul :
      (6 / 125 : ℝ) * ((h : ℝ) - 1)
        ≤ 2 * (θ - 1 / 2) * ((h : ℝ) - 1) := by
    apply mul_le_mul_of_nonneg_right (le_of_lt hdelta)
    linarith
  have hprod :
      2 * (θ - 1 / 2) * ((h : ℝ) - 1) < (1 / 2 : ℝ) := by
    dsimp [intervalUpper] at hupperpos
    nlinarith
  have hbound :
      (6 / 125 : ℝ) * ((h : ℝ) - 1) < (1 / 2 : ℝ) :=
    lt_of_le_of_lt hmul hprod
  have hreal : (h : ℝ) < 12 := by
    nlinarith
  have hnat : h < 12 := by
    exact_mod_cast hreal
  omega

/-- The lower bound on the admissible β-range stated after BHP Lemma 12. -/
theorem beta_cap_lower
    {θ αStar ε : ℝ}
    (hθ : θ ≤ (107 / 200 : ℝ))
    (hα : αStar ≤ (1 / 2 : ℝ)) :
    (3 * θ - 1) / 2 - 2 * ε ≤
      min
        ((3 * θ + 1 - 4 * αStar) / 2)
        ((3 + θ - 4 * αStar) / 5) - 2 * ε := by
  have hfirst :
      (3 * θ - 1) / 2 ≤ (3 * θ + 1 - 4 * αStar) / 2 := by
    nlinarith
  have hsecond :
      (3 * θ - 1) / 2 ≤ (3 + θ - 4 * αStar) / 5 := by
    nlinarith
  have hmin := le_min hfirst hsecond
  linarith


/-- The logarithmic exponent of the first modified Case 2(ii) term
    in the character-valued BHP Lemma 9 when g = 5 and qT = X^(1-θ). -/
def caseTwoI1Exponent (θ lam : ℝ) : ℝ :=
  (1 - θ) * (1 - 1 / 10 : ℝ) + 1 / 40 + lam * (1 / 2 - 1 / 40 : ℝ)

/-- The logarithmic exponent of the second modified Case 2(ii) term
    in the character-valued BHP Lemma 9 when g = 5 and qT = X^(1-θ). -/
def caseTwoI2Exponent (θ lam : ℝ) : ℝ :=
  (1 - θ) + 1 / 120 + lam * (1 / 6 - 1 / 120 : ℝ)

/-- The g = 5 threshold that makes the modified I1 term power-saving. -/
def caseTwoI1Threshold (θ : ℝ) : ℝ := (36 * θ - 17) / 19

/-- The g = 5 threshold that makes the modified I2 term power-saving. -/
def caseTwoI2Threshold (θ : ℝ) : ℝ := (120 * θ - 61) / 19

/-- The g = 5 threshold for I1 is exactly the exponent boundary 1/2. -/
theorem caseTwoI1Exponent_boundary (θ : ℝ) :
    caseTwoI1Exponent θ (caseTwoI1Threshold θ) = (1 / 2 : ℝ) := by
  unfold caseTwoI1Exponent caseTwoI1Threshold
  ring

/-- The g = 5 threshold for I2 is exactly the exponent boundary 1/2. -/
theorem caseTwoI2Exponent_boundary (θ : ℝ) :
    caseTwoI2Exponent θ (caseTwoI2Threshold θ) = (1 / 2 : ℝ) := by
  unfold caseTwoI2Exponent caseTwoI2Threshold
  ring

/-- Below the g = 5 I1 threshold, the modified I1 term is power-saving. -/
theorem caseTwoI1Exponent_lt_half
    {θ lam : ℝ}
    (hlam : lam < caseTwoI1Threshold θ) :
    caseTwoI1Exponent θ lam < (1 / 2 : ℝ) := by
  unfold caseTwoI1Exponent caseTwoI1Threshold at *
  nlinarith

/-- Below the g = 5 I2 threshold, the modified I2 term is power-saving. -/
theorem caseTwoI2Exponent_lt_half
    {θ lam : ℝ}
    (hlam : lam < caseTwoI2Threshold θ) :
    caseTwoI2Exponent θ lam < (1 / 2 : ℝ) := by
  unfold caseTwoI2Exponent caseTwoI2Threshold at *
  nlinarith


/-- The full g = 5 threshold required by BHP Lemma 9. -/
def lemma9G5Threshold (θ : ℝ) : ℝ :=
  min (4 * θ - 2)
    (min ((36 * θ - 17) / 19) ((120 * θ - 61) / 19))

/-- Below 0.525, the first g = 5 threshold is stricter than the
    second threshold appearing in the printed ν(α) formula. -/
theorem lemma9G5_first_below_second
    {θ : ℝ}
    (hθhi : θ < (21 / 40 : ℝ)) :
    4 * θ - 2 < (36 * θ - 17) / 19 := by
  have hden : (0 : ℝ) < 19 := by norm_num
  apply (lt_div_iff₀ hden).2
  nlinarith

/-- In the interval 0.524 < θ < 0.525, the first g = 5
    threshold is the active minimum in Lemma 9. -/
theorem lemma9G5_threshold_eq_first
    {θ : ℝ}
    (hθlo : (131 / 250 : ℝ) < θ)
    (hθhi : θ < (21 / 40 : ℝ)) :
    lemma9G5Threshold θ = 4 * θ - 2 := by
  have hsecond := lemma9G5_first_below_second hθhi
  have hthird : 4 * θ - 2 < (120 * θ - 61) / 19 := by
    apply (lt_div_iff₀ (show (0 : ℝ) < 19 by norm_num)).2
    nlinarith
  have hinner : 4 * θ - 2 ≤
      min ((36 * θ - 17) / 19) ((120 * θ - 61) / 19) :=
    le_min (le_of_lt hsecond) (le_of_lt hthird)
  unfold lemma9G5Threshold
  rw [min_eq_left hinner]

/-- At and above 0.525, the second g = 5 threshold is the active minimum. -/
theorem lemma9G5_threshold_eq_second
    {θ : ℝ}
    (hθlo : (21 / 40 : ℝ) ≤ θ) :
    lemma9G5Threshold θ = (36 * θ - 17) / 19 := by
  have hfirst : (36 * θ - 17) / 19 ≤ 4 * θ - 2 := by
    nlinarith
  have hthird : (36 * θ - 17) / 19 ≤ (120 * θ - 61) / 19 := by
    nlinarith
  have hinner :
      min ((36 * θ - 17) / 19) ((120 * θ - 61) / 19)
        ≤ 4 * θ - 2 :=
    le_trans (min_le_left _ _) hfirst
  unfold lemma9G5Threshold
  rw [min_eq_right hinner]
  exact min_eq_left hthird

/-- The h = 1 witness lies outside the h > 1 hypothesis in the
    ν(α) clause of BHP Lemma 12.  It explains why that hypothesis matters. -/
theorem excluded_h_one_nuCap_exceeds_g5_threshold_witness :
    lemma9G5Threshold (1049 / 2000 : ℝ) <
      nuCap (1049 / 2000 : ℝ) (23 / 50 : ℝ) 1 := by
  norm_num [lemma9G5Threshold, nuCap]


/-- For h ≥ 2, the first branch of BHP's printed ν(α) cap is
    automatically at most 4θ - 2, by the lower endpoint of I_h. -/
theorem nu_first_branch_le_4theta_minus_2
    {θ α : ℝ} {h : ℕ}
    (hh : 2 ≤ h)
    (hθ : (1 / 2 : ℝ) < θ)
    (hαlo : intervalLower θ h ≤ α) :
    2 * (θ - α) / (2 * (h : ℝ) - 1) ≤ 4 * θ - 2 := by
  have hhR : (2 : ℝ) ≤ (h : ℝ) := by
    exact_mod_cast hh
  have hden : 0 < 2 * (h : ℝ) - 1 := by
    nlinarith
  have ht : 0 ≤ θ - 1 / 2 := by
    linarith
  have hcoef : 0 ≤ 2 * (2 * (h : ℝ) - 1) - (2 * (h : ℝ) + 1) := by
    nlinarith
  have hnum :
      2 * (θ - α) ≤ 2 * (2 * (h : ℝ) + 1) * (θ - 1 / 2) := by
    dsimp [intervalLower] at hαlo
    nlinarith
  have hscaled :
      2 * (2 * (h : ℝ) + 1) * (θ - 1 / 2) ≤
        4 * (2 * (h : ℝ) - 1) * (θ - 1 / 2) := by
    have := mul_nonneg ht hcoef
    nlinarith
  apply (div_le_iff₀ hden).2
  calc
    2 * (θ - α) ≤ 2 * (2 * (h : ℝ) + 1) * (θ - 1 / 2) := hnum
    _ ≤ 4 * (2 * (h : ℝ) - 1) * (θ - 1 / 2) := hscaled
    _ = (4 * θ - 2) * (2 * (h : ℝ) - 1) := by ring

/-- The printed BHP Lemma 12 cap satisfies the complete g = 5
    threshold in Lemma 9 whenever h > 1 (equivalently h ≥ 2). -/
theorem nuCap_le_g5_threshold_on_Ih
    {θ α : ℝ} {h : ℕ}
    (hh : 2 ≤ h)
    (hθlo : (131 / 250 : ℝ) < θ)
    (hαlo : intervalLower θ h ≤ α) :
    nuCap θ α h ≤ lemma9G5Threshold θ := by
  have hfirstBranch := nu_first_branch_le_4theta_minus_2 hh (by linarith) hαlo
  have hsecondlethird :
      (36 * θ - 17) / 19 ≤ (120 * θ - 61) / 19 := by
    nlinarith
  have hnuFirst : nuCap θ α h ≤ 4 * θ - 2 := by
    unfold nuCap
    exact le_trans (min_le_left _ _) hfirstBranch
  have hnuSecond : nuCap θ α h ≤ (36 * θ - 17) / 19 := by
    unfold nuCap
    exact min_le_right _ _
  have hnuThird : nuCap θ α h ≤ (120 * θ - 61) / 19 :=
    le_trans hnuSecond hsecondlethird
  unfold lemma9G5Threshold
  exact le_min hnuFirst (le_min hnuSecond hnuThird)

/-- The printed BHP Lemma 12 cap remains strictly above 2θ - 1
    on I_h, for h ≥ 2. -/
theorem nuCap_lower_bound_on_Ih
    {θ α : ℝ} {h : ℕ}
    (hh : 2 ≤ h)
    (hθ : (131 / 250 : ℝ) < θ)
    (hθle : θ ≤ (107 / 200 : ℝ))
    (hαhi : α < intervalUpper θ h) :
    2 * θ - 1 ≤ nuCap θ α h := by
  have hh' : 1 ≤ h := by omega
  exact nuCap_lower_bound hh' (by linarith) (by linarith) hαhi

end
end H12Chi.BHPTheta524ExponentEnvelope
