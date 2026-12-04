import Mathlib

/-!
H12χ / BHP: safe Buchstab cutoff and exponent transfer for the
character-valued Alweiss--Luo Lemma 5.8 / Lemma 5.9 framework.

Important source check: the BHP Lemma 1 page image has P_i >= w
(the text extraction can misread this sign). This matches the
Alweiss--Luo bounded-product-type condition P_i >= w. Thus the input
polynomial types are compatible; this file certifies only the
real-exponent conditions, not the analytic mean-value theorem itself.

This module proves only elementary real-exponent inequalities. It
DOES NOT prove Kumchev's analytic Lemma 2, an extension of AL Lemma 5.9
below its printed delta-range, a Perron estimate, or final H12χ.

The safe cutoff is
  min( 2(δ-α)/(2h-1), (36δ-17)/19, 4δ-2 ).
The additional 4δ-2 cap is the first g=5 condition in Kumchev's
Lemma 2 / BHP Lemma 9.  The conclusion of BHP Lemma 12 is valid for
every smaller ν, so this cap can be imposed without changing the
Buchstab decomposition, provided the analytic g=5 estimate is
available.
-/

namespace H12Chi.BHPTheta524SafeNuAndLemma58

noncomputable section

def intervalUpper (delta : ℝ) (h : ℕ) : ℝ :=
  (1 / 2 : ℝ) - 2 * ((h : ℝ) - 1) * (delta - 1 / 2)

def nuFirstBranch (delta alpha : ℝ) (h : ℕ) : ℝ :=
  2 * (delta - alpha) / (2 * (h : ℝ) - 1)

def nuMiddleBranch (delta : ℝ) : ℝ :=
  (36 * delta - 17) / 19

def nuSafe (delta alpha : ℝ) (h : ℕ) : ℝ :=
  min (min (nuFirstBranch delta alpha h) (nuMiddleBranch delta))
    (4 * delta - 2)

def gammaFive (delta : ℝ) : ℝ :=
  min (4 * delta - 2)
    (min ((36 * delta - 17) / 19) ((120 * delta - 61) / 19))

def alphaStar (delta alpha : ℝ) (h : ℕ) : ℝ :=
  max
    ((2 * (h : ℝ) * (1 - delta) - alpha) / (2 * (h : ℝ) - 1))
    ((2 * ((h : ℝ) - 1) * delta + alpha) / (2 * (h : ℝ) - 1))

def alphaPrime (delta theta aStar : ℝ) : ℝ :=
  max aStar (theta + (1 - delta))

def betaOne59 (delta aStar : ℝ) : ℝ :=
  (3 * delta + 1 - 4 * aStar) / 2

def betaTwo59 (delta aStar : ℝ) : ℝ :=
  (3 + delta - 4 * aStar) / 5

def betaOne58 (delta theta aStar : ℝ) : ℝ :=
  (3 * delta + 1 - 4 * alphaPrime delta theta aStar) / 2 + 2 * theta

def betaTwo58 (delta theta aStar : ℝ) : ℝ :=
  (3 + delta - 4 * alphaPrime delta theta aStar) / 5 + (6 / 5 : ℝ) * theta

def betaCap59 (delta aStar : ℝ) : ℝ :=
  min (betaOne59 delta aStar) (betaTwo59 delta aStar)

def betaCap58 (delta theta aStar : ℝ) : ℝ :=
  min (betaOne58 delta theta aStar) (betaTwo58 delta theta aStar)

/-- In the range δ > 0.524, the second g=5 bound is no larger
    than the third. -/
theorem nu_middle_le_third
    {delta : ℝ} (hdelta : (131 / 250 : ℝ) < delta) :
    (36 * delta - 17) / 19 ≤ (120 * delta - 61) / 19 := by
  nlinarith

/-- The safe Buchstab cutoff satisfies all three g=5 constraints. -/
theorem nuSafe_le_gammaFive
    {delta alpha : ℝ} {h : ℕ}
    (hdelta : (131 / 250 : ℝ) < delta) :
    nuSafe delta alpha h ≤ gammaFive delta := by
  have hfirst : nuSafe delta alpha h ≤ 4 * delta - 2 := by
    unfold nuSafe
    exact min_le_right _ _
  have hsecond : nuSafe delta alpha h ≤ (36 * delta - 17) / 19 := by
    unfold nuSafe nuFirstBranch nuMiddleBranch
    exact le_trans (min_le_left _ _) (min_le_right _ _)
  have hthird : nuSafe delta alpha h ≤ (120 * delta - 61) / 19 :=
    le_trans hsecond (nu_middle_le_third hdelta)
  unfold gammaFive
  exact le_min hfirst (le_min hsecond hthird)

/-- The safe cutoff is no larger than the cutoff printed in BHP/AL. -/
theorem nuSafe_le_printed_cap
    {delta alpha : ℝ} {h : ℕ} :
    nuSafe delta alpha h ≤
      min (nuFirstBranch delta alpha h) (nuMiddleBranch delta) := by
  unfold nuSafe
  exact min_le_left _ _

/-- The extra cap is redundant at and above δ = 0.525. -/
theorem nuSafe_eq_printed_cap
    {delta alpha : ℝ} {h : ℕ}
    (hdelta : (21 / 40 : ℝ) ≤ delta) :
    nuSafe delta alpha h =
      min (nuFirstBranch delta alpha h) (nuMiddleBranch delta) := by
  have hmiddle : nuMiddleBranch delta ≤ 4 * delta - 2 := by
    dsimp [nuMiddleBranch]
    nlinarith
  unfold nuSafe
  rw [min_assoc, min_eq_left hmiddle]

/-- The first branch of ν is at least 2δ-1 on the upper edge of I_h. -/
theorem nuFirstBranch_lower
    {delta alpha : ℝ} {h : ℕ}
    (hh : 1 ≤ h)
    (hdelta : (1 / 2 : ℝ) < delta)
    (halpha : alpha < intervalUpper delta h) :
    2 * delta - 1 ≤ nuFirstBranch delta alpha h := by
  have hhR : (1 : ℝ) ≤ (h : ℝ) := by
    exact_mod_cast hh
  have hden : 0 < 2 * (h : ℝ) - 1 := by
    nlinarith
  have hfirst :
      (2 * delta - 1) * (2 * (h : ℝ) - 1)
        ≤ 2 * (delta - alpha) := by
    dsimp [intervalUpper] at halpha
    nlinarith
  unfold nuFirstBranch
  exact (le_div_iff₀ hden).2 hfirst

/-- The safe cutoff retains the roughness lower bound needed by the
    fine Buchstab decomposition. -/
theorem nuSafe_lower
    {delta alpha : ℝ} {h : ℕ}
    (hh : 1 ≤ h)
    (hdelta : (1 / 2 : ℝ) < delta)
    (hdeltaLe : delta ≤ 1)
    (halpha : alpha < intervalUpper delta h) :
    2 * delta - 1 ≤ nuSafe delta alpha h := by
  have hfirst := nuFirstBranch_lower hh hdelta halpha
  have hmiddle : 2 * delta - 1 ≤ nuMiddleBranch delta := by
    dsimp [nuMiddleBranch]
    nlinarith
  have hcap : 2 * delta - 1 ≤ 4 * delta - 2 := by
    linarith
  unfold nuSafe
  exact le_min (le_min hfirst hmiddle) hcap

/-- In the target θ-window, the safe cutoff remains positive. -/
theorem nuSafe_pos
    {delta alpha : ℝ} {h : ℕ}
    (hh : 1 ≤ h)
    (hdelta : (131 / 250 : ℝ) < delta)
    (hdeltaLe : delta ≤ (21 / 40 : ℝ))
    (halpha : alpha < intervalUpper delta h) :
    0 < nuSafe delta alpha h := by
  have hlo := nuSafe_lower hh (by linarith) (by linarith) halpha
  linarith

/-- The first alpha-star branch lies above 1-δ when α is below 1-δ. -/
theorem alphaStar_lower_left
    {delta alpha : ℝ} {h : ℕ}
    (hh : 1 ≤ h)
    (hdelta : (1 / 2 : ℝ) < delta)
    (halpha : alpha < 1 - delta) :
    1 - delta ≤
      (2 * (h : ℝ) * (1 - delta) - alpha) / (2 * (h : ℝ) - 1) := by
  have hhR : (1 : ℝ) ≤ (h : ℝ) := by
    exact_mod_cast hh
  have hden : 0 < 2 * (h : ℝ) - 1 := by
    nlinarith
  apply (le_div_iff₀ hden).2
  nlinarith

/-- The second alpha-star branch lies above 1-δ when α is above 1-δ. -/
theorem alphaStar_lower_right
    {delta alpha : ℝ} {h : ℕ}
    (hh : 1 ≤ h)
    (hdelta : (1 / 2 : ℝ) < delta)
    (halpha : 1 - delta ≤ alpha) :
    1 - delta ≤
      (2 * ((h : ℝ) - 1) * delta + alpha) / (2 * (h : ℝ) - 1) := by
  have hhR : (1 : ℝ) ≤ (h : ℝ) := by
    exact_mod_cast hh
  have hden : 0 < 2 * (h : ℝ) - 1 := by
    nlinarith
  apply (le_div_iff₀ hden).2
  nlinarith

/-- The alpha-star appearing in BHP/AL lies in [1-δ, 1/2]. -/
theorem alphaStar_in_range
    {delta alpha : ℝ} {h : ℕ}
    (hh : 1 ≤ h)
    (hdelta : (1 / 2 : ℝ) < delta)
    (hlo : (1 / 2 : ℝ) - 2 * (h : ℝ) * (delta - 1 / 2) ≤ alpha)
    (hhi : alpha < intervalUpper delta h) :
    1 - delta ≤ alphaStar delta alpha h ∧
      alphaStar delta alpha h ≤ (1 / 2 : ℝ) := by
  have hhR : (1 : ℝ) ≤ (h : ℝ) := by
    exact_mod_cast hh
  have hden : 0 < 2 * (h : ℝ) - 1 := by
    nlinarith
  have hleft : 1 - delta ≤ alphaStar delta alpha h := by
    by_cases ha : alpha < 1 - delta
    · unfold alphaStar
      exact le_trans (alphaStar_lower_left hh hdelta ha) (le_max_left _ _)
    · have ha' : 1 - delta ≤ alpha := le_of_not_gt ha
      unfold alphaStar
      exact le_trans (alphaStar_lower_right hh hdelta ha') (le_max_right _ _)
  have hA :
      (2 * (h : ℝ) * (1 - delta) - alpha) / (2 * (h : ℝ) - 1)
        ≤ (1 / 2 : ℝ) := by
    apply (div_le_iff₀ hden).2
    nlinarith [hlo]
  have hB :
      (2 * ((h : ℝ) - 1) * delta + alpha) / (2 * (h : ℝ) - 1)
        ≤ (1 / 2 : ℝ) := by
    apply (div_le_iff₀ hden).2
    dsimp [intervalUpper] at hhi
    nlinarith
  have hright : alphaStar delta alpha h ≤ (1 / 2 : ℝ) := by
    unfold alphaStar
    exact max_le hA hB
  exact ⟨hleft, hright⟩

/-- The first beta ceiling from BHP Lemma 12 is no larger than the
    first beta ceiling required by AL Lemma 5.8 after α* is replaced
    by α' = max(α*, θ+1-δ). -/
theorem betaOne59_le_betaOne58
    {delta theta aStar : ℝ}
    (ha : 1 - delta ≤ aStar)
    (htheta : 0 ≤ theta) :
    betaOne59 delta aStar ≤ betaOne58 delta theta aStar := by
  by_cases hcase : aStar ≤ theta + (1 - delta)
  · simp [betaOne58, alphaPrime, max_eq_right hcase, betaOne59]
    nlinarith
  · have hcase' : theta + (1 - delta) ≤ aStar :=
      le_of_lt (lt_of_not_ge hcase)
    simp [betaOne58, alphaPrime, max_eq_left hcase', betaOne59]
    linarith

/-- The second beta ceiling from BHP Lemma 12 is no larger than the
    second beta ceiling required by AL Lemma 5.8. -/
theorem betaTwo59_le_betaTwo58
    {delta theta aStar : ℝ}
    (ha : 1 - delta ≤ aStar)
    (htheta : 0 ≤ theta) :
    betaTwo59 delta aStar ≤ betaTwo58 delta theta aStar := by
  by_cases hcase : aStar ≤ theta + (1 - delta)
  · simp [betaTwo58, alphaPrime, max_eq_right hcase, betaTwo59]
    nlinarith
  · have hcase' : theta + (1 - delta) ≤ aStar :=
      le_of_lt (lt_of_not_ge hcase)
    simp [betaTwo58, alphaPrime, max_eq_left hcase', betaTwo59]
    linarith

/-- Consequently the entire beta interval in BHP Lemma 12 feeds into
    the beta interval of AL Lemma 5.8, preserving the same -2ε margin. -/
theorem betaCap59_le_betaCap58
    {delta theta aStar epsilon : ℝ}
    (ha : 1 - delta ≤ aStar)
    (htheta : 0 ≤ theta) :
    betaCap59 delta aStar - 2 * epsilon ≤
      betaCap58 delta theta aStar - 2 * epsilon := by
  have hcap : betaCap59 delta aStar ≤ betaCap58 delta theta aStar :=
    min_le_min (betaOne59_le_betaOne58 ha htheta)
      (betaTwo59_le_betaTwo58 ha htheta)
  exact sub_le_sub_right hcap (2 * epsilon)

/-- Since α* ≤ 1/2 and δ > 1/2, the AL Lemma 5.8 length condition
    α* ≤ δ+θ-ε can be met with a sufficiently small ε when θ≥0. -/
theorem alphaStar_fits_lemma58
    {delta theta epsilon aStar : ℝ}
    (ha : aStar ≤ (1 / 2 : ℝ))
    (htheta : 0 ≤ theta)
    (hepsilon : 0 ≤ epsilon)
    (hepsilonSmall : epsilon ≤ delta - 1 / 2) :
    aStar ≤ delta + theta - epsilon := by
  linarith

/-- A fixed choice ε_K=0.01 places every δ in (0.524,0.525]
    inside Kumchev Lemma 2's θ-range [1/2+ε_K, 7/12]. -/
theorem kumchev_theta_window
    {delta : ℝ}
    (hdeltaLo : (131 / 250 : ℝ) < delta)
    (hdeltaHi : delta ≤ (21 / 40 : ℝ)) :
    (1 / 2 + 1 / 100 : ℝ) < delta ∧ delta < (7 / 12 : ℝ) := by
  constructor <;> nlinarith

end
end H12Chi.BHPTheta524SafeNuAndLemma58
