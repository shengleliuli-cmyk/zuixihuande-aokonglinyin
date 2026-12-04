import Mathlib

/-!
H12χ / BHP: character-transfer parameter adapter and the h = 1
Buchstab-envelope correction.

This file formalizes only real-exponent inequalities.  It does NOT
formalize the analytic large-sieve / Dirichlet-polynomial mean-value
theorem, nor does it prove that the modified BHP Lemma 9 argument
has been carried out for characters.

Important source correction:
BHP, *The Difference Between Consecutive Primes II* (2001), Lemma 12,
p. 544, prints h >= 1.  An abstract h = 1 point can make the printed
 two-branch nu(alpha) cap exceed the full g = 5 threshold when
0.524 < theta < 0.525.  However, in the actual application M(s) is of
type (2.4): each supported m is a product of at most B primes with
p_i < 2w, so its dyadic length exponent alpha is o(1).  Since the
h = 1 interval starts at 3/2 - 2 theta >= 0.43 for theta <= 0.535,
h = 1 is absent for sufficiently large x.  The theorems below formalize
the numerical implication alpha < 0.43 => h >= 2 and then show that
the printed cap satisfies the full g = 5 threshold.  The abstract
witness is retained to prevent accidental use outside this support.

Character transfer parameters:
The 1997 BHP Theorem 4 is explicitly character-valued and works on
well-spaced sets of pairs (t, chi).  BHP 2001 Lemma 9 changes only
Case 2(ii) of that proof, replacing I_1,I_2 by I'_1,I'_2 for g = 5.
The intended character version reruns the 1997 character proof with
that same g = 5 replacement.  In the 2001 application the required
height budget is q T <= X^(1-theta-eps/2).  The substitutions
  theta_char = theta + eps/2, eps_char = eps/4
supply the spacing and exponent margins.  This file checks only those
numerical implications; it does not prove the analytic adaptation.
-/

namespace H12Chi.BHPTheta524CharacterTransfer

noncomputable section

def intervalLower (theta : ℝ) (h : ℕ) : ℝ :=
  (1 / 2 : ℝ) - 2 * (h : ℝ) * (theta - 1 / 2)

def intervalUpper (theta : ℝ) (h : ℕ) : ℝ :=
  (1 / 2 : ℝ) - 2 * ((h : ℝ) - 1) * (theta - 1 / 2)

def printedNuCap (theta alpha : ℝ) (h : ℕ) : ℝ :=
  min (2 * (theta - alpha) / (2 * (h : ℝ) - 1))
    ((36 * theta - 17) / 19)

def gamma5 (theta : ℝ) : ℝ :=
  min (4 * theta - 2)
    (min ((36 * theta - 17) / 19) ((120 * theta - 61) / 19))

def safeNuCap (theta alpha : ℝ) (h : ℕ) : ℝ :=
  min (printedNuCap theta alpha h) (4 * theta - 2)

def characterTheta (theta eps : ℝ) : ℝ := theta + eps / 2

def characterEpsilon (eps : ℝ) : ℝ := eps / 4

/-- The printed two-branch cap in BHP Lemma 12 is at least 2 theta - 1
    whenever alpha lies below the upper endpoint of I_h. -/
theorem printedNuCap_lower
    {theta alpha : ℝ} {h : ℕ}
    (hh : 1 ≤ h)
    (hTheta : (1 / 2 : ℝ) < theta)
    (hThetaLe : theta ≤ 1)
    (hAlphaHi : alpha < intervalUpper theta h) :
    2 * theta - 1 ≤ printedNuCap theta alpha h := by
  have hhR : (1 : ℝ) ≤ (h : ℝ) := by
    exact_mod_cast hh
  have hden : 0 < 2 * (h : ℝ) - 1 := by
    nlinarith
  have hfirst :
      2 * theta - 1 ≤ 2 * (theta - alpha) / (2 * (h : ℝ) - 1) := by
    apply (le_div_iff₀ hden).2
    dsimp [intervalUpper] at hAlphaHi
    nlinarith
  have hsecond :
      2 * theta - 1 ≤ (36 * theta - 17) / 19 := by
    nlinarith
  unfold printedNuCap
  exact le_min hfirst hsecond

/-- The safe cap retains the useful lower bound 2 theta - 1. -/
theorem safeNuCap_lower
    {theta alpha : ℝ} {h : ℕ}
    (hh : 1 ≤ h)
    (hTheta : (1 / 2 : ℝ) < theta)
    (hThetaLe : theta ≤ 1)
    (hAlphaHi : alpha < intervalUpper theta h) :
    2 * theta - 1 ≤ safeNuCap theta alpha h := by
  have hPrinted := printedNuCap_lower hh hTheta hThetaLe hAlphaHi
  have hFirst : 2 * theta - 1 ≤ 4 * theta - 2 := by
    linarith
  unfold safeNuCap
  exact le_min hPrinted hFirst

/-- The second and third g = 5 bounds are ordered throughout
    theta > 0.524. -/
theorem gamma5_second_le_third
    {theta : ℝ}
    (hTheta : (131 / 250 : ℝ) < theta) :
    (36 * theta - 17) / 19 ≤ (120 * theta - 61) / 19 := by
  nlinarith

/-- The safe Buchstab cap always satisfies every g = 5 condition
    appearing in BHP Lemma 9. -/
theorem safeNuCap_le_gamma5
    {theta alpha : ℝ} {h : ℕ}
    (hTheta : (131 / 250 : ℝ) < theta) :
    safeNuCap theta alpha h ≤ gamma5 theta := by
  have hA : safeNuCap theta alpha h ≤ 4 * theta - 2 := by
    unfold safeNuCap
    exact min_le_right _ _
  have hB : safeNuCap theta alpha h ≤ (36 * theta - 17) / 19 := by
    unfold safeNuCap printedNuCap
    exact le_trans (min_le_left _ _) (min_le_right _ _)
  have hBC := gamma5_second_le_third hTheta
  have hC : safeNuCap theta alpha h ≤ (120 * theta - 61) / 19 :=
    le_trans hB hBC
  unfold gamma5
  exact le_min hA (le_min hB hC)

/-- At theta >= 0.525 the extra 4 theta - 2 cap is redundant:
    safeNuCap equals the printed Lemma 12 cap. -/
theorem safeNuCap_eq_printed
    {theta alpha : ℝ} {h : ℕ}
    (hTheta : (21 / 40 : ℝ) ≤ theta) :
    safeNuCap theta alpha h = printedNuCap theta alpha h := by
  have hB : (36 * theta - 17) / 19 ≤ 4 * theta - 2 := by
    nlinarith
  have hPrinted : printedNuCap theta alpha h ≤
      (36 * theta - 17) / 19 := by
    unfold printedNuCap
    exact min_le_right _ _
  unfold safeNuCap
  exact min_eq_left (le_trans hPrinted hB)

/-- A concrete h = 1 point in I_1 where the printed two-branch cap
    exceeds the full g = 5 Lemma 9 threshold.  Lemma 12 does say h >= 1;
    this abstract witness is outside the actual type-(2.4) support for
    large x, as shown by type24_index_ge_two below. -/
theorem h1_printed_cap_witness :
    intervalLower (1049 / 2000 : ℝ) 1 ≤ (23 / 50 : ℝ) ∧
    (23 / 50 : ℝ) < intervalUpper (1049 / 2000 : ℝ) 1 ∧
    gamma5 (1049 / 2000 : ℝ) <
      printedNuCap (1049 / 2000 : ℝ) (23 / 50 : ℝ) 1 := by
  norm_num [intervalLower, intervalUpper, gamma5, printedNuCap]

/-- Throughout the BHP theta interval, the lower endpoint of I_1
    is at least 0.43. -/
theorem intervalLower_one_ge_043
    {theta : ℝ}
    (hThetaHi : theta ≤ (107 / 200 : ℝ)) :
    (43 / 100 : ℝ) ≤ intervalLower theta 1 := by
  dsimp [intervalLower]
  norm_num
  nlinarith

/-- A type-(2.4) length exponent is small for large x.  This abstract
    envelope is the consequence used here: alpha < 0.43.  Indeed, if
    2M = x^alpha and M is supported on products of at most B primes
    p_i < 2w, then 2M < 2^(B+1) w^B and hence
    alpha <= B/log(log x) + (B+1)log(2)/log(x), which is < 0.43
    once x is sufficiently large (B is fixed). -/
theorem type24_small_alpha_excludes_h1
    {theta alpha : ℝ}
    (hThetaHi : theta ≤ (107 / 200 : ℝ))
    (hAlphaSmall : alpha < (43 / 100 : ℝ))
    (hAlphaInI : intervalLower theta 1 ≤ alpha ∧
      alpha < intervalUpper theta 1) : False := by
  have hLower := intervalLower_one_ge_043 hThetaHi
  linarith [hLower, hAlphaInI.1]

/-- If alpha is below the type-(2.4) cutoff and lies in I_h, then
    the BHP index h cannot be 1. -/
theorem type24_index_ge_two
    {theta alpha : ℝ} {h : ℕ}
    (hh : 1 ≤ h)
    (hThetaHi : theta ≤ (107 / 200 : ℝ))
    (hAlphaSmall : alpha < (43 / 100 : ℝ))
    (hAlphaInI : intervalLower theta h ≤ alpha ∧
      alpha < intervalUpper theta h) :
    2 ≤ h := by
  by_contra hNot
  have hEq : h = 1 := by omega
  subst h
  have hFalse := type24_small_alpha_excludes_h1 hThetaHi hAlphaSmall hAlphaInI
  exact hFalse.elim

/-- If the explicit type-(2.4) logarithmic envelope is already below
    0.43, then the Buchstab index is at least two. -/
theorem type24_envelope_index_ge_two
    {theta alpha bound : ℝ} {h : ℕ}
    (hh : 1 ≤ h)
    (hThetaHi : theta ≤ (107 / 200 : ℝ))
    (hAlphaBound : alpha ≤ bound)
    (hBoundSmall : bound < (43 / 100 : ℝ))
    (hAlphaInI : intervalLower theta h ≤ alpha ∧
      alpha < intervalUpper theta h) :
    2 ≤ h := by
  apply type24_index_ge_two hh hThetaHi
    (lt_of_le_of_lt hAlphaBound hBoundSmall) hAlphaInI

/-- For h >= 2, the first branch of BHP's printed nu(alpha) is
    already <= 4 theta - 2.  This is the missing inequality that is
    automatic in the actual type-(2.4) application. -/
theorem firstNuBranch_le_fourTheta_sub_two
    {theta alpha : ℝ} {h : ℕ}
    (hh : 2 ≤ h)
    (hTheta : (1 / 2 : ℝ) < theta)
    (hAlphaLo : intervalLower theta h ≤ alpha) :
    2 * (theta - alpha) / (2 * (h : ℝ) - 1) ≤ 4 * theta - 2 := by
  have hhR : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hden : 0 < 2 * (h : ℝ) - 1 := by nlinarith
  have hfactor : 0 ≤ (2 * (h : ℝ) - 3) * (2 * theta - 1) :=
    mul_nonneg (by nlinarith) (by linarith)
  apply (div_le_iff₀ hden).2
  dsimp [intervalLower] at hAlphaLo
  nlinarith [hfactor]

/-- For h >= 2, the printed two-branch cap satisfies all three
    conditions in the g = 5 exponent threshold of BHP Lemma 9. -/
theorem printedNuCap_le_gamma5_of_h_ge_two
    {theta alpha : ℝ} {h : ℕ}
    (hh : 2 ≤ h)
    (hTheta : (131 / 250 : ℝ) < theta)
    (hAlphaLo : intervalLower theta h ≤ alpha) :
    printedNuCap theta alpha h ≤ gamma5 theta := by
  have hA : printedNuCap theta alpha h ≤ 4 * theta - 2 := by
    unfold printedNuCap
    exact le_trans (min_le_left _ _) 
      (firstNuBranch_le_fourTheta_sub_two hh (by linarith) hAlphaLo)
  have hB : printedNuCap theta alpha h ≤ (36 * theta - 17) / 19 := by
    unfold printedNuCap
    exact min_le_right _ _
  have hC : printedNuCap theta alpha h ≤ (120 * theta - 61) / 19 :=
    le_trans hB (gamma5_second_le_third hTheta)
  unfold gamma5
  exact le_min hA (le_min hB hC)

/-- Replacing theta by theta + eps/2 provides enough spacing room
    for the 1997 character theorem's minus-epsilon condition. -/
theorem character_spacing_transfer
    {theta eps sigma1 sigma2 : ℝ}
    (hEps : 0 < eps)
    (hSpacing : |sigma1 - sigma2| < 2 * theta - 1 + eps / 8) :
    |sigma1 - sigma2| <
      2 * characterTheta theta eps - 1 - characterEpsilon eps := by
  have hMargin :
      2 * theta - 1 + eps / 8 <
        2 * characterTheta theta eps - 1 - characterEpsilon eps := by
    dsimp [characterTheta, characterEpsilon]
    nlinarith
  exact lt_trans hSpacing hMargin

/-- The g = 5 threshold grows by at least 18 eps / 19 under the
    character-theorem shift theta -> theta + eps/2. -/
theorem gamma5_character_shift_lower
    (theta eps : ℝ)
    (hEps : 0 ≤ eps) :
    gamma5 theta + (18 / 19 : ℝ) * eps ≤
      gamma5 (characterTheta theta eps) := by
  let b1 : ℝ := (36 * theta - 17) / 19
  let c1 : ℝ := (120 * theta - 61) / 19
  let b2 : ℝ := (36 * characterTheta theta eps - 17) / 19
  let c2 : ℝ := (120 * characterTheta theta eps - 61) / 19
  let a1 : ℝ := 4 * theta - 2
  let a2 : ℝ := 4 * characterTheta theta eps - 2
  let gain : ℝ := (18 / 19 : ℝ) * eps
  have hA : a1 + gain ≤ a2 := by
    dsimp [a1, a2, gain, characterTheta]
    ring_nf
    nlinarith
  have hB : b1 + gain ≤ b2 := by
    dsimp [b1, b2, gain, characterTheta]
    ring_nf
    norm_num
  have hC : c1 + gain ≤ c2 := by
    dsimp [c1, c2, gain, characterTheta]
    ring_nf
    nlinarith
  have hInner : min b1 c1 + gain ≤ min b2 c2 := by
    apply le_min
    · exact le_trans (add_le_add_left (min_le_left b1 c1) gain) hB
    · exact le_trans (add_le_add_left (min_le_right b1 c1) gain) hC
  unfold gamma5
  change min a1 (min b1 c1) + gain ≤ min a2 (min b2 c2)
  apply le_min
  · exact le_trans (add_le_add_left (min_le_left a1 (min b1 c1)) gain) hA
  · exact le_trans (add_le_add_left (min_le_right a1 (min b1 c1)) gain) hInner

/-- After the character-theorem shift, the g = 5 exponent margin
    still exceeds the original BHP Lemma 9 threshold. -/
theorem gamma5_character_shift_margin
    {theta eps : ℝ}
    (hEps : 0 < eps) :
    gamma5 theta + characterEpsilon eps <
      gamma5 (characterTheta theta eps) := by
  have hShift := gamma5_character_shift_lower theta eps (le_of_lt hEps)
  have hCompare : characterEpsilon eps < (18 / 19 : ℝ) * eps := by
    dsimp [characterEpsilon]
    nlinarith
  linarith

/-- The shifted parameter stays in the 1997 character Theorem 4 range
    for the BHP theta interval and a fixed small epsilon. -/
theorem character_theta_range
    {theta eps : ℝ}
    (hThetaLo : (131 / 250 : ℝ) < theta)
    (hThetaHi : theta ≤ (107 / 200 : ℝ))
    (hEps : 0 < eps)
    (hEpsHi : eps ≤ (1 / 20 : ℝ)) :
    (1 / 2 : ℝ) + characterEpsilon eps < characterTheta theta eps ∧
      characterTheta theta eps < 7 / 12 := by
  constructor
  · dsimp [characterTheta, characterEpsilon]
    nlinarith
  · dsimp [characterTheta]
    nlinarith

/-- The height condition T <= X^(1-theta-eps/2) is exactly the
    qT bound required after the shifted parameter is chosen. -/
theorem character_qT_transfer
    {X q T theta eps : ℝ}
    (hQT : q * T ≤ X ^ (1 - theta - eps / 2)) :
    q * T ≤ X ^ (1 - characterTheta theta eps) := by
  have hExponent :
      1 - characterTheta theta eps = 1 - theta - eps / 2 := by
    dsimp [characterTheta]
    ring
  rw [hExponent]
  exact hQT

end
end H12Chi.BHPTheta524CharacterTransfer
