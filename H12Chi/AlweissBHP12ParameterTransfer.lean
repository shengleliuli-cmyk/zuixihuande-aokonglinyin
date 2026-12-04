import Mathlib

noncomputable section

namespace H12Chi

/-- The interval I_h used in BHP Lemma 12. -/
def bhpIh12 (theta : ℝ) (h : ℕ) : Set ℝ :=
  Set.Ico
    (1 / 2 - 2 * (h : ℝ) * (theta - 1 / 2))
    (1 / 2 - 2 * ((h : ℝ) - 1) * (theta - 1 / 2))

/-- The interval I_h used in Alweiss--Luo Lemma 5.9. -/
def alweissIh59 (delta : ℝ) (h : ℕ) : Set ℝ :=
  Set.Ico
    (1 / 2 - 2 * (h : ℝ) * (delta - 1 / 2))
    (1 / 2 - 2 * ((h : ℝ) - 1) * (delta - 1 / 2))

/-- The BHP and Alweiss--Luo interval partition has identical endpoints
when the short-interval exponents are identified. -/
theorem bhpIh12_eq_alweissIh59 (theta : ℝ) (h : ℕ) :
    bhpIh12 theta h = alweissIh59 theta h := by
  rfl

/-- BHP Lemma 12's shifted exponent alpha-star. -/
def bhpAlphaStar12 (alpha theta : ℝ) (h : ℕ) : ℝ :=
  max
    ((2 * (h : ℝ) * (1 - theta) - alpha) / (2 * (h : ℝ) - 1))
    ((2 * ((h : ℝ) - 1) * theta + alpha) / (2 * (h : ℝ) - 1))

/-- Alweiss--Luo Lemma 5.9's shifted exponent alpha-star. -/
def alweissAlphaStar59 (alpha delta : ℝ) (h : ℕ) : ℝ :=
  max
    ((2 * (h : ℝ) * (1 - delta) - alpha) / (2 * (h : ℝ) - 1))
    ((2 * ((h : ℝ) - 1) * delta + alpha) / (2 * (h : ℝ) - 1))

/-- Exact equality of the shifted exponents. -/
theorem bhpAlphaStar12_eq_alweissAlphaStar59
    (alpha theta : ℝ) (h : ℕ) :
    bhpAlphaStar12 alpha theta h = alweissAlphaStar59 alpha theta h := by
  rfl

/-- The beta upper bound in BHP Lemma 12. -/
def bhpBetaCap12 (alphaStar theta eps : ℝ) : ℝ :=
  min
    ((3 * theta + 1 - 4 * alphaStar) / 2)
    ((3 + theta - 4 * alphaStar) / 5) - 2 * eps

/-- The beta upper bound in Alweiss--Luo Lemma 5.9. -/
def alweissBetaCap59 (alphaStar delta eps : ℝ) : ℝ :=
  min
    ((3 * delta + 1 - 4 * alphaStar) / 2)
    ((3 + delta - 4 * alphaStar) / 5) - 2 * eps

/-- The beta admissibility bounds agree exactly under delta = theta. -/
theorem bhpBetaCap12_eq_alweissBetaCap59
    (alphaStar theta eps : ℝ) :
    bhpBetaCap12 alphaStar theta eps =
      alweissBetaCap59 alphaStar theta eps := by
  rfl

/-- BHP Lemma 12's upper bound nu(alpha). -/
def bhpNu12 (alpha theta : ℝ) (h : ℕ) : ℝ :=
  min
    ((2 * (theta - alpha)) / (2 * (h : ℝ) - 1))
    ((36 * theta - 17) / 19)

/-- Alweiss--Luo Lemma 5.9's upper bound nu(alpha). -/
def alweissNu59 (alpha delta : ℝ) (h : ℕ) : ℝ :=
  min
    ((2 * (delta - alpha)) / (2 * (h : ℝ) - 1))
    ((36 * delta - 17) / 19)

/-- Exact equality of the admissible roughness exponents. -/
theorem bhpNu12_eq_alweissNu59
    (alpha theta : ℝ) (h : ℕ) :
    bhpNu12 alpha theta h = alweissNu59 alpha theta h := by
  rfl

/-- For a common h, the BHP and Alweiss--Luo hypotheses on alpha,
beta, and nu are literally the same real inequalities. -/
theorem bhpLemma12_parameter_iff_alweissLemma59
    (alpha beta theta eps nu : ℝ) (h : ℕ) :
    (alpha ∈ bhpIh12 theta h ∧
      0 ≤ beta ∧ beta ≤ bhpBetaCap12
        (bhpAlphaStar12 alpha theta h) theta eps ∧
      nu ≤ bhpNu12 alpha theta h) ↔
    (alpha ∈ alweissIh59 theta h ∧
      0 ≤ beta ∧ beta ≤ alweissBetaCap59
        (alweissAlphaStar59 alpha theta h) theta eps ∧
      nu ≤ alweissNu59 alpha theta h) := by
  simp only [bhpIh12_eq_alweissIh59,
    bhpAlphaStar12_eq_alweissAlphaStar59,
    bhpBetaCap12_eq_alweissBetaCap59,
    bhpNu12_eq_alweissNu59]

/-- The AL modulus cap Q <= z*x^(-delta-eta), with
z = x^(theta+eps), delta = theta, and eta = eps/2,
has exponent eps/2. -/
theorem alweissH12_modulusExponent_identity
    (theta eps : ℝ) :
    (theta + eps) - theta - eps / 2 = eps / 2 := by
  ring

/-- On the endpoint range covered by Alweiss--Luo, theta is below one,
which is the elementary condition used when comparing the second term
in nu(alpha) with 2*theta-1. -/
theorem alweissTheta_lt_one
    (theta : ℝ)
    (hlo : (21 : ℝ) / 40 ≤ theta)
    (hhi : theta ≤ (107 : ℝ) / 200) :
    theta < 1 := by
  linarith

/-- The BHP/Alweiss--Luo direct parameter transfer is intended for the
common short-interval range delta = theta >= 0.525. -/
theorem bhpEndpoint_in_alweissRange
    (theta : ℝ)
    (hlo : (21 : ℝ) / 40 ≤ theta)
    (hhi : theta ≤ (107 : ℝ) / 200) :
    (21 : ℝ) / 40 ≤ theta ∧ theta ≤ (107 : ℝ) / 200 := by
  exact ⟨hlo, hhi⟩

end H12Chi
