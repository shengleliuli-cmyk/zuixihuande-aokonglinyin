import Mathlib

/-!
# H12χ: integrated coefficient envelope for the grouped `c'_j` coefficient

This module combines two already separately formalized ingredients:

1. the exact reindexing of the grouped Icc coefficient to the divisor-
   supported convolution;
2. the divisor-convolution coefficient bound.

The reindexing identity is deliberately an explicit proof argument
(`hReindex`).  In the project it should be supplied by the proved
`CPrimeFullConvolution` identity followed by the proved
`CPrimeDivisorSupportEquivalence` identity.  This file does not replace those
proofs with axioms, and does not claim to formalize HWW/BHP/Perron estimates.
-/

namespace H12Chi.CPrimeIntegratedCoefficientEnvelope

/-- Pairs of positive divisors whose product also divides `k`. -/
noncomputable def admissibleDivisorPairs (k : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (k.divisors.product k.divisors).filter (fun p => p.1 * p.2 ∣ k)

@[simp]
theorem mem_admissibleDivisorPairs_iff {k r n : ℕ} :
    (r, n) ∈ admissibleDivisorPairs k ↔
      r ∈ k.divisors ∧ n ∈ k.divisors ∧ r * n ∣ k := by
  classical
  simp [admissibleDivisorPairs, and_left_comm, and_comm]

/-- Divisor-supported convolution; the third factor is the unique quotient. -/
noncomputable def divisorConvolutionCoefficient
    (A b psi : ℕ → ℤ) (k : ℕ) : ℤ :=
  ∑ p ∈ admissibleDivisorPairs k,
    A p.1 * b p.2 * psi (k / (p.1 * p.2))

/-- Original Icc-indexed grouped coefficient. -/
noncomputable def groupedIccConvolutionCoefficient
    (A b psi : ℕ → ℤ) (k : ℕ) : ℤ :=
  ∑ r ∈ Finset.Icc 1 k,
    ∑ n ∈ Finset.Icc 1 k,
      ∑ h ∈ Finset.Icc 1 k,
        (if r * n * h = k then A r else 0) * b n * psi h

/-- The quotient is the unique third factor in an admissible divisor pair. -/
theorem admissiblePair_factorization
    {k r n : ℕ}
    (hp : (r, n) ∈ admissibleDivisorPairs k) :
    r * n * (k / (r * n)) = k := by
  have hdiv : r * n ∣ k := (mem_admissibleDivisorPairs_iff.mp hp).2.2
  calc
    r * n * (k / (r * n)) = (k / (r * n)) * (r * n) := Nat.mul_comm _ _
    _ = k := Nat.div_mul_cancel hdiv

/-- A termwise estimate using the monotonicity of divisor sets under
positive divisibility. -/
theorem divisorConvolution_term_natAbs_le
    {k aExp bExp : ℕ}
    (hk : k ≠ 0) (A b psi : ℕ → ℤ)
    (hA : ∀ r ∈ k.divisors,
      (A r).natAbs ≤ (r.divisors.card) ^ aExp)
    (hb : ∀ n ∈ k.divisors,
      (b n).natAbs ≤ (n.divisors.card) ^ bExp)
    (hpsi : ∀ h : ℕ, (psi h).natAbs ≤ 1)
    {p : ℕ × ℕ} (hp : p ∈ admissibleDivisorPairs k) :
    (A p.1 * b p.2 * psi (k / (p.1 * p.2))).natAbs
      ≤ (k.divisors.card) ^ (aExp + bExp) := by
  classical
  rcases (mem_admissibleDivisorPairs_iff.mp hp) with ⟨hr, hn, _hmul⟩
  have hcardR : p.1.divisors.card ≤ k.divisors.card := by
    apply Finset.card_le_card
    exact Nat.divisors_subset_of_dvd hk (Nat.mem_divisors.mp hr).1
  have hcardN : p.2.divisors.card ≤ k.divisors.card := by
    apply Finset.card_le_card
    exact Nat.divisors_subset_of_dvd hk (Nat.mem_divisors.mp hn).1
  have hA' : (A p.1).natAbs ≤ (k.divisors.card) ^ aExp :=
    (hA p.1 hr).trans (Nat.pow_le_pow_left hcardR aExp)
  have hb' : (b p.2).natAbs ≤ (k.divisors.card) ^ bExp :=
    (hb p.2 hn).trans (Nat.pow_le_pow_left hcardN bExp)
  calc
    (A p.1 * b p.2 * psi (k / (p.1 * p.2))).natAbs
        = (A p.1).natAbs * (b p.2).natAbs *
            (psi (k / (p.1 * p.2))).natAbs := by
              simp [Int.natAbs_mul, mul_assoc]
    _ ≤ ((k.divisors.card) ^ aExp) *
          ((k.divisors.card) ^ bExp) * 1 := by
            exact Nat.mul_le_mul
              (Nat.mul_le_mul hA' hb')
              (hpsi (k / (p.1 * p.2)))
    _ = (k.divisors.card) ^ (aExp + bExp) := by
          simp [Nat.pow_add]

/-- The divisor-supported convolution has the coefficient bound with two
additional divisor-count factors for choosing `r` and `n`. -/
theorem divisorConvolutionCoefficient_natAbs_le
    {k aExp bExp : ℕ}
    (hk : k ≠ 0) (A b psi : ℕ → ℤ)
    (hA : ∀ r ∈ k.divisors,
      (A r).natAbs ≤ (r.divisors.card) ^ aExp)
    (hb : ∀ n ∈ k.divisors,
      (b n).natAbs ≤ (n.divisors.card) ^ bExp)
    (hpsi : ∀ h : ℕ, (psi h).natAbs ≤ 1) :
    (divisorConvolutionCoefficient A b psi k).natAbs
      ≤ (k.divisors.card) ^ (aExp + bExp + 2) := by
  classical
  let T := admissibleDivisorPairs k
  have hterm : ∀ p ∈ T,
      (A p.1 * b p.2 * psi (k / (p.1 * p.2))).natAbs
        ≤ (k.divisors.card) ^ (aExp + bExp) := by
    intro p hp
    exact divisorConvolution_term_natAbs_le hk A b psi hA hb hpsi
      (by simpa [T] using hp)
  have hcard : T.card ≤ (k.divisors.card) ^ 2 := by
    dsimp [T]
    calc
      ((k.divisors.product k.divisors).filter
          (fun p => p.1 * p.2 ∣ k)).card
          ≤ (k.divisors.product k.divisors).card := Finset.card_filter_le _ _
      _ = k.divisors.card * k.divisors.card := Finset.card_product _ _
      _ = (k.divisors.card) ^ 2 := by rw [pow_two]
  unfold divisorConvolutionCoefficient
  calc
    (∑ p ∈ admissibleDivisorPairs k,
        A p.1 * b p.2 * psi (k / (p.1 * p.2))).natAbs
        ≤ ∑ p ∈ admissibleDivisorPairs k,
            (k.divisors.card) ^ (aExp + bExp) := by
              apply le_trans (Int.natAbs_sum_le _ _)
              apply Finset.sum_le_sum
              intro p hp
              exact hterm p (by simpa [T] using hp)
    _ = (admissibleDivisorPairs k).card *
          (k.divisors.card) ^ (aExp + bExp) := by simp
    _ ≤ ((k.divisors.card) ^ 2) *
          (k.divisors.card) ^ (aExp + bExp) :=
          Nat.mul_le_mul_right _ hcard
    _ = (k.divisors.card) ^ (aExp + bExp + 2) := by
          rw [← Nat.pow_add]
          congr 1
          omega

/-- Main integration theorem.  `hReindex` is supplied by the already proved
finite reindexing modules; `hA` is supplied by the actual Buchstab-core
coefficient estimate. -/
theorem groupedIccConvolutionCoefficient_natAbs_le
    {k aExp bExp : ℕ}
    (hk : k ≠ 0) (A b psi : ℕ → ℤ)
    (hReindex : groupedIccConvolutionCoefficient A b psi k =
      divisorConvolutionCoefficient A b psi k)
    (hA : ∀ r ∈ k.divisors,
      (A r).natAbs ≤ (r.divisors.card) ^ aExp)
    (hb : ∀ n ∈ k.divisors,
      (b n).natAbs ≤ (n.divisors.card) ^ bExp)
    (hpsi : ∀ h : ℕ, (psi h).natAbs ≤ 1) :
    (groupedIccConvolutionCoefficient A b psi k).natAbs
      ≤ (k.divisors.card) ^ (aExp + bExp + 2) := by
  rw [hReindex]
  exact divisorConvolutionCoefficient_natAbs_le hk A b psi hA hb hpsi

/-- Specialized exponent: a core bound `τ(r)^(C+1)` and a second-factor
bound `τ(n)^B` yield `τ(k)^(C+B+3)` for the complete grouped coefficient. -/
theorem groupedIccConvolutionCoefficient_core_bound
    {k C B : ℕ}
    (hk : k ≠ 0) (A b psi : ℕ → ℤ)
    (hReindex : groupedIccConvolutionCoefficient A b psi k =
      divisorConvolutionCoefficient A b psi k)
    (hA : ∀ r ∈ k.divisors,
      (A r).natAbs ≤ (r.divisors.card) ^ (C + 1))
    (hb : ∀ n ∈ k.divisors,
      (b n).natAbs ≤ (n.divisors.card) ^ B)
    (hpsi : ∀ h : ℕ, (psi h).natAbs ≤ 1) :
    (groupedIccConvolutionCoefficient A b psi k).natAbs
      ≤ (k.divisors.card) ^ (C + B + 3) := by
  have h := groupedIccConvolutionCoefficient_natAbs_le
    hk A b psi hReindex hA hb hpsi
  simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h

end H12Chi.CPrimeIntegratedCoefficientEnvelope
