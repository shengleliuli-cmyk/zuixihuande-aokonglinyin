import Mathlib

/-!
# H12χ: support equivalence between the Icc-indexed and divisor-indexed
finite convolutions.

This module proves a purely finite identity.  It identifies the triples
`(r,n,h)` in `1..k` satisfying `r*n*h = k` with the divisor pairs `(r,n)`
such that `r*n ∣ k`, with the third coordinate uniquely given by
`k / (r*n)`.

The result is designed to be instantiated with the concrete core coefficient
from `CPrimeFullConvolution`.  No analytic estimate (HWW, BHP, Perron, or
Siegel--Walfisz) is used here.
-/

namespace H12Chi.CPrimeDivisorSupportEquivalence

/-- Positive-divisor pairs whose product divides `k`. -/
noncomputable def admissibleDivisorPairs (k : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (k.divisors.product k.divisors).filter (fun p => p.1 * p.2 ∣ k)

@[simp]
theorem mem_admissibleDivisorPairs_iff {k r n : ℕ} :
    (r, n) ∈ admissibleDivisorPairs k ↔
      r ∈ k.divisors ∧ n ∈ k.divisors ∧ r * n ∣ k := by
  classical
  simp [admissibleDivisorPairs, and_left_comm, and_comm]

/-- The same support, first written using the explicit interval `1..k`. -/
noncomputable def admissibleIccPairs (k : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact ((Finset.Icc 1 k).product (Finset.Icc 1 k)).filter
    (fun p => p.1 * p.2 ∣ k)

@[simp]
theorem mem_admissibleIccPairs_iff {k r n : ℕ} :
    (r, n) ∈ admissibleIccPairs k ↔
      r ∈ Finset.Icc 1 k ∧ n ∈ Finset.Icc 1 k ∧ r * n ∣ k := by
  classical
  simp [admissibleIccPairs, and_left_comm, and_comm]

/-- For nonzero `k`, the positive divisors are exactly the elements of
`Icc 1 k` that divide `k`.  Consequently the two pair supports agree. -/
theorem admissibleDivisorPairs_eq_admissibleIccPairs
    {k : ℕ} (hk : k ≠ 0) :
    admissibleDivisorPairs k = admissibleIccPairs k := by
  classical
  ext p
  rcases p with ⟨r, n⟩
  rw [mem_admissibleDivisorPairs_iff, mem_admissibleIccPairs_iff]
  constructor
  · rintro ⟨hr, hn, hrn⟩
    rcases Nat.mem_divisors.mp hr with ⟨hrdvd, _⟩
    rcases Nat.mem_divisors.mp hn with ⟨hndvd, _⟩
    have hkpos : 0 < k := Nat.pos_of_ne_zero hk
    have hrle : r ≤ k := Nat.le_of_dvd hkpos hrdvd
    have hnle : n ≤ k := Nat.le_of_dvd hkpos hndvd
    have hrpos : 0 < r := Nat.pos_of_mem_divisors hr
    have hnpos : 0 < n := Nat.pos_of_mem_divisors hn
    exact ⟨Finset.mem_Icc.mpr ⟨by omega, hrle⟩,
      Finset.mem_Icc.mpr ⟨by omega, hnle⟩, hrn⟩
  · rintro ⟨hr, hn, hrn⟩
    have hrdvd : r ∣ k :=
      dvd_trans (show r ∣ r * n from ⟨n, rfl⟩) hrn
    have hndvd : n ∣ k :=
      dvd_trans (show n ∣ r * n from ⟨r, by rw [Nat.mul_comm]⟩) hrn
    exact ⟨Nat.mem_divisors.mpr ⟨hrdvd, hk⟩,
      Nat.mem_divisors.mpr ⟨hndvd, hk⟩, hrn⟩

/-- The quotient is the unique third factor associated with an admissible
pair. -/
theorem divisorPair_quotient_factorization
    {k r n : ℕ} (hdiv : r * n ∣ k) :
    r * n * (k / (r * n)) = k := by
  calc
    r * n * (k / (r * n)) = (k / (r * n)) * (r * n) := Nat.mul_comm _ _
    _ = k := Nat.div_mul_cancel hdiv

/-- Any factor `h` satisfying `r*n*h=k` is the quotient `k/(r*n)`.
The positivity hypothesis is explicit so that cancellation in `ℕ` is valid. -/
theorem thirdFactor_eq_div
    {k r n h : ℕ} (hrnPos : 0 < r * n)
    (hdiv : r * n ∣ k) (heq : r * n * h = k) :
    h = k / (r * n) := by
  have hq : r * n * (k / (r * n)) = k :=
    divisorPair_quotient_factorization hdiv
  exact Nat.mul_left_cancel hrnPos (heq.trans hq.symm)

/-- Icc-indexed convolution as it appears after the finite `c'_j`
grouping identity. -/
noncomputable def groupedIccConvolutionCoefficient
    (A b psi : ℕ → ℤ) (k : ℕ) : ℤ :=
  ∑ r ∈ Finset.Icc 1 k,
    ∑ n ∈ Finset.Icc 1 k,
      ∑ h ∈ Finset.Icc 1 k,
        (if r * n * h = k then A r else 0) * b n * psi h

/-- Divisor-indexed version, with the third factor recovered by division. -/
noncomputable def divisorConvolutionCoefficient
    (A b psi : ℕ → ℤ) (k : ℕ) : ℤ :=
  ∑ p ∈ admissibleDivisorPairs k,
    A p.1 * b p.2 * psi (k / (p.1 * p.2))

/-- The inner sum over `h` has at most one nonzero term. -/
theorem sum_thirdFactor_eq_ite
    {k r n : ℕ} (hk : k ≠ 0)
    (hr : r ∈ Finset.Icc 1 k) (hn : n ∈ Finset.Icc 1 k)
    (A b psi : ℕ → ℤ) :
    (∑ h ∈ Finset.Icc 1 k,
      (if r * n * h = k then A r else 0) * b n * psi h)
      = if r * n ∣ k then A r * b n * psi (k / (r * n)) else 0 := by
  classical
  by_cases hdiv : r * n ∣ k
  · have hrpos : 0 < r := by
      have h := Finset.mem_Icc.mp hr
      omega
    have hnpos : 0 < n := by
      have h := Finset.mem_Icc.mp hn
      omega
    have hrnPos : 0 < r * n := Nat.mul_pos hrpos hnpos
    have hqfac : r * n * (k / (r * n)) = k := by
      calc
        r * n * (k / (r * n)) = (k / (r * n)) * (r * n) := Nat.mul_comm _ _
        _ = k := Nat.div_mul_cancel hdiv
    have hqne : k / (r * n) ≠ 0 := by
      intro hq
      rw [hq] at hqfac
      simp at hqfac
      exact hk hqfac.symm
    have hqmem : k / (r * n) ∈ Finset.Icc 1 k := by
      apply Finset.mem_Icc.mpr
      constructor
      · exact Nat.one_le_iff_ne_zero.mpr hqne
      · exact Nat.div_le_self k (r * n)
    have huniq : ∀ h, r * n * h = k → h = k / (r * n) := by
      intro h heq
      exact Nat.mul_left_cancel hrnPos (heq.trans hqfac.symm)
    rw [Finset.sum_eq_single (k / (r * n))]
    · simp only [if_pos hqfac, if_pos hdiv]
    · intro h hh hne
      have hfalse : r * n * h ≠ k := by
        intro heq
        exact hne (huniq h heq)
      simp [hfalse]
    · intro hnot
      exact (hnot hqmem).elim
  · have hzero : ∀ h ∈ Finset.Icc 1 k,
        (if r * n * h = k then A r else 0) * b n * psi h = 0 := by
      intro h hh
      have hfalse : r * n * h ≠ k := by
        intro heq
        apply hdiv
        exact ⟨h, heq.symm⟩
      simp [hfalse]
    rw [Finset.sum_eq_zero hzero]
    simp [hdiv]

/-- First collapse the `h` coordinate, then keep the explicit Icc pair support. -/
theorem groupedIcc_eq_IccPairCoefficient
    {k : ℕ} (hk : k ≠ 0) (A b psi : ℕ → ℤ) :
    groupedIccConvolutionCoefficient A b psi k =
      ∑ p ∈ admissibleIccPairs k,
        A p.1 * b p.2 * psi (k / (p.1 * p.2)) := by
  classical
  unfold groupedIccConvolutionCoefficient
  let S := Finset.Icc 1 k
  calc
    (∑ r ∈ S, ∑ n ∈ S, ∑ h ∈ S,
        (if r * n * h = k then A r else 0) * b n * psi h)
        = ∑ r ∈ S, ∑ n ∈ S,
            (if r * n ∣ k then A r * b n * psi (k / (r * n)) else 0) := by
          apply Finset.sum_congr rfl
          intro r hr
          apply Finset.sum_congr rfl
          intro n hn
          exact sum_thirdFactor_eq_ite hk hr hn A b psi
    _ = ∑ p ∈ S.product S,
          (if p.1 * p.2 ∣ k then A p.1 * b p.2 * psi (k / (p.1 * p.2)) else 0) := by
          rw [← Finset.sum_product']
          rfl
    _ = ∑ p ∈ (S.product S).filter (fun p => p.1 * p.2 ∣ k),
          A p.1 * b p.2 * psi (k / (p.1 * p.2)) := by
          rw [← Finset.sum_filter]
    _ = ∑ p ∈ admissibleIccPairs k,
          A p.1 * b p.2 * psi (k / (p.1 * p.2)) := by
          rfl

/-- Main support equivalence: the original Icc-indexed grouped coefficient
is exactly the divisor-indexed convolution coefficient. -/
theorem groupedIcc_eq_divisorConvolutionCoefficient
    {k : ℕ} (hk : k ≠ 0) (A b psi : ℕ → ℤ) :
    groupedIccConvolutionCoefficient A b psi k =
      divisorConvolutionCoefficient A b psi k := by
  classical
  rw [groupedIcc_eq_IccPairCoefficient hk A b psi]
  unfold divisorConvolutionCoefficient
  rw [← admissibleDivisorPairs_eq_admissibleIccPairs hk]

end H12Chi.CPrimeDivisorSupportEquivalence
