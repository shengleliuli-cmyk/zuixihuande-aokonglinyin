import Mathlib

/-!
# H12χ: full finite convolution for the concrete BHP `c'_j` region

This file combines the concrete finite Buchstab region with the exact
finite-sum reindexing of the `c'_j` coefficient.

For a core product `r`, an admissible decreasing tuple is obtained by
sorting a `j`-element subset of the prime factors of `r` that lie in
`[w,z)`, subject to the core scale and squared threshold restrictions.
The remaining factor is `m = r / product(tuple)`.

The raw coefficient is indexed by `(r,n,h,tuple)` and uses the original
factorization condition

  (m * product(tuple)) * n * h = k.

The grouped coefficient first sums over all admissible tuples to form the
core coefficient `A_j(r)`, and then uses `r*n*h = k`.

The theorem `actual_cPrime_full_convolution_exact` proves these two finite
expressions are exactly equal.  No analytic estimate is used.

This file does not prove that the real/analytic parameters in BHP are
represented by a particular `Xsq`, nor does it formalize HWW, BHP Lemmas
3--9, Perron estimates, or the final H12χ transfer estimate.
-/

namespace H12Chi.CPrimeFullConvolution

/-- Prime divisors of `r` in the Buchstab interval `[w,z)`. -/
noncomputable def regionPrimeFactors (r w z : ℕ) : Finset ℕ := by
  classical
  exact r.primeFactors.filter (fun p => w ≤ p ∧ p < z)

@[simp]
theorem mem_regionPrimeFactors_iff {r w z p : ℕ} :
    p ∈ regionPrimeFactors r w z ↔
      p ∈ r.primeFactors ∧ w ≤ p ∧ p < z := by
  simp [regionPrimeFactors]

/-- Squared version of the BHP square-root restriction. -/
def squareRootRegionCondition (r Xsq : ℕ) (S : Finset ℕ) : Prop :=
  ∃ p ∈ S,
    (∀ q ∈ S, p ≤ q) ∧
    ((r / S.prod id * (S.erase p).prod id) ^ 2) * p ≤ Xsq

/-- The scale restriction `M ≤ m < 2M`, with `m = r / product(S)`. -/
def coreScaleCondition (r M : ℕ) (S : Finset ℕ) : Prop :=
  M ≤ r / S.prod id ∧ r / S.prod id < 2 * M

/-- Finite family of admissible selected prime subsets. -/
noncomputable def actualSelectionFamily
    (r j w z Xsq M : ℕ) : Finset (Finset ℕ) := by
  classical
  exact ((regionPrimeFactors r w z).powersetCard j).filter
    (fun S => squareRootRegionCondition r Xsq S ∧ coreScaleCondition r M S)

theorem mem_actualSelectionFamily_iff
    {r j w z Xsq M : ℕ} {S : Finset ℕ} :
    S ∈ actualSelectionFamily r j w z Xsq M ↔
      S ⊆ regionPrimeFactors r w z ∧
      S.card = j ∧
      squareRootRegionCondition r Xsq S ∧
      coreScaleCondition r M S := by
  classical
  simp [actualSelectionFamily, and_assoc]

/-- Canonical strictly decreasing ordering of a finite set. -/
noncomputable def descendingList (S : Finset ℕ) : List ℕ :=
  S.sort (fun a b => a ≥ b)

@[simp]
theorem descendingList_toFinset (S : Finset ℕ) :
    (descendingList S).toFinset = S := by
  simp [descendingList]

/-- The actual finite family of ordered tuples in the BHP region. -/
noncomputable def actualTupleFamily
    (r j w z Xsq M : ℕ) : Finset (List ℕ) :=
  (actualSelectionFamily r j w z Xsq M).image descendingList

/-- A subset of the distinct prime factors has pairwise relatively-prime
members, so its product divides the ambient integer. -/
theorem primeFactorSubset_prod_dvd
    {r : ℕ} (hr : r ≠ 0) {S : Finset ℕ}
    (hS : S ⊆ r.primeFactors) :
    S.prod id ∣ r := by
  classical
  have hpair : (S : Set ℕ).Pairwise (Function.onFun IsRelPrime id) := by
    intro p hp q hq hpq
    have hpF : Nat.Prime p ∧ p ∣ r :=
      (Nat.mem_primeFactors_of_ne_zero hr).mp (hS hp)
    have hqF : Nat.Prime q ∧ q ∣ r :=
      (Nat.mem_primeFactors_of_ne_zero hr).mp (hS hq)
    have hpqCoprime : p.Coprime q :=
      (Nat.coprime_primes hpF.1 hqF.1).2 hpq
    exact (Nat.coprime_iff_isRelPrime).mp hpqCoprime
  apply Finset.prod_dvd_of_isRelPrime hpair
  intro p hp
  exact (Nat.mem_primeFactors_of_ne_zero hr).mp (hS hp) |>.2

/-- Every concrete admissible tuple gives the exact factorization
`(r / product(tuple)) * product(tuple) = r`. -/
theorem actualTuple_remainder_factorization
    {r j w z Xsq M : ℕ} (hr : r ≠ 0) {l : List ℕ}
    (hl : l ∈ actualTupleFamily r j w z Xsq M) :
    (r / l.toFinset.prod id) * l.toFinset.prod id = r := by
  classical
  rcases Finset.mem_image.mp hl with ⟨S, hS, hEq⟩
  have hsubset : S ⊆ r.primeFactors := by
    intro p hp
    have hpRange := (mem_actualSelectionFamily_iff.mp hS).1 hp
    exact (mem_regionPrimeFactors_iff.mp hpRange).1
  have hprod : S.prod id ∣ r := primeFactorSubset_prod_dvd hr hsubset
  have hlist : l.toFinset = S := by
    rw [← hEq]
    exact descendingList_toFinset S
  calc
    (r / l.toFinset.prod id) * l.toFinset.prod id
        = (r / S.prod id) * S.prod id := by rw [hlist]
    _ = r := Nat.div_mul_cancel hprod

/-- Collected core coefficient `A_j(r)` for the concrete BHP region. -/
noncomputable def actualCoreCoefficient
    (a : ℕ → ℤ) (r j w z Xsq M : ℕ) : ℤ :=
  ∑ l ∈ actualTupleFamily r j w z Xsq M,
    a (r / l.toFinset.prod id)

/-- Tuple-by-tuple form of the full finite `c'_j` coefficient.  The
condition is expressed using the unique remaining factor `m` and the
selected-prime product. -/
noncomputable def actualRawCPrimeCoefficient
    (a b psi : ℕ → ℤ) (k j w z Xsq M : ℕ) : ℤ :=
  ∑ r ∈ Finset.Icc 1 k,
    ∑ n ∈ Finset.Icc 1 k,
      ∑ h ∈ Finset.Icc 1 k,
        ∑ l ∈ actualTupleFamily r j w z Xsq M,
          (if ((r / l.toFinset.prod id) * l.toFinset.prod id) * n * h = k
            then a (r / l.toFinset.prod id) else 0) * b n * psi h

/-- Grouped convolution form: first collect all tuples into `A_j(r)`, then
convolve with the original `b_n` and sieve/roughness coefficient `psi(h)`. -/
noncomputable def actualGroupedCPrimeCoefficient
    (a b psi : ℕ → ℤ) (k j w z Xsq M : ℕ) : ℤ :=
  ∑ r ∈ Finset.Icc 1 k,
    ∑ n ∈ Finset.Icc 1 k,
      ∑ h ∈ Finset.Icc 1 k,
        (if r * n * h = k
          then actualCoreCoefficient a r j w z Xsq M else 0) * b n * psi h

/-- Pulling two factors independent of the tuple out of a conditional finite
sum. -/
private theorem sum_conditional_mul
    {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → ℤ) (c : Prop) [Decidable c]
    (b d : ℤ) :
    (∑ x ∈ s, (if c then f x else 0) * b * d)
      = (if c then (∑ x ∈ s, f x) else 0) * b * d := by
  classical
  by_cases hc : c
  · simp only [ite_eq_left hc]
    simp_rw [mul_assoc]
    rw [← Finset.sum_mul]
  · simp [hc]

/-- Exact full finite convolution identity for the concrete BHP `c'_j`
region.  The proof uses the factorization of every selected-prime tuple;
there is no analytic estimate in this theorem. -/
theorem actual_cPrime_full_convolution_exact
    (a b psi : ℕ → ℤ) (k j w z Xsq M : ℕ) :
    actualRawCPrimeCoefficient a b psi k j w z Xsq M
      = actualGroupedCPrimeCoefficient a b psi k j w z Xsq M := by
  classical
  unfold actualRawCPrimeCoefficient actualGroupedCPrimeCoefficient
    actualCoreCoefficient
  refine Finset.sum_congr rfl ?_
  intro r hr
  have hr0 : r ≠ 0 := by
    have hr' := Finset.mem_Icc.mp hr
    omega
  refine Finset.sum_congr rfl ?_
  intro n hn
  refine Finset.sum_congr rfl ?_
  intro h hh
  calc
    (∑ l ∈ actualTupleFamily r j w z Xsq M,
      (if ((r / l.toFinset.prod id) * l.toFinset.prod id) * n * h = k
        then a (r / l.toFinset.prod id) else 0) * b n * psi h)
        = ∑ l ∈ actualTupleFamily r j w z Xsq M,
          (if r * n * h = k
            then a (r / l.toFinset.prod id) else 0) * b n * psi h := by
              apply Finset.sum_congr rfl
              intro l hl
              rw [actualTuple_remainder_factorization hr0 hl]
    _ = (if r * n * h = k then
          (∑ l ∈ actualTupleFamily r j w z Xsq M,
            a (r / l.toFinset.prod id)) else 0) * b n * psi h := by
          exact sum_conditional_mul
            (actualTupleFamily r j w z Xsq M)
            (fun l => a (r / l.toFinset.prod id))
            (r * n * h = k) (b n) (psi h)

/-- The grouped coefficient is supported on the expected product relation. -/
theorem actualGroupedCPrimeCoefficient_eq_sum_over_product
    (a b psi : ℕ → ℤ) (k j w z Xsq M : ℕ) :
    actualGroupedCPrimeCoefficient a b psi k j w z Xsq M =
      ∑ r ∈ Finset.Icc 1 k,
        ∑ n ∈ Finset.Icc 1 k,
          ∑ h ∈ Finset.Icc 1 k,
            (if r * n * h = k
              then actualCoreCoefficient a r j w z Xsq M * b n * psi h
              else 0) := by
  classical
  unfold actualGroupedCPrimeCoefficient
  refine Finset.sum_congr rfl ?_
  intro r hr
  refine Finset.sum_congr rfl ?_
  intro n hn
  refine Finset.sum_congr rfl ?_
  intro h hh
  by_cases hc : r * n * h = k
  · simp [hc, mul_assoc]
  · simp [hc]

end H12Chi.CPrimeFullConvolution
