import Mathlib

/-!
# H12χ: exact finite reindexing for the BHP `c'_j` coefficient

This file isolates the finite algebraic identity behind the `c'_j` term in
Baker--Harman--Pintz, Lemma 12.

For each core product `r` and Buchstab depth `j`, a finite family `T r j`
records exactly those decreasing prime tuples that satisfy the actual size
and ordering restrictions.  The coefficient attached to a tuple is evaluated
at the unique remaining factor `r / product(tuple)`.

The `c'_j` coefficient is then the convolution of this core coefficient
with the original `b_n` sequence and the roughness indicator `psi(h,w)`:

    k = r * n * h.

The theorem `cPrime_reindexing_exact` proves the exact finite identity between
summing tuple-by-tuple and first collecting the tuple sum into its Dirichlet
coefficient.  No analytic estimate is assumed here.

Limitations:
* The construction of the concrete finite family `T r j` from the real
  inequalities in BHP (including the square-root threshold) is an input to
  this interface and must be instantiated separately.
* The analytic transfer estimate (3.2), HWW, BHP Lemmas 3--9, and Perron
  estimates are not formalized by this file.
-/

namespace H12Chi.CPrimeReindexing

/-- The actual finite admissibility predicate for an ordered Buchstab tuple.
The remaining inequalities are encoded by the selected finite family `T`. -/
def BuchstabTuple (r j : ℕ) (l : List ℕ) : Prop :=
  l.length = j ∧
  l.SortedGT ∧
  ∀ p ∈ l, Nat.Prime p ∧ p ∣ r

/-- Product of the distinct prime factors occurring in a list. -/
noncomputable def tuplePrimeProduct (l : List ℕ) : ℕ :=
  l.toFinset.prod id

/-- The remaining factor after removing the selected prime factors. -/
noncomputable def tupleRemainder (r : ℕ) (l : List ℕ) : ℕ :=
  r / tuplePrimeProduct l

/-- A finite set of distinct prime factors has product dividing the ambient
integer. -/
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

/-- The selected prime product divides the core product. -/
theorem tuplePrimeProduct_dvd
    {r j : ℕ} (hr : r ≠ 0) {l : List ℕ}
    (hl : BuchstabTuple r j l) :
    tuplePrimeProduct l ∣ r := by
  apply primeFactorSubset_prod_dvd hr
  intro p hp
  have hpList : p ∈ l := by simpa using hp
  exact Nat.Prime.mem_primeFactors
    (hl.2.2 p hpList).1 (hl.2.2 p hpList).2 hr

/-- The canonical quotient and selected prime product reconstruct the core
product exactly.  This is the uniqueness fact for the eliminated `m` variable
in the BHP coefficient. -/
theorem tupleRemainder_mul_tuplePrimeProduct
    {r j : ℕ} (hr : r ≠ 0) {l : List ℕ}
    (hl : BuchstabTuple r j l) :
    tupleRemainder r l * tuplePrimeProduct l = r := by
  exact Nat.div_mul_cancel (tuplePrimeProduct_dvd hr hl)

/-- The collected coefficient of the `M_j` factor.  The family `T r j`
contains exactly the tuples satisfying all of the original Buchstab-region
conditions for core product `r`. -/
noncomputable def coreCoefficient
    (a : ℕ → ℤ) (T : ℕ → ℕ → Finset (List ℕ))
    (r j : ℕ) : ℤ :=
  ∑ l ∈ T r j, a (tupleRemainder r l)

/-- Tuple-by-tuple form of the finite `c'_j` coefficient.  The variables
`n` and `h` are the original `b_n` factor and the roughness/sieve factor,
respectively. -/
noncomputable def rawCPrimeCoefficient
    (a b psi : ℕ → ℤ) (T : ℕ → ℕ → Finset (List ℕ))
    (k j : ℕ) : ℤ :=
  ∑ r ∈ Finset.Icc 1 k,
    ∑ n ∈ Finset.Icc 1 k,
      ∑ h ∈ Finset.Icc 1 k,
        ∑ l ∈ T r j,
          (if r * n * h = k then a (tupleRemainder r l) else 0)
            * b n * psi h

/-- Collected convolution form of the same finite `c'_j` coefficient:
`A_j(r) b_n psi(h)` with `r*n*h=k`. -/
noncomputable def groupedCPrimeCoefficient
    (a b psi : ℕ → ℤ) (T : ℕ → ℕ → Finset (List ℕ))
    (k j : ℕ) : ℤ :=
  ∑ r ∈ Finset.Icc 1 k,
    ∑ n ∈ Finset.Icc 1 k,
      ∑ h ∈ Finset.Icc 1 k,
        (if r * n * h = k then coreCoefficient a T r j else 0)
          * b n * psi h

/-- Pulling factors independent of the tuple out of a finite tuple sum. -/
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

/-- Exact reindexing identity for the finite `c'_j` coefficient.
It is simply finite-sum interchange and distributivity; all original
Buchstab restrictions are retained in `T r j`. -/
theorem cPrime_reindexing_exact
    (a b psi : ℕ → ℤ) (T : ℕ → ℕ → Finset (List ℕ))
    (k j : ℕ) :
    rawCPrimeCoefficient a b psi T k j
      = groupedCPrimeCoefficient a b psi T k j := by
  classical
  unfold rawCPrimeCoefficient groupedCPrimeCoefficient coreCoefficient
  refine Finset.sum_congr rfl ?_
  intro r hr
  refine Finset.sum_congr rfl ?_
  intro n hn
  refine Finset.sum_congr rfl ?_
  intro h hh
  exact sum_conditional_mul (T r j)
    (fun l => a (tupleRemainder r l))
    (r * n * h = k) (b n) (psi h)

/-- Every valid tuple gives the intended factorization `r = m * product`. -/
theorem tuple_remainder_factorization
    {r j : ℕ} (hr : r ≠ 0) {l : List ℕ}
    (hl : BuchstabTuple r j l) :
    tupleRemainder r l * tuplePrimeProduct l = r :=
  tupleRemainder_mul_tuplePrimeProduct hr hl

end H12Chi.CPrimeReindexing
