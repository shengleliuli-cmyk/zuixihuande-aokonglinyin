import Mathlib

/-!
# H12χ: divisor-supported finite convolution coefficient bound

This module isolates the purely finite coefficient estimate needed after
`CPrimeFullConvolution`.

For a fixed nonzero `k`, the pairs `(r,n)` are restricted to positive
 divisors of `k` for which `r*n` divides `k`.  The remaining factor is the
unique quotient `h = k / (r*n)`.  Thus there are at most `τ(k)^2` terms.

If the core coefficient and the `b` coefficient are bounded by fixed powers
of `τ(k)`, and the roughness/sieve coefficient has absolute value at most 1,
then the resulting convolution coefficient has a fixed divisor-function
bound.

This is a coefficient-envelope theorem only.  It does not prove the
analytic HWW/BHP/Perron estimates, nor does it yet establish the exact
reindexing from the earlier `Icc`-indexed grouped coefficient to this
`Nat.divisors`-indexed form.
-/

namespace H12Chi.CPrimeConvolutionBound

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

/-- The number of admissible pairs is at most `τ(k)^2`. -/
theorem card_admissibleDivisorPairs_le (k : ℕ) :
    (admissibleDivisorPairs k).card ≤ (k.divisors.card) ^ 2 := by
  classical
  unfold admissibleDivisorPairs
  calc
    ((k.divisors.product k.divisors).filter
        (fun p => p.1 * p.2 ∣ k)).card
        ≤ (k.divisors.product k.divisors).card := Finset.card_filter_le _ _
    _ = k.divisors.card * k.divisors.card := Finset.card_product _ _
    _ = (k.divisors.card) ^ 2 := by rw [pow_two]

/-- The quotient is the unique remaining factor in a divisor pair. -/
theorem admissiblePair_factorization
    {k r n : ℕ}
    (hp : (r, n) ∈ admissibleDivisorPairs k) :
    r * n * (k / (r * n)) = k := by
  have hdiv : r * n ∣ k := (mem_admissibleDivisorPairs_iff.mp hp).2.2
  calc
    r * n * (k / (r * n)) = (k / (r * n)) * (r * n) := Nat.mul_comm _ _
    _ = k := Nat.div_mul_cancel hdiv

/-- The finite divisor-supported convolution coefficient.  The third factor
is uniquely determined by `k/(r*n)`. -/
noncomputable def divisorConvolutionCoefficient
    (A b psi : ℕ → ℤ) (k : ℕ) : ℤ :=
  ∑ p ∈ admissibleDivisorPairs k,
    A p.1 * b p.2 * psi (k / (p.1 * p.2))

/-- A termwise bound for the divisor-supported convolution. -/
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
  rcases (mem_admissibleDivisorPairs_iff.mp hp) with ⟨hr, hn, hmul⟩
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

/-- The full finite convolution coefficient is bounded by one additional
factor `τ(k)^2`, accounting for the two freely chosen divisors `r,n`.
The exponent is independent of the number of Buchstab prime variables used
to construct `A`. -/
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
    exact divisorConvolution_term_natAbs_le hk A b psi hA hb hpsi hp
  have hcard : T.card ≤ (k.divisors.card) ^ 2 := by
    dsimp [T]
    exact card_admissibleDivisorPairs_le k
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

/-- If the core coefficient has exponent `C+1` and the second factor has
exponent `B`, then the complete divisor-supported convolution has exponent
`C+B+3`. -/
theorem divisorConvolutionCoefficient_core_bound
    {k C B : ℕ}
    (hk : k ≠ 0) (A b psi : ℕ → ℤ)
    (hA : ∀ r ∈ k.divisors,
      (A r).natAbs ≤ (r.divisors.card) ^ (C + 1))
    (hb : ∀ n ∈ k.divisors,
      (b n).natAbs ≤ (n.divisors.card) ^ B)
    (hpsi : ∀ h : ℕ, (psi h).natAbs ≤ 1) :
    (divisorConvolutionCoefficient A b psi k).natAbs
      ≤ (k.divisors.card) ^ (C + B + 3) := by
  have h := divisorConvolutionCoefficient_natAbs_le
    hk A b psi hA hb hpsi
  simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h

end H12Chi.CPrimeConvolutionBound
