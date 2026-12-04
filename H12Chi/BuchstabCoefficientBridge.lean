import Mathlib

/-!
# H12χ: finite coefficient bound for a Buchstab-type prime tuple sum

This module is the next finite-arithmetic bridge after
`FiniteCombinatorics`, `PrimeFactorBridge`, and `DivisorCountBridge`.

It formalizes the following statement.  Let `T` be a finite family of
strictly decreasing lists of distinct prime divisors of a nonzero natural
number `n`.  Associate to a list `l` the remaining factor

    n / (∏ p ∈ l.toFinset, p).

If the original coefficient `a m : ℤ` is bounded by `τ(m)^C` in
absolute value, then the sum over any such filtered family is bounded by
`τ(n)^(C+1)`.

The additional admissibility conditions from the Buchstab decomposition
are represented by the choice of the finite subfamily `T`; filtering a
family cannot increase the counting bound.

Important limitations:
* This file does not prove that the analytic BHP coefficient is exactly
  represented by this finite sum; that reindexing identity is a separate
  formalization goal.
* It does not formalize HWW, BHP, Perron, FGM, or Siegel--Walfisz.
* The divisor inequality `2^ω(n) ≤ τ(n)` is passed as an explicit theorem
  argument, so this file can be checked independently and then combined
  with the already verified `DivisorCountBridge`.
-/

namespace H12Chi

/-- A Buchstab tuple is a strictly decreasing list of distinct prime
factors of `n`, with prescribed length. -/
def BuchstabTuple (n j : ℕ) (l : List ℕ) : Prop :=
  l.length = j ∧
  l.SortedGT ∧
  ∀ p ∈ l, Nat.Prime p ∧ p ∣ n

/-- Product of the distinct prime factors occurring in a list. -/
noncomputable def tuplePrimeProduct (l : List ℕ) : ℕ :=
  l.toFinset.prod id

/-- The remaining factor after removing the selected distinct prime factors. -/
noncomputable def tupleRemainder (n : ℕ) (l : List ℕ) : ℕ :=
  n / tuplePrimeProduct l

/-- A finite family of distinct prime factors has a product dividing `n`.
The pairwise coprimality follows from primality and distinctness. -/
theorem primeFactorSubset_prod_dvd
    {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ}
    (hS : S ⊆ n.primeFactors) :
    S.prod id ∣ n := by
  classical
  have hpair : (S : Set ℕ).Pairwise (Function.onFun IsRelPrime id) := by
    intro p hp q hq hpq
    have hpF : Nat.Prime p ∧ p ∣ n :=
      (Nat.mem_primeFactors_of_ne_zero hn).mp (hS hp)
    have hqF : Nat.Prime q ∧ q ∣ n :=
      (Nat.mem_primeFactors_of_ne_zero hn).mp (hS hq)
    have hpqCoprime : p.Coprime q :=
      (Nat.coprime_primes hpF.1 hqF.1).2 hpq
    exact (Nat.coprime_iff_isRelPrime).mp hpqCoprime
  apply Finset.prod_dvd_of_isRelPrime hpair
  intro p hp
  exact (Nat.mem_primeFactors_of_ne_zero hn).mp (hS hp) |>.2

/-- The product of the prime factors in a Buchstab tuple divides `n`. -/
theorem tuplePrimeProduct_dvd
    {n j : ℕ} (hn : n ≠ 0) {l : List ℕ}
    (hl : BuchstabTuple n j l) :
    tuplePrimeProduct l ∣ n := by
  apply primeFactorSubset_prod_dvd hn
  intro p hp
  have hpList : p ∈ l := by simpa using hp
  exact Nat.Prime.mem_primeFactors
    (hl.2.2 p hpList).1 (hl.2.2 p hpList).2 hn

/-- The remaining factor is nonzero. -/
theorem tupleRemainder_ne_zero
    {n j : ℕ} (hn : n ≠ 0) {l : List ℕ}
    (hl : BuchstabTuple n j l) :
    tupleRemainder n l ≠ 0 := by
  have hdvd : tuplePrimeProduct l ∣ n := tuplePrimeProduct_dvd hn hl
  have hmul : n / tuplePrimeProduct l * tuplePrimeProduct l = n :=
    Nat.div_mul_cancel hdvd
  intro hzero
  apply hn
  calc
    n = n / tuplePrimeProduct l * tuplePrimeProduct l := hmul.symm
    _ = 0 := by
      have hq : n / tuplePrimeProduct l = 0 := by
        simpa [tupleRemainder] using hzero
      rw [hq, zero_mul]

/-- The quotient left after removing the selected primes divides `n`. -/
theorem tupleRemainder_dvd
    {n j : ℕ} (hn : n ≠ 0) {l : List ℕ}
    (hl : BuchstabTuple n j l) :
    tupleRemainder n l ∣ n := by
  have hdvd : tuplePrimeProduct l ∣ n := tuplePrimeProduct_dvd hn hl
  have hmul : n / tuplePrimeProduct l * tuplePrimeProduct l = n :=
    Nat.div_mul_cancel hdvd
  exact ⟨tuplePrimeProduct l, hmul.symm⟩

/-- Strictly decreasing lists with the same underlying finite set are equal.
This is the injectivity step used to count the tuple family. -/
theorem buchstab_eq_of_toFinset_eq
    {l₁ l₂ : List ℕ}
    (h₁ : l₁.SortedGT) (h₂ : l₂.SortedGT)
    (hset : l₁.toFinset = l₂.toFinset) :
    l₁ = l₂ := by
  have h₁nd : l₁.Nodup :=
    ((List.sortedGT_iff_nodup_and_sortedGE).mp h₁).1
  have h₂nd : l₂.Nodup :=
    ((List.sortedGT_iff_nodup_and_sortedGE).mp h₂).1
  have hp : l₁.Perm l₂ :=
    List.perm_of_nodup_nodup_toFinset_eq h₁nd h₂nd hset
  exact List.Perm.eq_of_pairwise' h₁.pairwise h₂.pairwise hp

/-- The number of admissible Buchstab tuples is at most the number of
subsets of the distinct prime factors of `n`. -/
theorem card_buchstabTuples_le_pow_two
    {n j : ℕ} (hn : n ≠ 0)
    (T : Finset (List ℕ))
    (hT : ∀ l ∈ T, BuchstabTuple n j l) :
    T.card ≤ 2 ^ n.primeFactors.card := by
  classical
  have himage : T.image List.toFinset ⊆ n.primeFactors.powerset := by
    intro S hS
    rcases Finset.mem_image.mp hS with ⟨l, hl, rfl⟩
    apply Finset.mem_powerset.mpr
    intro p hp
    have hpList : p ∈ l := by simpa using hp
    exact Nat.Prime.mem_primeFactors
      ((hT l hl).2.2 p hpList).1 ((hT l hl).2.2 p hpList).2 hn
  have hinj : Set.InjOn List.toFinset (T : Set (List ℕ)) := by
    intro l hl l' hl' hEq
    exact buchstab_eq_of_toFinset_eq (hT l hl).2.1 (hT l' hl').2.1 hEq
  have hcard : (T.image List.toFinset).card = T.card :=
    Finset.card_image_iff.mpr hinj
  calc
    T.card = (T.image List.toFinset).card := hcard.symm
    _ ≤ n.primeFactors.powerset.card := Finset.card_le_card himage
    _ = 2 ^ n.primeFactors.card := by simp

/-- Sum the coefficients attached to the remaining factors of a finite
Buchstab tuple family.  All additional Buchstab inequalities may be encoded
in the choice of `T`. -/
noncomputable def buchstabTupleCoefficient
    (a : ℕ → ℤ) (n _j : ℕ) (T : Finset (List ℕ)) : ℤ :=
  ∑ l ∈ T, a (tupleRemainder n l)

/-- Main finite coefficient bound:
if each original coefficient is bounded by `τ(m)^C`, then summing over
any admissible family of distinct prime-factor tuples costs at most one
additional factor `τ(n)`. -/
theorem buchstabTupleCoefficient_natAbs_le
    {n j C : ℕ} (hn : n ≠ 0)
    (T : Finset (List ℕ))
    (hT : ∀ l ∈ T, BuchstabTuple n j l)
    (hTau : 2 ^ n.primeFactors.card ≤ n.divisors.card)
    (a : ℕ → ℤ)
    (ha : ∀ m : ℕ, m ≠ 0 →
      (a m).natAbs ≤ (m.divisors.card) ^ C) :
    (buchstabTupleCoefficient a n j T).natAbs
      ≤ (n.divisors.card) ^ (C + 1) := by
  classical
  let f : List ℕ → ℤ := fun l => a (tupleRemainder n l)
  have hterm : ∀ l ∈ T, (f l).natAbs ≤ (n.divisors.card) ^ C := by
    intro l hl
    have htuple : BuchstabTuple n j l := hT l hl
    have hremNe : tupleRemainder n l ≠ 0 := tupleRemainder_ne_zero hn htuple
    have hremDvd : tupleRemainder n l ∣ n := tupleRemainder_dvd hn htuple
    have hdivSubset : (tupleRemainder n l).divisors ⊆ n.divisors :=
      Nat.divisors_subset_of_dvd hn hremDvd
    have hcard : (tupleRemainder n l).divisors.card ≤ n.divisors.card :=
      Finset.card_le_card hdivSubset
    have hpow :
        ((tupleRemainder n l).divisors.card) ^ C
          ≤ (n.divisors.card) ^ C :=
      Nat.pow_le_pow_left hcard C
    exact (ha (tupleRemainder n l) hremNe).trans hpow
  have hcardT : T.card ≤ 2 ^ n.primeFactors.card :=
    card_buchstabTuples_le_pow_two hn T hT
  calc
    (buchstabTupleCoefficient a n j T).natAbs
        ≤ ∑ l ∈ T, (f l).natAbs := by
          simpa [buchstabTupleCoefficient, f] using
            (Int.natAbs_sum_le T (fun l => f l))
    _ ≤ ∑ _l ∈ T, (n.divisors.card) ^ C := by
          apply Finset.sum_le_sum
          intro l hl
          exact hterm l hl
    _ = T.card * (n.divisors.card) ^ C := by simp
    _ ≤ (2 ^ n.primeFactors.card) * (n.divisors.card) ^ C :=
          Nat.mul_le_mul_right _ hcardT
    _ ≤ (n.divisors.card) * (n.divisors.card) ^ C :=
          Nat.mul_le_mul_right _ hTau
    _ = (n.divisors.card) ^ (C + 1) := by
          rw [Nat.pow_succ]
          exact Nat.mul_comm _ _

end H12Chi
