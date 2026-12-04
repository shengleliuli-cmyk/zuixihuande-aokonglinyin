import Mathlib

/-!
# H12χ: concrete finite region for the BHP `c'_j` tuples

The original BHP region in Lemma 12 has

  w ≤ p_j < ... < p_1 < z,
  M ≤ m < 2M,
  m p_1 ... p_{j-1} p_j^(1/2) ≤ X,
  r = m p_1 ... p_j.

We encode the selected primes by a finite subset `S` of `r.primeFactors`.
The least selected prime is `p_j`.  Put

  m = r / S.prod id,
  rest = (S.erase p_j).prod id.

The square-root condition is represented by

  (m * rest)^2 * p_j ≤ Xsq.

`Xsq` is an explicit natural-number parameter representing the square of
an analytic threshold.  The bridge from `x^(2(1-θ))` to this natural-number
parameter is intentionally not asserted here.

This file formalizes the finite region and its unique decreasing-list
representation.  It does not formalize any analytic estimate.
-/

namespace H12Chi.CPrimeActualRegion

/-- Prime divisors of `r` in the Buchstab interval `[w,z)`. -/
noncomputable def regionPrimeFactors (r w z : ℕ) : Finset ℕ :=
  r.primeFactors.filter (fun p => w ≤ p ∧ p < z)

@[simp]
theorem mem_regionPrimeFactors_iff {r w z p : ℕ} :
    p ∈ regionPrimeFactors r w z ↔
      p ∈ r.primeFactors ∧ w ≤ p ∧ p < z := by
  simp [regionPrimeFactors]

/-- The squared smallest-prime threshold.  `p` is the least element of `S`;
`S.erase p` contains exactly the other selected primes. -/
def squareRootRegionCondition (r Xsq : ℕ) (S : Finset ℕ) : Prop :=
  ∃ p ∈ S,
    (∀ q ∈ S, p ≤ q) ∧
    ((r / S.prod id * (S.erase p).prod id) ^ 2) * p ≤ Xsq

/-- The omitted BHP condition `m ∼ M`, with `m = r / product(S)`. -/
def coreScaleCondition (r M : ℕ) (S : Finset ℕ) : Prop :=
  M ≤ r / S.prod id ∧ r / S.prod id < 2 * M

/-- The concrete finite family of `j`-element prime selections satisfying
all the finite BHP region restrictions. -/
noncomputable def actualSelectionFamily
    (r j w z Xsq M : ℕ) : Finset (Finset ℕ) := by
  classical
  exact ((regionPrimeFactors r w z).powersetCard j).filter
    (fun S => squareRootRegionCondition r Xsq S ∧ coreScaleCondition r M S)

/-- Exact membership criterion for the concrete selection family. -/
theorem mem_actualSelectionFamily_iff
    {r j w z Xsq M : ℕ} {S : Finset ℕ} :
    S ∈ actualSelectionFamily r j w z Xsq M ↔
      S ⊆ regionPrimeFactors r w z ∧
      S.card = j ∧
      squareRootRegionCondition r Xsq S ∧
      coreScaleCondition r M S := by
  classical
  simp [actualSelectionFamily, and_assoc]

/-- The canonical decreasing ordering of a finite set. -/
noncomputable def descendingList (S : Finset ℕ) : List ℕ :=
  S.sort (fun a b => a ≥ b)

@[simp]
theorem descendingList_sortedGT (S : Finset ℕ) :
    (descendingList S).SortedGT := by
  simpa [descendingList] using (Finset.sortedGT_sort S)

@[simp]
theorem descendingList_toFinset (S : Finset ℕ) :
    (descendingList S).toFinset = S := by
  simp [descendingList]

@[simp]
theorem descendingList_length (S : Finset ℕ) :
    (descendingList S).length = S.card := by
  simp [descendingList]

/-- The concrete finite family of ordered BHP tuples. -/
noncomputable def actualTupleFamily
    (r j w z Xsq M : ℕ) : Finset (List ℕ) :=
  (actualSelectionFamily r j w z Xsq M).image descendingList

/-- List-level version of the actual BHP region.  The final field expresses
the square-root inequality after squaring, using natural numbers only. -/
def ActualBuchstabTuple
    (r j w z Xsq M : ℕ) (l : List ℕ) : Prop :=
  l.length = j ∧
  l.SortedGT ∧
  (∀ p ∈ l, Nat.Prime p ∧ p ∣ r ∧ w ≤ p ∧ p < z) ∧
  coreScaleCondition r M l.toFinset ∧
  squareRootRegionCondition r Xsq l.toFinset

/-- Two strictly decreasing lists with the same underlying set are equal. -/
theorem list_eq_of_sortedGT_and_toFinset_eq
    {l₁ l₂ : List ℕ}
    (h₁ : l₁.SortedGT) (h₂ : l₂.SortedGT)
    (hset : l₁.toFinset = l₂.toFinset) :
    l₁ = l₂ := by
  have h₁nd : l₁.Nodup :=
    ((List.sortedGT_iff_nodup_and_sortedGE.mp h₁).1)
  have h₂nd : l₂.Nodup :=
    ((List.sortedGT_iff_nodup_and_sortedGE.mp h₂).1)
  have hp : l₁.Perm l₂ :=
    List.perm_of_nodup_nodup_toFinset_eq h₁nd h₂nd hset
  exact List.Perm.eq_of_pairwise' h₁.pairwise h₂.pairwise hp

/-- Every tuple produced from an admissible selection satisfies the BHP
list-level restrictions. -/
theorem actualTupleFamily_sound
    {r j w z Xsq M : ℕ} (hr : r ≠ 0) {l : List ℕ}
    (hl : l ∈ actualTupleFamily r j w z Xsq M) :
    ActualBuchstabTuple r j w z Xsq M l := by
  classical
  rcases Finset.mem_image.mp hl with ⟨S, hS, rfl⟩
  rcases (mem_actualSelectionFamily_iff.mp hS) with
    ⟨hsubset, hcard, hthreshold, hscale⟩
  refine ⟨?_, descendingList_sortedGT S, ?_, ?_, ?_⟩
  · simpa using hcard
  · intro p hp
    have hpS : p ∈ S := by simpa [descendingList] using hp
    have hpRange : p ∈ regionPrimeFactors r w z := hsubset hpS
    rcases mem_regionPrimeFactors_iff.mp hpRange with ⟨hpPF, hpLow, hpHigh⟩
    have hpInfo : Nat.Prime p ∧ p ∣ r :=
      (Nat.mem_primeFactors_of_ne_zero hr).mp hpPF
    exact ⟨hpInfo.1, hpInfo.2, hpLow, hpHigh⟩
  · simpa [descendingList] using hscale
  · simpa [descendingList] using hthreshold

/-- Conversely, every list satisfying the BHP conditions is the canonical
decreasing representative of an admissible selection. -/
theorem actualTupleFamily_complete
    {r j w z Xsq M : ℕ} (hr : r ≠ 0) {l : List ℕ}
    (hl : ActualBuchstabTuple r j w z Xsq M l) :
    l ∈ actualTupleFamily r j w z Xsq M := by
  classical
  let S := l.toFinset
  have hnd : l.Nodup :=
    ((List.sortedGT_iff_nodup_and_sortedGE.mp hl.2.1).1)
  have hcard : S.card = j := by
    simpa [S] using (List.toFinset_card_of_nodup hnd).trans hl.1
  have hsubset : S ⊆ regionPrimeFactors r w z := by
    intro p hpS
    have hpL : p ∈ l := by simpa [S] using hpS
    rcases hl.2.2.1 p hpL with ⟨hpPrime, hpDvd, hpLow, hpHigh⟩
    have hpPF : p ∈ r.primeFactors :=
      Nat.Prime.mem_primeFactors hpPrime hpDvd hr
    exact mem_regionPrimeFactors_iff.mpr ⟨hpPF, hpLow, hpHigh⟩
  have hscale : coreScaleCondition r M S := by
    simpa [S] using hl.2.2.2.1
  have hthreshold : squareRootRegionCondition r Xsq S := by
    simpa [S] using hl.2.2.2.2
  have hSmem : S ∈ actualSelectionFamily r j w z Xsq M :=
    mem_actualSelectionFamily_iff.mpr ⟨hsubset, hcard, hthreshold, hscale⟩
  have hcanonical : descendingList S = l := by
    apply list_eq_of_sortedGT_and_toFinset_eq
    · exact descendingList_sortedGT S
    · exact hl.2.1
    · simp [S, descendingList]
  exact Finset.mem_image.mpr ⟨S, hSmem, hcanonical⟩

/-- Exact characterization of the finite ordered tuple family by the actual
BHP prime, interval, scale, ordering, and squared-threshold conditions. -/
theorem mem_actualTupleFamily_iff
    {r j w z Xsq M : ℕ} (hr : r ≠ 0) {l : List ℕ} :
    l ∈ actualTupleFamily r j w z Xsq M ↔
      ActualBuchstabTuple r j w z Xsq M l := by
  constructor
  · exact actualTupleFamily_sound hr
  · exact actualTupleFamily_complete hr

/-- The canonical decreasing-list map is injective. -/
theorem descendingList_injective :
    Function.Injective descendingList := by
  intro S T h
  have hset := congrArg List.toFinset h
  simpa using hset

/-- The number of actual ordered tuples is at most the number of subsets of
all distinct prime factors of `r`. -/
theorem card_actualTupleFamily_le_pow_two
    (r j w z Xsq M : ℕ) :
    (actualTupleFamily r j w z Xsq M).card ≤ 2 ^ r.primeFactors.card := by
  classical
  have hbase : regionPrimeFactors r w z ⊆ r.primeFactors := by
    exact Finset.filter_subset _ _
  have hsubset : actualSelectionFamily r j w z Xsq M ⊆ r.primeFactors.powerset := by
    intro S hS
    apply Finset.mem_powerset.mpr
    have hmem := (mem_actualSelectionFamily_iff.mp hS).1
    exact hmem.trans hbase
  have himageCard : (actualTupleFamily r j w z Xsq M).card =
      (actualSelectionFamily r j w z Xsq M).card := by
    unfold actualTupleFamily
    exact Finset.card_image_iff.mpr (by
      intro S hS T hT hEq
      exact descendingList_injective hEq)
  calc
    (actualTupleFamily r j w z Xsq M).card
        = (actualSelectionFamily r j w z Xsq M).card := himageCard
    _ ≤ r.primeFactors.powerset.card := Finset.card_le_card hsubset
    _ = 2 ^ r.primeFactors.card := by simp

/-- The product of any finite subset of the distinct prime factors divides
`r`. -/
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

/-- The remaining integer `m = r / product(S)` divides `r`. -/
theorem selectionRemainder_dvd
    {r j w z Xsq M : ℕ} (hr : r ≠ 0) {S : Finset ℕ}
    (hS : S ∈ actualSelectionFamily r j w z Xsq M) :
    r / S.prod id ∣ r := by
  have hsub : S ⊆ r.primeFactors := by
    intro p hp
    have hpRange := (mem_actualSelectionFamily_iff.mp hS).1 hp
    exact (mem_regionPrimeFactors_iff.mp hpRange).1
  have hprod : S.prod id ∣ r := primeFactorSubset_prod_dvd hr hsub
  have hmul : r / S.prod id * S.prod id = r := Nat.div_mul_cancel hprod
  exact ⟨S.prod id, hmul.symm⟩

/-- The remaining integer `m = r / product(S)` is nonzero for `r ≠ 0`. -/
theorem selectionRemainder_ne_zero
    {r j w z Xsq M : ℕ} (hr : r ≠ 0) {S : Finset ℕ}
    (hS : S ∈ actualSelectionFamily r j w z Xsq M) :
    r / S.prod id ≠ 0 := by
  intro hzero
  apply hr
  have hprod : S.prod id ∣ r := by
    apply primeFactorSubset_prod_dvd hr
    intro p hp
    have hpRange := (mem_actualSelectionFamily_iff.mp hS).1 hp
    exact (mem_regionPrimeFactors_iff.mp hpRange).1
  have hmul : r / S.prod id * S.prod id = r := Nat.div_mul_cancel hprod
  calc
    r = r / S.prod id * S.prod id := hmul.symm
    _ = 0 := by rw [hzero, zero_mul]

/-- The concrete core coefficient in the BHP `c'_j` decomposition. -/
noncomputable def actualCoreCoefficient
    (a : ℕ → ℤ) (r j w z Xsq M : ℕ) : ℤ :=
  ∑ l ∈ actualTupleFamily r j w z Xsq M,
    a (r / l.toFinset.prod id)

/-- If two elements both satisfy the least-element property in a finite
selection, they are equal. -/
theorem least_selected_prime_unique
    {S : Finset ℕ} {p q : ℕ}
    (hp : p ∈ S) (hpmin : ∀ x ∈ S, p ≤ x)
    (hq : q ∈ S) (hqmin : ∀ x ∈ S, q ≤ x) :
    p = q := by
  exact Nat.le_antisymm (hpmin q hq) (hqmin p hp)

/-- The concrete core coefficient has a divisor-function bound.  The
exponent loss is independent of the Buchstab depth `j`. -/
theorem actualCoreCoefficient_natAbs_le
    {r j w z Xsq M C : ℕ} (hr : r ≠ 0)
    (hTau : 2 ^ r.primeFactors.card ≤ r.divisors.card)
    (a : ℕ → ℤ)
    (ha : ∀ m : ℕ, m ≠ 0 →
      (a m).natAbs ≤ (m.divisors.card) ^ C) :
    (actualCoreCoefficient a r j w z Xsq M).natAbs
      ≤ (r.divisors.card) ^ (C + 1) := by
  classical
  let T := actualTupleFamily r j w z Xsq M
  have hterm : ∀ l ∈ T,
      (a (r / l.toFinset.prod id)).natAbs ≤ (r.divisors.card) ^ C := by
    intro l hl
    rcases Finset.mem_image.mp hl with ⟨S, hS, hEq⟩
    have hset : l.toFinset = S := by
      simpa using congrArg List.toFinset hEq.symm
    have hremNeS : r / S.prod id ≠ 0 :=
      selectionRemainder_ne_zero hr hS
    have hremDvdS : r / S.prod id ∣ r :=
      selectionRemainder_dvd hr hS
    have hremNe : r / l.toFinset.prod id ≠ 0 := by
      simpa [hset] using hremNeS
    have hremDvd : r / l.toFinset.prod id ∣ r := by
      simpa [hset] using hremDvdS
    have hdivSubset : (r / l.toFinset.prod id).divisors ⊆ r.divisors :=
      Nat.divisors_subset_of_dvd hr hremDvd
    have hcard : (r / l.toFinset.prod id).divisors.card ≤ r.divisors.card :=
      Finset.card_le_card hdivSubset
    exact (ha (r / l.toFinset.prod id) hremNe).trans
      (Nat.pow_le_pow_left hcard C)
  have hcardT : T.card ≤ 2 ^ r.primeFactors.card := by
    dsimp [T]
    exact card_actualTupleFamily_le_pow_two r j w z Xsq M
  unfold actualCoreCoefficient
  calc
    (∑ l ∈ actualTupleFamily r j w z Xsq M,
        a (r / l.toFinset.prod id)).natAbs
        ≤ ∑ l ∈ actualTupleFamily r j w z Xsq M,
            (a (r / l.toFinset.prod id)).natAbs := by
          exact Int.natAbs_sum_le _ _
    _ ≤ ∑ _l ∈ actualTupleFamily r j w z Xsq M,
          (r.divisors.card) ^ C := by
          apply Finset.sum_le_sum
          intro l hl
          exact hterm l (by simpa [T] using hl)
    _ = T.card * (r.divisors.card) ^ C := by simp [T]
    _ ≤ (2 ^ r.primeFactors.card) * (r.divisors.card) ^ C :=
          Nat.mul_le_mul_right _ hcardT
    _ ≤ (r.divisors.card) * (r.divisors.card) ^ C :=
          Nat.mul_le_mul_right _ hTau
    _ = (r.divisors.card) ^ (C + 1) := by
          rw [Nat.pow_succ]
          exact Nat.mul_comm _ _

end H12Chi.CPrimeActualRegion
