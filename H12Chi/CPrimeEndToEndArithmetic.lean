import Mathlib

/-!
# H12χ: end-to-end finite arithmetic envelope for the actual grouped c'_j coefficient

This single-file package includes the previously checked finite arithmetic
components and proves that their interfaces can be instantiated together.
The final theorem starts with coefficient bounds for the input sequences and
ends with a divisor-function bound for the actual raw BHP-style finite sum.
It does not assert any analytic mean-value estimate.
-/


/-! BEGIN INCLUDED MODULE: DivisorCountBridge.lean -/


/-!
# H12χ: bridge from distinct prime factors to divisor counting

This file formalizes the elementary inequality

    2 ^ (n.primeFactors.card) ≤ n.divisors.card

for nonzero natural numbers.  The proof injects the powerset of the distinct
prime factors into the interval of exponent vectors bounded by `n.factorization`,
then uses Mathlib's factorization description of `Nat.divisors`.

This is a finite arithmetic result only.  It does not formalize the analytic
BHP/HWW/Perron estimates, nor does it prove H12χ.
-/

namespace H12Chi

/-- The squarefree exponent vector associated with a finite set of naturals:
coordinate `p` is `1` precisely when `p` belongs to `S`. -/
noncomputable def subsetIndicator (S : Finset ℕ) : ℕ →₀ ℕ :=
  Finsupp.onFinset S (fun p => if p ∈ S then 1 else 0) (by
    intro p hp
    by_contra hnot
    simp [hnot] at hp)

@[simp]
theorem subsetIndicator_apply (S : Finset ℕ) (p : ℕ) :
    subsetIndicator S p = if p ∈ S then 1 else 0 := by
  simp [subsetIndicator]

/-- The squarefree exponent vector is bounded coordinatewise by the
factorization of `n` whenever `S` is a subset of its distinct prime factors. -/
theorem subsetIndicator_le_factorization
    {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ}
    (hS : S ⊆ n.primeFactors) :
    subsetIndicator S ≤ n.factorization := by
  rw [Finsupp.le_def]
  intro p
  by_cases hp : p ∈ S
  · have hpD : p ∈ n.primeFactors := hS hp
    have hpInfo : Nat.Prime p ∧ p ∣ n :=
      (Nat.mem_primeFactors_of_ne_zero hn).mp hpD
    have hfac : 1 ≤ n.factorization p :=
      (Nat.Prime.dvd_iff_one_le_factorization hpInfo.1 hn).mp hpInfo.2
    simpa [hp] using hfac
  · simp [hp]

/-- The map from finite sets to their squarefree exponent vectors is injective. -/
theorem subsetIndicator_injective :
    Function.Injective subsetIndicator := by
  intro S T h
  apply Finset.ext
  intro p
  have hp := congrArg (fun f : ℕ →₀ ℕ => f p) h
  by_cases hs : p ∈ S <;> by_cases ht : p ∈ T <;>
    simp [subsetIndicator_apply, hs, ht] at hp ⊢

/-- The powerset of the distinct prime factors injects into the interval
`Iic n.factorization`. -/
theorem card_powerset_primeFactors_le_card_factorization_Iic
    {n : ℕ} (hn : n ≠ 0) :
    (n.primeFactors.powerset).card ≤ (Finset.Iic n.factorization).card := by
  classical
  let enc : Finset ℕ → ℕ →₀ ℕ := subsetIndicator
  have hinj : Set.InjOn enc (n.primeFactors.powerset : Set (Finset ℕ)) := by
    intro S hS T hT hST
    exact subsetIndicator_injective hST
  have himage : n.primeFactors.powerset.image enc ⊆ Finset.Iic n.factorization := by
    intro f hf
    rcases Finset.mem_image.mp hf with ⟨S, hS, rfl⟩
    exact Finset.mem_Iic.mpr
      (subsetIndicator_le_factorization hn (Finset.mem_powerset.mp hS))
  have hcard : (n.primeFactors.powerset.image enc).card =
      n.primeFactors.powerset.card :=
    Finset.card_image_iff.mpr hinj
  calc
    n.primeFactors.powerset.card =
        (n.primeFactors.powerset.image enc).card := hcard.symm
    _ ≤ (Finset.Iic n.factorization).card := Finset.card_le_card himage

/-- Mathlib's factorization parametrization of divisors preserves cardinality. -/
theorem card_divisors_eq_card_factorization_Iic
    {n : ℕ} (hn : n ≠ 0) :
    n.divisors.card = (Finset.Iic n.factorization).card := by
  rw [Nat.divisors_eq_map_attach_Iic_factorization_prod_pow hn]
  simp

/-- For every nonzero natural number, the number of squarefree choices of
its distinct prime factors is at most its number of positive divisors. -/
theorem two_pow_card_primeFactors_le_card_divisors
    {n : ℕ} (hn : n ≠ 0) :
    2 ^ n.primeFactors.card ≤ n.divisors.card := by
  rw [card_divisors_eq_card_factorization_Iic hn]
  calc
    2 ^ n.primeFactors.card = n.primeFactors.powerset.card := by simp
    _ ≤ (Finset.Iic n.factorization).card :=
      card_powerset_primeFactors_le_card_factorization_Iic hn

/-- `omegaCount` is the number of distinct prime divisors. -/
def omegaCount (n : ℕ) : ℕ := n.primeFactors.card

/-- `tauCount` is the number of positive divisors. -/
def tauCount (n : ℕ) : ℕ := n.divisors.card

/-- The elementary number-theoretic inequality `2^ω(n) ≤ τ(n)`. -/
theorem two_pow_omegaCount_le_tauCount
    {n : ℕ} (hn : n ≠ 0) :
    2 ^ omegaCount n ≤ tauCount n := by
  exact two_pow_card_primeFactors_le_card_divisors hn

end H12Chi


/-! END INCLUDED MODULE: DivisorCountBridge.lean -/


/-! BEGIN INCLUDED MODULE: CPrimeActualRegion.lean -/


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


/-! END INCLUDED MODULE: CPrimeActualRegion.lean -/


/-! BEGIN INCLUDED MODULE: CPrimeFullConvolution.lean -/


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


/-! END INCLUDED MODULE: CPrimeFullConvolution.lean -/


/-! BEGIN INCLUDED MODULE: CPrimeDivisorSupportEquivalence_v2.lean -/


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


/-! END INCLUDED MODULE: CPrimeDivisorSupportEquivalence_v2.lean -/


/-! BEGIN INCLUDED MODULE: CPrimeConvolutionBound_v2.lean -/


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


/-! END INCLUDED MODULE: CPrimeConvolutionBound_v2.lean -/


namespace H12Chi.CPrimeEndToEndArithmetic

open H12Chi

/-- The tuple families in the actual-region coefficient estimate and the
full-convolution identity are definitionally the same finite family. -/
theorem actualTupleFamily_eq
    (r j w z Xsq M : ℕ) :
    H12Chi.CPrimeFullConvolution.actualTupleFamily r j w z Xsq M =
      H12Chi.CPrimeActualRegion.actualTupleFamily r j w z Xsq M := by
  rfl

/-- The two presentations of the actual core coefficient agree. -/
theorem actualCoreCoefficient_eq
    (a : ℕ → ℤ) (r j w z Xsq M : ℕ) :
    H12Chi.CPrimeFullConvolution.actualCoreCoefficient a r j w z Xsq M =
      H12Chi.CPrimeActualRegion.actualCoreCoefficient a r j w z Xsq M := by
  rfl

/-- The actual grouped coefficient is the support-equivalence module's
Icc-indexed convolution after instantiating its first coefficient by the
concrete Buchstab core. -/
theorem actualGrouped_eq_supportGrouped
    (a b psi : ℕ → ℤ) (k j w z Xsq M : ℕ) :
    H12Chi.CPrimeFullConvolution.actualGroupedCPrimeCoefficient
        a b psi k j w z Xsq M =
      H12Chi.CPrimeDivisorSupportEquivalence.groupedIccConvolutionCoefficient
        (fun r => H12Chi.CPrimeActualRegion.actualCoreCoefficient
          a r j w z Xsq M) b psi k := by
  rfl

/-- The two divisor-supported convolution definitions have the same finite
support and summand. -/
theorem supportDivisorConv_eq_boundDivisorConv
    (A b psi : ℕ → ℤ) (k : ℕ) :
    H12Chi.CPrimeDivisorSupportEquivalence.divisorConvolutionCoefficient
        A b psi k =
      H12Chi.CPrimeConvolutionBound.divisorConvolutionCoefficient A b psi k := by
  rfl

/-- The actual Buchstab core satisfies the divisor-function coefficient
bound required by the convolution estimate. -/
theorem actualCore_bound_for_divisors
    {k j w z Xsq M C : ℕ} (hk : k ≠ 0)
    (a : ℕ → ℤ)
    (ha : ∀ m : ℕ, m ≠ 0 →
      (a m).natAbs ≤ (m.divisors.card) ^ C) :
    ∀ r ∈ k.divisors,
      (H12Chi.CPrimeActualRegion.actualCoreCoefficient
        a r j w z Xsq M).natAbs ≤ (r.divisors.card) ^ (C + 1) := by
  intro r hr
  have hrpos : 0 < r := Nat.pos_of_mem_divisors hr
  have hrne : r ≠ 0 := ne_of_gt hrpos
  exact H12Chi.CPrimeActualRegion.actualCoreCoefficient_natAbs_le
    hrne
    (H12Chi.two_pow_card_primeFactors_le_card_divisors hrne)
    a ha

/-- End-to-end coefficient envelope for the actual grouped c'_j coefficient.
The only arithmetic inputs are the pointwise divisor-function bounds for the
original coefficients and the unit bound for the sieve coefficient. -/
theorem actualGroupedCPrimeCoefficient_natAbs_le
    {k j w z Xsq M C B : ℕ} (hk : k ≠ 0)
    (a b psi : ℕ → ℤ)
    (ha : ∀ m : ℕ, m ≠ 0 →
      (a m).natAbs ≤ (m.divisors.card) ^ C)
    (hb : ∀ n ∈ k.divisors,
      (b n).natAbs ≤ (n.divisors.card) ^ B)
    (hpsi : ∀ h : ℕ, (psi h).natAbs ≤ 1) :
    (H12Chi.CPrimeFullConvolution.actualGroupedCPrimeCoefficient
      a b psi k j w z Xsq M).natAbs
      ≤ (k.divisors.card) ^ (C + B + 3) := by
  let A : ℕ → ℤ := fun r =>
    H12Chi.CPrimeActualRegion.actualCoreCoefficient a r j w z Xsq M
  have hA : ∀ r ∈ k.divisors,
      (A r).natAbs ≤ (r.divisors.card) ^ (C + 1) := by
    intro r hr
    exact actualCore_bound_for_divisors hk a ha r hr
  have hReindex :
      H12Chi.CPrimeDivisorSupportEquivalence.groupedIccConvolutionCoefficient
          A b psi k =
        H12Chi.CPrimeDivisorSupportEquivalence.divisorConvolutionCoefficient
          A b psi k :=
    H12Chi.CPrimeDivisorSupportEquivalence.groupedIcc_eq_divisorConvolutionCoefficient
      hk A b psi
  have hBound :=
    H12Chi.CPrimeConvolutionBound.divisorConvolutionCoefficient_core_bound
      hk A b psi hA hb hpsi
  calc
    (H12Chi.CPrimeFullConvolution.actualGroupedCPrimeCoefficient
        a b psi k j w z Xsq M).natAbs
        = (H12Chi.CPrimeDivisorSupportEquivalence.groupedIccConvolutionCoefficient
            A b psi k).natAbs := by
              rw [actualGrouped_eq_supportGrouped]
    _ = (H12Chi.CPrimeDivisorSupportEquivalence.divisorConvolutionCoefficient
          A b psi k).natAbs := congrArg Int.natAbs hReindex
    _ = (H12Chi.CPrimeConvolutionBound.divisorConvolutionCoefficient
          A b psi k).natAbs := by
            rw [supportDivisorConv_eq_boundDivisorConv]
    _ ≤ (k.divisors.card) ^ (C + B + 3) := hBound

/-- The tuple-by-tuple raw coefficient has the same bound, by the exact
finite convolution identity already proved for the concrete BHP region. -/
theorem actualRawCPrimeCoefficient_natAbs_le
    {k j w z Xsq M C B : ℕ} (hk : k ≠ 0)
    (a b psi : ℕ → ℤ)
    (ha : ∀ m : ℕ, m ≠ 0 →
      (a m).natAbs ≤ (m.divisors.card) ^ C)
    (hb : ∀ n ∈ k.divisors,
      (b n).natAbs ≤ (n.divisors.card) ^ B)
    (hpsi : ∀ h : ℕ, (psi h).natAbs ≤ 1) :
    (H12Chi.CPrimeFullConvolution.actualRawCPrimeCoefficient
      a b psi k j w z Xsq M).natAbs
      ≤ (k.divisors.card) ^ (C + B + 3) := by
  have hEq :=
    H12Chi.CPrimeFullConvolution.actual_cPrime_full_convolution_exact
      a b psi k j w z Xsq M
  calc
    (H12Chi.CPrimeFullConvolution.actualRawCPrimeCoefficient
        a b psi k j w z Xsq M).natAbs
        = (H12Chi.CPrimeFullConvolution.actualGroupedCPrimeCoefficient
            a b psi k j w z Xsq M).natAbs := by
              rw [hEq]
    _ ≤ (k.divisors.card) ^ (C + B + 3) :=
      actualGroupedCPrimeCoefficient_natAbs_le hk a b psi ha hb hpsi

end H12Chi.CPrimeEndToEndArithmetic
