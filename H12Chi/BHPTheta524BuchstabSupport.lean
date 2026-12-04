import Mathlib

/-!
# H12χ Module 20: Buchstab support recursion and the missing rough-core condition

This module formalizes the finite support mechanism behind Buchstab's identity.

The first part is the integer version of the rough-number recursion

  R(x,y) = R(x,z) + sum_{y < p <= z} R(x/p,p-1),

with the prime ranges chosen so that every rough integer in the layer is
assigned to its unique least prime factor.  The proof follows the finite
least-prime-fiber argument used in OpenAI/math's
`OAI/NumberTheory/Jacobsthal/Estimates/RoughRecursion.lean`.

The second part audits the existing finite model for BHP Lemma 12's c'_k(j).
In the paper, c'_k(j) is obtained by replacing ψ(h_j,p_j) with ψ(h_j,w).
Therefore its residual factor h_j must be w-rough.  The earlier
`actualSelectionFamily` conditions (prime selection, interval, scale, and
square-root cutoff) do not by themselves imply that condition.  We define a
rough-core-filtered version and give an explicit counterexample to the
unfiltered implication.

No analytic character estimate, Perron estimate, or H12χ theorem is claimed.
-/

namespace H12Chi.BuchstabSupportRecursion

open scoped BigOperators

/-- An integer is `y`-rough when it is 1 or every prime divisor is > y. -/
def IsRough (m y : ℕ) : Prop :=
  m = 1 ∨ ∀ p : ℕ, p.Prime → p ∣ m → y < p

@[simp]
theorem one_isRough (y : ℕ) : IsRough 1 y := Or.inl rfl

theorem isRough_of_minFac_lt {m y : ℕ} (h : y < m.minFac) :
    IsRough m y := by
  right
  intro p hp hpm
  exact h.trans_le (Nat.minFac_le_of_dvd hp.two_le hpm)

theorem minFac_lt_of_isRough {m y : ℕ} (hm : m ≠ 1)
    (h : IsRough m y) : y < m.minFac := by
  rcases h with hOne | hDivisors
  · exact (hm hOne).elim
  · exact hDivisors m.minFac (Nat.minFac_prime hm) (Nat.minFac_dvd m)

theorem isRough_iff_minFac {m y : ℕ} (hm : m ≠ 1) :
    IsRough m y ↔ y < m.minFac :=
  ⟨minFac_lt_of_isRough hm, isRough_of_minFac_lt⟩

/-- Positive integers at most `x` with no prime factor at most `y`. -/
noncomputable def roughSet (x y : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 x).filter fun m => IsRough m y

@[simp]
theorem mem_roughSet {x y m : ℕ} :
    m ∈ roughSet x y ↔ 1 ≤ m ∧ m ≤ x ∧ IsRough m y := by
  classical
  simp [roughSet, and_assoc]

noncomputable def roughCount (x y : ℕ) : ℕ := (roughSet x y).card

/-- The layer removed when the roughness threshold rises from `y` to `z`.
Its least prime factor lies in `(y,z]`. -/
noncomputable def roughLayer (x y z : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 2 x).filter fun m => y < m.minFac ∧ m.minFac ≤ z

@[simp]
theorem mem_roughLayer {x y z m : ℕ} :
    m ∈ roughLayer x y z ↔
      2 ≤ m ∧ m ≤ x ∧ y < m.minFac ∧ m.minFac ≤ z := by
  classical
  simp [roughLayer, and_assoc]

/-- The fiber of integers whose least prime factor is exactly `p`. -/
noncomputable def leastPrimeFiber (x p : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 2 x).filter fun m => m.minFac = p

@[simp]
theorem mem_leastPrimeFiber {x p m : ℕ} :
    m ∈ leastPrimeFiber x p ↔ 2 ≤ m ∧ m ≤ x ∧ m.minFac = p := by
  classical
  simp [leastPrimeFiber, and_assoc]

/-- Primes indexing the Buchstab layer. -/
def layerPrimes (y z : ℕ) : Finset ℕ :=
  (Finset.Ioc y z).filter Nat.Prime

@[simp]
theorem mem_layerPrimes {y z p : ℕ} :
    p ∈ layerPrimes y z ↔ y < p ∧ p ≤ z ∧ p.Prime := by
  simp [layerPrimes, and_assoc]

/-- If `p` is prime and `k` is `(p-1)`-rough, then `p` is the least prime
factor of `p*k`.  This is the uniqueness mechanism for the recursion. -/
theorem minFac_mul_eq_left_of_prime_of_rough {p k : ℕ}
    (hp : p.Prime) (hk : 1 ≤ k)
    (hrough : IsRough k (p - 1)) :
    (p * k).minFac = p := by
  have hprod : p * k ≠ 1 := by
    have hpk : 2 * 1 ≤ p * k := Nat.mul_le_mul hp.two_le hk
    have : 2 ≤ p * k := by simpa using hpk
    omega
  apply le_antisymm
  · exact Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p k)
  · have hqprime : (p * k).minFac.Prime := Nat.minFac_prime hprod
    have hqdiv : (p * k).minFac ∣ p * k := Nat.minFac_dvd (p * k)
    rcases hqprime.dvd_mul.mp hqdiv with hqp | hqk
    · exact le_of_eq (Nat.prime_dvd_prime_iff_eq hqprime hp |>.mp hqp).symm
    · rcases hrough with hkOne | hkDivisors
      · subst k
        simpa using (le_of_eq hp.minFac_eq.symm)
      · have := hkDivisors (p * k).minFac hqprime hqk
        omega

/-- Removing the least prime factor from `m` leaves a `(p-1)`-rough
quotient. -/
theorem rough_of_minFac_eq_prime {m p : ℕ}
    (_hm : 2 ≤ m) (_hp : p.Prime) (hmin : m.minFac = p) :
    IsRough (m / p) (p - 1) := by
  right
  intro q hq hqdiv
  have hpdiv : p ∣ m := by simpa [hmin] using Nat.minFac_dvd m
  have hrecover : p * (m / p) = m := Nat.mul_div_cancel' hpdiv
  have hqdivm : q ∣ m := by
    rw [← hrecover]
    exact dvd_mul_of_dvd_right hqdiv p
  have hle : p ≤ q := by
    rw [← hmin]
    exact Nat.minFac_le_of_dvd hq.two_le hqdivm
  have hpMinus : p - 1 < p := Nat.sub_one_lt (ne_of_gt (Nat.Prime.pos _hp))
  exact hpMinus.trans_le hle

/-- A least-prime fiber is in bijection with the rough integers after
removing that prime. -/
theorem card_leastPrimeFiber_eq_roughCount {x p : ℕ}
    (hp : p.Prime) :
    (leastPrimeFiber x p).card = roughCount (x / p) (p - 1) := by
  rw [roughCount]
  symm
  apply Finset.card_bij (fun k _ => p * k)
  · intro k hk
    rw [mem_leastPrimeFiber]
    have hk' := mem_roughSet.mp hk
    refine ⟨?_, ?_, minFac_mul_eq_left_of_prime_of_rough hp hk'.1 hk'.2.2⟩
    · have hpk : 2 * 1 ≤ p * k := Nat.mul_le_mul hp.two_le hk'.1
      simpa using hpk
    · have hmul : k * p ≤ x :=
        (Nat.le_div_iff_mul_le hp.pos).mp hk'.2.1
      simpa [mul_comm] using hmul
  · intro k₁ hk₁ k₂ hk₂ hmul
    exact Nat.eq_of_mul_eq_mul_left hp.pos hmul
  · intro m hm
    have hm' := mem_leastPrimeFiber.mp hm
    have hpdiv : p ∣ m := by
      simpa [hm'.2.2] using Nat.minFac_dvd m
    refine ⟨m / p, ?_, ?_⟩
    · rw [mem_roughSet]
      refine ⟨?_, Nat.div_le_div_right hm'.2.1,
        rough_of_minFac_eq_prime hm'.1 hp hm'.2.2⟩
      exact Nat.div_pos (by
        rw [← hm'.2.2]
        exact Nat.minFac_le (by omega)) hp.pos
    · exact Nat.mul_div_cancel' hpdiv

/-- The rough set splits into the more-rough integers and the least-prime
layer. -/
theorem roughSet_eq_union_layer {x y z : ℕ} (hyz : y ≤ z) :
    roughSet x y = roughSet x z ∪ roughLayer x y z := by
  classical
  ext m
  by_cases hm1 : m = 1
  · subst m
    simp
  have hmrough_y : IsRough m y ↔ y < m.minFac := isRough_iff_minFac hm1
  have hmrough_z : IsRough m z ↔ z < m.minFac := isRough_iff_minFac hm1
  by_cases hmx : 1 ≤ m ∧ m ≤ x
  · have hm2 : 2 ≤ m := by omega
    simp only [mem_roughSet, Finset.mem_union, mem_roughLayer,
      hmrough_y, hmrough_z, hmx.1, hmx.2, hm2, true_and]
    omega
  · simp only [mem_roughSet, Finset.mem_union, mem_roughLayer,
      hmrough_y, hmrough_z]
    omega

theorem roughSet_disjoint_layer (x y z : ℕ) :
    Disjoint (roughSet x z) (roughLayer x y z) := by
  classical
  rw [Finset.disjoint_left]
  intro m hmrough hmlayer
  have hm1 : m ≠ 1 := by
    have := (mem_roughLayer.mp hmlayer).1
    omega
  have hzlt : z < m.minFac :=
    (isRough_iff_minFac hm1).mp (mem_roughSet.mp hmrough).2.2
  exact (not_lt_of_ge (mem_roughLayer.mp hmlayer).2.2.2) hzlt

theorem roughCount_eq_add_layer {x y z : ℕ} (hyz : y ≤ z) :
    roughCount x y = roughCount x z + (roughLayer x y z).card := by
  simp only [roughCount, roughSet_eq_union_layer hyz,
    Finset.card_union_of_disjoint (roughSet_disjoint_layer x y z)]

theorem roughLayer_mapsTo_layerPrimes {x y z : ℕ} :
    (roughLayer x y z : Set ℕ).MapsTo Nat.minFac (layerPrimes y z) := by
  intro m hm
  have hm' := mem_roughLayer.mp hm
  exact mem_layerPrimes.mpr
    ⟨hm'.2.2.1, hm'.2.2.2, Nat.minFac_prime (by omega)⟩

theorem roughLayer_fiber_eq {x y z p : ℕ}
    (hp : p ∈ layerPrimes y z) :
    {m ∈ roughLayer x y z | m.minFac = p} = leastPrimeFiber x p := by
  classical
  ext m
  have hp' := mem_layerPrimes.mp hp
  simp only [Finset.mem_filter, mem_roughLayer, mem_leastPrimeFiber]
  constructor
  · rintro ⟨⟨hm2, hmx, -, -⟩, hmin⟩
    exact ⟨hm2, hmx, hmin⟩
  · rintro ⟨hm2, hmx, hmin⟩
    exact ⟨⟨hm2, hmx, hmin ▸ hp'.1, hmin ▸ hp'.2.1⟩, hmin⟩

theorem card_roughLayer_eq_sum_roughCount (x y z : ℕ) :
    (roughLayer x y z).card =
      ∑ p ∈ layerPrimes y z, roughCount (x / p) (p - 1) := by
  rw [Finset.card_eq_sum_card_fiberwise roughLayer_mapsTo_layerPrimes]
  apply Finset.sum_congr rfl
  intro p hp
  rw [roughLayer_fiber_eq hp, card_leastPrimeFiber_eq_roughCount
    (mem_layerPrimes.mp hp).2.2]

/-- The exact finite Buchstab recursion for the number of rough integers. -/
theorem roughCount_buchstab_recursion {x y z : ℕ} (hyz : y ≤ z) :
    roughCount x y = roughCount x z +
      ∑ p ∈ layerPrimes y z, roughCount (x / p) (p - 1) := by
  rw [roughCount_eq_add_layer hyz, card_roughLayer_eq_sum_roughCount]

/-- Half-open endpoint convention matching BHP's `w ≤ p < z`.
The translation is `IsRough n (w-1) ↔ ψ(n,w)=1`, so the layer-prime
range in the sum is exactly `[w,z)`. -/
theorem roughCount_buchstab_half_open {x w z : ℕ} (hwz : w ≤ z) :
    roughCount x (w - 1) = roughCount x (z - 1) +
      ∑ p ∈ layerPrimes (w - 1) (z - 1),
        roughCount (x / p) (p - 1) := by
  apply roughCount_buchstab_recursion
  omega

/-- Every recursive first argument strictly decreases for primes p and x≥2. -/
theorem quotient_lt_of_prime {x p : ℕ}
    (hx : 2 ≤ x) (hp : p.Prime) : x / p < x := by
  have hxpos : 0 < x := by omega
  have hpgt : 1 < p := by
    exact lt_of_lt_of_le (by norm_num : 1 < 2) hp.two_le
  exact Nat.div_lt_self hxpos hpgt

/-- The canonical factorization attached to an element of the Buchstab
layer: its least prime p and the remaining `(p-1)`-rough quotient k satisfy
m = p*k. -/
theorem roughLayer_minFac_factorization {x y z m : ℕ}
    (hm : m ∈ roughLayer x y z) :
    let p := m.minFac
    let k := m / p
    p.Prime ∧ y < p ∧ p ≤ z ∧ IsRough k (p - 1) ∧ p * k = m := by
  have hm' := mem_roughLayer.mp hm
  have hpPrime : m.minFac.Prime := Nat.minFac_prime (by omega)
  have hpDiv : m.minFac ∣ m := Nat.minFac_dvd m
  have hkRough : IsRough (m / m.minFac) (m.minFac - 1) :=
    rough_of_minFac_eq_prime hm'.1 hpPrime rfl
  have hfactor : m.minFac * (m / m.minFac) = m :=
    Nat.mul_div_cancel' hpDiv
  dsimp
  exact ⟨hpPrime, hm'.2.2.1, hm'.2.2.2, hkRough, hfactor⟩

end H12Chi.BuchstabSupportRecursion


namespace H12Chi.BuchstabSupportRecursion

/-- The prime factors of r in the half-open BHP interval [w,z). -/
noncomputable def regionPrimeFactors (r w z : ℕ) : Finset ℕ :=
  r.primeFactors.filter fun p => w ≤ p ∧ p < z

@[simp]
theorem mem_regionPrimeFactors_iff {r w z p : ℕ} :
    p ∈ regionPrimeFactors r w z ↔
      p ∈ r.primeFactors ∧ w ≤ p ∧ p < z := by
  simp [regionPrimeFactors]

def squareRootRegionCondition (r Xsq : ℕ) (S : Finset ℕ) : Prop :=
  ∃ p ∈ S, (∀ q ∈ S, p ≤ q) ∧
    ((r / S.prod id * (S.erase p).prod id) ^ 2) * p ≤ Xsq

def coreScaleCondition (r M : ℕ) (S : Finset ℕ) : Prop :=
  M ≤ r / S.prod id ∧ r / S.prod id < 2 * M

/-- The unfiltered finite selection family used by the earlier c'_j model. -/
noncomputable def actualSelectionFamily
    (r j w z Xsq M : ℕ) : Finset (Finset ℕ) := by
  classical
  exact ((regionPrimeFactors r w z).powersetCard j).filter
    fun S => squareRootRegionCondition r Xsq S ∧ coreScaleCondition r M S

@[simp]
theorem mem_actualSelectionFamily_iff
    {r j w z Xsq M : ℕ} {S : Finset ℕ} :
    S ∈ actualSelectionFamily r j w z Xsq M ↔
      S ⊆ regionPrimeFactors r w z ∧ S.card = j ∧
      squareRootRegionCondition r Xsq S ∧ coreScaleCondition r M S := by
  classical
  simp [actualSelectionFamily, and_assoc]

/-- `IsRough n (w-1)` is exactly the integer form of the paper's
`ψ(n,w)=1`: every prime divisor of n is at least w. -/
def roughCoreCondition (r w : ℕ) (S : Finset ℕ) : Prop :=
  IsRough (r / S.prod id) (w - 1)

/-- Corrected finite c'_j support: impose the omitted `ψ(h_j,w)` condition
on the residual factor after the selected prime factors are removed. -/
noncomputable def roughCoreSelectionFamily
    (r j w z Xsq M : ℕ) : Finset (Finset ℕ) := by
  classical
  exact (actualSelectionFamily r j w z Xsq M).filter
    fun S => roughCoreCondition r w S

@[simp]
theorem mem_roughCoreSelectionFamily_iff
    {r j w z Xsq M : ℕ} {S : Finset ℕ} :
    S ∈ roughCoreSelectionFamily r j w z Xsq M ↔
      S ∈ actualSelectionFamily r j w z Xsq M ∧
      roughCoreCondition r w S := by
  classical
  simp [roughCoreSelectionFamily]

theorem roughCoreSelectionFamily_subset_actual
    (r j w z Xsq M : ℕ) :
    roughCoreSelectionFamily r j w z Xsq M ⊆
      actualSelectionFamily r j w z Xsq M := by
  classical
  intro S hS
  exact (Finset.mem_filter.mp hS).1

/-- The selected-prime product divides r, since the selected primes are a
subset of the distinct prime divisors of r. -/
theorem primeFactorSubset_prod_dvd
    {r : ℕ} (hr : r ≠ 0) {S : Finset ℕ}
    (hS : S ⊆ r.primeFactors) : S.prod id ∣ r := by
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

theorem selectionRemainder_dvd
    {r j w z Xsq M : ℕ} (hr : r ≠ 0) {S : Finset ℕ}
    (hS : S ∈ actualSelectionFamily r j w z Xsq M) :
    r / S.prod id ∣ r := by
  have hsubsetRegion : S ⊆ regionPrimeFactors r w z :=
    (mem_actualSelectionFamily_iff.mp hS).1
  have hsubsetPrime : S ⊆ r.primeFactors :=
    hsubsetRegion.trans (Finset.filter_subset _ _)
  have hprod : S.prod id ∣ r := primeFactorSubset_prod_dvd hr hsubsetPrime
  refine ⟨S.prod id, ?_⟩
  exact (Nat.div_mul_cancel hprod).symm

theorem selectionRemainder_ne_zero
    {r j w z Xsq M : ℕ} (hr : r ≠ 0) {S : Finset ℕ}
    (hS : S ∈ actualSelectionFamily r j w z Xsq M) :
    r / S.prod id ≠ 0 := by
  intro hzero
  have hdiv : r / S.prod id ∣ r := selectionRemainder_dvd hr hS
  rcases hdiv with ⟨t, ht⟩
  apply hr
  rw [hzero] at ht
  simp only [zero_mul] at ht
  exact ht

/-- A concrete witness that the unfiltered old family does not imply the
BHP `ψ(h_j,w)` condition.  Here r=6, w=3, z=7 and S={3}; the residual
factor is 2, so it is not 3-rough. -/
theorem old_selection_does_not_imply_rough_core :
    ∃ r j w z Xsq M : ℕ, ∃ S : Finset ℕ,
      S ∈ actualSelectionFamily r j w z Xsq M ∧
      ¬ roughCoreCondition r w S := by
  refine ⟨6, 1, 3, 7, 12, 2, {3}, ?_⟩
  have h3prime : Nat.Prime 3 := by norm_num
  have h3dvd : 3 ∣ 6 := by norm_num
  have h6ne : 6 ≠ 0 := by norm_num
  have h3mem : 3 ∈ (6 : ℕ).primeFactors :=
    Nat.Prime.mem_primeFactors h3prime h3dvd h6ne
  have hsubset : ({3} : Finset ℕ) ⊆ regionPrimeFactors 6 3 7 := by
    intro p hp
    have hpEq : p = 3 := by simpa using hp
    subst p
    exact mem_regionPrimeFactors_iff.mpr ⟨h3mem, by norm_num, by norm_num⟩
  have hthreshold : squareRootRegionCondition 6 12 ({3} : Finset ℕ) := by
    refine ⟨3, by simp, ?_, ?_⟩
    · intro q hq
      have hqEq : q = 3 := by simpa using hq
      omega
    · norm_num [Finset.prod]
  have hscale : coreScaleCondition 6 2 ({3} : Finset ℕ) := by
    norm_num [coreScaleCondition, Finset.prod]
  have hmem : ({3} : Finset ℕ) ∈ actualSelectionFamily 6 1 3 7 12 2 := by
    rw [mem_actualSelectionFamily_iff]
    exact ⟨hsubset, by simp, hthreshold, hscale⟩
  have hnotRough : ¬ IsRough 2 2 := by
    intro hrough
    rcases hrough with hOne | hFactors
    · norm_num at hOne
    · have hbad := hFactors 2 (by norm_num) (by norm_num)
      omega
  have hquot : 6 / ({3} : Finset ℕ).prod id = 2 := by
    norm_num [Finset.prod]
  refine ⟨hmem, ?_⟩
  change ¬ IsRough (6 / ({3} : Finset ℕ).prod id) (3 - 1)
  simpa [hquot] using hnotRough

/-- Every member of the corrected family has a nonzero residual factor
which is w-rough, matching the paper's `ψ(h_j,w)` support. -/
theorem roughCoreSelection_has_rough_nonzero_remainder
    {r j w z Xsq M : ℕ} {S : Finset ℕ}
    (hr : r ≠ 0)
    (hS : S ∈ roughCoreSelectionFamily r j w z Xsq M) :
    r / S.prod id ≠ 0 ∧ IsRough (r / S.prod id) (w - 1) := by
  have hmem := mem_roughCoreSelectionFamily_iff.mp hS
  exact ⟨selectionRemainder_ne_zero hr hmem.1, hmem.2⟩

end H12Chi.BuchstabSupportRecursion
