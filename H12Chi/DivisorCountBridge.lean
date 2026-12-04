import Mathlib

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
