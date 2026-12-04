import Mathlib

/-!
# H12χ: rough support forces exact primitive-character transfer

In the BHP Lemma 12 `c'_j` branch, a typical summand has the form

    k = m * (p₁ * ... * pⱼ) * n * h,

where every prime divisor of `m`, `n`, and `h` is at least `w`, and
`w ≤ pᵢ` for each selected prime.  The condition `ψ(h,w)=1` is represented
by the explicit roughness hypothesis on `h`.

This file proves:
* products of `w`-rough integers are `w`-rough;
* a product of selected primes `pᵢ ≥ w` is `w`-rough;
* every supported `c'_j` summand is coprime to any positive modulus `q < w`;
* on such a summand, a Dirichlet character modulo `q` agrees exactly with
  its associated primitive character modulo its conductor.

The final point is an exact algebraic transfer, not an estimate for the
Dirichlet-polynomial mean value required by H12χ.
-/

namespace H12Chi
namespace BHPTheta524RoughCharacterSupport

/-- Every prime divisor of `n` is at least `w`.  The integer `1` is
`w`-rough by vacuity. -/
def RoughAt (w n : ℕ) : Prop :=
  ∀ p : ℕ, Nat.Prime p → p ∣ n → w ≤ p

theorem roughAt_one (w : ℕ) : RoughAt w 1 := by
  intro p hp hdiv
  have hple : p ≤ 1 := Nat.le_of_dvd (by norm_num) hdiv
  have hfalse : False := (not_le_of_gt hp.one_lt) hple
  exact hfalse.elim

theorem roughAt_mul {w a b : ℕ}
    (ha : RoughAt w a) (hb : RoughAt w b) :
    RoughAt w (a * b) := by
  intro p hp hdiv
  rcases hp.dvd_mul.mp hdiv with hpa | hpb
  · exact ha p hp hpa
  · exact hb p hp hpb

theorem roughAt_prime_of_ge {w p : ℕ}
    (hp : Nat.Prime p) (hwp : w ≤ p) :
    RoughAt w p := by
  intro r hr hdiv
  have hEq : r = p :=
    (Nat.prime_dvd_prime_iff_eq hr hp).mp hdiv
  simpa [hEq] using hwp

/-- A finite selected-prime list above `w` has a `w`-rough product. -/
theorem roughAt_list_prod (w : ℕ) :
    ∀ l : List ℕ,
      (∀ p ∈ l, Nat.Prime p ∧ w ≤ p) → RoughAt w l.prod
  | [], _ => by
      intro p hp hdiv
      have hple : p ≤ 1 := Nat.le_of_dvd (by norm_num) hdiv
      have hfalse : False := (not_le_of_gt hp.one_lt) hple
      exact hfalse.elim
  | a :: l, hl => by
      have ha : Nat.Prime a ∧ w ≤ a := hl a (by simp)
      have htail : ∀ p ∈ l, Nat.Prime p ∧ w ≤ p := by
        intro p hp
        exact hl p (by simp [hp])
      have hroughTail := roughAt_list_prod w l htail
      change RoughAt w (a * l.prod)
      exact roughAt_mul (roughAt_prime_of_ge ha.1 ha.2) hroughTail

/-- A `w`-rough integer is coprime to every positive integer smaller than `w`. -/
theorem roughAt_coprime_of_lt {w n q : ℕ}
    (hn : RoughAt w n) (hq : 0 < q) (hqw : q < w) :
    Nat.Coprime n q := by
  apply Nat.coprime_of_dvd
  intro p hp hpn hpq
  have hpLe : p ≤ q := Nat.le_of_dvd hq hpq
  have hwp : w ≤ p := hn p hp hpn
  exact (not_lt_of_ge hpLe) (lt_of_lt_of_le hqw hwp)

/-- A summand from the `c'_j` decomposition.  The four factors are:
`m` from the original coefficient, the selected prime product, `n` from the
second coefficient, and `h` from the Buchstab roughness condition. -/
structure CPrimeSupportedTerm (w k : ℕ) : Type where
  m : ℕ
  n : ℕ
  h : ℕ
  selectedPrimes : List ℕ
  factorization : k = m * selectedPrimes.prod * n * h
  m_rough : RoughAt w m
  n_rough : RoughAt w n
  h_rough : RoughAt w h
  selected_primes_ge_w :
    ∀ p ∈ selectedPrimes, Nat.Prime p ∧ w ≤ p

theorem supportedTerm_roughAt {w k : ℕ}
    (ht : CPrimeSupportedTerm w k) : RoughAt w k := by
  have hd : RoughAt w ht.selectedPrimes.prod :=
    roughAt_list_prod w ht.selectedPrimes ht.selected_primes_ge_w
  have hmn : RoughAt w (ht.m * ht.selectedPrimes.prod) :=
    roughAt_mul ht.m_rough hd
  have hnh : RoughAt w (ht.n * ht.h) :=
    roughAt_mul ht.n_rough ht.h_rough
  have hprod : RoughAt w
      ((ht.m * ht.selectedPrimes.prod) * (ht.n * ht.h)) :=
    roughAt_mul hmn hnh
  rw [ht.factorization]
  simpa [Nat.mul_assoc] using hprod

theorem supportedTerm_coprime {w k q : ℕ}
    (hq : 0 < q) (hqw : q < w)
    (ht : CPrimeSupportedTerm w k) : Nat.Coprime k q :=
  roughAt_coprime_of_lt (supportedTerm_roughAt ht) hq hqw

/-- On every supported `c'_j` summand, the original character modulo `q`
and its associated primitive character have exactly the same value,
provided `0 < q < w`. -/
theorem primitiveCharacter_agrees_on_supportedTerm
    {w k q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q)
    (hqw : q < w)
    (ht : CPrimeSupportedTerm w k) :
    χ.primitiveCharacter (k : ℤ) = χ (k : ℤ) := by
  have hcopNat : Nat.Coprime k q :=
    supportedTerm_coprime (Nat.pos_of_ne_zero (NeZero.ne q)) hqw ht
  have hcopInt : IsCoprime (k : ℤ) (q : ℤ) :=
    Nat.Coprime.cast hcopNat
  exact χ.primitiveCharacter_apply_of_isCoprime hcopInt

end BHPTheta524RoughCharacterSupport
end H12Chi
