import Mathlib

/-!
# H12χ: reduction of a nontrivial Dirichlet character to its primitive character

For a nontrivial Dirichlet character modulo a nonzero modulus q, Mathlib's
conductor and primitiveCharacter construction gives a unique primitive
character at the conductor which induces the original character modulo q.
We package the exact data needed later in H12χ and record pointwise agreement
on integers coprime to q.

This is a formalization of the algebraic reduction only.  It does not estimate
character sums, transfer exceptional sets, or prove the analytic H12χ claim.
-/

namespace H12Chi
namespace PrimitiveCharacters

/-- The primitive character associated with a nontrivial character modulo q,
packaged together with its conductor and the induction identity. -/
structure PrimitiveCharacterReduction (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) where
  conductor : ℕ
  conductor_pos : 0 < conductor
  conductor_dvd_modulus : conductor ∣ q
  character : DirichletCharacter ℂ conductor
  primitive : character.IsPrimitive
  nontrivial : character ≠ 1
  induces : DirichletCharacter.changeLevel conductor_dvd_modulus character = χ

/-- A nontrivial character has a nontrivial primitive character. -/
theorem primitiveCharacter_ne_one
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    χ.primitiveCharacter ≠ 1 := by
  intro hprim
  have hLift := χ.changeLevel_primitiveCharacter
  rw [hprim, DirichletCharacter.changeLevel_one] at hLift
  exact hχ hLift.symm

/-- Construct the conductor-level primitive reduction of a nontrivial
Dirichlet character. -/
noncomputable def reduce
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    PrimitiveCharacterReduction q χ where
  conductor := χ.conductor
  conductor_pos := Nat.pos_of_ne_zero (DirichletCharacter.conductor_ne_zero χ)
  conductor_dvd_modulus := χ.conductor_dvd_level
  character := χ.primitiveCharacter
  primitive := χ.primitiveCharacter_isPrimitive
  nontrivial := primitiveCharacter_ne_one χ hχ
  induces := χ.changeLevel_primitiveCharacter

@[simp]
theorem reduce_conductor
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    (reduce χ hχ).conductor = χ.conductor := rfl

@[simp]
theorem reduce_character
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    (reduce χ hχ).character = χ.primitiveCharacter := rfl

/-- Any character at the conductor which induces χ is exactly the
canonical primitive character. -/
theorem primitiveCharacter_unique_at_conductor
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (ψ : DirichletCharacter ℂ χ.conductor)
    (hψ : DirichletCharacter.changeLevel χ.conductor_dvd_level ψ = χ) :
    ψ = χ.primitiveCharacter := by
  apply DirichletCharacter.changeLevel_injective χ.conductor_dvd_level
  calc
    DirichletCharacter.changeLevel χ.conductor_dvd_level ψ = χ := hψ
    _ = DirichletCharacter.changeLevel χ.conductor_dvd_level χ.primitiveCharacter :=
      χ.changeLevel_primitiveCharacter.symm

/-- The primitive character agrees with the original character on every
integer coprime to the ambient modulus. -/
theorem primitiveCharacter_apply_eq_of_coprime
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {a : ℤ}
    (ha : IsCoprime a q) :
    χ.primitiveCharacter a = χ a :=
  χ.primitiveCharacter_apply_of_isCoprime ha

/-- The same pointwise agreement for the packaged reduction. -/
theorem reduce_apply_eq_of_coprime
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {a : ℤ} (ha : IsCoprime a q) :
    (reduce χ hχ).character a = χ a := by
  rw [reduce_character]
  exact primitiveCharacter_apply_eq_of_coprime χ ha

/-- Changing the ambient level does not change the conductor. -/
theorem conductor_changeLevel
    {q m : ℕ} [NeZero q] [NeZero m] (hm : q ∣ m)
    (χ : DirichletCharacter ℂ q) :
    (DirichletCharacter.changeLevel hm χ).conductor = χ.conductor :=
  DirichletCharacter.conductor_changeLevel χ hm

end PrimitiveCharacters
end H12Chi
