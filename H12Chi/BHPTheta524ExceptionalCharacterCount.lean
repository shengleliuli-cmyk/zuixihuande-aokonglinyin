import Mathlib

/-!
# H12χ: finite counting interface for primitive characters and one exceptional label

A primitive nonprincipal character is represented by its conductor together
with the primitive Dirichlet character at that conductor.  For each fixed
conductor q, the number of such labels in any finite family is at most q,
since the full Dirichlet-character group modulo q has cardinality phi(q) <= q.
Consequently, a family with conductor at most Q has cardinality at most Q^2.

The exceptional-character interface mirrors a Landau--Page input: the
exceptional object is an Option, hence it singles out at most one primitive
character label.  This module proves only the elementary finite counting
statements.  It does not prove that an exceptional character exists, nor any
zero-free region, zero-density estimate, or H12χ character-sum estimate.
-/

namespace H12Chi.BHPTheta524ExceptionalCharacterCount

open scoped Classical BigOperators

/-- A nonprincipal primitive Dirichlet character, recorded at its conductor. -/
structure PrimitiveCharacter where
  modulus : ℕ
  positive : 0 < modulus
  character : DirichletCharacter ℂ modulus
  primitive : character.IsPrimitive
  nontrivial : character ≠ 1

/-- View a primitive-character label as a Dirichlet character at a named
modulus equal to its conductor. -/
noncomputable def PrimitiveCharacter.atModulus
    (χ : PrimitiveCharacter) (q : ℕ) (h : χ.modulus = q) :
    DirichletCharacter ℂ q := h ▸ χ.character

/-- At a fixed conductor q, any finite family of distinct primitive
nonprincipal characters contains at most q elements. -/
theorem primitive_character_fiber_card
    (F : Finset PrimitiveCharacter) (q : ℕ) (hq : 0 < q) :
    (F.filter fun χ => χ.modulus = q).card ≤ q := by
  classical
  let S := F.filter fun χ => χ.modulus = q
  let f : S → DirichletCharacter ℂ q := fun χ =>
    χ.val.atModulus q (Finset.mem_filter.mp χ.property).2
  have hf : Function.Injective f := by
    intro χ ψ he
    apply Subtype.ext
    have hχ := (Finset.mem_filter.mp χ.property).2
    have hψ := (Finset.mem_filter.mp ψ.property).2
    obtain ⟨⟨m, hm, c, hc, hn⟩, hmem⟩ := χ
    obtain ⟨⟨n, hp, d, hd, hd'⟩, hmem'⟩ := ψ
    dsimp at hχ hψ
    subst m
    subst n
    dsimp [f, PrimitiveCharacter.atModulus] at he
    cases he
    rfl
  letI : NeZero q := ⟨hq.ne'⟩
  calc
    (F.filter fun χ => χ.modulus = q).card = Fintype.card S :=
      (Fintype.card_coe S).symm
    _ ≤ Fintype.card (DirichletCharacter ℂ q) := Fintype.card_le_of_injective f hf
    _ = q.totient := by
      rw [← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
    _ ≤ q := Nat.totient_le q

/-- The total number of primitive nonprincipal character labels of conductor
at most Q is at most Q squared. -/
theorem primitive_character_family_card
    (F : Finset PrimitiveCharacter) (Q : ℕ)
    (hF : ∀ χ ∈ F, χ.modulus ≤ Q) :
    F.card ≤ Q ^ 2 := by
  classical
  have hmap : (F : Set PrimitiveCharacter).MapsTo
      PrimitiveCharacter.modulus (Finset.Icc 1 Q) := by
    intro χ hχ
    exact Finset.mem_Icc.mpr ⟨χ.positive, hF χ hχ⟩
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  calc
    _ ≤ ∑ q ∈ Finset.Icc 1 Q, Q := by
      apply Finset.sum_le_sum
      intro q hq
      exact (primitive_character_fiber_card F q (Finset.mem_Icc.mp hq).1).trans
        (Finset.mem_Icc.mp hq).2
    _ = Q ^ 2 := by simp [Nat.card_Icc, pow_two]

/-- The finite subfamily singled out by an optional exceptional primitive
character.  If the option is `none`, this family is empty. -/
noncomputable def exceptionalCharacters
    (F : Finset PrimitiveCharacter)
    (exception : Option PrimitiveCharacter) : Finset PrimitiveCharacter := by
  classical
  exact F.filter fun χ => some χ = exception

/-- The complementary family after removing the optional exceptional label. -/
noncomputable def regularCharacters
    (F : Finset PrimitiveCharacter)
    (exception : Option PrimitiveCharacter) : Finset PrimitiveCharacter := by
  classical
  exact F.filter fun χ => some χ ≠ exception

/-- There is at most one exceptional primitive-character label. -/
theorem exceptionalCharacters_card_le_one
    (F : Finset PrimitiveCharacter)
    (exception : Option PrimitiveCharacter) :
    (exceptionalCharacters F exception).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro χ hχ ψ hψ
  have hχ' : some χ = exception := (Finset.mem_filter.mp hχ).2
  have hψ' : some ψ = exception := (Finset.mem_filter.mp hψ).2
  exact Option.some.inj (hχ'.trans hψ'.symm)

/-- The exceptional and regular subfamilies are disjoint. -/
theorem exceptional_regular_disjoint
    (F : Finset PrimitiveCharacter)
    (exception : Option PrimitiveCharacter) :
    Disjoint (exceptionalCharacters F exception)
      (regularCharacters F exception) := by
  classical
  rw [Finset.disjoint_left]
  intro χ hχE hχR
  exact (Finset.mem_filter.mp hχR).2 (Finset.mem_filter.mp hχE).2

/-- Every member belongs to exactly one of the exceptional and regular
subfamilies. -/
theorem exceptional_union_regular
    (F : Finset PrimitiveCharacter)
    (exception : Option PrimitiveCharacter) :
    exceptionalCharacters F exception ∪ regularCharacters F exception = F := by
  classical
  ext χ
  simp only [Finset.mem_union, exceptionalCharacters, regularCharacters,
    Finset.mem_filter]
  constructor
  · rintro (⟨hF, _⟩ | ⟨hF, _⟩) <;> exact hF
  · intro hF
    by_cases he : some χ = exception
    · exact Or.inl ⟨hF, he⟩
    · exact Or.inr ⟨hF, he⟩

/-- Exact finite partition of the family into the one possible exception
and all remaining labels. -/
theorem exceptional_regular_card_partition
    (F : Finset PrimitiveCharacter)
    (exception : Option PrimitiveCharacter) :
    (exceptionalCharacters F exception).card +
      (regularCharacters F exception).card = F.card := by
  rw [← Finset.card_union_of_disjoint
    (exceptional_regular_disjoint F exception), exceptional_union_regular]

@[simp]
theorem exceptionalCharacters_none
    (F : Finset PrimitiveCharacter) :
    exceptionalCharacters F none = ∅ := by
  classical
  ext χ
  simp [exceptionalCharacters]

/-- The number of nonexceptional labels is bounded by the full finite
primitive-character family, while the exceptional part has size at most one. -/
theorem exceptional_partition_card_bounds
    (F : Finset PrimitiveCharacter)
    (exception : Option PrimitiveCharacter) :
    (exceptionalCharacters F exception).card ≤ 1 ∧
      (exceptionalCharacters F exception).card ≤ F.card := by
  constructor
  · exact exceptionalCharacters_card_le_one F exception
  · change (F.filter (fun χ => some χ = exception)).card ≤ F.card
    exact Finset.card_le_card (Finset.filter_subset _ _)

/-- Combined conductor and exceptional-label count: if all conductors in F
are at most Q, then the whole family has at most Q^2 elements and the
exceptional subfamily has at most one element. -/
theorem conductor_and_exception_count
    (F : Finset PrimitiveCharacter) (Q : ℕ)
    (hF : ∀ χ ∈ F, χ.modulus ≤ Q)
    (exception : Option PrimitiveCharacter) :
    F.card ≤ Q ^ 2 ∧
      (exceptionalCharacters F exception).card ≤ 1 := by
  exact ⟨primitive_character_family_card F Q hF,
    exceptionalCharacters_card_le_one F exception⟩

end H12Chi.BHPTheta524ExceptionalCharacterCount
