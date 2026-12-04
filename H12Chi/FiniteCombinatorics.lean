import Mathlib

/-!
# H12χ: finite combinatorial core

This file formalizes only the finite counting step used in the proposed
coefficient aggregation for the Buchstab variables.

It does NOT formalize the analytic-number-theory estimates (HWW, BHP,
Perron, Siegel--Walfisz, etc.).

The key interface is an injective encoding of an admissible tuple by the
finite set of its distinct prime factors.  The injectivity hypothesis is
intentionally explicit: for the actual application it must be proved from
the strict ordering of the prime variables.
-/

namespace H12Chi

/--
If a finite family can be encoded injectively by subsets of `D`, then its
cardinality is at most the cardinality of the powerset of `D`, hence at most
`2 ^ D.card`.
-/
theorem card_le_pow_two_of_injective_subset_encoding
    {α β : Type*} [DecidableEq α]
    (D : Finset α) (T : Finset β) (encode : β → Finset α)
    (hsubset : ∀ b ∈ T, encode b ⊆ D)
    (hinj : ∀ ⦃b₁ b₂ : β⦄, b₁ ∈ T → b₂ ∈ T →
      encode b₁ = encode b₂ → b₁ = b₂) :
    T.card ≤ 2 ^ D.card := by
  have himage : T.image encode ⊆ D.powerset := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨b, hb, rfl⟩
    exact Finset.mem_powerset.mpr (hsubset b hb)
  have hinjOn : Set.InjOn encode (T : Set β) := by
    intro b hb₁ c hb₂ hbc
    exact hinj hb₁ hb₂ hbc
  have hcard : (T.image encode).card = T.card :=
    Finset.card_image_iff.mpr hinjOn
  calc
    T.card = (T.image encode).card := hcard.symm
    _ ≤ D.powerset.card := Finset.card_le_card himage
    _ = 2 ^ D.card := by simp

/--
A sharpened version: if every encoded object uses exactly `j` distinct
members of `D`, the family is bounded by the number of `j`-element subsets.
-/
theorem card_le_choose_of_injective_fixed_card_encoding
    {α β : Type*} [DecidableEq α]
    (D : Finset α) (T : Finset β) (encode : β → Finset α)
    (j : ℕ)
    (hsubset : ∀ b ∈ T, encode b ⊆ D)
    (hsize : ∀ b ∈ T, (encode b).card = j)
    (hinj : ∀ ⦃b₁ b₂ : β⦄, b₁ ∈ T → b₂ ∈ T →
      encode b₁ = encode b₂ → b₁ = b₂) :
    T.card ≤ Nat.choose D.card j := by
  have himage : T.image encode ⊆ D.powersetCard j := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨b, hb, rfl⟩
    exact Finset.mem_powersetCard.mpr ⟨hsubset b hb, hsize b hb⟩
  have hinjOn : Set.InjOn encode (T : Set β) := by
    intro b hb₁ c hb₂ hbc
    exact hinj hb₁ hb₂ hbc
  have hcard : (T.image encode).card = T.card :=
    Finset.card_image_iff.mpr hinjOn
  calc
    T.card = (T.image encode).card := hcard.symm
    _ ≤ (D.powersetCard j).card := Finset.card_le_card himage
    _ = Nat.choose D.card j := by simp


/--
Two strictly decreasing lists with the same finite set of entries are equal.
This is the injectivity fact needed to encode the Buchstab prime tuple by
its underlying set of distinct prime factors.
-/
theorem eq_of_toFinset_eq_of_sortedGT
    {α : Type*} [LinearOrder α] [DecidableEq α]
    {l₁ l₂ : List α}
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

/--
A finite family of strictly decreasing lists of length `j`, all drawn from
`D`, has at most `choose D.card j` members.  The proof encodes each list by
its `toFinset`; strict decreasing order makes this encoding injective.
-/
theorem card_strictDescending_lists_le_choose
    {α : Type*} [LinearOrder α] [DecidableEq α]
    (D : Finset α) (T : Finset (List α)) (j : ℕ)
    (hsorted : ∀ l ∈ T, l.SortedGT)
    (hlen : ∀ l ∈ T, l.length = j)
    (hsubset : ∀ l ∈ T, l.toFinset ⊆ D) :
    T.card ≤ Nat.choose D.card j := by
  apply card_le_choose_of_injective_fixed_card_encoding
    (D := D) (T := T) (encode := List.toFinset) (j := j)
  · exact hsubset
  · intro l hl
    have hnd : l.Nodup :=
      ((List.sortedGT_iff_nodup_and_sortedGE).mp (hsorted l hl)).1
    calc
      l.toFinset.card = l.length := List.toFinset_card_of_nodup hnd
      _ = j := hlen l hl
  · intro l₁ l₂ hl₁ hl₂ hset
    exact eq_of_toFinset_eq_of_sortedGT (hsorted l₁ hl₁) (hsorted l₂ hl₂) hset

/-- The number of fixed-size subsets is bounded by the full powerset. -/
theorem card_powersetCard_le_pow_two
    {α : Type*} [DecidableEq α] (D : Finset α) (j : ℕ) :
    (D.powersetCard j).card ≤ 2 ^ D.card := by
  have hsub : D.powersetCard j ⊆ D.powerset := by
    intro s hs
    exact Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hs).1
  calc
    (D.powersetCard j).card ≤ D.powerset.card := Finset.card_le_card hsub
    _ = 2 ^ D.card := by simp

end H12Chi
