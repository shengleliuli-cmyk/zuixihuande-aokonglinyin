import Mathlib

noncomputable section

namespace H12Chi

/-- Extract one nonnegative term from a dyadic average estimate.
The factor `Q` is the modulus-block size in the averaged estimate. -/
theorem pointwise_from_dyadic_average
    {α : Type*} [DecidableEq α]
    (S : Finset α) (i : α) (E : α → ℝ)
    (Q z L : ℝ) (A B : ℕ)
    (hmem : i ∈ S)
    (hE : ∀ j ∈ S, 0 ≤ E j)
    (hQ : Q ≤ L ^ B)
    (hz : 0 ≤ z)
    (hL : 0 < L)
    (hmean : ∑ j ∈ S, E j ≤ Q * z / L ^ (A + B)) :
    E i ≤ z / L ^ A := by
  have hsingle : E i ≤ ∑ j ∈ S, E j := by
    exact Finset.single_le_sum (fun j hj => hE j hj) hmem
  calc
    E i ≤ Q * z / L ^ (A + B) := hsingle.trans hmean
    _ ≤ L ^ B * z / L ^ (A + B) := by
      apply div_le_div_of_nonneg_right
      · exact mul_le_mul_of_nonneg_right hQ hz
      · positivity
    _ = z / L ^ A := by
      rw [pow_add]
      have hA : L ^ A ≠ 0 := ne_of_gt (pow_pos hL A)
      have hB : L ^ B ≠ 0 := ne_of_gt (pow_pos hL B)
      field_simp [hA, hB]

/-- A short-interval length `x^(delta+eps)` combined with the
Alweiss--Luo modulus factor `x^(-delta-eps/2)` leaves `x^(eps/2)`. -/
theorem alweiss_short_interval_modulus_exponent
    (delta eps : ℝ) :
    (delta + eps) - delta - eps / 2 = eps / 2 := by
  ring

/-- If the support of a coefficient sequence is coprime to the modulus,
then replacing a character by another character that agrees on coprime
arguments leaves the twisted finite sum unchanged. -/
theorem twisted_sum_eq_of_coprime_support
    (S : Finset ℕ) (q : ℕ)
    (c chi chiPrim : ℕ → ℂ)
    (hsupport : ∀ n ∈ S, c n ≠ 0 → Nat.Coprime n q)
    (hagree : ∀ n, Nat.Coprime n q → chi n = chiPrim n) :
    (∑ n ∈ S, c n * chi n) =
      (∑ n ∈ S, c n * chiPrim n) := by
  apply Finset.sum_congr rfl
  intro n hn
  by_cases hc : c n = 0
  · simp [hc]
  · rw [hagree n (hsupport n hn hc)]

/-- Centered character sums are unchanged when both the twisted sum and
its prescribed main term agree. -/
def centeredTwistedSum
    (S : Finset ℕ) (c chi : ℕ → ℂ) (mainTerm : ℂ) : ℂ :=
  (∑ n ∈ S, c n * chi n) - mainTerm

theorem centered_twisted_sum_eq_of_coprime_support
    (S : Finset ℕ) (q : ℕ)
    (c chi chiPrim : ℕ → ℂ) (mainChi mainPrim : ℂ)
    (hsupport : ∀ n ∈ S, c n ≠ 0 → Nat.Coprime n q)
    (hagree : ∀ n, Nat.Coprime n q → chi n = chiPrim n)
    (hmain : mainChi = mainPrim) :
    centeredTwistedSum S c chi mainChi =
      centeredTwistedSum S c chiPrim mainPrim := by
  unfold centeredTwistedSum
  rw [twisted_sum_eq_of_coprime_support S q c chi chiPrim hsupport hagree,
    hmain]

/-- The dyadic extraction loses at most the logarithmic exponent of the
modulus block. This corollary is stated with integer exponents so that
its Lean proof is purely algebraic. -/
theorem dyadic_log_loss_absorbed
    {α : Type*} [DecidableEq α]
    (S : Finset α) (i : α) (E : α → ℝ)
    (Q z L : ℝ) (A B : ℕ)
    (hmem : i ∈ S)
    (hE : ∀ j ∈ S, 0 ≤ E j)
    (hQ : Q ≤ L ^ B)
    (hz : 0 ≤ z)
    (hL : 0 < L)
    (hmean : ∑ j ∈ S, E j ≤ Q * z / L ^ (A + B)) :
    E i ≤ z / L ^ A := by
  exact pointwise_from_dyadic_average S i E Q z L A B
    hmem hE hQ hz hL hmean

end H12Chi
