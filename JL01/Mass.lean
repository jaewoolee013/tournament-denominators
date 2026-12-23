import JL01.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Integer masses

`F n D` is equivalent to the existence of an integer valued mass function with total `D`,
in which one reversal `i → j ↦ j → i` lets `i` lose `x` and `j` gain `y` with `y ≤ 2x` and `x ≤ 2y`.
-/

namespace JL01

open Finset

variable {V : Type*}

theorem FlipOf.symm {S S' : Tour V} {i j : V} (h : FlipOf S S' i j) : FlipOf S' S i j :=
  ⟨h.1, by rw [h.2.1, Bool.not_not], fun a b hab => (h.2.2 a b hab).symm⟩

theorem FlipOf.swap {S S' : Tour V} {i j : V} (h : FlipOf S S' i j) : FlipOf S S' j i := by
  refine ⟨h.1.symm, ?_, fun a b hab => h.2.2 a b (fun e => hab e.symm)⟩
  rw [S'.anti i j h.1, S.anti i j h.1, h.2.1]

/-- A mass function with total `D`: the integer form of an admissible rule. -/
structure IsMass [Fintype V] (D : ℤ) (R : Tour V → V → ℤ) : Prop where
  nonneg : ∀ T i, 0 ≤ R T i
  sum_eq : ∀ T, ∑ i, R T i = D
  undefeated : ∀ T i, T.Undefeated i → R T i = D
  flip : ∀ S S' i j, FlipOf S S' i j → S.beats i j = true →
    R S' j - R S j ≤ 2 * (R S i - R S' i) ∧ R S i - R S' i ≤ 2 * (R S' j - R S j)
  anonymous : ∀ (π : Equiv.Perm V) T i, R (T.relabel π) (π i) = R T i

/-- The two forms of the reversal condition for one match, over the reals:
`x` is what the old winner loses and `y` what the new winner gains. -/
theorem reversal_iff (x y : ℝ) :
    (0 ≤ x ∧ 0 ≤ y ∧ y - x ≤ max x (-y) ∧ x - y ≤ max (-x) y) ↔ (y ≤ 2 * x ∧ x ≤ 2 * y) := by
  constructor
  · rintro ⟨hx, hy, h1, h2⟩
    rcases le_max_iff.1 h1 with h | h <;> rcases le_max_iff.1 h2 with h' | h' <;>
      constructor <;> linarith
  · rintro ⟨h1, h2⟩
    refine ⟨by linarith, by linarith, le_max_of_le_left (by linarith), le_max_of_le_right (by linarith)⟩

/-- For an admissible rule: `y ≤ 2x` and `x ≤ 2y` at every reversal. -/
theorem IsRule.flip [Fintype V] {r : Tour V → V → ℝ} (hr : IsRule r) {S S' : Tour V} {i j : V}
    (h : FlipOf S S' i j) (hij : S.beats i j = true) :
    r S' j - r S j ≤ 2 * (r S i - r S' i) ∧ r S i - r S' i ≤ 2 * (r S' j - r S j) := by
  have hm := hr.monotone S S' i j h hij
  have h1 := hr.twoNM1 S S' i j h
  have h2 := hr.twoNM1 S' S i j h.symm
  refine (reversal_iff _ _).1 ⟨by linarith [hm.1], by linarith [hm.2], ?_, ?_⟩
  · calc _ = (r S' i + r S' j) - (r S i + r S j) := by ring
      _ ≤ _ := h1
      _ = _ := by rw [neg_sub]
  · calc _ = (r S i + r S j) - (r S' i + r S' j) := by ring
      _ ≤ _ := h2
      _ = _ := by rw [neg_sub]

/-- `D ∈ Fₙ` in terms of integer masses (both directions). -/
theorem F_iff_mass (n D : ℕ) :
    F n D ↔ 0 < D ∧ ∃ R : Tour (Fin n) → Fin n → ℤ, IsMass (D : ℤ) R := by
  constructor
  · rintro ⟨hD, r, hr, hint⟩
    refine ⟨hD, ?_⟩
    choose R hR using hint
    have hD' : (0 : ℝ) < D := by exact_mod_cast hD
    refine ⟨R, ?_, ?_, ?_, ?_, ?_⟩
    · intro T i
      have : (0 : ℝ) ≤ R T i := by rw [← hR]; exact mul_nonneg hD'.le (hr.nonneg T i)
      exact_mod_cast this
    · intro T
      have : ((∑ i, R T i : ℤ) : ℝ) = D := by
        push_cast
        rw [Finset.sum_congr rfl (fun i _ => (hR T i).symm), ← Finset.mul_sum, hr.sum_one, mul_one]
      exact_mod_cast this
    · intro T i h
      have : ((R T i : ℤ) : ℝ) = D := by rw [← hR, hr.undefeated T i h, mul_one]
      exact_mod_cast this
    · intro S S' i j h hij
      have h12 := hr.flip h hij
      have h1 := mul_le_mul_of_nonneg_left h12.1 hD'.le
      have h2 := mul_le_mul_of_nonneg_left h12.2 hD'.le
      constructor
      · have : ((R S' j - R S j : ℤ) : ℝ) ≤ ((2 * (R S i - R S' i) : ℤ) : ℝ) := by
          push_cast; rw [← hR, ← hR, ← hR, ← hR]; linarith
        exact_mod_cast this
      · have : ((R S i - R S' i : ℤ) : ℝ) ≤ ((2 * (R S' j - R S j) : ℤ) : ℝ) := by
          push_cast; rw [← hR, ← hR, ← hR, ← hR]; linarith
        exact_mod_cast this
    · intro π T i
      have : ((R (T.relabel π) (π i) : ℤ) : ℝ) = R T i := by rw [← hR, ← hR, hr.anonymous]
      exact_mod_cast this
  · rintro ⟨hD, R, hR⟩
    have hD' : (0 : ℝ) < D := by exact_mod_cast hD
    have hD0 : (D : ℝ) ≠ 0 := hD'.ne'
    refine ⟨hD, fun T i => (R T i : ℝ) / D, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun T i => ⟨R T i, ?_⟩⟩
    · intro T i
      have : (0 : ℝ) ≤ R T i := by exact_mod_cast hR.nonneg T i
      positivity
    · intro T
      have : ((∑ i, R T i : ℤ) : ℝ) = ((D : ℤ) : ℝ) := by rw [hR.sum_eq]
      push_cast at this
      simp only [div_eq_mul_inv]
      rw [← Finset.sum_mul, this, mul_inv_cancel₀ hD0]
    · intro T i h
      have : ((R T i : ℤ) : ℝ) = ((D : ℤ) : ℝ) := by rw [hR.undefeated T i h]
      push_cast at this
      simp only [this, div_self hD0]
    · intro S S' i j h
      -- both orientations of the match
      have key : ∀ S S' : Tour (Fin n), ∀ i j, FlipOf S S' i j → S.beats i j = true →
          ((R S' j : ℝ) / D - R S j / D ≤ 2 * ((R S i : ℝ) / D - R S' i / D) ∧
           (R S i : ℝ) / D - R S' i / D ≤ 2 * ((R S' j : ℝ) / D - R S j / D)) := by
        intro S S' i j h hij
        have h12 := hR.flip S S' i j h hij
        have h1 : ((R S' j - R S j : ℤ) : ℝ) ≤ ((2 * (R S i - R S' i) : ℤ) : ℝ) := by
          exact_mod_cast h12.1
        have h2 : ((R S i - R S' i : ℤ) : ℝ) ≤ ((2 * (R S' j - R S j) : ℤ) : ℝ) := by
          exact_mod_cast h12.2
        push_cast at h1 h2
        have h1' := div_le_div_of_nonneg_right h1 hD'.le
        have h2' := div_le_div_of_nonneg_right h2 hD'.le
        have e1 : ((R S' j : ℝ) - R S j) / D = R S' j / D - R S j / D := sub_div _ _ _
        have e2 : (2 * ((R S i : ℝ) - R S' i)) / D = 2 * (R S i / D - R S' i / D) := by ring
        have e3 : ((R S i : ℝ) - R S' i) / D = R S i / D - R S' i / D := sub_div _ _ _
        have e4 : (2 * ((R S' j : ℝ) - R S j)) / D = 2 * (R S' j / D - R S j / D) := by ring
        constructor <;> linarith
      cases hb : S.beats i j with
      | true =>
        have := key S S' i j h hb
        exact le_max_of_le_left (by linarith [this.1])
      | false =>
        have hb' : S.beats j i = true := by rw [S.anti i j h.1, hb]; rfl
        have := key S S' j i h.swap hb'
        exact le_max_of_le_right (by linarith [this.1])
    · intro T T' i j h hij
      have h12 := hR.flip T T' i j h hij
      have h1 : ((R T' i : ℤ) : ℝ) ≤ R T i := by exact_mod_cast (by linarith [h12.1, h12.2])
      have h2 : ((R T j : ℤ) : ℝ) ≤ R T' j := by exact_mod_cast (by linarith [h12.1, h12.2])
      exact ⟨div_le_div_of_nonneg_right h1 hD'.le, div_le_div_of_nonneg_right h2 hD'.le⟩
    · intro π T i
      simp only [hR.anonymous π T i]
    · field_simp

end JL01
