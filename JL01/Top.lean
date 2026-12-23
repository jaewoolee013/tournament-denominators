import JL01.Mass
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.Group.Fin.Basic

/-!
# Dominating blocks and circular tournaments

`over A O`: every team of `A` beats every team of `O`.  The masses of the top block, for a fixed
outer tournament `O`, inherit all conditions except that the sum is only `≤ D`.
-/

namespace JL01

open Finset

variable {V W V' : Type*}

/-- Transport of a tournament along a bijection of the team sets. -/
def Tour.map (e : V ≃ V') (T : Tour V) : Tour V' where
  beats a b := T.beats (e.symm a) (e.symm b)
  irrefl _ := T.irrefl _
  anti _ _ h := T.anti _ _ (fun e' => h (e.symm.injective e'))

theorem IsMass.transport [Fintype V] [Fintype V'] {D : ℤ} {R : Tour V' → V' → ℤ}
    (hR : IsMass D R) (e : V ≃ V') : IsMass D (fun T v => R (T.map e) (e v)) := by
  refine ⟨fun T i => hR.nonneg _ _, fun T => ?_, fun T i h => ?_, fun S S' i j h hij => ?_,
    fun π T i => ?_⟩
  · rw [← hR.sum_eq (T.map e)]
    exact Equiv.sum_comp e (fun v => R (T.map e) v)
  · refine hR.undefeated _ _ (fun j => ?_)
    show T.beats (e.symm j) (e.symm (e i)) = false
    rw [e.symm_apply_apply]; exact h _
  · refine hR.flip _ _ _ _ ⟨fun h' => h.1 (e.injective h'), ?_, fun a b hab => ?_⟩ ?_
    · show S'.beats (e.symm (e i)) (e.symm (e j)) = !S.beats (e.symm (e i)) (e.symm (e j))
      rw [e.symm_apply_apply, e.symm_apply_apply]; exact h.2.1
    · refine h.2.2 _ _ (fun h' => hab ?_)
      rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨by rw [← h1, e.apply_symm_apply], by rw [← h2, e.apply_symm_apply]⟩
      · exact Or.inr ⟨by rw [← h1, e.apply_symm_apply], by rw [← h2, e.apply_symm_apply]⟩
    · show S.beats (e.symm (e i)) (e.symm (e j)) = true
      rw [e.symm_apply_apply, e.symm_apply_apply]; exact hij
  · have := hR.anonymous ((e.symm.trans π).trans e) (T.map e) (e i)
    simp only [Equiv.trans_apply, e.symm_apply_apply] at this
    rw [← this]
    congr 1
    ext a b
    show T.beats (π.symm (e.symm a)) (π.symm (e.symm b)) =
      T.beats (e.symm (e (π.symm (e.symm a)))) (e.symm (e (π.symm (e.symm b))))
    rw [e.symm_apply_apply, e.symm_apply_apply]

/-- `A` on top of `O`. -/
def over (A : Tour V) (O : Tour W) : Tour (V ⊕ W) where
  beats
    | .inl a, .inl b => A.beats a b
    | .inl _, .inr _ => true
    | .inr _, .inl _ => false
    | .inr a, .inr b => O.beats a b
  irrefl := by rintro (a | a); exacts [A.irrefl a, O.irrefl a]
  anti := by
    rintro (a | a) (b | b) h
    · exact A.anti a b (fun e => h (by rw [e]))
    · rfl
    · rfl
    · exact O.anti a b (fun e => h (by rw [e]))

/-- Conditions satisfied by the masses of a dominating block. -/
structure IsSub [Fintype V] (D : ℤ) (μ : Tour V → V → ℤ) : Prop where
  nonneg : ∀ T i, 0 ≤ μ T i
  sum_le : ∀ T, ∑ i, μ T i ≤ D
  undefeated : ∀ T i, T.Undefeated i → μ T i = D
  flip : ∀ S S' i j, FlipOf S S' i j → S.beats i j = true →
    μ S' j - μ S j ≤ 2 * (μ S i - μ S' i) ∧ μ S i - μ S' i ≤ 2 * (μ S' j - μ S j)
  anonymous : ∀ (π : Equiv.Perm V) T i, μ (T.relabel π) (π i) = μ T i

theorem IsMass.top [Fintype V] [Fintype W] {D : ℤ} {R : Tour (V ⊕ W) → V ⊕ W → ℤ}
    (hR : IsMass D R) (O : Tour W) : IsSub D (fun (A : Tour V) i => R (over A O) (.inl i)) := by
  refine ⟨fun T i => hR.nonneg _ _, fun T => ?_, fun T i h => ?_, fun S S' i j h hij => ?_,
    fun π T i => ?_⟩
  · have h1 := hR.sum_eq (over T O)
    rw [Fintype.sum_sum_type] at h1
    have h2 : 0 ≤ ∑ w, R (over T O) (.inr w) := Finset.sum_nonneg (fun w _ => hR.nonneg _ _)
    linarith
  · refine hR.undefeated _ _ ?_
    rintro (j | j)
    · exact h j
    · rfl
  · refine hR.flip _ _ _ _ ⟨fun e => h.1 (Sum.inl.inj e), h.2.1, ?_⟩ hij
    rintro (a | a) (b | b) hab
    · refine h.2.2 a b (fun h' => hab ?_)
      rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨by rw [h1], by rw [h2]⟩
      · exact Or.inr ⟨by rw [h1], by rw [h2]⟩
    all_goals rfl
  · have := hR.anonymous (Equiv.sumCongr π (Equiv.refl W)) (over T O) (.inl i)
    rw [← this]
    congr 1
    ext (a | a) (b | b) <;> rfl

theorem IsMass.toSub [Fintype V] {D : ℤ} {R : Tour V → V → ℤ} (hR : IsMass D R) : IsSub D R :=
  ⟨hR.nonneg, fun T => (hR.sum_eq T).le, hR.undefeated, hR.flip, hR.anonymous⟩

/-- An automorphism preserves the masses. -/
theorem IsMass.aut [Fintype V] {D : ℤ} {R : Tour V → V → ℤ} (hR : IsMass D R)
    {T : Tour V} {π : Equiv.Perm V} (h : T.relabel π = T) (i : V) : R T (π i) = R T i := by
  have := hR.anonymous π T i
  rwa [h] at this

/-- The circular tournament on `m = 2k+1` teams: `i` beats the next `k` teams. -/
def circ (k : ℕ) : Tour (Fin (2 * k + 1)) where
  beats i j := decide ((i.val < j.val ∧ j.val ≤ i.val + k) ∨ (j.val < i.val ∧ j.val + k < i.val))
  irrefl i := by simp
  anti i j h := by
    have h' : i.val ≠ j.val := fun e => h (Fin.ext e)
    have hi := i.isLt
    have hj := j.isLt
    rw [← decide_not, decide_eq_decide]
    omega

/-- Rotation by `c` is an automorphism of the circular tournament. -/
theorem circ_rot (k : ℕ) (c : Fin (2 * k + 1)) : (circ k).relabel (Equiv.addRight c) = circ k := by
  have key : ∀ a b : Fin (2 * k + 1), (circ k).beats (a + c) (b + c) = (circ k).beats a b := by
    intro a b
    have ha := a.isLt
    have hb := b.isLt
    have hc := c.isLt
    unfold circ
    simp only [decide_eq_decide, Fin.val_add_eq_ite]
    split_ifs <;> omega
  ext a b
  have := key ((Equiv.addRight c).symm a) ((Equiv.addRight c).symm b)
  have e1 : (Equiv.addRight c).symm a + c = a := (Equiv.addRight c).apply_symm_apply a
  have e2 : (Equiv.addRight c).symm b + c = b := (Equiv.addRight c).apply_symm_apply b
  rw [e1, e2] at this
  exact this.symm

/-- If all rotations preserve `f`, then `f` is constant. -/
theorem const_of_rot {k : ℕ} {f : Fin (2 * k + 1) → ℤ}
    (h : ∀ c i, f (Equiv.addRight c i) = f i) (i j : Fin (2 * k + 1)) : f i = f j := by
  have := h (i - j) j
  have e : j + (i - j) = i := add_sub_cancel _ _
  change f (j + (i - j)) = f j at this
  rwa [e] at this

end JL01
