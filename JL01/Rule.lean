import JL01.Mass
import JL01.Check
import Mathlib.Data.Fintype.BigOperators

/-!
# The rule with total mass `6 n`

Every quantity below is a sum over all teams, so it does not depend on any choice of names or
representatives; anonymity is a change of the summation variable.
-/

namespace JL01

open Finset

variable {V : Type*} [Fintype V]

/-- number of losses -/
def loss (T : Tour V) (v : V) : ℕ := ∑ u, (T.beats u v).toNat

/-- weight: the number of losses if it is 1 or 2, else 0 -/
def al (T : Tour V) (v : V) : ℕ := wt (loss T v)

def hh (T : Tour V) (x : V) : ℕ := (∑ v, if T.beats x v then al T v else 0) + 2 * al T x

def ga (T : Tour V) (v : V) : ℕ := if al T v = 0 then 0 else ∑ u, if T.beats u v then hh T u else 0

/-- invariant of a team -/
def ident (T : Tour V) (x : V) : ℕ := ga T x + 4 * ∑ v, if T.beats x v then ga T v else 0

/-- invariant of the tournament -/
def key (T : Tour V) : ℕ := ∑ v, ga T v * ga T v

/-- value of a pair `(a, b)` at `t` -/
def ev (q : ℤ × ℤ) (t : ℕ) : ℤ := q.1 * t + q.2

/-- Mass of `v` if nobody is undefeated: table A. -/
def massT (T : Tour V) (v : V) : ℤ :=
  ev (cell (rowOf (key T)) (ident T v) (Fintype.card V % 3)) (Fintype.card V / 3)

open Classical in
/-- An undefeated team gets the total `D`; if there is none, the masses are given by `m`. -/
noncomputable def ruleG {U : Type*} (D : ℤ) (m : Tour U → U → ℤ) (T : Tour U) (v : U) : ℤ :=
  if ∃ w, T.Undefeated w then (if T.Undefeated v then D else 0) else m T v

/-- The rule: an undefeated team gets everything, otherwise table A. -/
noncomputable def ruleZ : Tour V → V → ℤ := ruleG (6 * (Fintype.card V : ℤ)) massT

/-! ### Invariance under renaming -/

omit [Fintype V] in
theorem relabel_beats (π : Equiv.Perm V) (T : Tour V) (a b : V) :
    (T.relabel π).beats (π a) (π b) = T.beats a b := by
  show T.beats (π.symm (π a)) (π.symm (π b)) = _
  rw [π.symm_apply_apply, π.symm_apply_apply]

theorem loss_relabel (π : Equiv.Perm V) (T : Tour V) (v : V) :
    loss (T.relabel π) (π v) = loss T v := by
  unfold loss
  rw [← Equiv.sum_comp π]
  simp only [relabel_beats]

theorem al_relabel (π : Equiv.Perm V) (T : Tour V) (v : V) :
    al (T.relabel π) (π v) = al T v := by unfold al; rw [loss_relabel]

theorem hh_relabel (π : Equiv.Perm V) (T : Tour V) (v : V) :
    hh (T.relabel π) (π v) = hh T v := by
  unfold hh
  rw [← Equiv.sum_comp π]
  simp only [relabel_beats, al_relabel]

theorem ga_relabel (π : Equiv.Perm V) (T : Tour V) (v : V) :
    ga (T.relabel π) (π v) = ga T v := by
  unfold ga
  rw [← Equiv.sum_comp π]
  simp only [relabel_beats, al_relabel, hh_relabel]

theorem ident_relabel (π : Equiv.Perm V) (T : Tour V) (v : V) :
    ident (T.relabel π) (π v) = ident T v := by
  unfold ident
  rw [← Equiv.sum_comp π]
  simp only [relabel_beats, ga_relabel]

theorem key_relabel (π : Equiv.Perm V) (T : Tour V) : key (T.relabel π) = key T := by
  unfold key
  rw [← Equiv.sum_comp π]
  simp only [ga_relabel]

omit [Fintype V] in
theorem undefeated_relabel (π : Equiv.Perm V) (T : Tour V) (v : V) :
    (T.relabel π).Undefeated (π v) ↔ T.Undefeated v := by
  constructor
  · intro h j; rw [← relabel_beats π]; exact h _
  · intro h j
    have := h (π.symm j)
    rwa [← relabel_beats π, π.apply_symm_apply] at this

theorem ruleG_anonymous {U : Type*} (D : ℤ) (m : Tour U → U → ℤ)
    (hm : ∀ (π : Equiv.Perm U) (T : Tour U) (v : U), m (T.relabel π) (π v) = m T v)
    (π : Equiv.Perm U) (T : Tour U) (v : U) : ruleG D m (T.relabel π) (π v) = ruleG D m T v := by
  have h : (∃ w, (T.relabel π).Undefeated w) ↔ ∃ w, T.Undefeated w := by
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨π.symm w, ?_⟩
      rw [← undefeated_relabel π, π.apply_symm_apply]; exact hw
    · rintro ⟨w, hw⟩; exact ⟨π w, (undefeated_relabel π T w).2 hw⟩
  unfold ruleG
  by_cases hw : ∃ w, T.Undefeated w
  · rw [ite_eq_left (h.2 hw), ite_eq_left hw]
    by_cases hv : T.Undefeated v
    · rw [ite_eq_left ((undefeated_relabel π T v).2 hv), ite_eq_left hv]
    · rw [ite_eq_right (fun h' => hv ((undefeated_relabel π T v).1 h')), ite_eq_right hv]
  · rw [ite_eq_right (fun h' => hw (h.1 h')), ite_eq_right hw, hm]

theorem massT_relabel (π : Equiv.Perm V) (T : Tour V) (v : V) :
    massT (T.relabel π) (π v) = massT T v := by
  unfold massT; rw [key_relabel, ident_relabel]

/-! ### Losses -/

theorem loss_eq_zero_iff (T : Tour V) (v : V) : loss T v = 0 ↔ T.Undefeated v := by
  unfold loss Tour.Undefeated
  rw [Finset.sum_eq_zero_iff]
  constructor
  · intro h j
    have := h j (Finset.mem_univ j)
    cases hb : T.beats j v
    · rfl
    · rw [hb] at this; exact absurd this (by decide)
  · intro h j _; rw [h j]; rfl

theorem loss_lt_card (T : Tour V) (v : V) : loss T v + 1 ≤ Fintype.card V := by
  classical
  have h1 : loss T v = ∑ u ∈ Finset.univ.erase v, (T.beats u v).toNat := by
    unfold loss
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), T.irrefl]; simp
  have h2 : loss T v ≤ (Finset.univ.erase v).card := by
    rw [h1, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum (fun u _ => Bool.toNat_le _)
  have h3 : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨v⟩
  rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ] at h2
  omega

omit [Fintype V] in
/-- Every match inside `S` is lost by exactly one of its two teams. -/
theorem sum_loss_inside (T : Tour V) (S : Finset V) :
    2 * ∑ v ∈ S, ∑ u ∈ S, (T.beats u v).toNat + S.card = S.card * S.card := by
  classical
  have h2 : ∑ v ∈ S, ∑ u ∈ S, ((T.beats u v).toNat + (T.beats v u).toNat) =
      ∑ v ∈ S, ∑ u ∈ S, (if u = v then 0 else 1) := by
    refine Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun u _ => ?_))
    by_cases e : u = v
    · subst e; simp [T.irrefl]
    · rw [ite_eq_right e, T.anti u v e]; cases T.beats u v <;> rfl
  have h3 : ∀ v ∈ S, (∑ u ∈ S, (if u = v then 0 else 1)) + 1 = S.card := by
    intro v hv
    rw [Finset.card_eq_sum_ones, ← Finset.add_sum_erase _ _ hv, ← Finset.add_sum_erase S _ hv,
      ite_eq_left rfl, zero_add, add_comm]
    congr 1
    exact Finset.sum_congr rfl (fun u hu => ite_eq_right (Finset.ne_of_mem_erase hu))
  have h4 : ∑ v ∈ S, ((∑ u ∈ S, (if u = v then 0 else 1)) + 1) = S.card * S.card := by
    rw [Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul]
  rw [Finset.sum_add_distrib, ← Finset.card_eq_sum_ones, ← h2] at h4
  simp only [Finset.sum_add_distrib] at h4
  rw [Finset.sum_comm (f := fun v u => (T.beats v u).toNat)] at h4
  omega

/-- At most five teams have at most two losses. -/
theorem core_le_five (T : Tour V) (S : Finset V) (h : ∀ v ∈ S, loss T v ≤ 2) : S.card ≤ 5 := by
  classical
  have h1 : ∑ v ∈ S, ∑ u ∈ S, (T.beats u v).toNat ≤ 2 * S.card := by
    calc _ ≤ ∑ v ∈ S, 2 := Finset.sum_le_sum (fun v hv =>
          le_trans (Finset.sum_le_sum_of_subset (Finset.subset_univ S)) (h v hv))
      _ = 2 * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have h2 := sum_loss_inside T S
  by_contra h6
  have h6' : 6 ≤ S.card := by omega
  nlinarith

end JL01
