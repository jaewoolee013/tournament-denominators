import JR05.DefsPlus
import JR05.KernPB
import JR05.KernPA
import JR05.KernPC
import JR05.KernPD
import JL01.Upper

/-!
# `6 n ∈ Fₙ⁺` for every `n ≥ 1`

The enumeration of all pictures (`JL01.picture`) and the assembly of a rule (`JL01.ruleG`) are those
of J-L01. New are table B⁺, the two inequalities for the sum of the two teams, and `testB`.
-/

namespace JR05

open JL01 Finset

theorem testB_accepts : Accepts testB := by
  intro k hk li hi lj hj1 hj lo hlo
  have h : checkLi testB k li = true := by
    interval_cases k <;> interval_cases li
    exacts [kernB0_0, kernB0_1, kernB0_2, kernB0_3, kernB1_0, kernB1_1, kernB1_2, kernB1_3,
      kernB2_0, kernB2_1, kernB2_2, kernB2_3, kernB3_0, kernB3_1, kernB3_2, kernB3_3,
      kernB4_0, kernB4_1, kernB4_2, kernB4_3, kernB5_0, kernB5_1, kernB5_2, kernB5_3]
  unfold checkLi at h
  rw [List.all_eq_true] at h
  have h' := h lj (by interval_cases lj <;> simp)
  rw [List.all_eq_true] at h'
  exact h' lo hlo

/-- What `checkRB` says for the masses at `n = 4 t + r`. -/
theorem checkRB_sound {li lj N r t n : ℕ} {I I' : ℕ × List ℕ × List ℕ}
    (h : checkRB li lj N I I' r = true) (hr : r < 4) (hn : n = 4 * t + r) (h1 : N ≤ n)
    (h2 : li + 1 ≤ n) (h3 : lj + 1 ≤ n) :
    let a := if li = 0 then 6 * (n : ℤ) else ev (cellB (rowB I.1) (two I.2.1).1 r) t
    let b := if li = 0 then 0 else ev (cellB (rowB I.1) (two I.2.1).2 r) t
    let a' := if lj = 1 then 0 else ev (cellB (rowB I'.1) (two I'.2.1).1 r) t
    let b' := if lj = 1 then 6 * (n : ℤ) else ev (cellB (rowB I'.1) (two I'.2.1).2 r) t
    (0 ≤ a ∧ 0 ≤ b ∧ b' - b ≤ 2 * (a - a') ∧ a - a' ≤ 2 * (b' - b) ∧
      (li ≠ 0 → ((I.2.1 ++ I.2.2).map (fun x => ev (cellB (rowB I.1) x r) t)).sum +
        ((n : ℤ) - N) * (rowB I.1).1 = 6 * n)) ∧
      2 * (a' + b') ≤ 3 * (a + b) ∧ 2 * (a + b) ≤ 3 * (a' + b') := by
  have ht : (max N (max (li + 1) (lj + 1)) + 3 - r) / 4 ≤ t := by omega
  have hD : ev (24, 6 * (r : ℤ)) t = 6 * (n : ℤ) := by
    rw [hn]; unfold ev; push_cast; ring
  have h0 : ev (0, 0) t = 0 := by unfold ev; ring
  unfold checkRB at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨ha, hb⟩, hx⟩, hy⟩, hp⟩, hq⟩, hs⟩ := h
  have ha := okF_ev ht ha
  have hb := okF_ev ht hb
  have hx := okF_ev ht hx
  have hy := okF_ev ht hy
  have hp := okF_ev ht hp
  have hq := okF_ev ht hq
  intro a b a' b'
  have ea : a = ev (if li = 0 then ((24 : ℤ), 6 * (r : ℤ))
      else cellB (rowB I.1) (two I.2.1).1 r) t := by
    simp only [a]; split_ifs <;> [exact hD.symm; rfl]
  have eb : b = ev (if li = 0 then ((0 : ℤ), (0 : ℤ))
      else cellB (rowB I.1) (two I.2.1).2 r) t := by
    simp only [b]; split_ifs <;> [exact h0.symm; rfl]
  have ea' : a' = ev (if lj = 1 then ((0 : ℤ), (0 : ℤ))
      else cellB (rowB I'.1) (two I'.2.1).1 r) t := by
    simp only [a']; split_ifs <;> [exact h0.symm; rfl]
  have eb' : b' = ev (if lj = 1 then ((24 : ℤ), 6 * (r : ℤ))
      else cellB (rowB I'.1) (two I'.2.1).2 r) t := by
    simp only [b']; split_ifs <;> [exact hD.symm; rfl]
  rw [← ea] at ha
  rw [← eb] at hb
  refine ⟨⟨ha, hb, ?_, ?_, fun hli => ?_⟩, ?_, ?_⟩
  · rw [ea, eb, ea', eb']; unfold ev at hx ⊢; linarith
  · rw [ea, eb, ea', eb']; unfold ev at hy ⊢; linarith
  · have hs := hs.resolve_left hli
    simp only [decide_eq_true_eq] at hs
    have e := ev_sumP ((I.2.1 ++ I.2.2).map (fun x => cellB (rowB I.1) x r)) t
    rw [List.map_map] at e
    have e' : ((I.2.1 ++ I.2.2).map (fun x => ev (cellB (rowB I.1) x r) t)).sum =
        ev (sumP ((I.2.1 ++ I.2.2).map (fun x => cellB (rowB I.1) x r))) t := e.symm
    rw [e', hn]
    unfold ev
    push_cast
    linear_combination (t : ℤ) * hs.1 + hs.2
  · rw [ea, eb, ea', eb']; unfold ev at hp ⊢; linarith
  · rw [ea, eb, ea', eb']; unfold ev at hq ⊢; linarith

variable {V : Type*} [Fintype V]

/-- Mass of `v` if nobody is undefeated: table B⁺. -/
def massB (T : Tour V) (v : V) : ℤ :=
  ev (cellB (rowB (key T)) (ident T v) (Fintype.card V % 4)) (Fintype.card V / 4)

theorem massB_relabel (π : Equiv.Perm V) (T : Tour V) (v : V) :
    massB (T.relabel π) (π v) = massB T v := by
  unfold massB; rw [key_relabel, ident_relabel]

/-- The bounds for the sum of the two teams of one match, under the hypotheses of `MatchOK`. -/
def SumOK (D : ℤ) (m : Tour V → V → ℤ) : Prop :=
  ∀ (S S' : Tour V) (i j : V), FlipOf S S' i j → S.beats i j = true →
    (∀ h, h ≠ i → loss S h ≠ 0) →
    let a := if loss S i = 0 then D else m S i
    let b := if loss S i = 0 then 0 else m S j
    let a' := if loss S j = 1 then 0 else m S' i
    let b' := if loss S j = 1 then D else m S' j
    2 * (a' + b') ≤ 3 * (a + b) ∧ 2 * (a + b) ≤ 3 * (a' + b')

theorem massB_ok : MatchOK (6 * (Fintype.card V : ℤ)) (massB (V := V)) ∧
    SumOK (6 * (Fintype.card V : ℤ)) (massB (V := V)) := by
  suffices H : ∀ (S S' : Tour V) (i j : V), FlipOf S S' i j → S.beats i j = true →
      (∀ h, h ≠ i → loss S h ≠ 0) →
      let D : ℤ := 6 * (Fintype.card V : ℤ)
      let a := if loss S i = 0 then D else massB S i
      let b := if loss S i = 0 then 0 else massB S j
      let a' := if loss S j = 1 then 0 else massB S' i
      let b' := if loss S j = 1 then D else massB S' j
      (0 ≤ a ∧ 0 ≤ b ∧ b' - b ≤ 2 * (a - a') ∧ a - a' ≤ 2 * (b' - b) ∧
        (loss S i ≠ 0 → ∑ v, massB S v = D)) ∧
        2 * (a' + b') ≤ 3 * (a + b) ∧ 2 * (a + b) ≤ 3 * (a' + b') from
    ⟨fun S S' i j hf hij hu => (H S S' i j hf hij hu).1,
      fun S S' i j hf hij hu => (H S S' i j hf hij hu).2⟩
  intro S S' i j hf hij hu
  classical
  obtain ⟨cs, Es, hnd, hout, _, _, htest⟩ := picture testB testB_accepts hf hij hu
  have hr : Fintype.card V % 4 < 4 := Nat.mod_lt _ (by decide)
  have hc : ∀ r < 4, checkRB (min (loss S i) 3) (min (loss S j) 4) (i :: j :: cs ++ Es).length
      (key S, (i :: j :: cs).map (ident S), Es.map (ident S))
      (key S', (i :: j :: cs).map (ident S'), Es.map (ident S')) r = true := by
    simp only [testB, Bool.and_eq_true] at htest
    intro r hr
    interval_cases r
    exacts [htest.1.1.1, htest.1.1.2, htest.1.2, htest.2]
  have h := checkRB_sound (t := Fintype.card V / 4) (hc _ hr) hr
    (by omega) (length_le_card hnd) (by have := loss_lt_card S i; omega)
    (by have := loss_lt_card S j; omega)
  have e1 : min (loss S i) 3 = 0 ↔ loss S i = 0 := by omega
  have e2 : min (loss S j) 4 = 1 ↔ loss S j = 1 := by omega
  simp only [e1, e2, List.map_cons, two] at h
  refine ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.1, fun h0 => ?_⟩, h.2⟩
  have hs := h.1.2.2.2.2 (fun h' => h0 (e1.1 h'))
  -- teams outside of the list have the mass `c`
  have hsum : ∑ v, massB S v = ∑ v ∈ (i :: j :: cs ++ Es).toFinset, massB S v +
      ((Fintype.card V : ℤ) - (i :: j :: cs ++ Es).length) * (rowB (key S)).1 := by
    rw [← Finset.sum_add_sum_compl (i :: j :: cs ++ Es).toFinset]
    congr 1
    rw [Finset.sum_congr rfl (g := fun _ => (rowB (key S)).1) (fun v hv => ?_)]
    · rw [Finset.sum_const, Finset.card_compl, List.toFinset_card_of_nodup hnd, nsmul_eq_mul,
        Nat.cast_sub (length_le_card hnd)]
    · rw [Finset.mem_compl, List.mem_toFinset] at hv
      unfold massB
      rw [hout v hv]
      simp [cellB, ev]
  rw [hsum, List.sum_toFinset _ hnd, ← hs]
  congr 1
  rw [← List.map_cons, ← List.map_cons, ← List.map_append, List.map_map]
  rfl

/-- The four values of `ruleG` at one match. -/
theorem ruleG_values {D : ℤ} {m : Tour V → V → ℤ} {S S' : Tour V} {i j : V}
    (hf : FlipOf S S' i j) (hij : S.beats i j = true) :
    (ruleG D m S i = 0 ∧ ruleG D m S j = 0 ∧ ruleG D m S' i = 0 ∧ ruleG D m S' j = 0) ∨
    ((∀ h, h ≠ i → loss S h ≠ 0) ∧
      ruleG D m S i = (if loss S i = 0 then D else m S i) ∧
      ruleG D m S j = (if loss S i = 0 then 0 else m S j) ∧
      ruleG D m S' i = (if loss S j = 1 then 0 else m S' i) ∧
      ruleG D m S' j = (if loss S j = 1 then D else m S' j)) := by
  classical
  have hne := hf.1
  have hji' : S'.beats j i = true := by rw [S'.anti i j hne, hf.2.1, hij]; rfl
  have hnj : ¬ S.Undefeated j := fun h => by rw [h i] at hij; exact absurd hij (by decide)
  have hni' : ¬ S'.Undefeated i := fun h => by rw [h j] at hji'; exact absurd hji' (by decide)
  by_cases hcase : ∃ h, h ≠ i ∧ S.Undefeated h
  · -- somebody else is undefeated, before and after
    obtain ⟨h, hhi, hh⟩ := hcase
    have hhj : h ≠ j := fun e => hnj (e ▸ hh)
    have hh' : S'.Undefeated h := fun u => by rw [hf.beats_ne u h hhi hhj]; exact hh u
    have z1 : ruleG D m S i = 0 := by
      unfold ruleG
      rw [ite_eq_left ⟨h, hh⟩, ite_eq_right (fun h' => hhi (undefeated_unique hh h'))]
    have z2 : ruleG D m S j = 0 := by
      unfold ruleG; rw [ite_eq_left ⟨h, hh⟩, ite_eq_right hnj]
    have z3 : ruleG D m S' i = 0 := by
      unfold ruleG; rw [ite_eq_left ⟨h, hh'⟩, ite_eq_right hni']
    have z4 : ruleG D m S' j = 0 := by
      unfold ruleG
      rw [ite_eq_left ⟨h, hh'⟩, ite_eq_right (fun h' => hhj (undefeated_unique hh' h'))]
    rw [z1, z2, z3, z4]; exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
  · have hu : ∀ h, h ≠ i → loss S h ≠ 0 :=
      fun h hh h0 => hcase ⟨h, hh, (loss_eq_zero_iff S h).1 h0⟩
    have ex1 : (∃ w, S.Undefeated w) ↔ loss S i = 0 := by
      rw [loss_eq_zero_iff]
      refine ⟨?_, fun h => ⟨i, h⟩⟩
      rintro ⟨w, hw⟩
      by_cases e : w = i
      · exact e ▸ hw
      · exact absurd ⟨w, e, hw⟩ hcase
    have hlj := loss_flip_loser hf hij
    have ex2 : (∃ w, S'.Undefeated w) ↔ loss S j = 1 := by
      have : loss S j = 1 ↔ S'.Undefeated j := by rw [← loss_eq_zero_iff]; omega
      rw [this]
      refine ⟨?_, fun h => ⟨j, h⟩⟩
      rintro ⟨w, hw⟩
      by_cases e : w = j
      · exact e ▸ hw
      · have e' : w ≠ i := fun e' => hni' (e' ▸ hw)
        exact absurd ⟨w, e', fun u => by rw [← hf.beats_ne u w e' e]; exact hw u⟩ hcase
    have r1 : ruleG D m S i = if loss S i = 0 then D else m S i := by
      unfold ruleG
      by_cases h0 : loss S i = 0
      · rw [ite_eq_left (ex1.2 h0), ite_eq_left ((loss_eq_zero_iff S i).1 h0), ite_eq_left h0]
      · rw [ite_eq_right (fun h => h0 (ex1.1 h)), ite_eq_right h0]
    have r2 : ruleG D m S j = if loss S i = 0 then 0 else m S j := by
      unfold ruleG
      by_cases h0 : loss S i = 0
      · rw [ite_eq_left (ex1.2 h0), ite_eq_right hnj, ite_eq_left h0]
      · rw [ite_eq_right (fun h => h0 (ex1.1 h)), ite_eq_right h0]
    have r3 : ruleG D m S' i = if loss S j = 1 then 0 else m S' i := by
      unfold ruleG
      by_cases h0 : loss S j = 1
      · rw [ite_eq_left (ex2.2 h0), ite_eq_right hni', ite_eq_left h0]
      · rw [ite_eq_right (fun h => h0 (ex2.1 h)), ite_eq_right h0]
    have r4 : ruleG D m S' j = if loss S j = 1 then D else m S' j := by
      unfold ruleG
      by_cases h0 : loss S j = 1
      · have : S'.Undefeated j := by rw [← loss_eq_zero_iff]; omega
        rw [ite_eq_left (ex2.2 h0), ite_eq_left this, ite_eq_left h0]
      · rw [ite_eq_right (fun h => h0 (ex2.1 h)), ite_eq_right h0]
    exact Or.inr ⟨hu, r1, r2, r3, r4⟩

/-- Integer form of the condition on the sum of the two teams, for every match. -/
theorem ruleG_sum {D : ℤ} {m : Tour V → V → ℤ} (hs : SumOK D m) {S S' : Tour V} {i j : V}
    (hf : FlipOf S S' i j) :
    2 * (ruleG D m S' i + ruleG D m S' j) ≤ 3 * (ruleG D m S i + ruleG D m S j) ∧
      2 * (ruleG D m S i + ruleG D m S j) ≤ 3 * (ruleG D m S' i + ruleG D m S' j) := by
  have key : ∀ (S S' : Tour V) (i j : V), FlipOf S S' i j → S.beats i j = true →
      2 * (ruleG D m S' i + ruleG D m S' j) ≤ 3 * (ruleG D m S i + ruleG D m S j) ∧
        2 * (ruleG D m S i + ruleG D m S j) ≤ 3 * (ruleG D m S' i + ruleG D m S' j) := by
    intro S S' i j hf hij
    rcases ruleG_values (D := D) (m := m) hf hij with ⟨z1, z2, z3, z4⟩ | ⟨hu, r1, r2, r3, r4⟩
    · rw [z1, z2, z3, z4]; constructor <;> norm_num
    · rw [r1, r2, r3, r4]; exact hs S S' i j hf hij hu
  cases hb : S.beats i j with
  | true => exact key S S' i j hf hb
  | false =>
    have hb' : S.beats j i = true := by rw [S.anti i j hf.1, hb]; rfl
    have := key S S' j i hf.swap hb'
    constructor <;> linarith [this.1, this.2]

/-- The rule with integer masses `R` and total `D` (the construction in `JL01.F_iff_mass`). -/
theorem isRule_of_mass {n D : ℕ} (hD : 0 < D) {R : Tour (Fin n) → Fin n → ℤ}
    (hR : IsMass (D : ℤ) R) : IsRule (fun T i => (R T i : ℝ) / D) := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hD0 : (D : ℝ) ≠ 0 := hD'.ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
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

/-- `6 n ∈ Fₙ⁺` for every `n ≥ 1`. -/
theorem upperPlus (n : ℕ) (hn : 1 ≤ n) : FPlus n (6 * n) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hD : 0 < 6 * n := by omega
  have hm := massB_ok (V := Fin n)
  rw [Fintype.card_fin] at hm
  have hR : IsMass ((6 * n : ℕ) : ℤ) (ruleG (6 * (n : ℤ)) (massB (V := Fin n))) := by
    have := ruleG_isMass (by positivity) massB_relabel hm.1
    push_cast
    exact this
  have hD' : (0 : ℝ) < ((6 * n : ℕ) : ℝ) := by exact_mod_cast hD
  refine ⟨hD, _, isRule_of_mass hD hR, fun S S' i j hf => ?_, fun T i =>
    ⟨ruleG (6 * (n : ℤ)) massB T i, ?_⟩⟩
  · have h := ruleG_sum hm.2 hf
    have h1 : (2 * (ruleG (6 * (n : ℤ)) massB S' i + ruleG (6 * (n : ℤ)) massB S' j) : ℝ) ≤
        3 * (ruleG (6 * (n : ℤ)) massB S i + ruleG (6 * (n : ℤ)) massB S j) := by exact_mod_cast h.1
    have h2 : (2 * (ruleG (6 * (n : ℤ)) massB S i + ruleG (6 * (n : ℤ)) massB S j) : ℝ) ≤
        3 * (ruleG (6 * (n : ℤ)) massB S' i + ruleG (6 * (n : ℤ)) massB S' j) := by exact_mod_cast h.2
    have h1' := div_le_div_of_nonneg_right h1 hD'.le
    have h2' := div_le_div_of_nonneg_right h2 hD'.le
    constructor
    · calc _ = _ := by ring
        _ ≤ _ := h1'
        _ = _ := by ring
    · calc _ = _ := by ring
        _ ≤ _ := h2'
        _ = _ := by ring
  · field_simp

end JR05
