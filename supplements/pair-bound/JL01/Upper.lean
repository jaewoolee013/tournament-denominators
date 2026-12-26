import JL01.Lists
import JL01.KernA
import JL01.KernB
import JL01.KernC
import JL01.KernD
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-!
# Upper bound: `6 n ∈ Fₙ` for every `n ≥ 1`

From a real tournament and a match `i → j` we build the picture that is tested by `check`,
show that it is among the enumerated ones, and translate the test back.
-/

namespace JL01

open Finset

/-- The finite check, all cases together. -/
theorem kern (k : ℕ) (hk : k ≤ 5) (li : ℕ) (hi : li ≤ 3) (lj : ℕ) (hj1 : 1 ≤ lj) (hj : lj ≤ 4)
    (lo : List ℕ) (hlo : lo ∈ ones k) : checkL testA li lj lo = true := by
  have h : checkLi testA k li = true := by
    interval_cases k <;> interval_cases li
    exacts [kern0_0, kern0_1, kern0_2, kern0_3, kern1_0, kern1_1, kern1_2, kern1_3,
      kern2_0, kern2_1, kern2_2, kern2_3, kern3_0, kern3_1, kern3_2, kern3_3,
      kern4_0, kern4_1, kern4_2, kern4_3, kern5_0, kern5_1, kern5_2, kern5_3]
  unfold checkLi at h
  rw [List.all_eq_true] at h
  have h' := h lj (by interval_cases lj <;> simp)
  rw [List.all_eq_true] at h'
  exact h' lo hlo

variable {V : Type*} [Fintype V]

/-- Reversal of one match. -/
def Tour.flip {V : Type*} [DecidableEq V] (T : Tour V) (i j : V) (h : i ≠ j) : Tour V where
  beats a b := if (a = i ∧ b = j) ∨ (a = j ∧ b = i) then !T.beats a b else T.beats a b
  irrefl a := by
    have : ¬ ((a = i ∧ a = j) ∨ (a = j ∧ a = i)) := by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact h (h1.symm.trans h2)
      · exact h (h2.symm.trans h1)
    rw [ite_eq_right this, T.irrefl]
  anti a b hab := by
    by_cases hc : (a = i ∧ b = j) ∨ (a = j ∧ b = i)
    · rw [ite_eq_left hc, ite_eq_left (by tauto), T.anti a b hab]
    · rw [ite_eq_right hc, ite_eq_right (by tauto), T.anti a b hab]

theorem flip_flipOf {V : Type*} [DecidableEq V] (T : Tour V) (i j : V) (h : i ≠ j) :
    FlipOf T (T.flip i j h) i j := by
  refine ⟨h, ?_, fun a b hab => ?_⟩
  · show (if _ then _ else _) = _
    rw [ite_eq_left (Or.inl ⟨rfl, rfl⟩)]
  · show (if _ then _ else _) = _
    rw [ite_eq_right hab]

/-! ### Losses after a reversal -/

theorem FlipOf.beats_ne {V : Type*} {S S' : Tour V} {i j : V} (h : FlipOf S S' i j) (a b : V)
    (hb1 : b ≠ i) (hb2 : b ≠ j) : S'.beats a b = S.beats a b :=
  h.2.2 a b (by rintro (⟨_, e⟩ | ⟨_, e⟩); exacts [hb2 e, hb1 e])

theorem loss_flip_other {S S' : Tour V} {i j : V} (h : FlipOf S S' i j) {v : V} (h1 : v ≠ i)
    (h2 : v ≠ j) : loss S' v = loss S v := by
  unfold loss
  exact Finset.sum_congr rfl (fun u _ => by rw [h.beats_ne u v h1 h2])

theorem loss_flip_winner {S S' : Tour V} {i j : V} (h : FlipOf S S' i j)
    (hij : S.beats i j = true) : loss S' i = loss S i + 1 := by
  classical
  unfold loss
  rw [← Finset.add_sum_erase _ (fun u => (S'.beats u i).toNat) (Finset.mem_univ j),
    ← Finset.add_sum_erase _ (fun u => (S.beats u i).toNat) (Finset.mem_univ j)]
  have e1 : S.beats j i = false := by rw [S.anti i j h.1, hij]; rfl
  have e2 : S'.beats j i = true := by
    rw [S'.anti i j h.1, h.2.1, hij]; rfl
  rw [e1, e2, Finset.sum_congr rfl (fun u hu => by
    rw [h.2.2 u i (by
      rintro (⟨_, e⟩ | ⟨e, _⟩)
      · exact h.1 e
      · exact Finset.ne_of_mem_erase hu e)])]
  simp [add_comm]

theorem loss_flip_loser {S S' : Tour V} {i j : V} (h : FlipOf S S' i j)
    (hij : S.beats i j = true) : loss S' j + 1 = loss S j := by
  have h' : FlipOf S' S j i := h.symm.swap
  have : S'.beats j i = true := by
    rw [S'.anti i j h.1, h.2.1, hij]; rfl
  exact (loss_flip_winner h' this).symm

theorem wt_min3 (l : ℕ) : wt (min l 3) = wt l := by
  unfold wt; split_ifs <;> omega
theorem wt_min3' (l : ℕ) : wt (min l 3 + 1) = wt (l + 1) := by
  unfold wt; split_ifs <;> omega
theorem wt_min4 (l : ℕ) : wt (min l 4) = wt l := by
  unfold wt; split_ifs <;> omega
theorem wt_min4' (l : ℕ) : wt (min l 4 - 1) = wt (l - 1) := by
  unfold wt; split_ifs <;> omega

/-! ### The picture of a match -/

/-- `t` accepts every enumerated picture. -/
def Accepts (t : Test) : Prop := ∀ k ≤ 5, ∀ li ≤ 3, ∀ lj, 1 ≤ lj → lj ≤ 4 → ∀ lo ∈ ones k,
  checkL t li lj lo = true

theorem testA_accepts : Accepts testA := fun k hk li hi lj h1 h2 lo hlo =>
  kern k hk li hi lj h1 h2 lo hlo

/-- For every match `i → j` in a tournament in which nobody except possibly `i` is undefeated there
is an enumerated picture: a duplicate free list `i :: j :: cs ++ Es` of teams containing every team
with a nonzero invariant.  Hence a test that accepts all enumerated pictures accepts the invariants
of the two tournaments. -/
theorem picture (t : Test) (ht : Accepts t) {S S' : Tour V} {i j : V} (hf : FlipOf S S' i j)
    (hij : S.beats i j = true)
    (hu : ∀ h, h ≠ i → loss S h ≠ 0) :
    ∃ cs Es : List V, (i :: j :: cs ++ Es).Nodup ∧
      (∀ v, v ∉ i :: j :: cs ++ Es → ident S v = 0) ∧
      (∀ v, v ∈ cs ↔ v ≠ i ∧ v ≠ j ∧ loss S v ≤ 2) ∧ cs.Nodup ∧
      t (min (loss S i) 3) (min (loss S j) 4) (cs.map (loss S)) (i :: j :: cs ++ Es).length
        (key S, (i :: j :: cs).map (ident S), Es.map (ident S))
        (key S', (i :: j :: cs).map (ident S'), Es.map (ident S')) = true := by
  classical
  have hne := hf.1
  let cs : List V := (Finset.univ.filter (fun v => v ≠ i ∧ v ≠ j ∧ loss S v ≤ 2)).toList
  have hcs : ∀ v, v ∈ cs ↔ v ≠ i ∧ v ≠ j ∧ loss S v ≤ 2 := by
    intro v; simp only [cs, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
  have hcsnd : cs.Nodup := Finset.nodup_toList _
  have hlen : cs.length ≤ 5 := by
    rw [Finset.length_toList]
    exact core_le_five S _ (fun v hv => (Finset.mem_filter.1 hv).2.2.2)
  let Ks : List V := i :: j :: cs
  have hKs : ∀ v, v ∈ Ks ↔ v = i ∨ v = j ∨ v ∈ cs := by
    intro v; simp only [Ks, List.mem_cons]
  have hKnd : Ks.Nodup := by
    refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨?_, hcsnd⟩⟩
    · rw [List.mem_cons]
      rintro (e | e)
      · exact hne e
      · exact ((hcs i).1 e).1 rfl
    · exact fun e => ((hcs j).1 e).2.1 rfl
  -- teams whose losses must be explained
  let rel : V → Bool := fun b =>
    if b = i then decide (loss S i ≤ 2) else if b = j then decide (loss S j ≤ 3) else true
  have rel_i : rel i = decide (loss S i ≤ 2) := by simp only [rel, ite_true]
  have rel_j : rel j = decide (loss S j ≤ 3) := by
    simp only [rel, ite_true]; rw [ite_eq_right hne.symm]
  have rel_o : ∀ b, b ≠ i → b ≠ j → rel b = true := by
    intro b h1 h2; simp only [rel]; rw [ite_eq_right h1, ite_eq_right h2]
  let P : V → V → Bool := fun x b => S.beats x b && rel b
  let X : Finset V := Finset.univ.filter (fun x => x ∉ Ks ∧ ∃ b ∈ Ks, P x b = true)
  have hX : ∀ x, x ∈ X ↔ x ∉ Ks ∧ ∃ b ∈ Ks, P x b = true := by
    intro x; simp only [X, Finset.mem_filter, Finset.mem_univ, true_and]
  let cap : V → Option ℕ := fun b => if rel b then some (loss S b) else none
  let d : V → ℕ := fun b => getZ ((cap b).map (fun m => m - inn S Ks b))
  -- losses inside and outside of the listed teams
  have hsplit : ∀ b ∈ Ks, rel b = true →
      loss S b = inn S Ks b + ∑ x ∈ X, (P x b).toNat := by
    intro b hb hr
    have e1 : inn S Ks b = ∑ u ∈ Ks.toFinset, (S.beats u b).toNat := (List.sum_toFinset _ hKnd).symm
    have e2 : ∑ x ∈ X, (P x b).toNat = ∑ x ∈ X, (S.beats x b).toNat := by
      refine Finset.sum_congr rfl (fun x _ => ?_)
      show (S.beats x b && rel b).toNat = _
      rw [hr, Bool.and_true]
    rw [e1, e2, ← Finset.sum_union]
    · unfold loss
      symm
      refine Finset.sum_subset (Finset.subset_univ _) (fun u _ hu' => ?_)
      cases hub : S.beats u b
      · rfl
      · exfalso
        refine hu' ?_
        rw [Finset.mem_union, List.mem_toFinset]
        by_cases huk : u ∈ Ks
        · exact Or.inl huk
        · refine Or.inr ((hX u).2 ⟨huk, b, hb, ?_⟩)
          show (S.beats u b && rel b) = true
          rw [hub, hr]; rfl
    · rw [Finset.disjoint_left]
      intro u hu1 hu2
      exact ((hX u).1 hu2).1 (List.mem_toFinset.1 hu1)
  have hd : ∀ b ∈ Ks, d b = ∑ x ∈ X, (P x b).toNat := by
    intro b hb
    cases hr : rel b with
    | true =>
      have := hsplit b hb hr
      simp only [d, cap, hr, ite_true, Option.map_some, getZ, Option.getD_some]
      omega
    | false =>
      have e : ∑ x ∈ X, (P x b).toNat = 0 := Finset.sum_eq_zero (fun x _ => by
        show (S.beats x b && rel b).toNat = 0
        rw [hr, Bool.and_false]; rfl)
      rw [e]
      simp only [d, cap, hr, Bool.false_eq_true, ite_false, Option.map_none, getZ,
        Option.getD_none]
  have hXc : ∀ x ∈ X, ∃ b ∈ Ks, P x b = true := fun x hx => ((hX x).1 hx).2
  obtain ⟨Es, hE1, hE2, hE3⟩ := genE_mem P Ks (Ks.map d).sum X d
    (card_le_sum P Ks X d hd hXc) hd hXc
  have hnd : (Ks ++ Es).Nodup := by
    refine List.nodup_append.2 ⟨hKnd, hE1, fun a ha b hb e => ?_⟩
    rw [← e] at hb
    exact ((hX a).1 ((hE2 a).1 hb)).1 ha
  have htri := genTri_mem S Ks hKnd cap (2 + cs.length) (by simp only [Ks, List.length_cons]; omega)
    (fun b hb m hm => by
      cases hr : rel b with
      | true =>
        simp only [cap, hr, ite_true, Option.some.injEq] at hm
        have := hsplit b hb hr
        omega
      | false =>
        simp only [cap, hr, Bool.false_eq_true, ite_false] at hm
        cases hm)
  -- the first two bounds and the losses of the others
  have capi : cap i = capI (min (loss S i) 3) := by
    simp only [cap, capI, rel_i, decide_eq_true_eq]
    by_cases h : loss S i ≤ 2
    · rw [ite_eq_left h, ite_eq_left (by omega), Nat.min_eq_left (by omega)]
    · rw [ite_eq_right h, ite_eq_right (by omega)]
  have capj : cap j = capJ (min (loss S j) 4) := by
    simp only [cap, capJ, rel_j, decide_eq_true_eq]
    by_cases h : loss S j ≤ 3
    · rw [ite_eq_left h, ite_eq_left (by omega), Nat.min_eq_left (by omega)]
    · rw [ite_eq_right h, ite_eq_right (by omega)]
  have capo : cs.map cap = (cs.map (loss S)).map some := by
    rw [List.map_map]
    refine List.map_congr_left (fun b hb => ?_)
    have := (hcs b).1 hb
    simp only [cap, rel_o b this.1 this.2.1, ite_true, Function.comp]
  have hcapKs : Ks.map cap = capI (min (loss S i) 3) :: capJ (min (loss S j) 4) ::
      (cs.map (loss S)).map some := by
    simp only [Ks, List.map_cons, capi, capj, capo]
  rw [hcapKs] at htri
  have hlj : 1 ≤ min (loss S j) 4 := by
    have := hu j hne.symm; omega
  have hk := ht cs.length hlen (min (loss S i) 3) (by omega) (min (loss S j) 4) hlj (by omega)
    (cs.map (loss S)) (ones_mem _ _ (fun b hb => by
      have h1 := (hcs b).1 hb
      have h2 := hu b h1.1
      omega))
  unfold checkL at hk
  rw [List.length_map, List.all_eq_true] at hk
  have hk1 := hk _ htri
  have hhead : headWins (triOf S Ks) = true := by
    simp only [Ks, triOf, List.map_cons, hij, headWins]
  simp only [hhead, Bool.not_true, Bool.false_or] at hk1
  have hdmap : (Ks.map (fun b => (cap b).map (fun m => m - inn S Ks b))).map getZ = Ks.map d := by
    rw [List.map_map]; rfl
  rw [hdmap, List.all_eq_true] at hk1
  have hk2 := hk1 _ hE3
  -- the invariants of both tournaments
  have core1 : ∀ v, al S v ≠ 0 → v ∈ Ks := by
    intro v hv
    rw [hKs]
    by_cases h1 : v = i
    · exact Or.inl h1
    · by_cases h2 : v = j
      · exact Or.inr (Or.inl h2)
      · refine Or.inr (Or.inr ((hcs v).2 ⟨h1, h2, ?_⟩))
        by_contra h3; exact hv (by unfold al wt; rw [ite_eq_right h3])
  have rel1 : ∀ v, al S v ≠ 0 → rel v = true := by
    intro v hv
    have h3 : loss S v ≤ 2 := by
      by_contra h3; exact hv (by unfold al wt; rw [ite_eq_right h3])
    by_cases h1 : v = i
    · rw [h1, rel_i, decide_eq_true_eq]; rw [h1] at h3; exact h3
    · by_cases h2 : v = j
      · rw [h2, rel_j, decide_eq_true_eq]; rw [h2] at h3; omega
      · exact rel_o v h1 h2
  have beat1 : ∀ b u, b ∈ Ks → rel b = true → S.beats u b = true → u ∈ Ks ++ Es := by
    intro b u hb hr hub
    rw [List.mem_append]
    by_cases huk : u ∈ Ks
    · exact Or.inl huk
    · refine Or.inr ((hE2 u).2 ((hX u).2 ⟨huk, b, hb, ?_⟩))
      show (S.beats u b && rel b) = true
      rw [hub, hr]; rfl
  have li' := loss_flip_winner hf hij
  have lj' := loss_flip_loser hf hij
  have core2 : ∀ v, al S' v ≠ 0 → v ∈ Ks := by
    intro v hv
    by_cases h1 : v = i
    · exact (hKs v).2 (Or.inl h1)
    · by_cases h2 : v = j
      · exact (hKs v).2 (Or.inr (Or.inl h2))
      · refine core1 v ?_
        unfold al at hv ⊢
        rwa [loss_flip_other hf h1 h2] at hv
  have rel2 : ∀ v, al S' v ≠ 0 → rel v = true := by
    intro v hv
    have h3 : loss S' v ≤ 2 := by
      by_contra h3; exact hv (by unfold al wt; rw [ite_eq_right h3])
    by_cases h1 : v = i
    · rw [h1, rel_i, decide_eq_true_eq]; rw [h1] at h3; omega
    · by_cases h2 : v = j
      · rw [h2, rel_j, decide_eq_true_eq]; rw [h2] at h3; omega
      · exact rel_o v h1 h2
  have beat2 : ∀ b u, al S' b ≠ 0 → S'.beats u b = true → u ∈ Ks ++ Es := by
    intro b u hb hub
    by_cases hc : (u = i ∧ b = j) ∨ (u = j ∧ b = i)
    · refine List.mem_append_left _ ((hKs u).2 ?_)
      rcases hc with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
    · rw [hf.2.2 u b hc] at hub
      exact beat1 b u (core2 b hb) (rel2 b hb) hub
  have I1 := invs_eq S Ks Es rel hnd core1 rel1
    (fun b u hb hub => beat1 b u (core1 b hb) (rel1 b hb) hub)
  have I2 := invs_eq S' Ks Es rel hnd core2 rel2 beat2
  have w1 : wt (min (loss S i) 3) :: wt (min (loss S j) 4) :: (cs.map (loss S)).map wt =
      Ks.map (al S) := by
    rw [wt_min3, wt_min4, List.map_map]; rfl
  have w2 : wt (min (loss S i) 3 + 1) :: wt (min (loss S j) 4 - 1) :: (cs.map (loss S)).map wt =
      Ks.map (al S') := by
    rw [wt_min3', wt_min4', List.map_map]
    simp only [Ks, List.map_cons]
    have e1 : al S' i = wt (loss S i + 1) := by unfold al; rw [li']
    have e2 : al S' j = wt (loss S j - 1) := by
      unfold al; congr 1; omega
    rw [e1, e2]
    congr 2
    refine List.map_congr_left (fun b hb => ?_)
    have := (hcs b).1 hb
    show wt (loss S b) = wt (loss S' b)
    rw [loss_flip_other hf this.1 this.2.1]
  have hB : flipB (full (triOf S Ks)) = Ks.map (fun a => Ks.map (fun b => S'.beats a b)) := by
    rw [full_triOf S Ks hKnd]
    simp only [Ks, List.map_cons, flipB]
    have b1 : S'.beats i i = S.beats i i := by rw [S.irrefl, S'.irrefl]
    have b2 : S'.beats j j = S.beats j j := by rw [S.irrefl, S'.irrefl]
    have b3 : S'.beats i j = false := by rw [hf.2.1, hij]; rfl
    have b4 : S'.beats j i = true := by rw [S'.anti i j hne, b3]; rfl
    have row : ∀ a, cs.map (fun b => S'.beats a b) = cs.map (fun b => S.beats a b) := fun a =>
      List.map_congr_left (fun b hb => hf.beats_ne a b ((hcs b).1 hb).1 ((hcs b).1 hb).2.1)
    have col : ∀ a ∈ cs, S'.beats a i = S.beats a i ∧ S'.beats a j = S.beats a j := fun a ha => by
      have := (hcs a).1 ha
      exact ⟨hf.2.2 a i (by rintro (⟨e, _⟩ | ⟨e, _⟩); exacts [this.1 e, this.2.1 e]),
        hf.2.2 a j (by rintro (⟨e, _⟩ | ⟨e, _⟩); exacts [this.1 e, this.2.1 e])⟩
    rw [b1, b2, b3, b4, row i, row j]
    congr 2
    refine List.map_congr_left (fun a ha => ?_)
    rw [(col a ha).1, (col a ha).2, row a]
  have hE' : Es.map (fun x => Ks.map (P x)) =
      Es.map (fun x => Ks.map (fun b => S'.beats x b && rel b)) := by
    refine List.map_congr_left (fun x hx => List.map_congr_left (fun b _ => ?_))
    have hxk := ((hX x).1 ((hE2 x).1 hx)).1
    show (S.beats x b && rel b) = _
    rw [hf.2.2 x b]
    rintro (⟨e, _⟩ | ⟨e, _⟩)
    · exact hxk ((hKs x).2 (Or.inl e))
    · exact hxk ((hKs x).2 (Or.inr (Or.inl e)))
  unfold check at hk2
  simp only [w1, w2, hB] at hk2
  rw [full_triOf S Ks hKnd] at hk2
  have I1' : invs (Ks.map (al S)) (Ks.map (fun a => Ks.map (fun b => S.beats a b)))
      (Es.map (fun x => Ks.map (P x))) = (key S, Ks.map (ident S), Es.map (ident S)) := I1
  rw [I1', hE', I2] at hk2
  have hN : 2 + (cs.map (loss S)).length +
      (Es.map (fun x => Ks.map (fun b => S'.beats x b && rel b))).length = (Ks ++ Es).length := by
    simp only [Ks, List.length_map, List.length_append, List.length_cons]; omega
  rw [hN] at hk2
  refine ⟨cs, Es, hnd, fun v hv => ?_, hcs, hcsnd, hk2⟩
  · -- a team outside of the list has invariant 0
    have hv1 : v ∉ Ks := fun h => hv (List.mem_append_left _ h)
    have h0 : ga S v = 0 := by
      unfold ga; rw [ite_eq_left (by by_contra h; exact hv1 (core1 v h))]
    unfold ident
    rw [h0, zero_add, Finset.sum_eq_zero, mul_zero]
    intro b _
    cases hvb : S.beats v b with
    | false => rfl
    | true =>
      by_cases hb : al S b = 0
      · unfold ga; rw [ite_eq_left hb]; rfl
      · exact absurd (beat1 b v (core1 b hb) (rel1 b hb) hvb) hv

/-! ### Reading the test -/

theorem okF_ev {t0 t : ℕ} (ht : t0 ≤ t) {q : ℤ × ℤ} (h : okF t0 q = true) : 0 ≤ ev q t := by
  simp only [okF, Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 : (t0 : ℤ) ≤ t := by exact_mod_cast ht
  have h2 := mul_le_mul_of_nonneg_left h1 h.1
  unfold ev; linarith [h.2]

theorem ev_sumP (l : List (ℤ × ℤ)) (t : ℕ) : ev (sumP l) t = (l.map (fun q => ev q t)).sum := by
  induction l with
  | nil => simp [sumP, ev]
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    simp only [sumP, ev]; ring

/-- What `checkR` says for the masses at `n = 3 t + r`. -/
theorem checkR_sound {li lj N r t n : ℕ} {I I' : ℕ × List ℕ × List ℕ}
    (h : checkR li lj N I I' r = true) (hr : r < 3) (hn : n = 3 * t + r) (h1 : N ≤ n)
    (h2 : li + 1 ≤ n) (h3 : lj + 1 ≤ n) :
    let a := if li = 0 then 6 * (n : ℤ) else ev (cell (rowOf I.1) (two I.2.1).1 r) t
    let b := if li = 0 then 0 else ev (cell (rowOf I.1) (two I.2.1).2 r) t
    let a' := if lj = 1 then 0 else ev (cell (rowOf I'.1) (two I'.2.1).1 r) t
    let b' := if lj = 1 then 6 * (n : ℤ) else ev (cell (rowOf I'.1) (two I'.2.1).2 r) t
    0 ≤ a ∧ 0 ≤ b ∧ b' - b ≤ 2 * (a - a') ∧ a - a' ≤ 2 * (b' - b) ∧
      (li ≠ 0 → ((I.2.1 ++ I.2.2).map (fun x => ev (cell (rowOf I.1) x r) t)).sum +
        ((n : ℤ) - N) * (rowOf I.1).1 = 6 * n) := by
  have ht : (max N (max (li + 1) (lj + 1)) + 2 - r) / 3 ≤ t := by omega
  have hD : ev (18, 6 * (r : ℤ)) t = 6 * (n : ℤ) := by
    rw [hn]; unfold ev; push_cast; ring
  have h0 : ev (0, 0) t = 0 := by unfold ev; ring
  unfold checkR at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hx⟩, hy⟩, hs⟩ := h
  have ha := okF_ev ht ha
  have hb := okF_ev ht hb
  have hx := okF_ev ht hx
  have hy := okF_ev ht hy
  intro a b a' b'
  have ea : a = ev (if li = 0 then ((18 : ℤ), 6 * (r : ℤ))
      else cell (rowOf I.1) (two I.2.1).1 r) t := by
    simp only [a]; split_ifs <;> [exact hD.symm; rfl]
  have eb : b = ev (if li = 0 then ((0 : ℤ), (0 : ℤ))
      else cell (rowOf I.1) (two I.2.1).2 r) t := by
    simp only [b]; split_ifs <;> [exact h0.symm; rfl]
  have ea' : a' = ev (if lj = 1 then ((0 : ℤ), (0 : ℤ))
      else cell (rowOf I'.1) (two I'.2.1).1 r) t := by
    simp only [a']; split_ifs <;> [exact h0.symm; rfl]
  have eb' : b' = ev (if lj = 1 then ((18 : ℤ), 6 * (r : ℤ))
      else cell (rowOf I'.1) (two I'.2.1).2 r) t := by
    simp only [b']; split_ifs <;> [exact hD.symm; rfl]
  rw [← ea] at ha
  rw [← eb] at hb
  refine ⟨ha, hb, ?_, ?_, fun hli => ?_⟩
  · rw [ea, eb, ea', eb']; unfold ev at hx ⊢; linarith
  · rw [ea, eb, ea', eb']; unfold ev at hy ⊢; linarith
  · have hs := hs.resolve_left hli
    simp only [decide_eq_true_eq] at hs
    have e := ev_sumP ((I.2.1 ++ I.2.2).map (fun x => cell (rowOf I.1) x r)) t
    rw [List.map_map] at e
    have e' : ((I.2.1 ++ I.2.2).map (fun x => ev (cell (rowOf I.1) x r) t)).sum =
        ev (sumP ((I.2.1 ++ I.2.2).map (fun x => cell (rowOf I.1) x r))) t := e.symm
    rw [e', hn]
    unfold ev
    push_cast
    linear_combination (t : ℤ) * hs.1 + hs.2

/-! ### The rule satisfies all conditions -/

theorem length_le_card {L : List V} (h : L.Nodup) : L.length ≤ Fintype.card V := by
  classical
  rw [← List.toFinset_card_of_nodup h]; exact Finset.card_le_univ _

/-- The conditions on masses `m` with total `D` for one match `i → j` in a tournament in which nobody
except possibly `i` is undefeated.  `i` is undefeated before the reversal iff `loss S i = 0`, and `j`
is undefeated after it iff `loss S j = 1`. -/
def MatchOK (D : ℤ) (m : Tour V → V → ℤ) : Prop :=
  ∀ (S S' : Tour V) (i j : V), FlipOf S S' i j → S.beats i j = true →
    (∀ h, h ≠ i → loss S h ≠ 0) →
    let a := if loss S i = 0 then D else m S i
    let b := if loss S i = 0 then 0 else m S j
    let a' := if loss S j = 1 then 0 else m S' i
    let b' := if loss S j = 1 then D else m S' j
    0 ≤ a ∧ 0 ≤ b ∧ b' - b ≤ 2 * (a - a') ∧ a - a' ≤ 2 * (b' - b) ∧
      (loss S i ≠ 0 → ∑ v, m S v = D)

theorem massT_matchOK : MatchOK (6 * (Fintype.card V : ℤ)) (massT (V := V)) := by
  intro S S' i j hf hij hu
  classical
  obtain ⟨cs, Es, hnd, hout, _, _, htest⟩ := picture testA testA_accepts hf hij hu
  have hr : Fintype.card V % 3 < 3 := Nat.mod_lt _ (by decide)
  have hc : ∀ r < 3, checkR (min (loss S i) 3) (min (loss S j) 4) (i :: j :: cs ++ Es).length
      (key S, (i :: j :: cs).map (ident S), Es.map (ident S))
      (key S', (i :: j :: cs).map (ident S'), Es.map (ident S')) r = true := by
    simp only [testA, Bool.and_eq_true] at htest
    intro r hr
    interval_cases r
    exacts [htest.1.1, htest.1.2, htest.2]
  have h := checkR_sound (t := Fintype.card V / 3) (hc _ hr) hr
    (by omega) (length_le_card hnd) (by have := loss_lt_card S i; omega)
    (by have := loss_lt_card S j; omega)
  have e1 : min (loss S i) 3 = 0 ↔ loss S i = 0 := by omega
  have e2 : min (loss S j) 4 = 1 ↔ loss S j = 1 := by omega
  simp only [e1, e2, List.map_cons, two] at h
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun h0 => ?_⟩
  have hs := h.2.2.2.2 (fun h' => h0 (e1.1 h'))
  -- teams outside of the list have the mass `c`
  have hsum : ∑ v, massT S v = ∑ v ∈ (i :: j :: cs ++ Es).toFinset, massT S v +
      ((Fintype.card V : ℤ) - (i :: j :: cs ++ Es).length) * (rowOf (key S)).1 := by
    rw [← Finset.sum_add_sum_compl (i :: j :: cs ++ Es).toFinset]
    congr 1
    rw [Finset.sum_congr rfl (g := fun _ => (rowOf (key S)).1) (fun v hv => ?_)]
    · rw [Finset.sum_const, Finset.card_compl, List.toFinset_card_of_nodup hnd, nsmul_eq_mul,
        Nat.cast_sub (length_le_card hnd)]
    · rw [Finset.mem_compl, List.mem_toFinset] at hv
      unfold massT
      rw [hout v hv]
      simp [cell, ev]
  rw [hsum, List.sum_toFinset _ hnd, ← hs]
  congr 1
  rw [← List.map_cons, ← List.map_cons, ← List.map_append, List.map_map]
  rfl

omit [Fintype V] in
theorem undefeated_unique {T : Tour V} {v w : V} (hv : T.Undefeated v) (hw : T.Undefeated w) :
    v = w := by
  by_contra h
  have := T.anti v w h
  rw [hv w, hw v] at this
  exact absurd this (by decide)

/-- Masses that satisfy `MatchOK` give a mass function. -/
theorem ruleG_isMass [Nonempty V] {D : ℤ} (n0 : 0 ≤ D) {m : Tour V → V → ℤ}
    (hm : ∀ (π : Equiv.Perm V) (T : Tour V) (v : V), m (T.relabel π) (π v) = m T v)
    (match_facts : MatchOK D m) : IsMass D (ruleG D m) := by
  classical
  -- a match lost by `v`, if nobody is undefeated
  have lost : ∀ (T : Tour V) (v : V), ¬ (∃ w, T.Undefeated w) →
      ∃ u, ∃ h : u ≠ v, T.beats u v = true ∧ FlipOf T (T.flip u v h) u v := by
    intro T v hT
    by_contra hno
    refine hT ⟨v, fun u => ?_⟩
    by_contra hb
    have hb' : T.beats u v = true := by simpa using hb
    have hne : u ≠ v := fun e => by rw [e, T.irrefl] at hb'; exact absurd hb' (by decide)
    exact hno ⟨u, hne, hb', flip_flipOf T u v hne⟩
  have nz : ∀ T : Tour V, ¬ (∃ w, T.Undefeated w) → ∀ h, loss T h ≠ 0 :=
    fun T hT h h0 => hT ⟨h, (loss_eq_zero_iff T h).1 h0⟩
  refine ⟨fun T v => ?_, fun T => ?_, fun T v hv => ?_, fun S S' i j hf hij => ?_, ruleG_anonymous D m hm⟩
  · by_cases hT : ∃ w, T.Undefeated w
    · unfold ruleG; rw [ite_eq_left hT]; split_ifs
      · exact n0
      · exact le_refl _
    · obtain ⟨u, hne, hb, hf⟩ := lost T v hT
      have := (match_facts _ _ _ _ hf hb (fun h _ => nz T hT h)).2.1
      rw [ite_eq_right (nz T hT u)] at this
      unfold ruleG; rw [ite_eq_right hT]; exact this
  · by_cases hT : ∃ w, T.Undefeated w
    · obtain ⟨w, hw⟩ := hT
      rw [Finset.sum_eq_single w]
      · unfold ruleG; rw [ite_eq_left ⟨w, hw⟩, ite_eq_left hw]
      · intro v _ hv
        unfold ruleG
        rw [ite_eq_left ⟨w, hw⟩, ite_eq_right (fun h => hv (undefeated_unique h hw))]
      · intro h; exact absurd (Finset.mem_univ w) h
    · obtain ⟨v⟩ := (inferInstance : Nonempty V)
      obtain ⟨u, hne, hb, hf⟩ := lost T v hT
      have := (match_facts _ _ _ _ hf hb (fun h _ => nz T hT h)).2.2.2.2 (nz T hT u)
      rw [← this]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      unfold ruleG; rw [ite_eq_right hT]
  · unfold ruleG; rw [ite_eq_left ⟨v, hv⟩, ite_eq_left hv]
  · have hne := hf.1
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
      rw [z1, z2, z3, z4]; constructor <;> norm_num
    · have hu : ∀ h, h ≠ i → loss S h ≠ 0 :=
        fun h hh h0 => hcase ⟨h, hh, (loss_eq_zero_iff S h).1 h0⟩
      have h := match_facts _ _ _ _ hf hij hu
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
      rw [r1, r2, r3, r4]
      exact ⟨h.2.2.1, h.2.2.2.1⟩

/-- `ruleZ` is a mass function with total `6 n`. -/
theorem ruleZ_isMass [Nonempty V] : IsMass (6 * (Fintype.card V : ℤ)) (ruleZ (V := V)) :=
  ruleG_isMass (by positivity) massT_relabel massT_matchOK

/-- `6 n ∈ Fₙ` for every `n ≥ 1`. -/
theorem upper (n : ℕ) (hn : 1 ≤ n) : F n (6 * n) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine (F_iff_mass _ _).2 ⟨by omega, ruleZ, ?_⟩
  have := ruleZ_isMass (V := Fin n)
  rw [Fintype.card_fin] at this
  push_cast
  exact this

end JL01
