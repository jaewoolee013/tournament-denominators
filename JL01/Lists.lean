import JL01.Rule
import Mathlib.Tactic.Tauto

/-!
# The list computation agrees with the invariants, and the enumeration is complete
-/

namespace JL01

open Finset

variable {V : Type*}

/-! ### Lists indexed by teams -/

theorem zipWith_map_self {α β γ : Type*} (f : α → β → γ) (p : V → α) (q : V → β) (L : List V) :
    List.zipWith f (L.map p) (L.map q) = L.map (fun x => f (p x) (q x)) := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [List.map_cons, List.zipWith_cons_cons, ih]

theorem dot_map (p : V → Bool) (w : V → ℕ) (L : List V) :
    dot (L.map p) (L.map w) = (L.map (fun b => if p b then w b else 0)).sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    cases h : p a
    · simp only [dot, ih, Bool.false_eq_true, ite_false, zero_add]
    · simp only [dot, ih, ite_true]

theorem cols_map (p : V → V → Bool) (h s : V → ℕ) (L A : List V) :
    cols (A.map (fun a => L.map (p a))) (A.map h) (L.map s) =
      L.map (fun b => (A.map (fun a => if p a b then h a else 0)).sum + s b) := by
  induction A with
  | nil => simp [cols]
  | cons a A ih =>
    simp only [List.map_cons, cols, ih, addRow, zipWith_map_self, List.sum_cons]
    refine List.map_congr_left (fun b _ => ?_)
    cases p a b
    · simp
    · simp [add_assoc]

/-- A sum over all teams is the sum over a list containing every nonzero term. -/
theorem sum_cov [Fintype V] {L : List V} (hL : L.Nodup) {f : V → ℕ} (h : ∀ v, f v ≠ 0 → v ∈ L) :
    ∑ v, f v = (L.map f).sum := by
  classical
  rw [← List.sum_toFinset f hL]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) (fun v _ hv => ?_)
  by_contra h'
  exact hv (List.mem_toFinset.2 (h v h'))

/-- The list computation `invs` returns the invariants of the tournament. -/
theorem invs_eq [Fintype V] (T : Tour V) (Ks Es : List V) (rel : V → Bool)
    (hnd : (Ks ++ Es).Nodup) (h1 : ∀ v, al T v ≠ 0 → v ∈ Ks) (h2 : ∀ v, al T v ≠ 0 → rel v = true)
    (h3 : ∀ b u, al T b ≠ 0 → T.beats u b = true → u ∈ Ks ++ Es) :
    invs (Ks.map (al T)) (Ks.map (fun a => Ks.map (fun b => T.beats a b)))
      (Es.map (fun x => Ks.map (fun b => T.beats x b && rel b))) =
      (key T, Ks.map (ident T), Es.map (ident T)) := by
  have hK : Ks.Nodup := (List.nodup_append.1 hnd).1
  have hE : ∀ x ∈ Es, x ∉ Ks := fun x hx hx' => (List.nodup_append.1 hnd).2.2 x hx' x hx rfl
  have e0 : ∀ x ∈ Es, al T x = 0 := fun x hx => by
    by_contra h; exact hE x hx (h1 x h)
  have g0 : ∀ v, ga T v ≠ 0 → al T v ≠ 0 := fun v h h' => h (by unfold ga; rw [ite_eq_left h'])
  -- sums of a weight `f` supported on teams with one or two losses
  have sK : ∀ (f : V → ℕ), (∀ v, f v ≠ 0 → al T v ≠ 0) → ∀ x,
      (Ks.map (fun b => if T.beats x b then f b else 0)).sum = ∑ v, if T.beats x v then f v else 0 := by
    intro f hf x
    refine (sum_cov hK (fun v hv => h1 v (hf v (fun h => hv ?_)))).symm
    rw [h]; exact ite_self 0
  have sE : ∀ (f : V → ℕ), (∀ v, f v ≠ 0 → al T v ≠ 0) → ∀ x,
      (Ks.map (fun b => if (T.beats x b && rel b) then f b else 0)).sum =
        ∑ v, if T.beats x v then f v else 0 := by
    intro f hf x
    rw [← sK f hf x]
    congr 1
    refine List.map_congr_left (fun b _ => ?_)
    by_cases hb : f b = 0
    · rw [hb, ite_self, ite_self]
    · rw [h2 b (hf b hb), Bool.and_true]
  have hhK : List.zipWith (fun r x => dot r (Ks.map (al T)) + 2 * x)
      (Ks.map (fun a => Ks.map (fun b => T.beats a b))) (Ks.map (al T)) = Ks.map (hh T) := by
    rw [zipWith_map_self]
    refine List.map_congr_left (fun a _ => ?_)
    rw [dot_map, sK (al T) (fun _ h => h)]; rfl
  have hhE : (Es.map (fun x => Ks.map (fun b => T.beats x b && rel b))).map
      (fun r => dot r (Ks.map (al T))) = Es.map (hh T) := by
    rw [List.map_map]
    refine List.map_congr_left (fun x hx => ?_)
    show dot _ _ = _
    rw [dot_map, sE (al T) (fun _ h => h)]
    unfold hh; rw [e0 x hx]; rfl
  have hga : List.zipWith (fun x y => if x = 0 then 0 else y) (Ks.map (al T))
      (cols (Ks.map (fun a => Ks.map (fun b => T.beats a b))) (Ks.map (hh T))
        (cols (Es.map (fun x => Ks.map (fun b => T.beats x b && rel b))) (Es.map (hh T))
          ((Ks.map (al T)).map (fun _ => 0)))) = Ks.map (ga T) := by
    rw [List.map_map]
    have : ((fun _ => 0) ∘ al T : V → ℕ) = fun _ => 0 := rfl
    rw [this, cols_map (fun x b => T.beats x b && rel b), cols_map, zipWith_map_self]
    refine List.map_congr_left (fun b _ => ?_)
    unfold ga
    by_cases hb : al T b = 0
    · rw [ite_eq_left hb, ite_eq_left hb]
    · rw [ite_eq_right hb, ite_eq_right hb, add_zero]
      rw [sum_cov (L := Ks ++ Es) hnd (f := fun u => if T.beats u b then hh T u else 0)
        (fun u hu => h3 b u hb (by
          cases hbu : T.beats u b
          · rw [hbu] at hu; exact absurd rfl hu
          · rfl)), List.map_append, List.sum_append]
      rw [h2 b hb]
      simp only [Bool.and_true]
  unfold invs
  simp only [hhK, hhE, hga]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show ((Ks.map (ga T)).map (fun x => x * x)).sum = key T
    rw [List.map_map]
    exact (sum_cov hK (f := fun v => ga T v * ga T v)
      (fun v hv => h1 v (g0 v (fun h => hv (by rw [h]))))).symm
  · show List.zipWith _ _ _ = _
    rw [zipWith_map_self]
    refine List.map_congr_left (fun a _ => ?_)
    rw [dot_map, sK (ga T) g0]; rfl
  · show List.map _ _ = _
    rw [List.map_map]
    refine List.map_congr_left (fun x hx => ?_)
    show 4 * dot _ _ = _
    rw [dot_map, sE (ga T) g0]
    unfold ident
    have : ga T x = 0 := by unfold ga; rw [ite_eq_left (e0 x hx)]
    rw [this, zero_add]

/-! ### Completeness of the enumeration of results inside the picture -/

def triOf (T : Tour V) : List V → List (List Bool)
  | [] => []
  | a :: L => L.map (fun b => T.beats a b) :: triOf T L

theorem full_triOf (T : Tour V) (L : List V) (h : L.Nodup) :
    full (triOf T L) = L.map (fun a => L.map (fun b => T.beats a b)) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    have ha := (List.nodup_cons.1 h).1
    simp only [triOf, full, ih (List.nodup_cons.1 h).2, zipWith_map_self, List.map_cons, T.irrefl]
    congr 1
    refine List.map_congr_left (fun b hb => ?_)
    rw [T.anti a b (fun e => ha (e ▸ hb))]

/-- losses of `b` against the teams in `L` -/
def inn (T : Tour V) (L : List V) (b : V) : ℕ := (L.map (fun u => (T.beats u b).toNat)).sum

theorem rows_mem (T : Tour V) (a : V) (c : V → Option ℕ) (L : List V) (ha : a ∉ L) (x : Option ℕ)
    (hx : ∀ m, x = some m → inn T L a ≤ m)
    (hc : ∀ b ∈ L, T.beats a b = true → c b ≠ some 0) :
    (L.map (fun b => T.beats a b), x.map (fun m => m - inn T L a),
      L.map (fun b => if T.beats a b then (c b).map (fun m => m - 1) else c b)) ∈
        rows x (L.map c) := by
  induction L generalizing x with
  | nil => cases x <;> simp [rows, inn]
  | cons b L ih =>
    have hab : a ≠ b := fun e => ha (e ▸ List.mem_cons_self)
    have ha' : a ∉ L := fun h => ha (List.mem_cons_of_mem _ h)
    have hc' : ∀ b ∈ L, T.beats a b = true → c b ≠ some 0 :=
      fun b' h => hc b' (List.mem_cons_of_mem _ h)
    have hin : inn T (b :: L) a = (T.beats b a).toNat + inn T L a := by
      simp only [inn, List.map_cons, List.sum_cons]
    simp only [List.map_cons, rows, List.mem_append]
    rw [hin] at hx ⊢
    rw [T.anti a b hab] at hx ⊢
    cases hb : T.beats a b with
    | true =>
      left
      rw [hb] at hx
      simp only [Bool.not_true, Bool.toNat_false, zero_add] at hx ⊢
      have := ih ha' x hx hc'
      have hc0 := hc b List.mem_cons_self hb
      cases hcb : c b with
      | none =>
        simp only [dec, List.mem_map]
        exact ⟨_, this, rfl⟩
      | some m =>
        cases m with
        | zero => exact absurd hcb hc0
        | succ m =>
          simp only [dec, List.mem_map]
          exact ⟨_, this, rfl⟩
    | false =>
      right
      rw [hb] at hx
      simp only [Bool.not_false, Bool.toNat_true] at hx ⊢
      cases x with
      | none =>
        have := ih ha' none (fun m h => by cases h) hc'
        simp only [dec, List.mem_map]
        exact ⟨_, this, rfl⟩
      | some m =>
        have hm := hx m rfl
        cases m with
        | zero => omega
        | succ m =>
          have := ih ha' (some m) (fun m' h => by cases h; omega) hc'
          simp only [dec, List.mem_map]
          refine ⟨_, this, ?_⟩
          simp only [Option.map_some, Bool.false_eq_true, ite_false]
          have e : m + 1 - (1 + inn T L a) = m - inn T L a := by omega
          rw [e]

theorem genTri_mem (T : Tour V) (L : List V) (h : L.Nodup) (c : V → Option ℕ) (k : ℕ)
    (hk : L.length ≤ k) (hc : ∀ b ∈ L, ∀ m, c b = some m → inn T L b ≤ m) :
    (triOf T L, L.map (fun b => (c b).map (fun m => m - inn T L b))) ∈ genTri k (L.map c) := by
  induction L generalizing c k with
  | nil => cases k <;> simp [triOf, genTri]
  | cons a L ih =>
    have ha := (List.nodup_cons.1 h).1
    cases k with
    | zero => simp at hk
    | succ k =>
      have ina : inn T (a :: L) a = inn T L a := by
        simp only [inn, List.map_cons, List.sum_cons, T.irrefl, Bool.toNat_false, zero_add]
      have inb : ∀ b, inn T (a :: L) b = (T.beats a b).toNat + inn T L b := by
        intro b; simp only [inn, List.map_cons, List.sum_cons]
      have h1 := rows_mem T a c L ha (c a) (fun m hm => by
        rw [← ina]; exact hc a List.mem_cons_self m hm) (fun b hb hab h0 => by
          have := hc b (List.mem_cons_of_mem _ hb) 0 h0
          rw [inb, hab] at this; simp at this)
      have h2 := ih (List.nodup_cons.1 h).2
        (fun b => if T.beats a b then (c b).map (fun m => m - 1) else c b) k
        (by simp at hk; omega) (fun b hb m hm => by
          have h0 := hc b (List.mem_cons_of_mem _ hb)
          rw [inb] at h0
          cases hab : T.beats a b with
          | true =>
            rw [hab] at h0 hm
            simp only [ite_true] at hm
            cases hcb : c b with
            | none => rw [hcb] at hm; cases hm
            | some m' =>
              rw [hcb] at hm; cases hm
              have := h0 m' hcb
              simp only [Bool.toNat_true] at this
              show inn T L b ≤ m' - 1
              omega
          | false =>
            rw [hab] at h0 hm
            have := h0 m (by simpa using hm)
            simpa using this)
      simp only [List.map_cons, genTri, List.mem_flatMap, List.mem_map]
      refine ⟨_, h1, _, h2, ?_⟩
      refine Prod.ext rfl ?_
      show _ :: _ = _ :: _
      rw [ina]
      congr 1
      refine List.map_congr_left (fun b _ => ?_)
      rw [inb]
      cases T.beats a b with
      | true =>
        cases c b with
        | none => rfl
        | some m =>
          simp only [ite_true, Option.map_some, Bool.toNat_true]
          congr 1; omega
      | false =>
        simp only [Bool.false_eq_true, ite_false, Bool.toNat_false, zero_add]

/-! ### Completeness of the enumeration of further teams -/

theorem subs_mem (p : V → Bool) (d : V → ℕ) (L : List V) (h : ∀ b ∈ L, p b = true → d b ≠ 0) :
    (L.map p, L.map (fun b => d b - (p b).toNat)) ∈ subs (L.map d) := by
  induction L with
  | nil => simp [subs]
  | cons b L ih =>
    have ih' := ih (fun b' hb' => h b' (List.mem_cons_of_mem _ hb'))
    have h0 := h b List.mem_cons_self
    simp only [List.map_cons]
    cases hd : d b with
    | zero =>
      have hp : p b = false := by
        cases hp : p b
        · rfl
        · exact absurd hd (h0 hp)
      rw [hp]
      simp only [subs, List.mem_map]
      exact ⟨_, ih', rfl⟩
    | succ m =>
      simp only [subs, List.mem_append, List.mem_map]
      cases hp : p b with
      | true => left; exact ⟨_, ih', by simp⟩
      | false => right; exact ⟨_, ih', by simp⟩

theorem subs1_mem (P : V → V → Bool) (X : Finset V) (d : V → ℕ) (L : List V)
    (h : ∀ b ∈ L, d b = ∑ x ∈ X, (P x b).toNat) (h0 : ∃ b ∈ L, d b ≠ 0) :
    ∃ x ∈ X, (L.map (P x), L.map (fun b => d b - (P x b).toNat)) ∈ subs1 (L.map d) := by
  have pos : ∀ b ∈ L, ∀ x ∈ X, P x b = true → d b ≠ 0 := by
    intro b hb x hx hp h'
    rw [h b hb, Finset.sum_eq_zero_iff] at h'
    have := h' x hx
    rw [hp] at this; exact absurd this (by decide)
  induction L with
  | nil => obtain ⟨b, hb, _⟩ := h0; cases hb
  | cons b L ih =>
    simp only [List.map_cons]
    cases hd : d b with
    | zero =>
      have h0' : ∃ b ∈ L, d b ≠ 0 := by
        obtain ⟨b', hb', hd'⟩ := h0
        rcases List.mem_cons.1 hb' with e | e
        · subst e; exact absurd hd hd'
        · exact ⟨b', e, hd'⟩
      obtain ⟨x, hx, hm⟩ := ih (fun b' hb' => h b' (List.mem_cons_of_mem _ hb')) h0'
        (fun b' hb' => pos b' (List.mem_cons_of_mem _ hb'))
      refine ⟨x, hx, ?_⟩
      have hp : P x b = false := by
        cases hp : P x b
        · rfl
        · exact absurd hd (pos b List.mem_cons_self x hx hp)
      rw [hp]
      simp only [subs1, List.mem_map]
      exact ⟨_, hm, rfl⟩
    | succ m =>
      have : ∃ x ∈ X, P x b = true := by
        by_contra hno
        have hz : ∑ x ∈ X, (P x b).toNat = 0 := Finset.sum_eq_zero (fun x hx => by
          cases hp : P x b
          · rfl
          · exact absurd ⟨x, hx, hp⟩ hno)
        rw [← h b List.mem_cons_self, hd] at hz
        cases hz
      obtain ⟨x, hx, hp⟩ := this
      refine ⟨x, hx, ?_⟩
      simp only [subs1, List.mem_map, hp]
      refine ⟨_, subs_mem (P x) d L (fun b' hb' => pos b' (List.mem_cons_of_mem _ hb') x hx), ?_⟩
      simp

theorem genE_mem (P : V → V → Bool) (L : List V) (f : ℕ) (X : Finset V) (d : V → ℕ)
    (hf : X.card ≤ f) (h : ∀ b ∈ L, d b = ∑ x ∈ X, (P x b).toNat)
    (hX : ∀ x ∈ X, ∃ b ∈ L, P x b = true) :
    ∃ Es : List V, Es.Nodup ∧ (∀ x, x ∈ Es ↔ x ∈ X) ∧
      Es.map (fun x => L.map (P x)) ∈ genE f (L.map d) := by
  classical
  induction f generalizing X d with
  | zero =>
    have : X = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hf)
    subst this
    exact ⟨[], List.nodup_nil, by simp, by simp [genE]⟩
  | succ f ih =>
    by_cases hz : ∃ b ∈ L, d b ≠ 0
    · obtain ⟨x, hx, hm⟩ := subs1_mem P X d L h hz
      obtain ⟨Es, hE1, hE2, hE3⟩ := ih (X.erase x) (fun b => d b - (P x b).toNat)
        (by rw [Finset.card_erase_of_mem hx]; omega)
        (fun b hb => by
          show d b - (P x b).toNat = _
          rw [h b hb, ← Finset.add_sum_erase _ _ hx]; omega)
        (fun y hy => hX y (Finset.mem_of_mem_erase hy))
      refine ⟨x :: Es, List.nodup_cons.2 ⟨fun hx' => ?_, hE1⟩, fun y => ?_, ?_⟩
      · exact absurd rfl (Finset.ne_of_mem_erase ((hE2 x).1 hx'))
      · rw [List.mem_cons, hE2, Finset.mem_erase]
        constructor
        · rintro (e | e)
          · rw [e]; exact hx
          · exact e.2
        · intro hy
          by_cases e : y = x
          · exact Or.inl e
          · exact Or.inr ⟨e, hy⟩
      · have hall : (L.map d).all (fun x => x == 0) = false := by
          rw [← Bool.not_eq_true, List.all_eq_true]
          intro hall
          obtain ⟨b, hb, hd⟩ := hz
          have := hall (d b) (List.mem_map_of_mem hb)
          exact hd (by simpa using this)
        rw [genE, hall]
        simp only [Bool.false_eq_true, ite_false, List.mem_flatMap, List.mem_map, List.map_cons]
        exact ⟨_, hm, _, hE3, rfl⟩
    · have hX0 : X = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        obtain ⟨b, hb, hp⟩ := hX x hx
        refine hz ⟨b, hb, fun h' => ?_⟩
        rw [h b hb, Finset.sum_eq_zero_iff] at h'
        have := h' x hx
        rw [hp] at this; exact absurd this (by decide)
      subst hX0
      refine ⟨[], List.nodup_nil, by simp, ?_⟩
      have hall : (L.map d).all (fun x => x == 0) = true := by
        rw [List.all_eq_true]
        intro y hy
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
        by_contra hne
        exact hz ⟨b, hb, fun h' => hne (by rw [h']; rfl)⟩
      rw [genE, hall]
      simp

/-- The bound on the number of further teams used in `checkL`. -/
theorem card_le_sum (P : V → V → Bool) (L : List V) (X : Finset V) (d : V → ℕ)
    (h : ∀ b ∈ L, d b = ∑ x ∈ X, (P x b).toNat) (hX : ∀ x ∈ X, ∃ b ∈ L, P x b = true) :
    X.card ≤ (L.map d).sum := by
  have h1 : (L.map d).sum = ∑ x ∈ X, (L.map (fun b => (P x b).toNat)).sum := by
    clear hX
    induction L with
    | nil => simp
    | cons b L ih =>
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
      rw [ih (fun b' hb' => h b' (List.mem_cons_of_mem _ hb')), h b List.mem_cons_self]
  rw [h1, Finset.card_eq_sum_ones]
  refine Finset.sum_le_sum (fun x hx => ?_)
  obtain ⟨b, hb, hp⟩ := hX x hx
  have := List.single_le_sum (l := L.map (fun b => (P x b).toNat)) (fun _ _ => Nat.zero_le _) _
    (List.mem_map_of_mem (f := fun b => (P x b).toNat) hb)
  rwa [hp] at this

theorem ones_mem (l : V → ℕ) (L : List V) (h : ∀ b ∈ L, l b = 1 ∨ l b = 2) :
    L.map l ∈ ones L.length := by
  induction L with
  | nil => simp [ones]
  | cons b L ih =>
    simp only [List.map_cons, List.length_cons, ones, List.mem_flatMap]
    refine ⟨_, ih (fun b' hb' => h b' (List.mem_cons_of_mem _ hb')), ?_⟩
    rcases h b List.mem_cons_self with e | e <;> rw [e] <;> simp

end JL01
