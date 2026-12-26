import JL01.Top
import Mathlib.Tactic.LinearCombination

/-!
# Lower bound: `6 n ≤ D` for `n = 30 t + 271`

No table is used here.  Three facts about an arbitrary mass function:
a dominating 3-cycle gives `3 ∣ D`, the circular tournament gives `n ∣ D` for odd `n`,
and a dominating circular five-team block gives every one of its teams at least `D / 135`.
-/

namespace JL01

open Finset

instance {V : Type*} [Fintype V] [DecidableEq V] (S S' : Tour V) (i j : V) :
    Decidable (FlipOf S S' i j) := by unfold FlipOf; infer_instance

instance {V : Type*} [Fintype V] (T : Tour V) (i : V) : Decidable (T.Undefeated i) := by
  unfold Tour.Undefeated; infer_instance

/-- A tournament given by the lists of beaten teams. -/
def ofWins {h : ℕ} (w : Fin h → List (Fin h)) (h1 : ∀ i, (w i).contains i = false)
    (h2 : ∀ i j, i ≠ j → (w j).contains i = !(w i).contains j) : Tour (Fin h) :=
  ⟨fun i j => (w i).contains j, h1, h2⟩

/-- Renaming: if `f` carries `S` to `T`, then `f i` has in `T` the mass of `i` in `S`. -/
theorem IsSub.rename {V : Type*} [Fintype V] {D : ℤ} {μ : Tour V → V → ℤ} (h : IsSub D μ)
    (S T : Tour V) (f : Equiv.Perm V) (e : ∀ a b, T.beats (f a) (f b) = S.beats a b) (i : V) :
    μ T (f i) = μ S i := by
  rw [← h.anonymous f S i]
  congr 1
  ext a b
  have := e (f.symm a) (f.symm b)
  rwa [f.apply_symm_apply, f.apply_symm_apply] at this

/-! ### The dominating 3-cycle -/

def cyc3 : Tour (Fin 3) := ofWins ![[1], [2], [0]] (by decide) (by decide)
def trans3 : Tour (Fin 3) := ofWins ![[], [0, 2], [0]] (by decide) (by decide)
def rot3 : Equiv.Perm (Fin 3) := ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩

/-- Each team of a dominating 3-cycle has exactly one third of the total. -/
theorem IsSub.cyc3 {D : ℤ} {μ : Tour (Fin 3) → Fin 3 → ℤ} (h : IsSub D μ) :
    3 * μ cyc3 0 = D := by
  have e1 : μ JL01.cyc3 1 = μ JL01.cyc3 0 := h.rename JL01.cyc3 JL01.cyc3 rot3 (by decide) 0
  have e2 : μ JL01.cyc3 2 = μ JL01.cyc3 1 := h.rename JL01.cyc3 JL01.cyc3 rot3 (by decide) 1
  have hs := h.sum_le JL01.cyc3
  rw [Fin.sum_univ_three] at hs
  have hf := (h.flip JL01.cyc3 trans3 0 1 (by decide) (by decide)).1
  have hu := h.undefeated trans3 1 (by decide)
  have h0 := h.nonneg trans3 0
  linarith

theorem three_dvd {n : ℕ} (hn : 3 ≤ n) {D : ℤ} {R : Tour (Fin n) → Fin n → ℤ} (hR : IsMass D R) :
    (3 : ℤ) ∣ D := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h := (hR.transport (finSumFinEquiv (m := 3) (n := m))).top
    (⟨fun i j => decide (i < j), fun i => by simp, fun i j h => by
      rw [← decide_not, decide_eq_decide]
      constructor
      · intro h' h''; exact absurd (lt_trans h' h'') (lt_irrefl _)
      · intro h'; exact lt_of_le_of_ne (not_lt.1 h') (Ne.symm h)⟩ : Tour (Fin m))
  exact ⟨_, h.cyc3.symm⟩

/-! ### The circular tournament -/

theorem odd_dvd (k : ℕ) {D : ℤ} {R : Tour (Fin (2 * k + 1)) → Fin (2 * k + 1) → ℤ}
    (hR : IsMass D R) : ((2 * k + 1 : ℕ) : ℤ) ∣ D := by
  refine ⟨R (circ k) 0, ?_⟩
  rw [← hR.sum_eq (circ k)]
  rw [Finset.sum_congr rfl (fun i _ => const_of_rot (f := R (circ k))
    (fun c i => hR.aut (circ_rot k c) i) i 0)]
  simp

/-! ### Seven five-team tournaments (J-R03, section 5) -/

def tA : Tour (Fin 5) := ofWins ![[1, 2], [2, 3], [3, 4], [0, 4], [0, 1]] (by decide) (by decide)
def tB : Tour (Fin 5) := ofWins ![[1, 2, 3], [2, 3], [3, 4], [4], [0, 1]] (by decide) (by decide)
def tC : Tour (Fin 5) := ofWins ![[1, 2, 4], [2, 3], [3, 4], [0, 4], [1]] (by decide) (by decide)
def tG : Tour (Fin 5) := ofWins ![[1, 2, 4], [2, 3], [3, 4], [0], [1, 3]] (by decide) (by decide)
def tE : Tour (Fin 5) := ofWins ![[1, 2, 3], [2, 3, 4], [3, 4], [4], [0]] (by decide) (by decide)
def tF : Tour (Fin 5) := ofWins ![[1, 2, 3], [2, 3, 4], [3], [4], [0, 2]] (by decide) (by decide)
def tZ : Tour (Fin 5) := ofWins ![[1, 2, 3], [2, 3, 4], [3], [], [0, 2, 3]] (by decide) (by decide)

/-! the tournaments after the reversals -/
def tB01 : Tour (Fin 5) := ofWins ![[2, 3], [0, 2, 3], [3, 4], [4], [0, 1]] (by decide) (by decide)
def tC02 : Tour (Fin 5) := ofWins ![[1, 4], [2, 3], [0, 3, 4], [0, 4], [1]] (by decide) (by decide)
def tC01 : Tour (Fin 5) := ofWins ![[2, 4], [0, 2, 3], [3, 4], [0, 4], [1]] (by decide) (by decide)
def tB12 : Tour (Fin 5) := ofWins ![[1, 2, 3], [3], [1, 3, 4], [4], [0, 1]] (by decide) (by decide)
def tG12 : Tour (Fin 5) := ofWins ![[1, 2, 4], [3], [1, 3, 4], [0], [1, 3]] (by decide) (by decide)
def tE01 : Tour (Fin 5) := ofWins ![[2, 3], [0, 2, 3, 4], [3, 4], [4], [0]] (by decide) (by decide)
def tE02 : Tour (Fin 5) := ofWins ![[1, 3], [2, 3, 4], [0, 3, 4], [4], [0]] (by decide) (by decide)

def p01 : Equiv.Perm (Fin 5) := ⟨![1, 0, 2, 3, 4], ![1, 0, 2, 3, 4], by decide, by decide⟩
def p12 : Equiv.Perm (Fin 5) := ⟨![0, 2, 1, 3, 4], ![0, 2, 1, 3, 4], by decide, by decide⟩
/-- `tC02` with the names `0,1,2,3,4 ↦ 2,4,0,1,3` is `tB`. -/
def pC02 : Equiv.Perm (Fin 5) := ⟨![2, 4, 0, 1, 3], ![2, 3, 0, 4, 1], by decide, by decide⟩
/-- `tC01` with the names `0,1,2,3,4 ↦ 1,0,2,4,3` is `tG`. -/
def pC01 : Equiv.Perm (Fin 5) := ⟨![1, 0, 2, 4, 3], ![1, 0, 2, 4, 3], by decide, by decide⟩
/-- `tG12` with the names `0,1,2,3,4 ↦ 0,3,1,4,2` is `tE`. -/
def pG12 : Equiv.Perm (Fin 5) := ⟨![0, 3, 1, 4, 2], ![0, 2, 4, 1, 3], by decide, by decide⟩
/-- `tE02` with the names `0,1,2,3,4 ↦ 4,0,1,2,3` is `tF`. -/
def pE02 : Equiv.Perm (Fin 5) := ⟨![4, 0, 1, 2, 3], ![1, 2, 3, 4, 0], by decide, by decide⟩
/-- the automorphism `1 → 2 → 4 → 1` of `tG` -/
def pG : Equiv.Perm (Fin 5) := ⟨![0, 2, 4, 3, 1], ![0, 4, 1, 3, 2], by decide, by decide⟩
/-- the automorphism `0 → 1 → 4 → 0` of `tZ` -/
def pZ : Equiv.Perm (Fin 5) := ⟨![1, 4, 2, 3, 0], ![4, 0, 2, 3, 1], by decide, by decide⟩
def pA : Equiv.Perm (Fin 5) := ⟨![1, 2, 3, 4, 0], ![4, 0, 1, 2, 3], by decide, by decide⟩

theorem tA_eq_circ : tA = circ 2 := by
  ext a b; revert a b; decide

/-- J-C10 in integer form: `D ≤ 135 a` for the mass `a` of a team in a dominating circular
five-team block. -/
theorem IsSub.five {D : ℤ} {μ : Tour (Fin 5) → Fin 5 → ℤ} (h : IsSub D μ) :
    D ≤ 135 * μ tA 0 := by
  -- all masses in `tA` are equal
  have a1 : μ tA 1 = μ tA 0 := h.rename tA tA pA (by decide) 0
  have a2 : μ tA 2 = μ tA 1 := h.rename tA tA pA (by decide) 1
  have a3 : μ tA 3 = μ tA 2 := h.rename tA tA pA (by decide) 2
  have a4 : μ tA 4 = μ tA 3 := h.rename tA tA pA (by decide) 3
  -- `3 → 0` reversed in `tA` gives `tB`, `4 → 0` reversed gives `tC`
  have fB := (h.flip tA tB 3 0 (by decide) (by decide)).1
  have fC := (h.flip tA tC 4 0 (by decide) (by decide)).1
  have nB := h.nonneg tB 3
  have nC := h.nonneg tC 4
  -- `0 → 1` in `tB`
  have r1 : μ tB01 0 = μ tB 1 := (h.rename tB01 tB p01 (by decide) 0).symm
  have f1 := h.flip tB tB01 0 1 (by decide) (by decide)
  -- `0 → 2` in `tC`
  have r2 : μ tC02 0 = μ tB 2 := (h.rename tC02 tB pC02 (by decide) 0).symm
  have f2 := h.flip tC tC02 0 2 (by decide) (by decide)
  -- `0 → 1` in `tC`
  have r3 : μ tC01 0 = μ tG 1 := (h.rename tC01 tG pC01 (by decide) 0).symm
  have f3 := h.flip tC tC01 0 1 (by decide) (by decide)
  -- `1 → 2` in `tB`
  have r4 : μ tB12 2 = μ tF 1 := (h.rename tB12 tF p12 (by decide) 2).symm
  have f4 := (h.flip tB tB12 1 2 (by decide) (by decide)).1
  have n4 := h.nonneg tB12 1
  -- `1 → 2` in `tG`
  have r5 : μ tG12 2 = μ tE 1 := (h.rename tG12 tE pG12 (by decide) 2).symm
  have g2 : μ tG 2 = μ tG 1 := h.rename tG tG pG (by decide) 1
  have f5 := (h.flip tG tG12 1 2 (by decide) (by decide)).1
  have n5 := h.nonneg tG12 1
  -- `4 → 3` in `tZ` gives `tF`
  have z1 : μ tZ 1 = μ tZ 0 := h.rename tZ tZ pZ (by decide) 0
  have z4 : μ tZ 4 = μ tZ 1 := h.rename tZ tZ pZ (by decide) 1
  have sZ := h.sum_le tZ
  rw [Fin.sum_univ_five] at sZ
  have z2 := h.nonneg tZ 2
  have z3 := h.nonneg tZ 3
  have f6 := h.flip tZ tF 4 3 (by decide) (by decide)
  -- `0 → 1` in `tE` makes `1` undefeated
  have u7 := h.undefeated tE01 1 (by decide)
  have f7 := (h.flip tE tE01 0 1 (by decide) (by decide)).1
  have n7 := h.nonneg tE01 0
  -- `0 → 2` in `tE`
  have r8 : μ tE02 0 = μ tF 4 := (h.rename tE02 tF pE02 (by decide) 0).symm
  have r8' : μ tE02 2 = μ tF 1 := (h.rename tE02 tF pE02 (by decide) 2).symm
  have f8 := (h.flip tE tE02 0 2 (by decide) (by decide)).2
  have n8 := h.nonneg tE 2
  have b0 : μ tB 0 ≤ 3 * μ tA 0 := by linarith
  have c0 : μ tC 0 ≤ 3 * μ tA 0 := by linarith
  have b1 : μ tB 1 ≤ 3 * μ tA 0 := by linarith [f1.1, f1.2]
  have b2 : μ tB 2 ≤ 3 * μ tA 0 := by linarith [f2.1, f2.2]
  have g1 : μ tG 1 ≤ 3 * μ tA 0 := by linarith [f3.1, f3.2]
  have f1' : μ tF 1 ≤ 9 * μ tA 0 := by linarith
  have e1 : μ tE 1 ≤ 9 * μ tA 0 := by linarith
  have f4' : 3 * μ tF 4 ≤ D := by linarith [f6.1, f6.2]
  linarith

/-! ### `n = 30 t + 271` -/

theorem lower_mass (t : ℕ) {D : ℤ} (hD : 0 < D)
    {R : Tour (Fin (30 * t + 271)) → Fin (30 * t + 271) → ℤ} (hR : IsMass D R) :
    6 * (30 * (t : ℤ) + 271) ≤ D := by
  -- `3 n ∣ D`
  have h3 : (3 : ℤ) ∣ D := three_dvd (by omega) hR
  have hn : ((2 * (15 * t + 135) + 1 : ℕ) : ℤ) ∣ D := by
    have e : 2 * (15 * t + 135) + 1 = 30 * t + 271 := by ring
    exact odd_dvd (15 * t + 135) (hR.transport (finCongr e))
  push_cast at hn
  obtain ⟨q, hq⟩ := hn
  obtain ⟨p, hp⟩ := h3
  -- the tournament `C₅ ⇒ C₅ ⇒ C_{n-10}`
  have e2 : 5 + (5 + (2 * (15 * t + 130) + 1)) = 30 * t + 271 := by ring
  let e : Fin 5 ⊕ (Fin 5 ⊕ Fin (2 * (15 * t + 130) + 1)) ≃ Fin (30 * t + 271) :=
    ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv).trans (finCongr e2)
  have hM := hR.transport e
  set M := fun (T : Tour (Fin 5 ⊕ (Fin 5 ⊕ Fin (2 * (15 * t + 130) + 1)))) v => R (T.map e) (e v)
    with hMdef
  let T := over (circ 2) (over (circ 2) (circ (15 * t + 130)))
  have hsum := hM.sum_eq T
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hsum
  have c1 : ∀ i, M T (.inl i) = M T (.inl 0) := fun i =>
    const_of_rot (k := 2) (f := fun i => M T (.inl i)) (fun c i => by
      refine hM.aut (T := T) (π := Equiv.sumCongr (Equiv.addRight c) (Equiv.refl _)) ?_ (.inl i)
      have := circ_rot 2 c
      ext (a | a) (b | b)
      · exact congrFun (congrFun (congrArg Tour.beats this) a) b
      all_goals rfl) i 0
  have c2 : ∀ i, M T (.inr (.inl i)) = M T (.inr (.inl 0)) := fun i =>
    const_of_rot (k := 2) (f := fun i => M T (.inr (.inl i))) (fun c i => by
      refine hM.aut (T := T) (π := Equiv.sumCongr (Equiv.refl _)
        (Equiv.sumCongr (Equiv.addRight c) (Equiv.refl _))) ?_ (.inr (.inl i))
      have := circ_rot 2 c
      ext (a | a | a) (b | b | b)
      any_goals rfl
      exact congrFun (congrFun (congrArg Tour.beats this) a) b) i 0
  have c3 : ∀ i, M T (.inr (.inr i)) = M T (.inr (.inr 0)) := fun i =>
    const_of_rot (f := fun i => M T (.inr (.inr i))) (fun c i => by
      refine hM.aut (T := T) (π := Equiv.sumCongr (Equiv.refl _)
        (Equiv.sumCongr (Equiv.refl _) (Equiv.addRight c))) ?_ (.inr (.inr i))
      have := circ_rot (15 * t + 130) c
      ext (a | a | a) (b | b | b)
      any_goals rfl
      exact congrFun (congrFun (congrArg Tour.beats this) a) b) i 0
  rw [Finset.sum_congr rfl (fun i _ => c1 i), Finset.sum_congr rfl (fun i _ => c2 i),
    Finset.sum_congr rfl (fun i _ => c3 i)] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  push_cast at hsum
  have h5 := (hM.top (over (circ 2) (circ (15 * t + 130)))).five
  rw [tA_eq_circ] at h5
  have n2 : 0 ≤ M T (.inr (.inl 0)) := hM.nonneg _ _
  have n3 : 0 ≤ M T (.inr (.inr 0)) := hM.nonneg _ _
  change D ≤ 135 * M T (.inl 0) at h5
  generalize M T (.inl 0) = a at *
  generalize M T (.inr (.inl 0)) = a' at *
  generalize M T (.inr (.inr 0)) = b at *
  -- `D = q n` with `3 ∣ q`
  by_contra hlt
  push Not at hlt
  have ht : (0 : ℤ) ≤ t := Int.natCast_nonneg t
  have hq0 : 0 < q := by
    by_contra h0
    have : q ≤ 0 := not_lt.1 h0
    nlinarith
  have hq6 : q < 6 := by
    by_contra h6
    have : 6 ≤ q := not_lt.1 h6
    nlinarith
  have hq3 : q = 3 := by
    interval_cases q <;> omega
  subst hq3
  -- the third block: `b = 3`
  have hb3 : b ≤ 3 := by
    by_contra h4
    have : 4 ≤ b := by omega
    nlinarith
  interval_cases b <;> omega

/-- For `n = 30 t + 271` every `D ∈ Fₙ` is at least `6 n`. -/
theorem lower (t D : ℕ) (h : F (30 * t + 271) D) : 6 * (30 * t + 271) ≤ D := by
  obtain ⟨hD, R, hR⟩ := (F_iff_mass _ _).1 h
  have := lower_mass t (by exact_mod_cast hD) hR
  exact_mod_cast this

end JL01
