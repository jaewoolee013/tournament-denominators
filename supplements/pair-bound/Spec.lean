import JR05.DefsPlus
import Mathlib.Tactic.Linarith

/- A separate transcription of the question. No proposed rule or bound is imported. -/
namespace V01
open JL01 JR05

variable {n D : ℕ}

abbrev Tmt (n : ℕ) := Tour (Fin n)

def Changed (S T : Tmt n) (i j : Fin n) : Prop :=
  i ≠ j ∧ S.beats i j ≠ T.beats i j ∧
  ∀ a b, S.beats a b ≠ T.beats a b →
    (a = i ∧ b = j) ∨ (a = j ∧ b = i)

theorem flip {S T : Tmt n} {i j} : Changed S T i j ↔ FlipOf S T i j := by
  constructor
  · rintro ⟨h, h', h''⟩
    refine ⟨h, ?_, fun a b k => (Classical.byContradiction (fun f => k (h'' a b f))).symm⟩
    cases hs : S.beats i j <;> cases ht : T.beats i j <;> simp_all
  · rintro ⟨h, h', h''⟩
    refine ⟨h, ?_, fun a b f => Classical.byContradiction (fun k => f (h'' a b k).symm)⟩
    rw [h']; cases S.beats i j <;> decide

theorem beatsAll {S : Tmt n} {i} :
    S.Undefeated i ↔ ∀ j, i ≠ j → S.beats i j = true := by
  constructor
  · intro h j hj
    have e := h j
    rw [S.anti i j hj] at e
    cases e' : S.beats i j <;> simp_all
  · intro h j
    by_cases e : i = j
    · subst j; exact S.irrefl i
    · rw [S.anti i j e, h j e]; rfl

def Feasible (n D : ℕ) : Prop :=
  0 < D ∧ ∃ r : Tmt n → Fin n → ℝ,
    (∀ S i, 0 ≤ r S i) ∧ (∀ S, ∑ i, r S i = 1) ∧
    (∀ S i, (∀ j, i ≠ j → S.beats i j = true) → r S i = 1) ∧
    (∀ (p : Equiv.Perm (Fin n)) S i, r (S.relabel p) (p i) = r S i) ∧
    (∀ S i, ∃ m : ℕ, r S i = (m : ℝ) / (D : ℝ)) ∧
    ∀ S T i j, Changed S T i j →
      (S.beats i j = true → r T i ≤ r S i ∧ r S j ≤ r T j) ∧
      (r T i + r T j - (r S i + r S j) ≤ max (r S i - r T i) (r S j - r T j)) ∧
      r T i + r T j ≤ (3 / 2 : ℝ) * (r S i + r S j)

theorem spec : Feasible n D ↔ FPlus n D := by
  constructor
  · rintro ⟨d, r, nn, s, w, a, grid, f⟩
    refine ⟨d, r, ⟨nn, s, fun S i h => w S i (beatsAll.mp h),
      fun S T i j h => (f S T i j (flip.mpr h)).2.1,
      fun S T i j h => (f S T i j (flip.mpr h)).1, a⟩, ?_, ?_⟩
    · intro S T i j h
      have rev : FlipOf T S i j := ⟨h.1, by rw [h.2.1, Bool.not_not],
        fun x y e => (h.2.2 x y e).symm⟩
      constructor
      · linarith only [(f S T i j (flip.mpr h)).2.2]
      · linarith only [(f T S i j (flip.mpr rev)).2.2]
    · intro S i
      obtain ⟨m, e⟩ := grid S i
      have dp : (0:ℝ) < D := by exact_mod_cast d
      refine ⟨(m : ℤ), ?_⟩
      rw [mul_comm, (eq_div_iff dp.ne').mp e]
      simp
  · rintro ⟨d, r, h, ratio, grid⟩
    refine ⟨d, r, h.nonneg, h.sum_one, fun S i x => h.undefeated S i (beatsAll.mpr x),
      h.anonymous, ?_, ?_⟩
    · intro S i
      obtain ⟨m, e⟩ := grid S i
      have dp : (0:ℝ) < D := by exact_mod_cast d
      have mp : (0:ℝ) ≤ m := e ▸ mul_nonneg dp.le (h.nonneg S i)
      have mp' : (0:ℤ) ≤ m := by exact_mod_cast mp
      refine ⟨m.toNat, (eq_div_iff dp.ne').mpr ?_⟩
      rw [mul_comm, e]
      exact_mod_cast (Int.toNat_of_nonneg mp').symm
    · intro S T i j x
      have k := flip.mp x
      refine ⟨h.monotone S T i j k, h.twoNM1 S T i j k, ?_⟩
      linarith only [(ratio S T i j k).1]

theorem zero {r : Tmt n → Fin n → ℝ} (h : IsRule r) (hr : PairRatio r)
    {S T i j} (hc : Changed S T i j) :
    r S i + r S j = 0 ↔ r T i + r T j = 0 := by
  have k := hr S T i j (flip.mp hc)
  constructor
  · intro e; linarith only [k.1, e, h.nonneg T i, h.nonneg T j]
  · intro e; linarith only [k.2, e, h.nonneg S i, h.nonneg S j]

#print axioms spec
#print axioms zero
end V01
