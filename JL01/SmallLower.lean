import JL01.Lower
import JL01.Upper

/-!
# J-C14, exclusions for `n = 4` and `n = 6`

A few tournaments and reversals per excluded total; the short chains of integer bounds were
found with a linear program (`gen/gen_excl.py`) and are proved here by `linarith`.
-/

namespace JL01

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The reversal condition for a match `i → j` of `S`, read in a tournament `T` that is the reversed
one with the names `p`. -/
theorem IsMass.rel {D : ℤ} {R : Tour V → V → ℤ} (hR : IsMass D R) (S T : Tour V)
    (p : Equiv.Perm V) (i j : V) (h : i ≠ j) (hij : S.beats i j = true)
    (e : ∀ a b, T.beats (p a) (p b) = (S.flip i j h).beats a b) :
    R T (p j) - R S j ≤ 2 * (R S i - R T (p i)) ∧ R S i - R T (p i) ≤ 2 * (R T (p j) - R S j) := by
  rw [hR.toSub.rename (S.flip i j h) T p e i, hR.toSub.rename (S.flip i j h) T p e j]
  exact hR.flip _ _ _ _ (flip_flipOf S i j h) hij

/-- The same if the reversal makes `j` undefeated. -/
theorem IsMass.relU {D : ℤ} {R : Tour V → V → ℤ} (hR : IsMass D R) (S : Tour V)
    (i j : V) (h : i ≠ j) (hij : S.beats i j = true) (e : (S.flip i j h).Undefeated j) :
    D ≤ 2 * R S i + R S j := by
  have h1 := (hR.flip _ _ _ _ (flip_flipOf S i j h) hij).1
  rw [hR.undefeated _ _ e] at h1
  have h2 := hR.nonneg (S.flip i j h) i
  linarith

def u0 : Tour (Fin 4) := ofWins ![[1, 2], [2, 3], [], [0, 2]] (by decide) (by decide)
def u1 : Tour (Fin 4) := ofWins ![[1, 2], [2, 3], [3], [0]] (by decide) (by decide)

/-- No admissible integer masses with total `3` for `4` teams. -/
theorem excl4_3 {R : Tour (Fin 4) → Fin 4 → ℤ} (hR : IsMass 3 R) : False := by
  have s0 := hR.sum_eq u0
  simp only [Fin.sum_univ_four] at s0
  have s1 := hR.sum_eq u1
  simp only [Fin.sum_univ_four] at s1
  have e0_1 : R u0 1 = R u0 0 := hR.toSub.rename u0 u0 ⟨![1, 3, 2, 0], ![3, 0, 2, 1], by decide, by decide⟩ (by decide) 0
  have e0_3 : R u0 3 = R u0 0 := hR.toSub.rename u0 u0 ⟨![3, 0, 2, 1], ![1, 3, 2, 0], by decide, by decide⟩ (by decide) 0
  have r0 := hR.relU u0 0 1 (by decide) (by decide) (by decide)
  have r1 : _ := hR.rel u0 u1 ⟨![3, 0, 2, 1], ![1, 3, 2, 0], by decide, by decide⟩ 0 2 (by decide) (by decide) (by decide)
  change R u1 2 - R u0 2 ≤ 2 * (R u0 0 - R u1 3) ∧ R u0 0 - R u1 3 ≤ 2 * (R u1 2 - R u0 2) at r1
  have r7 : _ := hR.rel u1 u1 ⟨![3, 0, 1, 2], ![1, 2, 3, 0], by decide, by decide⟩ 0 2 (by decide) (by decide) (by decide)
  change R u1 1 - R u1 2 ≤ 2 * (R u1 0 - R u1 3) ∧ R u1 0 - R u1 3 ≤ 2 * (R u1 1 - R u1 2) at r7
  have r11 := hR.relU u1 3 0 (by decide) (by decide) (by decide)
  have h0 : 2 ≤ R u1 0 := by linarith only [s0, s1, r0, r1.1, r7.1, r11, e0_1, e0_3]
  linarith only [s0, s1, r1.2, r7.2, (hR.nonneg u0 2), (hR.nonneg u1 2), h0, e0_1, e0_3]

def a0 : Tour (Fin 6) := ofWins ![[1, 2, 3, 4], [2, 3, 4, 5], [3, 4], [4], [], [0, 2, 3, 4]] (by decide) (by decide)
def a1 : Tour (Fin 6) := ofWins ![[1, 2, 3, 4, 5], [2, 3, 4], [3, 4, 5], [4], [], [1, 3, 4]] (by decide) (by decide)
def a2 : Tour (Fin 6) := ofWins ![[1, 2, 3, 4], [2, 3, 4, 5], [3, 4, 5], [4], [], [0, 3, 4]] (by decide) (by decide)

/-- No admissible integer masses with total `3` for `6` teams. -/
theorem excl6_3 {R : Tour (Fin 6) → Fin 6 → ℤ} (hR : IsMass 3 R) : False := by
  have s0 := hR.sum_eq a0
  simp only [Fin.sum_univ_six] at s0
  have s2 := hR.sum_eq a2
  simp only [Fin.sum_univ_six] at s2
  have e0_1 : R a0 1 = R a0 0 := hR.toSub.rename a0 a0 ⟨![1, 5, 2, 3, 4, 0], ![5, 0, 2, 3, 4, 1], by decide, by decide⟩ (by decide) 0
  have e0_5 : R a0 5 = R a0 0 := hR.toSub.rename a0 a0 ⟨![5, 0, 2, 3, 4, 1], ![1, 5, 2, 3, 4, 0], by decide, by decide⟩ (by decide) 0
  have r0 := hR.relU a0 0 1 (by decide) (by decide) (by decide)
  have r1 : _ := hR.rel a0 a2 ⟨![5, 0, 2, 3, 4, 1], ![1, 5, 2, 3, 4, 0], by decide, by decide⟩ 0 2 (by decide) (by decide) (by decide)
  change R a2 2 - R a0 2 ≤ 2 * (R a0 0 - R a2 5) ∧ R a0 0 - R a2 5 ≤ 2 * (R a2 2 - R a0 2) at r1
  have r4 : _ := hR.rel a0 a0 ⟨![0, 1, 3, 2, 4, 5], ![0, 1, 3, 2, 4, 5], by decide, by decide⟩ 2 3 (by decide) (by decide) (by decide)
  change R a0 2 - R a0 3 ≤ 2 * (R a0 2 - R a0 3) ∧ R a0 2 - R a0 3 ≤ 2 * (R a0 2 - R a0 3) at r4
  have r5 : _ := hR.rel a0 a0 ⟨![0, 1, 2, 4, 3, 5], ![0, 1, 2, 4, 3, 5], by decide, by decide⟩ 3 4 (by decide) (by decide) (by decide)
  change R a0 3 - R a0 4 ≤ 2 * (R a0 3 - R a0 4) ∧ R a0 3 - R a0 4 ≤ 2 * (R a0 3 - R a0 4) at r5
  have r11 := hR.relU a2 0 1 (by decide) (by decide) (by decide)
  have r12 : _ := hR.rel a2 a2 ⟨![5, 0, 1, 3, 4, 2], ![1, 2, 5, 3, 4, 0], by decide, by decide⟩ 0 2 (by decide) (by decide) (by decide)
  change R a2 1 - R a2 2 ≤ 2 * (R a2 0 - R a2 5) ∧ R a2 0 - R a2 5 ≤ 2 * (R a2 1 - R a2 2) at r12
  have r17 := hR.relU a2 5 0 (by decide) (by decide) (by decide)
  have h0 : 2 ≤ R a2 0 := by linarith only [s0, r0, r1.1, r11, r12.1, r17, (hR.nonneg a0 3), (hR.nonneg a0 4), e0_1, e0_5]
  linarith only [s0, s2, r1.2, r4.1, r5.1, r12.2, (hR.nonneg a0 2), (hR.nonneg a2 2), (hR.nonneg a2 3), (hR.nonneg a2 4), h0, e0_1, e0_5]

def b0 : Tour (Fin 6) := ofWins ![[1, 2, 3, 4], [2, 3, 4, 5], [3, 4], [4], [], [0, 2, 3, 4]] (by decide) (by decide)
def b1 : Tour (Fin 6) := ofWins ![[1, 2, 3, 4], [2, 3, 4, 5], [3, 4, 5], [4], [], [0, 3, 4]] (by decide) (by decide)
def b2 : Tour (Fin 6) := ofWins ![[1, 2, 3, 5], [2, 3, 4], [3, 4, 5], [], [0, 3, 5], [1, 3]] (by decide) (by decide)
def b3 : Tour (Fin 6) := ofWins ![[1, 2, 3, 4], [2, 3, 4], [3, 4, 5], [4, 5], [], [0, 1, 4]] (by decide) (by decide)
def b4 : Tour (Fin 6) := ofWins ![[1, 2, 3, 4, 5], [2, 3, 4], [3, 4, 5], [4, 5], [], [1, 4]] (by decide) (by decide)
def b5 : Tour (Fin 6) := ofWins ![[1, 2, 3, 4], [2, 3, 4, 5], [3, 4], [4, 5], [], [0, 2, 4]] (by decide) (by decide)

/-- No admissible integer masses with total `6` for `6` teams. -/
theorem excl6_6 {R : Tour (Fin 6) → Fin 6 → ℤ} (hR : IsMass 6 R) : False := by
  have s0 := hR.sum_eq b0
  simp only [Fin.sum_univ_six] at s0
  have s1 := hR.sum_eq b1
  simp only [Fin.sum_univ_six] at s1
  have s2 := hR.sum_eq b2
  simp only [Fin.sum_univ_six] at s2
  have s5 := hR.sum_eq b5
  simp only [Fin.sum_univ_six] at s5
  have e0_1 : R b0 1 = R b0 0 := hR.toSub.rename b0 b0 ⟨![1, 5, 2, 3, 4, 0], ![5, 0, 2, 3, 4, 1], by decide, by decide⟩ (by decide) 0
  have e0_5 : R b0 5 = R b0 0 := hR.toSub.rename b0 b0 ⟨![5, 0, 2, 3, 4, 1], ![1, 5, 2, 3, 4, 0], by decide, by decide⟩ (by decide) 0
  have r0 := hR.relU b0 0 1 (by decide) (by decide) (by decide)
  have r1 : _ := hR.rel b0 b1 ⟨![5, 0, 2, 3, 4, 1], ![1, 5, 2, 3, 4, 0], by decide, by decide⟩ 0 2 (by decide) (by decide) (by decide)
  change R b1 2 - R b0 2 ≤ 2 * (R b0 0 - R b1 5) ∧ R b0 0 - R b1 5 ≤ 2 * (R b1 2 - R b0 2) at r1
  have r2 : _ := hR.rel b0 b5 ⟨![5, 0, 2, 3, 4, 1], ![1, 5, 2, 3, 4, 0], by decide, by decide⟩ 0 3 (by decide) (by decide) (by decide)
  change R b5 3 - R b0 3 ≤ 2 * (R b0 0 - R b5 5) ∧ R b0 0 - R b5 5 ≤ 2 * (R b5 3 - R b0 3) at r2
  have r11 := hR.relU b1 0 1 (by decide) (by decide) (by decide)
  have r12 : _ := hR.rel b1 b1 ⟨![5, 0, 1, 3, 4, 2], ![1, 2, 5, 3, 4, 0], by decide, by decide⟩ 0 2 (by decide) (by decide) (by decide)
  change R b1 1 - R b1 2 ≤ 2 * (R b1 0 - R b1 5) ∧ R b1 0 - R b1 5 ≤ 2 * (R b1 1 - R b1 2) at r12
  have r15 : _ := hR.rel b1 b2 ⟨![0, 1, 2, 5, 3, 4], ![0, 1, 2, 4, 5, 3], by decide, by decide⟩ 1 3 (by decide) (by decide) (by decide)
  change R b2 5 - R b1 3 ≤ 2 * (R b1 1 - R b2 1) ∧ R b1 1 - R b2 1 ≤ 2 * (R b2 5 - R b1 3) at r15
  have r18 : _ := hR.rel b1 b0 ⟨![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 4, 5], by decide, by decide⟩ 2 5 (by decide) (by decide) (by decide)
  change R b0 5 - R b1 5 ≤ 2 * (R b1 2 - R b0 2) ∧ R b1 2 - R b0 2 ≤ 2 * (R b0 5 - R b1 5) at r18
  have r20 := hR.relU b1 5 0 (by decide) (by decide) (by decide)
  have r22 : _ := hR.rel b2 b5 ⟨![0, 3, 1, 4, 5, 2], ![0, 2, 5, 1, 3, 4], by decide, by decide⟩ 1 2 (by decide) (by decide) (by decide)
  change R b5 1 - R b2 2 ≤ 2 * (R b2 1 - R b5 3) ∧ R b2 1 - R b5 3 ≤ 2 * (R b5 1 - R b2 2) at r22
  have r23 : _ := hR.rel b2 b5 ⟨![1, 3, 5, 4, 0, 2], ![4, 0, 5, 1, 3, 2], by decide, by decide⟩ 1 4 (by decide) (by decide) (by decide)
  change R b5 0 - R b2 4 ≤ 2 * (R b2 1 - R b5 3) ∧ R b2 1 - R b5 3 ≤ 2 * (R b5 0 - R b2 4) at r23
  have r24 : _ := hR.rel b2 b5 ⟨![1, 5, 2, 4, 0, 3], ![4, 0, 2, 5, 3, 1], by decide, by decide⟩ 2 4 (by decide) (by decide) (by decide)
  change R b5 0 - R b2 4 ≤ 2 * (R b2 2 - R b5 2) ∧ R b2 2 - R b5 2 ≤ 2 * (R b5 0 - R b2 4) at r24
  have r25 : _ := hR.rel b2 b3 ⟨![0, 2, 3, 4, 5, 1], ![0, 5, 1, 2, 3, 4], by decide, by decide⟩ 2 5 (by decide) (by decide) (by decide)
  change R b3 1 - R b2 5 ≤ 2 * (R b2 2 - R b3 3) ∧ R b2 2 - R b3 3 ≤ 2 * (R b3 1 - R b2 5) at r25
  have r26 := hR.relU b2 4 0 (by decide) (by decide) (by decide)
  have r30 : _ := hR.rel b3 b5 ⟨![0, 2, 1, 3, 4, 5], ![0, 2, 1, 3, 4, 5], by decide, by decide⟩ 1 2 (by decide) (by decide) (by decide)
  change R b5 1 - R b3 2 ≤ 2 * (R b3 1 - R b5 2) ∧ R b3 1 - R b5 2 ≤ 2 * (R b5 1 - R b3 2) at r30
  have r32 : _ := hR.rel b3 b3 ⟨![0, 1, 3, 2, 4, 5], ![0, 1, 3, 2, 4, 5], by decide, by decide⟩ 2 3 (by decide) (by decide) (by decide)
  change R b3 2 - R b3 3 ≤ 2 * (R b3 2 - R b3 3) ∧ R b3 2 - R b3 3 ≤ 2 * (R b3 2 - R b3 3) at r32
  have r38 := hR.relU b5 0 1 (by decide) (by decide) (by decide)
  have r43 : _ := hR.rel b5 b1 ⟨![0, 1, 3, 2, 4, 5], ![0, 1, 3, 2, 4, 5], by decide, by decide⟩ 2 3 (by decide) (by decide) (by decide)
  change R b1 2 - R b5 3 ≤ 2 * (R b5 2 - R b1 3) ∧ R b5 2 - R b1 3 ≤ 2 * (R b1 2 - R b5 3) at r43
  have r45 := hR.relU b5 5 0 (by decide) (by decide) (by decide)
  have h0 : 3 ≤ R b1 0 := by linarith only [s0, r0, r1.1, r11, r12.1, r20, (hR.nonneg b0 3), (hR.nonneg b0 4), e0_1, e0_5]
  have h1 : R b1 2 ≤ 0 := by linarith only [s1, r12.2, r20, (hR.nonneg b1 3), (hR.nonneg b1 4), h0]
  have h3 : 1 ≤ R b1 1 := by linarith only [s0, r0, r12.2, r18.2, (hR.nonneg b0 3), (hR.nonneg b0 4), (hR.nonneg b1 2), h0, e0_1, e0_5]
  have h4 : 2 ≤ R b2 4 := by linarith only [s2, r15.2, r22.1, r23.1, r24.1, r26, r38, (hR.nonneg b1 3), (hR.nonneg b2 3), (hR.nonneg b5 2), (hR.nonneg b5 3), h3]
  have h6 : 1 ≤ R b2 2 := by linarith only [r15.2, r22.1, r23.2, r24.1, r25.2, r30.2, r32.1, r43.2, (hR.nonneg b1 3), (hR.nonneg b3 3), (hR.nonneg b5 2), h1, h3]
  have h7 : R b2 0 ≤ 2 := by linarith only [s2, r15.2, r23.1, r24.2, r43.2, (hR.nonneg b1 3), (hR.nonneg b2 3), (hR.nonneg b5 3), h1, h3, h4, h6]
  have h8 : 1 ≤ R b2 1 := by linarith only [s1, r0, r18.1, r23.1, r24.2, r43.2, (hR.nonneg b0 2), (hR.nonneg b1 4), (hR.nonneg b5 3), h0, h1, h3, h6, e0_1, e0_5]
  have h9 : 2 ≤ R b5 1 := by linarith only [s1, r0, r18.1, r22.2, r43.2, (hR.nonneg b0 2), (hR.nonneg b1 4), (hR.nonneg b5 2), h0, h1, h3, h6, h8, e0_1, e0_5]
  linarith only [s5, r0, r2.2, r24.2, r26, r45, (hR.nonneg b0 3), (hR.nonneg b5 2), (hR.nonneg b5 4), h6, h7, h9, e0_1]

def c0 : Tour (Fin 6) := ofWins ![[1, 2, 3], [2, 3, 4], [3, 4, 5], [], [0, 3, 5], [0, 1, 3]] (by decide) (by decide)
def c1 : Tour (Fin 6) := ofWins ![[1, 2, 3, 4, 5], [2, 3, 5], [3, 4], [4, 5], [1, 5], [2]] (by decide) (by decide)
def c2 : Tour (Fin 6) := ofWins ![[1, 2, 3], [2, 3, 5], [3, 4], [4, 5], [0, 1, 5], [0, 2]] (by decide) (by decide)
def c3 : Tour (Fin 6) := ofWins ![[1, 2, 3], [2, 3, 4], [3, 4, 5], [4], [0, 5], [0, 1, 3]] (by decide) (by decide)
def c4 : Tour (Fin 6) := ofWins ![[1, 2, 3, 5], [2, 3, 4], [3, 4], [4, 5], [0, 5], [1, 2]] (by decide) (by decide)
def c5 : Tour (Fin 6) := ofWins ![[1, 2, 3], [2, 3, 4, 5], [3, 4], [4, 5], [0, 5], [0, 2]] (by decide) (by decide)
def c6 : Tour (Fin 6) := ofWins ![[1, 2, 3], [2, 3, 4], [3, 4, 5], [4, 5], [0, 5], [0, 1]] (by decide) (by decide)
def c7 : Tour (Fin 6) := ofWins ![[1, 2, 3, 4], [2, 3, 5], [3, 4], [4, 5], [1, 5], [0, 2]] (by decide) (by decide)

/-- No admissible integer masses with total `9` for `6` teams. -/
theorem excl6_9 {R : Tour (Fin 6) → Fin 6 → ℤ} (hR : IsMass 9 R) : False := by
  have s0 := hR.sum_eq c0
  simp only [Fin.sum_univ_six] at s0
  have s4 := hR.sum_eq c4
  simp only [Fin.sum_univ_six] at s4
  have s5 := hR.sum_eq c5
  simp only [Fin.sum_univ_six] at s5
  have s6 := hR.sum_eq c6
  simp only [Fin.sum_univ_six] at s6
  have e0_1 : R c0 1 = R c0 0 := hR.toSub.rename c0 c0 ⟨![1, 2, 4, 3, 5, 0], ![5, 0, 1, 3, 2, 4], by decide, by decide⟩ (by decide) 0
  have e0_2 : R c0 2 = R c0 0 := hR.toSub.rename c0 c0 ⟨![2, 4, 5, 3, 0, 1], ![4, 5, 0, 3, 1, 2], by decide, by decide⟩ (by decide) 0
  have e0_4 : R c0 4 = R c0 0 := hR.toSub.rename c0 c0 ⟨![4, 5, 0, 3, 1, 2], ![2, 4, 5, 3, 0, 1], by decide, by decide⟩ (by decide) 0
  have e0_5 : R c0 5 = R c0 0 := hR.toSub.rename c0 c0 ⟨![5, 0, 1, 3, 2, 4], ![1, 2, 4, 3, 5, 0], by decide, by decide⟩ (by decide) 0
  have r0 : _ := hR.rel c0 c3 ⟨![4, 5, 0, 3, 1, 2], ![2, 4, 5, 3, 0, 1], by decide, by decide⟩ 0 3 (by decide) (by decide) (by decide)
  change R c3 3 - R c0 3 ≤ 2 * (R c0 0 - R c3 4) ∧ R c0 0 - R c3 4 ≤ 2 * (R c3 3 - R c0 3) at r0
  have r6 : _ := hR.rel c2 c5 ⟨![3, 1, 4, 5, 0, 2], ![4, 1, 5, 0, 2, 3], by decide, by decide⟩ 0 1 (by decide) (by decide) (by decide)
  change R c5 1 - R c2 1 ≤ 2 * (R c2 0 - R c5 3) ∧ R c2 0 - R c5 3 ≤ 2 * (R c5 1 - R c2 1) at r6
  have r7 : _ := hR.rel c2 c6 ⟨![2, 3, 4, 5, 0, 1], ![4, 5, 0, 1, 2, 3], by decide, by decide⟩ 1 5 (by decide) (by decide) (by decide)
  change R c6 1 - R c2 5 ≤ 2 * (R c2 1 - R c6 3) ∧ R c2 1 - R c6 3 ≤ 2 * (R c6 1 - R c2 5) at r7
  have r8 : _ := hR.rel c2 c7 ⟨![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 4, 5], by decide, by decide⟩ 4 0 (by decide) (by decide) (by decide)
  change R c7 0 - R c2 0 ≤ 2 * (R c2 4 - R c7 4) ∧ R c2 4 - R c7 4 ≤ 2 * (R c7 0 - R c2 0) at r8
  have r9 : _ := hR.rel c2 c5 ⟨![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 4, 5], by decide, by decide⟩ 4 1 (by decide) (by decide) (by decide)
  change R c5 1 - R c2 1 ≤ 2 * (R c2 4 - R c5 4) ∧ R c2 4 - R c5 4 ≤ 2 * (R c5 1 - R c2 1) at r9
  have r10 : _ := hR.rel c3 c6 ⟨![1, 2, 4, 3, 5, 0], ![5, 0, 1, 3, 2, 4], by decide, by decide⟩ 2 3 (by decide) (by decide) (by decide)
  change R c6 3 - R c3 3 ≤ 2 * (R c3 2 - R c6 4) ∧ R c3 2 - R c6 4 ≤ 2 * (R c6 3 - R c3 3) at r10
  have r12 : _ := hR.rel c3 c6 ⟨![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 4, 5], by decide, by decide⟩ 5 3 (by decide) (by decide) (by decide)
  change R c6 3 - R c3 3 ≤ 2 * (R c3 5 - R c6 5) ∧ R c3 5 - R c6 5 ≤ 2 * (R c6 3 - R c3 3) at r12
  have r13 : _ := hR.rel c4 c7 ⟨![1, 0, 2, 3, 4, 5], ![1, 0, 2, 3, 4, 5], by decide, by decide⟩ 0 1 (by decide) (by decide) (by decide)
  change R c7 0 - R c4 1 ≤ 2 * (R c4 0 - R c7 1) ∧ R c4 0 - R c7 1 ≤ 2 * (R c7 0 - R c4 1) at r13
  have r14 : _ := hR.rel c4 c6 ⟨![1, 2, 3, 4, 5, 0], ![5, 0, 1, 2, 3, 4], by decide, by decide⟩ 0 5 (by decide) (by decide) (by decide)
  change R c6 0 - R c4 5 ≤ 2 * (R c4 0 - R c6 1) ∧ R c4 0 - R c6 1 ≤ 2 * (R c6 0 - R c4 5) at r14
  have r15 : _ := hR.rel c4 c4 ⟨![0, 2, 1, 3, 4, 5], ![0, 2, 1, 3, 4, 5], by decide, by decide⟩ 1 2 (by decide) (by decide) (by decide)
  change R c4 1 - R c4 2 ≤ 2 * (R c4 1 - R c4 2) ∧ R c4 1 - R c4 2 ≤ 2 * (R c4 1 - R c4 2) at r15
  have r16 : _ := hR.rel c4 c7 ⟨![0, 3, 4, 1, 5, 2], ![0, 3, 5, 1, 2, 4], by decide, by decide⟩ 1 3 (by decide) (by decide) (by decide)
  change R c7 1 - R c4 3 ≤ 2 * (R c4 1 - R c7 3) ∧ R c4 1 - R c7 3 ≤ 2 * (R c7 1 - R c4 3) at r16
  have r17 : _ := hR.rel c4 c5 ⟨![1, 3, 4, 5, 0, 2], ![4, 0, 5, 1, 2, 3], by decide, by decide⟩ 1 4 (by decide) (by decide) (by decide)
  change R c5 0 - R c4 4 ≤ 2 * (R c4 1 - R c5 3) ∧ R c4 1 - R c5 3 ≤ 2 * (R c5 0 - R c4 4) at r17
  have r18 := hR.relU c4 4 0 (by decide) (by decide) (by decide)
  have r22 : _ := hR.rel c5 c6 ⟨![0, 2, 1, 3, 4, 5], ![0, 2, 1, 3, 4, 5], by decide, by decide⟩ 1 2 (by decide) (by decide) (by decide)
  change R c6 1 - R c5 2 ≤ 2 * (R c5 1 - R c6 2) ∧ R c5 1 - R c6 2 ≤ 2 * (R c6 1 - R c5 2) at r22
  have r25 : _ := hR.rel c5 c6 ⟨![1, 2, 3, 4, 5, 0], ![5, 0, 1, 2, 3, 4], by decide, by decide⟩ 1 5 (by decide) (by decide) (by decide)
  change R c6 0 - R c5 5 ≤ 2 * (R c5 1 - R c6 2) ∧ R c5 1 - R c6 2 ≤ 2 * (R c6 0 - R c5 5) at r25
  have r28 : _ := hR.rel c6 c6 ⟨![5, 0, 1, 2, 3, 4], ![1, 2, 3, 4, 5, 0], by decide, by decide⟩ 0 3 (by decide) (by decide) (by decide)
  change R c6 2 - R c6 3 ≤ 2 * (R c6 0 - R c6 5) ∧ R c6 0 - R c6 5 ≤ 2 * (R c6 2 - R c6 3) at r28
  have h0 : R c0 0 ≤ 1 := by linarith only [s0, (hR.nonneg c0 3), e0_1, e0_2, e0_4, e0_5]
  have h1 : 2 ≤ R c4 1 := by linarith only [s0, s4, s5, s6, r0.1, r0.2, r10.1, r10.2, r13.1, r13.2, r14.2, r15.1, r16.1, r16.2, r17.2, r25.1, r28.2, (hR.nonneg c3 2), (hR.nonneg c4 5), (hR.nonneg c5 2), (hR.nonneg c5 3), (hR.nonneg c5 4), (hR.nonneg c5 5), (hR.nonneg c6 5), h0, e0_1, e0_2, e0_4, e0_5]
  linarith only [s0, s5, s6, r0.1, r0.2, r6.2, r7.1, r7.2, r8.1, r9.2, r10.2, r12.1, r12.2, r13.1, r13.2, r14.2, r17.2, r18, r22.1, r25.1, r28.2, (hR.nonneg c3 2), (hR.nonneg c4 5), (hR.nonneg c5 2), (hR.nonneg c5 3), (hR.nonneg c5 4), (hR.nonneg c5 5), (hR.nonneg c7 4), h0, h1, e0_1, e0_2, e0_4, e0_5]


end JL01
