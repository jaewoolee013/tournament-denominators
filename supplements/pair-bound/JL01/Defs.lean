import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.LiminfLimsup
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# J-L01, fixed definitions

This file contains only the original definitions (J-R03 Blind v1, "공통 정의").
Nothing here mentions a table, a value of a constant, or a proof device.
-/

namespace JL01

open Finset

/-- A tournament on the set of teams `V`: `beats i j = true` means that `i` won against `j`. -/
@[ext] structure Tour (V : Type*) where
  beats : V → V → Bool
  irrefl : ∀ i, beats i i = false
  anti : ∀ i j, i ≠ j → beats j i = !beats i j

variable {V : Type*}

/-- Renaming the teams by the permutation `π`: the team `i` is now called `π i`. -/
def Tour.relabel (π : Equiv.Perm V) (T : Tour V) : Tour V where
  beats a b := T.beats (π.symm a) (π.symm b)
  irrefl _ := T.irrefl _
  anti _ _ h := T.anti _ _ (fun e => h (π.symm.injective e))

/-- `i` never lost. -/
def Tour.Undefeated (T : Tour V) (i : V) : Prop := ∀ j, T.beats j i = false

/-- `S` and `S'` differ exactly in the result of the match between `i` and `j`. -/
def FlipOf (S S' : Tour V) (i j : V) : Prop :=
  i ≠ j ∧ S'.beats i j = !S.beats i j ∧
    ∀ a b, ¬ ((a = i ∧ b = j) ∨ (a = j ∧ b = i)) → S'.beats a b = S.beats a b

/-- An admissible rule: conditions (가)–(마) of J-R03. `r T i` is the probability of `i` in `T`.
The 2-NM₁ inequality is required for every ordered pair `(S, S')`, since `FlipOf` is symmetric. -/
structure IsRule [Fintype V] (r : Tour V → V → ℝ) : Prop where
  nonneg : ∀ T i, 0 ≤ r T i
  sum_one : ∀ T, ∑ i, r T i = 1
  undefeated : ∀ T i, T.Undefeated i → r T i = 1
  twoNM1 : ∀ S S' i j, FlipOf S S' i j →
    (r S' i + r S' j) - (r S i + r S j) ≤ max (r S i - r S' i) (r S j - r S' j)
  monotone : ∀ T T' i j, FlipOf T T' i j → T.beats i j = true → r T' i ≤ r T i ∧ r T j ≤ r T' j
  anonymous : ∀ (π : Equiv.Perm V) T i, r (T.relabel π) (π i) = r T i

/-- `F n D`: the positive integer `D` is a common denominator of one admissible rule for `n` teams
(one rule, all tournaments, all teams). -/
def F (n D : ℕ) : Prop :=
  0 < D ∧ ∃ r : Tour (Fin n) → Fin n → ℝ, IsRule r ∧ ∀ T i, ∃ m : ℤ, (D : ℝ) * r T i = m

/-- `D*(n) = min Fₙ`. (That the minimum exists for `n ≥ 1` is a theorem, `Dstar_isLeast`.) -/
noncomputable def Dstar (n : ℕ) : ℕ := sInf {D | F n D}

/-- The set of ratios `D*(n)/n`, `n ≥ 1`. -/
def ratios : Set ℝ := {x | ∃ n : ℕ, 1 ≤ n ∧ x = (Dstar n : ℝ) / n}

/-- `C = sup_{n ≥ 1} D*(n)/n`. -/
noncomputable def C : ℝ := sSup ratios

/-- `K = min {k ≥ 1 : k n ∈ Fₙ for all n ≥ 1}`. -/
noncomputable def K : ℕ := sInf {k | 1 ≤ k ∧ ∀ n, 1 ≤ n → F n (k * n)}

/-- `limsup_{n → ∞} D*(n)/n`. -/
noncomputable def L : ℝ := Filter.limsup (fun n : ℕ => (Dstar n : ℝ) / n) Filter.atTop

end JL01
