import JL01.Defs

/-!
# The targets, written down from the definitions only

This file imports only `JL01.Defs`.  The final theorems in `JL01.Main` are proofs of exactly
these propositions.
-/

namespace JL01

/-- (A) `6 n ∈ Fₙ` for all `n ≥ 1`; the least positive denominator exists and is `Dstar n`. -/
def TargetA : Prop :=
  (∀ n : ℕ, 1 ≤ n → F n (6 * n)) ∧
  (∀ n : ℕ, 1 ≤ n → F n (Dstar n) ∧ 0 < Dstar n ∧ ∀ D : ℕ, F n D → Dstar n ≤ D)

/-- (B) `D*(271) = 1626`, as a statement about all admissible rules, and the same for
every `n = 30 t + 271`. -/
def TargetB : Prop :=
  (∀ D : ℕ, F 271 D → 1626 ≤ D) ∧ Dstar 271 = 1626 ∧
  (∀ t D : ℕ, F (30 * t + 271) D → 6 * (30 * t + 271) ≤ D) ∧
  (∀ t : ℕ, Dstar (30 * t + 271) = 6 * (30 * t + 271))

/-- (C) `C = 6`, attained; `K = 6`, a minimum. -/
def TargetC : Prop :=
  (C = 6 ∧ IsGreatest ratios 6) ∧
  (K = 6 ∧ IsLeast {k : ℕ | 1 ≤ k ∧ ∀ n, 1 ≤ n → F n (k * n)} 6)

/-- (D) `limsup D*(n)/n = 6`; the sequence is bounded, so the real `limsup` is the usual one,
and the usual ε-description holds. -/
def TargetD : Prop :=
  L = 6 ∧
  (∀ n : ℕ, 0 ≤ (Dstar n : ℝ) / n ∧ (Dstar n : ℝ) / n ≤ 6) ∧
  (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, (Dstar n : ℝ) / n < 6 + ε) ∧
  (∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ N, 6 - ε < (Dstar n : ℝ) / n)

end JL01
