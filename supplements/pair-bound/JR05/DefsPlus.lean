import JL01.Defs

/-!
# J-R05, problem B: fixed definitions

`JL01.IsRule` is unchanged. The additional condition compares the sum `s = rᵢ + rⱼ` of the two teams
of one match before and after the reversal of this match: `2 s' ≤ 3 s` and `2 s ≤ 3 s'`.
(The masses of the text are `D · r`, so the factor `D > 0` cancels. `s = 0` is included.)
-/

namespace JR05

open JL01

variable {V : Type*}

/-- The sum of the probabilities of the two teams changes by a factor of at most `3 / 2`. -/
def PairRatio (r : Tour V → V → ℝ) : Prop :=
  ∀ S S' i j, FlipOf S S' i j →
    2 * (r S' i + r S' j) ≤ 3 * (r S i + r S j) ∧ 2 * (r S i + r S j) ≤ 3 * (r S' i + r S' j)

/-- `FPlus n D`: `D` is a common denominator of one admissible rule for `n` teams which also
satisfies `PairRatio`. -/
def FPlus (n D : ℕ) : Prop :=
  0 < D ∧ ∃ r : Tour (Fin n) → Fin n → ℝ, IsRule r ∧ PairRatio r ∧
    ∀ T i, ∃ m : ℤ, (D : ℝ) * r T i = m

/-- `min Fₙ⁺` -/
noncomputable def DstarPlus (n : ℕ) : ℕ := sInf {D | FPlus n D}

/-- `K₊ = min {k ≥ 1 : k n ∈ Fₙ⁺ for all n ≥ 1}` -/
noncomputable def KPlus : ℕ := sInf {k | 1 ≤ k ∧ ∀ n, 1 ≤ n → FPlus n (k * n)}

/-- `C₊ = sup_{n ≥ 1} min(Fₙ⁺) / n` -/
noncomputable def CPlus : ℝ := sSup {x | ∃ n : ℕ, 1 ≤ n ∧ x = (DstarPlus n : ℝ) / n}

/-- `limsup_{n → ∞} min(Fₙ⁺) / n` -/
noncomputable def LPlus : ℝ := Filter.limsup (fun n : ℕ => (DstarPlus n : ℝ) / n) Filter.atTop

end JR05
