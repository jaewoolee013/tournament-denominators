import JL01.Targets
import JL01.Lower
import JL01.Upper

/-!
# J-C13 (3): `C = K = limsup = 6`
-/

namespace JL01

open Filter

/-- With no team there is no admissible rule, so `n = 0` plays no role. -/
theorem not_F_zero (D : ℕ) : ¬ F 0 D := by
  rintro ⟨_, r, hr, _⟩
  have := hr.sum_one ⟨fun _ _ => false, fun _ => rfl, fun i => i.elim0⟩
  simp at this

/-- (A), first part. -/
theorem six_mul_mem (n : ℕ) (hn : 1 ≤ n) : F n (6 * n) := upper n hn

/-- (A), second part: the minimum exists. -/
theorem Dstar_isLeast (n : ℕ) (hn : 1 ≤ n) : IsLeast {D | F n D} (Dstar n) :=
  ⟨Nat.sInf_mem ⟨6 * n, six_mul_mem n hn⟩, fun _ hD => Nat.sInf_le hD⟩

theorem Dstar_le (n : ℕ) (hn : 1 ≤ n) : Dstar n ≤ 6 * n := (Dstar_isLeast n hn).2 (six_mul_mem n hn)

/-- (B) for the whole progression. -/
theorem Dstar_eq (t : ℕ) : Dstar (30 * t + 271) = 6 * (30 * t + 271) :=
  le_antisymm (Dstar_le _ (by omega)) (lower t _ (Dstar_isLeast _ (by omega)).1)

/-- (B) -/
theorem Dstar_271 : Dstar 271 = 1626 := Dstar_eq 0

theorem ratio_nonneg (n : ℕ) : 0 ≤ (Dstar n : ℝ) / n := by positivity

theorem ratio_le (n : ℕ) : (Dstar n : ℝ) / n ≤ 6 := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; norm_num
  · rw [div_le_iff₀ (by exact_mod_cast h)]
    exact_mod_cast Dstar_le n h

theorem ratio_eq (t : ℕ) : (Dstar (30 * t + 271) : ℝ) / ((30 * t + 271 : ℕ) : ℝ) = 6 := by
  rw [Dstar_eq]
  have : ((30 * t + 271 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [Nat.cast_mul]
  field_simp
  norm_num

/-- (C), the supremum is a maximum. -/
theorem ratios_isGreatest : IsGreatest ratios 6 := by
  refine ⟨⟨271, by norm_num, (ratio_eq 0).symm⟩, ?_⟩
  rintro x ⟨n, _, rfl⟩
  exact ratio_le n

/-- (C), `C = 6`. -/
theorem C_eq : C = 6 := ratios_isGreatest.csSup_eq

/-- (C), the least integer factor. -/
theorem K_isLeast : IsLeast {k : ℕ | 1 ≤ k ∧ ∀ n, 1 ≤ n → F n (k * n)} 6 := by
  refine ⟨⟨by norm_num, six_mul_mem⟩, ?_⟩
  rintro k ⟨_, hk⟩
  have := lower 0 (k * 271) (hk 271 (by norm_num))
  omega

/-- (C), `K = 6`. -/
theorem K_eq : K = 6 := K_isLeast.csInf_eq

theorem ratio_frequently : ∃ᶠ n in atTop, (6 : ℝ) ≤ (Dstar n : ℝ) / n := by
  rw [frequently_atTop]
  intro N
  exact ⟨30 * N + 271, by omega, (ratio_eq N).ge⟩

theorem ratio_bddAbove : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => (Dstar n : ℝ) / n) :=
  isBoundedUnder_of ⟨6, ratio_le⟩

theorem ratio_bddBelow : IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ => (Dstar n : ℝ) / n) :=
  isBoundedUnder_of ⟨0, ratio_nonneg⟩

/-- (D), the limsup itself. (Convergence is not claimed.) -/
theorem L_eq : L = 6 := by
  refine le_antisymm ?_ ?_
  · exact limsup_le_of_le ratio_bddBelow.isCoboundedUnder_le (Eventually.of_forall ratio_le)
  · exact le_limsup_of_frequently_le ratio_frequently ratio_bddAbove

/-! ### The fixed targets -/

theorem targetA : TargetA :=
  ⟨six_mul_mem, fun n hn => ⟨(Dstar_isLeast n hn).1, (Dstar_isLeast n hn).1.1,
    fun _ hD => (Dstar_isLeast n hn).2 hD⟩⟩

theorem targetB : TargetB := ⟨fun D h => lower 0 D h, Dstar_271, lower, Dstar_eq⟩

theorem targetC : TargetC := ⟨⟨C_eq, ratios_isGreatest⟩, ⟨K_eq, K_isLeast⟩⟩

theorem targetD : TargetD := by
  refine ⟨L_eq, fun n => ⟨ratio_nonneg n, ratio_le n⟩, fun ε hε => ⟨0, fun n _ => ?_⟩,
    fun ε hε N => ⟨30 * N + 271, by omega, ?_⟩⟩
  · linarith [ratio_le n]
  · rw [ratio_eq]; linarith

/-- J-C13 (3), everything together. -/
theorem main : TargetA ∧ TargetB ∧ TargetC ∧ TargetD := ⟨targetA, targetB, targetC, targetD⟩

end JL01
