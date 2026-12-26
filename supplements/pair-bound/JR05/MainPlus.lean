import JR05.UpperPlus
import JL01.Main

/-!
# J-R05, problem B: `K₊ = C₊ = 6`

The lower bound for `n = 30 t + 271` is the one of J-L01: every rule for `Fₙ⁺` is a rule for `Fₙ`.
-/

namespace JR05

open JL01 Filter

theorem FPlus.toF {n D : ℕ} (h : FPlus n D) : F n D := by
  obtain ⟨hD, r, hr, _, hm⟩ := h
  exact ⟨hD, r, hr, hm⟩

/-- B, first question: the old bound `6 n` survives the additional condition, for every `n ≥ 1`. -/
theorem six_mul_mem_plus (n : ℕ) (hn : 1 ≤ n) : FPlus n (6 * n) := upperPlus n hn

theorem DstarPlus_isLeast (n : ℕ) (hn : 1 ≤ n) : IsLeast {D | FPlus n D} (DstarPlus n) :=
  ⟨Nat.sInf_mem ⟨6 * n, six_mul_mem_plus n hn⟩, fun _ hD => Nat.sInf_le hD⟩

theorem DstarPlus_le (n : ℕ) (hn : 1 ≤ n) : DstarPlus n ≤ 6 * n :=
  (DstarPlus_isLeast n hn).2 (six_mul_mem_plus n hn)

theorem Dstar_le_DstarPlus (n : ℕ) (hn : 1 ≤ n) : Dstar n ≤ DstarPlus n :=
  (Dstar_isLeast n hn).2 (DstarPlus_isLeast n hn).1.toF

/-- `min Fₙ⁺ = 6 n` for `n = 30 t + 271`. -/
theorem DstarPlus_eq (t : ℕ) : DstarPlus (30 * t + 271) = 6 * (30 * t + 271) :=
  le_antisymm (DstarPlus_le _ (by omega)) (lower t _ (DstarPlus_isLeast _ (by omega)).1.toF)

theorem DstarPlus_271 : DstarPlus 271 = 1626 := DstarPlus_eq 0

/-- `K₊` is a minimum and equals 6. -/
theorem KPlus_isLeast : IsLeast {k : ℕ | 1 ≤ k ∧ ∀ n, 1 ≤ n → FPlus n (k * n)} 6 := by
  refine ⟨⟨by norm_num, six_mul_mem_plus⟩, ?_⟩
  rintro k ⟨_, hk⟩
  have := lower 0 (k * 271) (hk 271 (by norm_num)).toF
  omega

theorem KPlus_eq : KPlus = 6 := KPlus_isLeast.csInf_eq

theorem ratioPlus_nonneg (n : ℕ) : 0 ≤ (DstarPlus n : ℝ) / n := by positivity

theorem ratioPlus_le (n : ℕ) : (DstarPlus n : ℝ) / n ≤ 6 := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; norm_num
  · rw [div_le_iff₀ (by exact_mod_cast h)]
    exact_mod_cast DstarPlus_le n h

theorem ratioPlus_eq (t : ℕ) :
    (DstarPlus (30 * t + 271) : ℝ) / ((30 * t + 271 : ℕ) : ℝ) = 6 := by
  rw [DstarPlus_eq]
  have : ((30 * t + 271 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [Nat.cast_mul]
  field_simp
  norm_num

/-- the supremum `C₊` is a maximum, attained at `n = 271`. -/
theorem CPlus_isGreatest :
    IsGreatest {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = (DstarPlus n : ℝ) / n} 6 := by
  refine ⟨⟨271, by norm_num, (ratioPlus_eq 0).symm⟩, ?_⟩
  rintro x ⟨n, _, rfl⟩
  exact ratioPlus_le n

theorem CPlus_eq : CPlus = 6 := CPlus_isGreatest.csSup_eq

theorem LPlus_eq : LPlus = 6 := by
  have ha : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => (DstarPlus n : ℝ) / n) :=
    isBoundedUnder_of ⟨6, ratioPlus_le⟩
  have hb : IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ => (DstarPlus n : ℝ) / n) :=
    isBoundedUnder_of ⟨0, ratioPlus_nonneg⟩
  have hf : ∃ᶠ n in atTop, (6 : ℝ) ≤ (DstarPlus n : ℝ) / n := by
    rw [frequently_atTop]
    intro N
    exact ⟨30 * N + 271, by omega, (ratioPlus_eq N).ge⟩
  refine le_antisymm ?_ ?_
  · exact limsup_le_of_le hb.isCoboundedUnder_le (Eventually.of_forall ratioPlus_le)
  · exact le_limsup_of_frequently_le hf ha

end JR05
