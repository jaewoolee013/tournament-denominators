import JL01.SmallLower
import JL01.SmallKern4
import JL01.SmallKern5
import JL01.SmallKern6A
import JL01.SmallKern6B
import JL01.SmallKern6C
import JL01.SmallKern6D
import JL01.Main

/-!
# J-C14, `D*(4) = 6`, `D*(5) = 15`, `D*(6) = 12` (supplementary, not used in the main theorem)

The upper bounds use the same invariants and the same enumeration of pictures as table A,
with other masses and only for one number of teams.
-/

namespace JL01

open Finset

theorem accepts_of {t : Test} (h : ∀ k < 6, ∀ li < 4, checkLi t k li = true) : Accepts t := by
  intro k hk li hi lj hj1 hj lo hlo
  have h2 := h k (by omega) li (by omega)
  unfold checkLi at h2
  rw [List.all_eq_true] at h2
  have h3 := h2 lj (by interval_cases lj <;> simp)
  rw [List.all_eq_true] at h3
  exact h3 lo hlo

variable {V : Type*} [Fintype V]

def massS (tab : List (ℕ × List (ℕ × ℤ))) (T : Tour V) (v : V) : ℤ := look tab (key T) (ident T v)

theorem massS_relabel (tab : List (ℕ × List (ℕ × ℤ))) (π : Equiv.Perm V) (T : Tour V) (v : V) :
    massS tab (T.relabel π) (π v) = massS tab T v := by
  unfold massS; rw [key_relabel, ident_relabel]

/-- The number of losses of the listed teams and at least 3 for every other team fit into the total. -/
theorem losses_fit {S : Tour V} {i j : V} {cs : List V} (hij : i ≠ j)
    (hcs : ∀ v, v ∈ cs ↔ v ≠ i ∧ v ≠ j ∧ loss S v ≤ 2) (hnd : cs.Nodup) :
    2 * (loss S i + loss S j + (cs.map (loss S)).sum + 3 * (Fintype.card V - (2 + cs.length))) +
      Fintype.card V ≤ Fintype.card V * Fintype.card V := by
  classical
  have h := sum_loss_inside S Finset.univ
  rw [Finset.card_univ] at h
  have hK : (i :: j :: cs).Nodup := by
    refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨?_, hnd⟩⟩
    · rw [List.mem_cons]
      rintro (e | e)
      · exact hij e
      · exact ((hcs i).1 e).1 rfl
    · exact fun e => ((hcs j).1 e).2.1 rfl
  have h1 : ∑ v, loss S v = ((i :: j :: cs).map (loss S)).sum +
      ∑ v ∈ (i :: j :: cs).toFinsetᶜ, loss S v := by
    rw [← Finset.sum_add_sum_compl (i :: j :: cs).toFinset, List.sum_toFinset _ hK]
  have h2 : 3 * (Fintype.card V - (2 + cs.length)) ≤ ∑ v ∈ (i :: j :: cs).toFinsetᶜ, loss S v := by
    have hc : (i :: j :: cs).toFinsetᶜ.card = Fintype.card V - (2 + cs.length) := by
      rw [Finset.card_compl, List.toFinset_card_of_nodup hK]
      simp only [List.length_cons]; omega
    rw [← hc, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum (fun v hv => ?_)
    rw [Finset.mem_compl, List.mem_toFinset, List.mem_cons, List.mem_cons] at hv
    by_contra hl
    exact hv (Or.inr (Or.inr ((hcs v).2 ⟨fun e => hv (Or.inl e), fun e => hv (Or.inr (Or.inl e)),
      by omega⟩)))
  have h3 : ∑ v, ∑ u, (S.beats u v).toNat = ∑ v, loss S v := rfl
  rw [h3, h1] at h
  simp only [List.map_cons, List.sum_cons] at h
  omega

theorem massS_matchOK {D : ℤ} {tab : List (ℕ × List (ℕ × ℤ))}
    (ht : Accepts (testS (Fintype.card V) D tab)) : MatchOK D (massS (V := V) tab) := by
  classical
  intro S S' i j hf hij hu
  obtain ⟨cs, Es, hnd, hout, hcs, hcsnd, htest⟩ := picture _ ht hf hij hu
  have hfit := losses_fit hf.1 hcs hcsnd
  have hli := loss_lt_card S i
  have hlj := loss_lt_card S j
  have hN := length_le_card hnd
  have e1 : min (loss S i) 3 = 0 ↔ loss S i = 0 := by omega
  have e2 : min (loss S j) 4 = 1 ↔ loss S j = 1 := by omega
  unfold testS at htest
  rw [ite_eq_right (by
    rw [List.length_map]
    rintro (h | h | h | h)
    · exact absurd hN (by omega)
    · omega
    · omega
    · have h1 : min (loss S i) 3 ≤ loss S i := Nat.min_le_left _ _
      have h2 : min (loss S j) 4 ≤ loss S j := Nat.min_le_left _ _
      omega)] at htest
  simp only [e1, e2, List.map_cons, two, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    beq_iff_eq] at htest
  obtain ⟨⟨⟨⟨ha, hb⟩, hx⟩, hy⟩, hs⟩ := htest
  refine ⟨ha, hb, hx, hy, fun h0 => ?_⟩
  have hs := hs.resolve_left h0
  have hsum : ∑ v, massS tab S v = ∑ v ∈ (i :: j :: cs ++ Es).toFinset, massS tab S v +
      ((Fintype.card V : ℤ) - (i :: j :: cs ++ Es).length) * look tab (key S) 0 := by
    rw [← Finset.sum_add_sum_compl (i :: j :: cs ++ Es).toFinset]
    congr 1
    rw [Finset.sum_congr rfl (g := fun _ => look tab (key S) 0) (fun v hv => ?_)]
    · rw [Finset.sum_const, Finset.card_compl, List.toFinset_card_of_nodup hnd, nsmul_eq_mul,
        Nat.cast_sub hN]
    · rw [Finset.mem_compl, List.mem_toFinset] at hv
      unfold massS
      rw [hout v hv]
  rw [hsum, List.sum_toFinset _ hnd, ← hs]
  congr 1
  rw [← List.map_cons, ← List.map_cons, ← List.map_append, List.map_map]
  rfl

theorem F_of_accepts (n D : ℕ) (hn : 1 ≤ n) (hD : 0 < D) (tab : List (ℕ × List (ℕ × ℤ)))
    (ht : Accepts (testS n D tab)) : F n D := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine (F_iff_mass _ _).2 ⟨hD, ruleG D (massS tab), ?_⟩
  refine ruleG_isMass (by positivity) (massS_relabel tab) (massS_matchOK ?_)
  rwa [Fintype.card_fin]

theorem accepts4 : Accepts (testS 4 6 tab4) := accepts_of (by
  intro k hk li hi
  interval_cases k <;> interval_cases li
  exacts [small4_0_0, small4_0_1, small4_0_2, small4_0_3, small4_1_0, small4_1_1, small4_1_2,
    small4_1_3, small4_2_0, small4_2_1, small4_2_2, small4_2_3, small4_3_0, small4_3_1, small4_3_2,
    small4_3_3, small4_4_0, small4_4_1, small4_4_2, small4_4_3, small4_5_0, small4_5_1, small4_5_2,
    small4_5_3])

theorem accepts5 : Accepts (testS 5 15 tab5) := accepts_of (by
  intro k hk li hi
  interval_cases k <;> interval_cases li
  exacts [small5_0_0, small5_0_1, small5_0_2, small5_0_3, small5_1_0, small5_1_1, small5_1_2,
    small5_1_3, small5_2_0, small5_2_1, small5_2_2, small5_2_3, small5_3_0, small5_3_1, small5_3_2,
    small5_3_3, small5_4_0, small5_4_1, small5_4_2, small5_4_3, small5_5_0, small5_5_1, small5_5_2,
    small5_5_3])

theorem accepts6 : Accepts (testS 6 12 tab6) := accepts_of (by
  intro k hk li hi
  interval_cases k <;> interval_cases li
  exacts [small6_0_0, small6_0_1, small6_0_2, small6_0_3, small6_1_0, small6_1_1, small6_1_2,
    small6_1_3, small6_2_0, small6_2_1, small6_2_2, small6_2_3, small6_3_0, small6_3_1, small6_3_2,
    small6_3_3, small6_4_0, small6_4_1, small6_4_2, small6_4_3, small6_5_0, small6_5_1, small6_5_2,
    small6_5_3])

theorem three_dvd_nat {n D : ℕ} (hn : 3 ≤ n) (h : F n D) : 3 ∣ D := by
  obtain ⟨_, R, hR⟩ := (F_iff_mass _ _).1 h
  exact_mod_cast three_dvd hn hR

theorem Dstar_eq_of {n D : ℕ} (h : F n D) (hmin : ∀ D', F n D' → D ≤ D') : Dstar n = D :=
  le_antisymm (Nat.sInf_le h) (hmin _ (Nat.sInf_mem (s := {D | F n D}) ⟨D, h⟩))

/-- `D*(4) = 6`. -/
theorem Dstar_4 : Dstar 4 = 6 := by
  refine Dstar_eq_of (F_of_accepts 4 6 (by norm_num) (by norm_num) tab4 accepts4) ?_
  intro D h
  have h3 := three_dvd_nat (by norm_num) h
  obtain ⟨hD, R, hR⟩ := (F_iff_mass _ _).1 h
  by_contra hlt
  have : D = 3 := by omega
  subst this
  exact excl4_3 hR

/-- `D*(5) = 15`. -/
theorem Dstar_5 : Dstar 5 = 15 := by
  refine Dstar_eq_of (F_of_accepts 5 15 (by norm_num) (by norm_num) tab5 accepts5) ?_
  intro D h
  have h3 := three_dvd_nat (by norm_num) h
  obtain ⟨hD, R, hR⟩ := (F_iff_mass _ _).1 h
  have h5 : ((2 * 2 + 1 : ℕ) : ℤ) ∣ (D : ℤ) := odd_dvd 2 hR
  have h5' : 5 ∣ D := by exact_mod_cast h5
  omega

/-- `D*(6) = 12`. -/
theorem Dstar_6 : Dstar 6 = 12 := by
  refine Dstar_eq_of (F_of_accepts 6 12 (by norm_num) (by norm_num) tab6 accepts6) ?_
  intro D h
  have h3 := three_dvd_nat (by norm_num) h
  obtain ⟨hD, R, hR⟩ := (F_iff_mass _ _).1 h
  by_contra hlt
  have : D = 3 ∨ D = 6 ∨ D = 9 := by omega
  rcases this with e | e | e <;> subst e
  · exact excl6_3 hR
  · exact excl6_6 hR
  · exact excl6_9 hR

#print axioms Dstar_4
#print axioms Dstar_5
#print axioms Dstar_6

end JL01
