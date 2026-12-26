import Spec
import JR05

namespace V01
open JR05
theorem all_sizes (n : ℕ) (hn : 1 ≤ n) : Feasible n (6*n) :=
  spec.mpr (six_mul_mem_plus n hn)
theorem exact_subsequence (t : ℕ) :
    IsLeast {D | Feasible (30*t+271) D} (6*(30*t+271)) := by
  refine ⟨all_sizes _ (by omega), ?_⟩
  intro D hd
  exact JL01.lower t D (spec.mp hd).toF
theorem minimum271 : IsLeast {D | Feasible 271 D} 1626 := exact_subsequence 0
theorem optimal_integer :
    IsLeast {k : ℕ | 1 ≤ k ∧ ∀ n, 1 ≤ n → Feasible n (k*n)} 6 := by
  refine ⟨⟨by decide, all_sizes⟩, ?_⟩
  rintro k ⟨_, hk⟩
  have h : 1626 ≤ k * 271 := minimum271.2 (hk 271 (by decide))
  omega
noncomputable def leastD (n : ℕ) := sInf {D | Feasible n D}
theorem leastD_eq : leastD = DstarPlus := by
  funext n
  unfold leastD DstarPlus
  congr 1
  ext D
  exact spec
theorem maximum :
    IsGreatest {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = (leastD n : ℝ) / n} 6 := by
  rw [leastD_eq]
  exact CPlus_isGreatest
theorem limit_superior :
    Filter.limsup (fun n : ℕ => (leastD n : ℝ) / n) Filter.atTop = 6 := by
  rw [leastD_eq]
  exact LPlus_eq
#print axioms all_sizes
#print axioms exact_subsequence
#print axioms minimum271
#print axioms optimal_integer
#print axioms maximum
#print axioms limit_superior
end V01
