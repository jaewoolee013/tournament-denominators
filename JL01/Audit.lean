import JL01.Main

/-! Type checks against statements written out in full, and the axioms used. -/

open JL01

example : ∀ n : ℕ, 1 ≤ n → F n (6 * n) := six_mul_mem
example : ∀ n : ℕ, 1 ≤ n → IsLeast {D | F n D} (Dstar n) := Dstar_isLeast
example : Dstar 271 = 1626 := Dstar_271
example : ∀ t : ℕ, Dstar (30 * t + 271) = 6 * (30 * t + 271) := Dstar_eq
example : sSup {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = (Dstar n : ℝ) / n} = 6 := C_eq
example : IsGreatest {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = (Dstar n : ℝ) / n} 6 := ratios_isGreatest
example : sInf {k : ℕ | 1 ≤ k ∧ ∀ n, 1 ≤ n → F n (k * n)} = 6 := K_eq
example : Filter.limsup (fun n : ℕ => (Dstar n : ℝ) / n) Filter.atTop = 6 := L_eq

/-- (B) with every definition written out: whatever admissible rule for 271 teams has all
probabilities in `ℤ / D`, the denominator `D` is at least 1626. -/
example (D : ℕ) (hD : 0 < D) (r : Tour (Fin 271) → Fin 271 → ℝ)
    (nonneg : ∀ T i, 0 ≤ r T i)
    (sum_one : ∀ T, ∑ i, r T i = 1)
    (undefeated : ∀ T i, (∀ j, T.beats j i = false) → r T i = 1)
    (twoNM1 : ∀ S S' i j, (i ≠ j ∧ S'.beats i j = !S.beats i j ∧
        ∀ a b, ¬ ((a = i ∧ b = j) ∨ (a = j ∧ b = i)) → S'.beats a b = S.beats a b) →
      (r S' i + r S' j) - (r S i + r S j) ≤ max (r S i - r S' i) (r S j - r S' j))
    (monotone : ∀ T T' i j, (i ≠ j ∧ T'.beats i j = !T.beats i j ∧
        ∀ a b, ¬ ((a = i ∧ b = j) ∨ (a = j ∧ b = i)) → T'.beats a b = T.beats a b) →
      T.beats i j = true → r T' i ≤ r T i ∧ r T j ≤ r T' j)
    (anonymous : ∀ (π : Equiv.Perm (Fin 271)) T i, r (T.relabel π) (π i) = r T i)
    (integral : ∀ T i, ∃ m : ℤ, (D : ℝ) * r T i = m) : 1626 ≤ D :=
  targetB.1 D ⟨hD, r, ⟨nonneg, sum_one, undefeated, twoNM1, monotone, anonymous⟩, integral⟩

example : TargetA ∧ TargetB ∧ TargetC ∧ TargetD := main

#print axioms F_iff_mass
#print axioms lower
#print axioms upper
#print axioms six_mul_mem
#print axioms Dstar_isLeast
#print axioms Dstar_eq
#print axioms Dstar_271
#print axioms ratios_isGreatest
#print axioms C_eq
#print axioms K_isLeast
#print axioms K_eq
#print axioms L_eq
#print axioms targetA
#print axioms targetB
#print axioms targetC
#print axioms targetD
#print axioms main
