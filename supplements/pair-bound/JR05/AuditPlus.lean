import JR05.MainPlus

/-! Type checks against statements written out in full, and the axioms used. -/

open JL01 JR05

example : ∀ n : ℕ, 1 ≤ n → FPlus n (6 * n) := six_mul_mem_plus
example : sInf {k : ℕ | 1 ≤ k ∧ ∀ n, 1 ≤ n → FPlus n (k * n)} = 6 := KPlus_eq
example : IsGreatest {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = (DstarPlus n : ℝ) / n} 6 := CPlus_isGreatest
example : Filter.limsup (fun n : ℕ => (DstarPlus n : ℝ) / n) Filter.atTop = 6 := LPlus_eq

/-- `6 n ∈ Fₙ⁺` with every definition written out. -/
example (n : ℕ) (hn : 1 ≤ n) : ∃ r : Tour (Fin n) → Fin n → ℝ,
    (∀ T i, 0 ≤ r T i) ∧ (∀ T, ∑ i, r T i = 1) ∧
    (∀ T i, (∀ j, T.beats j i = false) → r T i = 1) ∧
    (∀ S S' i j, (i ≠ j ∧ S'.beats i j = !S.beats i j ∧
        ∀ a b, ¬ ((a = i ∧ b = j) ∨ (a = j ∧ b = i)) → S'.beats a b = S.beats a b) →
      (r S' i + r S' j) - (r S i + r S j) ≤ max (r S i - r S' i) (r S j - r S' j)) ∧
    (∀ T T' i j, (i ≠ j ∧ T'.beats i j = !T.beats i j ∧
        ∀ a b, ¬ ((a = i ∧ b = j) ∨ (a = j ∧ b = i)) → T'.beats a b = T.beats a b) →
      T.beats i j = true → r T' i ≤ r T i ∧ r T j ≤ r T' j) ∧
    (∀ (π : Equiv.Perm (Fin n)) T i, r (T.relabel π) (π i) = r T i) ∧
    (∀ S S' i j, (i ≠ j ∧ S'.beats i j = !S.beats i j ∧
        ∀ a b, ¬ ((a = i ∧ b = j) ∨ (a = j ∧ b = i)) → S'.beats a b = S.beats a b) →
      2 * (r S' i + r S' j) ≤ 3 * (r S i + r S j) ∧ 2 * (r S i + r S j) ≤ 3 * (r S' i + r S' j)) ∧
    (∀ T i, ∃ m : ℤ, ((6 * n : ℕ) : ℝ) * r T i = m) := by
  obtain ⟨_, r, h, h', hm⟩ := six_mul_mem_plus n hn
  exact ⟨r, h.nonneg, h.sum_one, h.undefeated, h.twoNM1, h.monotone, h.anonymous, h', hm⟩

#print axioms six_mul_mem_plus
#print axioms DstarPlus_isLeast
#print axioms DstarPlus_eq
#print axioms DstarPlus_271
#print axioms KPlus_isLeast
#print axioms KPlus_eq
#print axioms CPlus_isGreatest
#print axioms CPlus_eq
#print axioms LPlus_eq
