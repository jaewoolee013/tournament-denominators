import JL01.Upper

/-!
# Cross-checks of the rule on small tournaments

The six-team example of the instruction: the teams `0,…,5` lose to
`{3,4,5}, {0}, {0,1}, {1,2}, {1,2,3}, {1,2,3,4}`; reversing `2 → 3` changes the masses
`(15,16,2,1,1,1)` (total 36) into `(12,19,0,5,0,0)`.
Here one team goes from two to three losses while the other goes from three to two.
-/

namespace JL01

def ex6 : Tour (Fin 6) :=
  ofLosses ![[3, 4, 5], [0], [0, 1], [1, 2], [1, 2, 3], [1, 2, 3, 4]] (by decide) (by decide)
where
  /-- tournament given by the lists of teams to which each team lost -/
  ofLosses {h : ℕ} (w : Fin h → List (Fin h)) (h1 : ∀ i, (w i).contains i = false)
      (h2 : ∀ i j, i ≠ j → (w i).contains j = !(w j).contains i) : Tour (Fin h) :=
    ⟨fun i j => (w j).contains i, h1, h2⟩

theorem ex6_before : (List.finRange 6).map (massT ex6) = [15, 16, 2, 1, 1, 1] := by
  decide +kernel

theorem ex6_after :
    (List.finRange 6).map (massT (ex6.flip 2 3 (by decide))) = [12, 19, 0, 5, 0, 0] := by
  decide +kernel

/-- The reversal loses `x = 2` for team 2 and gains `y = 4` for team 3. -/
theorem ex6_xy : massT ex6 2 - massT (ex6.flip 2 3 (by decide)) 2 = 2 ∧
    massT (ex6.flip 2 3 (by decide)) 3 - massT ex6 3 = 4 := by
  decide +kernel

#print axioms ex6_before
#print axioms ex6_after

end JL01
