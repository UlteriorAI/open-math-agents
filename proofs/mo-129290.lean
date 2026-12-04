import OMAStatements.S_mo_129290

-- Problem: How quickly can we test if a graph is distance-regular?
-- Upstream: formal-conjectures statements/mo-129290.lean:0 (declaration OMA.S_mo_129290.main)
-- Credit: @UlteriorAI (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_129290.main := by
  classical
  intro V instV G instAdj hG
  dsimp only
  intro x y
  -- Expand each centered moment as a sum indexed by the vertices.
  simp only [OMA.S_mo_129290.neighborCounts, Matrix.mul_apply, Matrix.map_apply,
    Matrix.of_apply, Finset.mul_sum]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  constructor <;> apply Finset.sum_congr rfl <;> intro z _
  all_goals
    by_cases hAdj : G.Adj y z
    · have hAdj' := hAdj.symm
      have upper : G.dist x z ≤ G.dist x y + 1 := by
        simpa only [SimpleGraph.dist_eq_one_iff_adj.mpr hAdj] using
          (hG.dist_triangle (u := x) (v := y) (w := z))
      have lower : G.dist x y ≤ G.dist x z + 1 := by
        simpa only [SimpleGraph.dist_eq_one_iff_adj.mpr hAdj'] using
          (hG.dist_triangle (u := x) (v := z) (w := y))
      have offsets : (G.dist x z : ℤ) = (G.dist x y : ℤ) - 1 ∨
          (G.dist x z : ℤ) = (G.dist x y : ℤ) ∨
          (G.dist x z : ℤ) = (G.dist x y : ℤ) + 1 := by omega
      simp only [hAdj, hAdj', SimpleGraph.adjMatrix_apply,
        if_true, true_and, mul_one]
      rcases offsets with h | h | h <;> rw [h] <;>
        (split_ifs <;> first | omega | ring)
    · have hAdj' : ¬G.Adj z y := fun h => hAdj h.symm
      simp [SimpleGraph.adjMatrix_apply, hAdj, hAdj']
