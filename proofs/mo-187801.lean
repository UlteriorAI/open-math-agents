import OMAStatements.S_mo_187801

-- Problem: Many integral points on quartic models of elliptic curve via differences of squares
-- Upstream: formal-conjectures statements/mo-187801.lean:0 (declaration OMA.S_mo_187801.main)
-- Credit: @UlteriorAI (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_187801.main := by
  refine ⟨by decide, by decide, ?_⟩
  intro p hp
  simp only [OMA.S_mo_187801.points, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num [OMA.S_mo_187801.onCurve]
