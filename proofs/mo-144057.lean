import OMAStatements.S_mo_144057

-- Problem: The associated graded of a mixed Hodge module
-- Upstream: formal-conjectures statements/mo-144057.lean:0 (declaration OMA.S_mo_144057.main)
-- Credit: @UlteriorAI (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_144057.main := by
  intro surjective
  obtain ⟨f, hf⟩ := surjective (Complex.I • (LinearMap.id : ℂ →ₗ[ℂ] ℂ))
  have h := congrArg (fun g : ℂ →ₗ[ℂ] ℂ => Complex.im (g 1)) hf
  simpa using h
