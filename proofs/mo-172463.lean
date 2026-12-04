import OMAStatements.S_mo_172463

-- Problem: Trace class norms of special integral operators
-- Upstream: formal-conjectures statements/mo-172463.lean:0 (declaration OMA.S_mo_172463.main)
-- Credit: @UlteriorAI (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_172463.main := by
  constructor
  · intro a
    dsimp only
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Fin.sum_univ_two] <;> ring
  · have hden : ContinuousAt (fun a : ℝ => 1 + a ^ 2) 0 :=
      continuousAt_const.add (continuousAt_id.pow 2)
    have hquot : ContinuousAt (fun a : ℝ => a / (1 + a ^ 2)) 0 :=
      continuousAt_id.div hden (by norm_num)
    have hsq : ContinuousAt (fun a : ℝ => (a / (1 + a ^ 2)) ^ 2) 0 := hquot.pow 2
    simpa using hsq.tendsto
