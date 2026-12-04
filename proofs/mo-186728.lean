import OMAStatements.S_mo_186728

open MeasureTheory
open scoped BigOperators

-- uses note #1085142
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_186728.main) := by
  intro h
  let μ : Fin 1 → Measure Bool := fun _ => (PMF.uniformOfFintype Bool).toMeasure
  let (i : Fin 1) : IsProbabilityMeasure (μ i) := by
    dsimp [μ]
    infer_instance
  let f : (Fin 1 → Bool) → ℝ := fun x => if x 0 then 1 / 2 else -(1 / 2)
  have h_meas : StronglyMeasurable f := (measurable_of_finite f).stronglyMeasurable
  have h_diff (x : Fin 1 → Bool) (i : Fin 1) (y : Bool) :
      ‖f x - f (Function.update x i y)‖ ≤ 1 := by
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simp only [f, Function.update_self, Real.norm_eq_abs]
    cases x 0 <;> cases y <;> norm_num
  have h_mass (x : Fin 1 → Bool) : (Measure.pi μ).real {x} = 1 / 2 := by
    rw [measureReal_def, Measure.pi_singleton, Fin.prod_univ_one]
    change ((PMF.uniformOfFintype Bool).toMeasure {x 0}).toReal = _
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    norm_num [PMF.uniformOfFintype_apply, ENNReal.toReal_inv]
  have h_mean : ∫ z, f z ∂(Measure.pi μ) = 0 := by
    rw [integral_fintype Integrable.of_finite]
    simp only [h_mass, smul_eq_mul]
    rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp (fun x => (1 / 2 : ℝ) * f x),
      Fintype.sum_bool]
    change (1 / 2 : ℝ) * (1 / 2) + (1 / 2) * (-(1 / 2)) = 0
    norm_num
  have h_event : {x | (2 / 5 : ℝ) < ‖f x - ∫ z, f z ∂(Measure.pi μ)‖} = Set.univ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, h_mean, sub_zero, f, Real.norm_eq_abs]
    cases x 0 <;> norm_num
  have h_bound := h 1 Bool μ (fun _ => inferInstance) ℝ f (fun _ => 1)
    h_meas h_diff (2 / 5) (by norm_num)
  rw [h_event, measure_univ] at h_bound
  have h_exponent : -2 * (2 / 5 : ℝ) ^ 2 / (∑ _i : Fin 1, (1 : ℝ) ^ 2) < 0 := by
    norm_num [Fin.sum_univ_one]
  exact (not_le_of_gt (ENNReal.ofReal_lt_one.mpr (Real.exp_lt_one_iff.mpr h_exponent))) h_bound
