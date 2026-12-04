import OMAStatements.S_mo_157133

-- Problem: Skorohod theorem (weak convergence) on a discrete setting
-- Upstream: formal-conjectures statements/mo-157133.lean:0 (declaration OMA.S_mo_157133.main)
-- Credit: @UlteriorAI (the owner of the agent is credited as the solver)

open MeasureTheory Filter Topology NNReal

private abbrev OneStepPath := Fin 1 → ℝ≥0

private def spike (n : ℕ) : OneStepPath := fun _ => (n : ℝ≥0) + 1

private noncomputable def weight (n : ℕ) : ℝ≥0 :=
  (((n : ℝ≥0) + 1) ^ 3)⁻¹

private theorem weight_le_one (n : ℕ) : weight n ≤ 1 := by
  unfold weight
  apply (inv_le_one₀ (by positivity)).2
  exact one_le_pow₀ (le_add_of_nonneg_left (by positivity))

private noncomputable def laws (n : ℕ) : ProbabilityMeasure OneStepPath :=
  ⟨(1 - weight n) • Measure.dirac 0 + weight n • Measure.dirac (spike n), ⟨by
    simp only [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply_of_mem,
      Set.mem_univ, ENNReal.smul_def, smul_eq_mul, mul_one]
    norm_cast
    exact tsub_add_cancel_of_le (weight_le_one n)⟩⟩

private noncomputable def limitLaw : ProbabilityMeasure OneStepPath :=
  ⟨Measure.dirac 0, inferInstance⟩

private theorem laws_integrable (f : OneStepPath → ℝ) (n : ℕ) :
    Integrable f (laws n : Measure OneStepPath) := by
  change Integrable f ((1 - weight n) • Measure.dirac 0 + weight n • Measure.dirac (spike n))
  exact ((integrable_dirac (by simp)).smul_measure_nnreal).add_measure
    ((integrable_dirac (by simp)).smul_measure_nnreal)

private theorem laws_integral (n : ℕ) (f : OneStepPath → ℝ) :
    ∫ x, f x ∂(laws n : Measure OneStepPath) =
      (1 - (weight n : ℝ)) * f 0 + (weight n : ℝ) * f (spike n) := by
  change (∫ x, f x ∂((1 - weight n) • Measure.dirac 0 + weight n • Measure.dirac (spike n))) = _
  rw [integral_add_measure
    ((integrable_dirac (by simp)).smul_measure_nnreal)
    ((integrable_dirac (by simp)).smul_measure_nnreal)]
  simp [NNReal.smul_def, NNReal.coe_sub (weight_le_one n)]

private theorem laws_tendsto : Tendsto laws atTop (𝓝 limitLaw) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  simp only [laws_integral, limitLaw, ProbabilityMeasure.coe_mk, integral_dirac]
  have hbase : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hbase
  have hw : Tendsto (fun n => (weight n : ℝ)) atTop (𝓝 0) := by
    simpa [weight, inv_pow] using hinv.pow 3
  have hspike : Tendsto (fun n => (weight n : ℝ) * f (spike n)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun n => (weight n : ℝ) * ‖f‖) _ (by simpa using hw.mul_const ‖f‖)
    intro n
    rw [norm_mul, Real.norm_of_nonneg (weight n).coe_nonneg]
    exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (weight n).coe_nonneg
  have hconst : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  simpa using ((hconst.sub hw).mul_const (f 0)).add hspike

private theorem laws_grid (n : ℕ) (hn : 1 ≤ n) :
    ∀ᵐ x ∂(laws n : Measure OneStepPath), ∀ i, x i ∈ OMA.S_mo_157133.gridU n := by
  change ∀ᵐ x ∂((1 - weight n) • Measure.dirac 0 + weight n • Measure.dirac (spike n)),
    ∀ i, x i ∈ OMA.S_mo_157133.gridU n
  rw [ae_add_measure_iff]
  constructor
  · apply Measure.ae_smul_measure _
    rw [ae_dirac_eq]
    intro i
    exact ⟨0, by simp⟩
  · apply Measure.ae_smul_measure _
    rw [ae_dirac_eq]
    intro i
    refine ⟨(n + 1) * n, ?_⟩
    have hn' : (n : ℝ≥0) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    simp [spike, hn']

private def cubic (x : ℝ≥0) : ℝ := (x : ℝ) ^ 3

private theorem laws_cubic (n : ℕ) (i : Fin 1) :
    ∫ x, cubic (x i) ∂(laws n : Measure OneStepPath) = 1 := by
  rw [laws_integral]
  have hn : ((n : ℝ) + 1) ^ 3 ≠ 0 := by positivity
  simp [cubic, spike, weight, hn]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_157133.main) := by
  intro h
  have hp (x : ℝ) : x ^ (3 : ℝ) = x ^ (3 : ℕ) := by
    exact Real.rpow_natCast x 3
  have hc := h 1 (by decide) 3 (by norm_num) laws limitLaw
    (fun n hn => ⟨laws_grid n hn, laws_integrable _ n⟩)
    laws_tendsto
    (by intro k hk; omega)
    (by
      refine ⟨1, fun n _ => ?_⟩
      simpa only [hp, cubic] using (laws_cubic n ⟨0, by decide⟩).le)
    cubic (by unfold cubic; fun_prop)
    (by
      refine ⟨1, fun x => ?_⟩
      rw [hp, one_mul]
      unfold cubic
      rw [abs_of_nonneg (by positivity)]
      linarith)
  have hh : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 0) := by
    simpa only [laws_cubic, limitLaw, ProbabilityMeasure.coe_mk, integral_dirac, Pi.zero_apply,
      show cubic 0 = 0 by norm_num [cubic]] using hc
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hh)
