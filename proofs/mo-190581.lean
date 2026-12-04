import OMAStatements.S_mo_190581

/-!
On two copies of the unit circle, multiply the induced metric by a spatially constant
factor on each component. The two length scale factors add to five. The resulting
component diameters distinguish the parameter while the Hausdorff volume stays fixed.
-/

open Manifold Bundle MeasureTheory Filter Set
open scoped Manifold ContDiff BigOperators Bundle ENNReal Topology NNReal

namespace OMA.S_mo_190581

private theorem scalar_one (g : ChartMetric 1) (x : Model 1) : scalar g x = 0 := by
  simp [scalar, ricci, curvature]

private theorem hausdorff_one_image_mul
    {X Y : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {A : Set X} {B : Set Y} {f : X → Y} {g : Y → X}
    (c : ℝ≥0) (hc : c ≠ 0) (hf : f '' A = B) (hg : g '' B = A)
    (hfg : LipschitzOnWith c f A) (hgf : LipschitzOnWith c⁻¹ g B) :
    Measure.hausdorffMeasure 1 B = (c : ℝ≥0∞) * Measure.hausdorffMeasure 1 A := by
  have h₁ := hfg.hausdorffMeasure_image_le (d := 1) zero_le_one
  have h₂ := hgf.hausdorffMeasure_image_le (d := 1) zero_le_one
  rw [hf, ENNReal.rpow_one] at h₁
  rw [hg, ENNReal.rpow_one, ENNReal.coe_inv hc] at h₂
  refine le_antisymm h₁ ?_
  calc
    (c : ℝ≥0∞) * Measure.hausdorffMeasure 1 A ≤
      (c : ℝ≥0∞) * ((c : ℝ≥0∞)⁻¹ * Measure.hausdorffMeasure 1 B) :=
      mul_le_mul_right h₂ _
    _ = Measure.hausdorffMeasure 1 B := by
      rw [← mul_assoc, ENNReal.mul_inv_cancel (by simpa using hc) ENNReal.coe_ne_top, one_mul]

section Metric

variable {n : ℕ} {M : Type} [TopologicalSpace M] [T3Space M]
    [ChartedSpace (Model n) M] [IsManifold (𝓡 n) ∞ M]

private noncomputable abbrev metricSpaceOf (g : SmoothMetric n M) : EMetricSpace M :=
  letI : RiemannianBundle (TangentSpace (𝓡 n) (M := M)) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle (Model n) (TangentSpace (𝓡 n) (M := M)) :=
    ⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩
  EMetricSpace.ofRiemannianMetric (𝓡 n) M

private theorem edist_metricSpaceOf (g : SmoothMetric n M) (x y : M) :
    @edist M (metricSpaceOf g).toEDist x y =
      ⨅ (γ : Path x y) (_ : ContMDiff (𝓡∂ 1) (𝓡 n) 1 γ),
        ∫⁻ z, ENNReal.ofReal (Real.sqrt (g.inner (γ z)
          (mfderiv (𝓡∂ 1) (𝓡 n) γ z 1) (mfderiv (𝓡∂ 1) (𝓡 n) γ z 1))) := by
  let : RiemannianBundle (TangentSpace (𝓡 n) (M := M)) := ⟨g.toRiemannianMetric⟩
  change riemannianEDist (𝓡 n) x y = _
  simp only [riemannianEDist]
  congr 1
  funext γ
  congr 1
  funext hγ
  congr 1
  funext z
  rw [← ofReal_norm, norm_eq_sqrt_real_inner]
  rfl

-- A path with one endpoint in a clopen set stays in that set.
private theorem edist_metricSpaceOf_clopen_scale (g h : SmoothMetric n M)
    (A : Set M) (hA : IsClopen A) (c : ℝ≥0) (hc : c ≠ 0)
    (hh : ∀ p ∈ A, ∀ v, h.inner p v v = (c : ℝ) ^ 2 * g.inner p v v)
    {x y : M} (hx : x ∈ A) :
    @edist M (metricSpaceOf h).toEDist x y =
      (c : ℝ≥0∞) * @edist M (metricSpaceOf g).toEDist x y := by
  rw [edist_metricSpaceOf, edist_metricSpaceOf]
  simp only [ENNReal.mul_iInf_of_ne (show (c : ℝ≥0∞) ≠ 0 by exact_mod_cast hc)
    ENNReal.coe_ne_top]
  congr 1
  funext γ
  have hγA : ∀ z, γ z ∈ A := by
    have hsub := (isPreconnected_range γ.continuous).subset_isClopen hA
      ⟨x, ⟨0, γ.source⟩, hx⟩
    exact fun z => hsub ⟨z, rfl⟩
  congr 1
  funext hγ
  rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  congr 1
  funext z
  rw [hh _ (hγA z), Real.sqrt_mul (sq_nonneg (c : ℝ)), Real.sqrt_sq c.coe_nonneg,
    ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_coe_nnreal]

private theorem edist_metricSpaceOf_le_map (g h : SmoothMetric n M) (f : M → M)
    (hf : ContMDiff (𝓡 n) (𝓡 n) ∞ f)
    (hinner : ∀ p v, g.inner p v v =
      h.inner (f p) (mfderiv (𝓡 n) (𝓡 n) f p v) (mfderiv (𝓡 n) (𝓡 n) f p v))
    (x y : M) :
    @edist M (metricSpaceOf h).toEDist (f x) (f y) ≤
      @edist M (metricSpaceOf g).toEDist x y := by
  rw [edist_metricSpaceOf, edist_metricSpaceOf]
  refine le_iInf fun γ => le_iInf fun hγ => ?_
  have hfγ : ContMDiff (𝓡∂ 1) (𝓡 n) 1 (γ.map hf.continuous) := by
    rw [Path.map_coe]
    exact (hf.of_le (by simp)).comp hγ
  refine (iInf_le_of_le (γ.map hf.continuous) (iInf_le_of_le hfγ ?_))
  apply le_of_eq
  congr 1
  funext z
  rw [Path.map_coe, mfderiv_comp z (hf.mdifferentiableAt (by simp))
    (hγ.mdifferentiableAt one_ne_zero)]
  simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, hinner]

private theorem edist_metricSpaceOf_eq_of_isometric (g h : SmoothMetric n M)
    (e : M ≃ₜ M) (he : ContMDiff (𝓡 n) (𝓡 n) ∞ e)
    (he' : ContMDiff (𝓡 n) (𝓡 n) ∞ e.symm)
    (hinner : ∀ p v w, g.inner p v w =
      h.inner (e p) (mfderiv (𝓡 n) (𝓡 n) e p v) (mfderiv (𝓡 n) (𝓡 n) e p w))
    (x y : M) :
    @edist M (metricSpaceOf h).toEDist (e x) (e y) =
      @edist M (metricSpaceOf g).toEDist x y := by
  refine le_antisymm (edist_metricSpaceOf_le_map g h e he (fun p v => hinner p v v) x y) ?_
  have hinv : ∀ p v, h.inner p v v =
      g.inner (e.symm p) (mfderiv (𝓡 n) (𝓡 n) e.symm p v)
        (mfderiv (𝓡 n) (𝓡 n) e.symm p v) := by
    intro p v
    rw [hinner]
    have hcomp : (e : M → M) ∘ (e.symm : M → M) = id := funext e.apply_symm_apply
    have hmul := mfderiv_comp p (he.mdifferentiableAt (by simp) (x := e.symm p))
      (he'.mdifferentiableAt (by simp) (x := p))
    rw [hcomp, mfderiv_id] at hmul
    have hvec := congrArg (fun L : Model n →L[ℝ] Model n => L v) hmul
    change v = mfderiv (𝓡 n) (𝓡 n) e (e.symm p)
      (mfderiv (𝓡 n) (𝓡 n) e.symm p v) at hvec
    rw [← hvec]
    change h.inner p v v = h.inner (e (e.symm p)) v v
    rw [e.apply_symm_apply]
  simpa only [e.symm_apply_apply] using
    edist_metricSpaceOf_le_map h g e.symm he' hinv (e x) (e y)

private theorem chartMetric_contDiffOn (g : SmoothMetric n M) (p : M) (i j : Fin n) :
    ContDiffOn ℝ ∞ (fun x => chartMetric g p x i j) (chartAt (Model n) p).target := by
  letI : RiemannianBundle (TangentSpace (𝓡 n) (M := M)) := ⟨g.toRiemannianMetric⟩
  letI : IsContMDiffRiemannianBundle (𝓡 n) ∞ (Model n)
      (TangentSpace (𝓡 n) (M := M)) := ⟨g.inner, g.contMDiff, fun _ _ _ => rfl⟩
  let e := chartAt (Model n) p
  have he : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e.symm e.target := contMDiffOn_chart_symm
  have hsec (k : Fin n) : ContMDiffOn (𝓡 n) (𝓡 n).tangent ∞
      (fun x => (⟨e.symm x, mfderiv (𝓡 n) (𝓡 n) e.symm x
        (EuclideanSpace.single k 1)⟩ : TangentBundle (𝓡 n) M)) e.target := by
    let a : Model n := EuclideanSpace.single k 1
    have hmk : ContMDiff (𝓡 n) (𝓡 n).tangent ∞
        (fun x : Model n => (⟨x, a⟩ : TangentBundle (𝓡 n) (Model n))) :=
      contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
    have ht := he.contMDiffOn_tangentMapWithin (m := ∞) (by simp)
      (uniqueMDiffOn_iff_uniqueDiffOn.mpr e.open_target.uniqueDiffOn)
    refine (ht.comp hmk.contMDiffOn (fun _ hx => hx)).congr ?_
    intro x hx
    change (⟨e.symm x, mfderiv (𝓡 n) (𝓡 n) e.symm x a⟩ :
      TangentBundle (𝓡 n) M) =
      ⟨e.symm x, mfderivWithin (𝓡 n) (𝓡 n) e.symm e.target x a⟩
    rw [mfderivWithin_of_mem_nhds (e.open_target.mem_nhds hx)]
  exact ((hsec i).inner_bundle (hsec j)).contDiffOn

set_option synthInstance.maxHeartbeats 100000 in
private noncomputable def scaleSmoothMetric (g : SmoothMetric n M) (u : M → ℝ)
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u) (hp : ∀ p, 0 < u p) :
    SmoothMetric n M where
  inner p := u p • g.inner p
  symm p v w := by
    change u p * g.inner p v w = u p * g.inner p w v
    rw [g.symm p v w]
  pos p v hv := mul_pos (hp p) (g.pos p v hv)
  isVonNBounded p := by
    let a := Real.sqrt (u p)
    have ha : 0 < a := Real.sqrt_pos.2 (hp p)
    have ha2 : a * a = u p := Real.mul_self_sqrt (hp p).le
    let L : TangentSpace (𝓡 n) p →L[ℝ] TangentSpace (𝓡 n) p :=
      a⁻¹ • ContinuousLinearMap.id ℝ _
    refine ((g.isVonNBounded p).image L).subset ?_
    intro v hv
    change u p * g.inner p v v < 1 at hv
    refine ⟨a • v, ?_, ?_⟩
    · change g.inner p (a • v) (a • v) < 1
      simp only [map_smul, smul_apply, smul_eq_mul]
      rw [← mul_assoc, ha2]
      exact hv
    · simp [L, smul_smul, ha.ne']
  contMDiff := hu.smul_section g.contMDiff

private theorem smoothTopologyPath_of_clopen_scaling (g : SmoothMetric n M)
    (h : Time → SmoothMetric n M) {A : Set M} (hA : IsClopen A)
    {c d : Time → ℝ} (hc : Continuous c) (hd : Continuous d)
    (h₁ : ∀ t, ∀ p ∈ A, ∀ v w, (h t).inner p v w = c t * g.inner p v w)
    (h₂ : ∀ t, ∀ p ∈ Aᶜ, ∀ v w, (h t).inner p v w = d t * g.inner p v w) :
    smoothTopologyPath h := by
  intro p i j k
  let e := chartAt (Model n) p
  let F := fun x => chartMetric g p x i j
  have hF : ContDiffOn ℝ ∞ F e.target := chartMetric_contDiffOn g p i j
  have hk : (k : ℕ∞ω) ≤ (∞ : ℕ∞ω) := WithTop.coe_le_coe.mpr le_top
  have hder : ContinuousOn (iteratedFDeriv ℝ k F) e.target := by
    refine (hF.continuousOn_iteratedFDerivWithin hk
      e.open_target.uniqueDiffOn).congr ?_
    intro x hx
    exact (iteratedFDerivWithin_of_isOpen k e.open_target hx).symm
  have local_cont (B : Set M) (hB : IsOpen B) (a : Time → ℝ) (ha : Continuous a)
      (hscale : ∀ t, ∀ q ∈ B, ∀ v w, (h t).inner q v w = a t * g.inner q v w)
      (z : Time × Model n) (hz : z.2 ∈ e.target) (hzb : e.symm z.2 ∈ B) :
      ContinuousAt (fun z : Time × Model n =>
        iteratedFDeriv ℝ k (fun x => chartMetric (h z.1) p x i j) z.2) z := by
    have hU := e.continuousOn_symm.isOpen_inter_preimage e.open_target hB
    have hmem : e.target ∩ e.symm ⁻¹' B ∈ 𝓝 z.2 := hU.mem_nhds ⟨hz, hzb⟩
    have hcont : ContinuousAt (fun w : Time × Model n =>
        a w.1 • iteratedFDeriv ℝ k F w.2) z :=
      (ha.continuousAt.comp continuous_fst.continuousAt).smul
        ((hder.continuousAt (e.open_target.mem_nhds hz)).comp continuous_snd.continuousAt)
    refine hcont.congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds hmem] with w hw
    have hbase : ContDiffAt ℝ (k : ℕ∞ω) F w.2 :=
      ((hF w.2 hw.1).contDiffAt (e.open_target.mem_nhds hw.1)).of_le hk
    have hEq : (fun x => chartMetric (h w.1) p x i j) =ᶠ[𝓝 w.2] a w.1 • F := by
      filter_upwards [hU.mem_nhds hw] with x hx
      exact hscale w.1 _ hx.2 _ _
    exact ((hEq.iteratedFDeriv ℝ k).eq_of_nhds).trans
      (iteratedFDeriv_const_smul_apply hbase)
  apply continuousOn_of_forall_continuousAt
  intro z hz
  by_cases hmem : e.symm z.2 ∈ A
  · exact local_cont A hA.isOpen c hc h₁ z hz.2 hmem
  · exact local_cont Aᶜ hA.compl.isOpen d hd h₂ z hz.2 hmem

private noncomputable def ambientForm {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : V →L[ℝ] ℂ) : V →L[ℝ] V →L[ℝ] ℝ :=
  (((ContinuousLinearMap.precompR V (innerSL ℝ)).flip L).comp L)

private theorem ambientForm_apply {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : V →L[ℝ] ℂ) (v w : V) : ambientForm L v w = inner ℝ (L v) (L w) := rfl

private theorem ambientForm_contDiff {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    ContDiff ℝ ∞ (ambientForm (V := V)) := by
  let F := (ContinuousLinearMap.precompR V (innerSL ℝ (E := ℂ))).flip
  exact F.contDiff.clm_comp contDiff_id

private theorem ambientForm_bounded {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (L : V →L[ℝ] ℂ) (hi : Function.Injective L) :
    Bornology.IsVonNBounded ℝ {v : V | ambientForm L v v < 1} := by
  obtain ⟨K, hK⟩ := L.antilipschitz_of_injective_of_isClosed_range hi
    L.toLinearMap.range.closed_of_finiteDimensional
  rw [NormedSpace.isVonNBounded_iff]
  apply (hK.isBounded_preimage (Metric.isBounded_ball (x := (0 : ℂ)) (r := 1))).subset
  intro v hv
  change ambientForm L v v < 1 at hv
  rw [ambientForm_apply, real_inner_self_eq_norm_sq] at hv
  change L v ∈ Metric.ball 0 1
  rw [Metric.mem_ball, dist_zero_right]
  nlinarith [norm_nonneg (L v)]

set_option maxHeartbeats 250000 in
set_option synthInstance.maxHeartbeats 100000 in
private noncomputable def inducedSmoothMetric (f : M → ℂ)
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ f)
    (hi : ∀ p, Function.Injective (mfderiv (𝓡 n) 𝓘(ℝ, ℂ) f p)) :
    SmoothMetric n M where
  inner p := ambientForm (V := Model n) (mfderiv (𝓡 n) 𝓘(ℝ, ℂ) f p)
  symm p v w := by
    let D : Model n →L[ℝ] ℂ := mfderiv (𝓡 n) 𝓘(ℝ, ℂ) f p
    change inner ℝ (D v) (D w) = inner ℝ (D w) (D v)
    exact real_inner_comm _ _
  pos p v hv := by
    let D : Model n →L[ℝ] ℂ := mfderiv (𝓡 n) 𝓘(ℝ, ℂ) f p
    change 0 < inner ℝ (D v) (D v)
    apply real_inner_self_pos.mpr
    intro hz
    exact hv (hi p (hz.trans D.map_zero.symm))
  isVonNBounded p := by
    let D : Model n →L[ℝ] ℂ := mfderiv (𝓡 n) 𝓘(ℝ, ℂ) f p
    change Bornology.IsVonNBounded ℝ {v : Model n | ambientForm D v v < 1}
    exact ambientForm_bounded D (hi p)
  contMDiff p := by
    let bForm (q : M) : TangentSpace (𝓡 n) q →L[ℝ] TangentSpace (𝓡 n) q →L[ℝ] ℝ :=
      ambientForm (V := Model n) (mfderiv (𝓡 n) 𝓘(ℝ, ℂ) f q)
    change ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n →L[ℝ] Model n →L[ℝ] ℝ)) ∞
      (fun q => TotalSpace.mk' (Model n →L[ℝ] Model n →L[ℝ] ℝ) q (bForm q)) p
    rw [contMDiffAt_section]
    have hd := (hf p).mfderiv_const (m := ∞) (by simp)
    refine (ambientForm_contDiff.comp_contMDiffAt hd).congr_of_eventuallyEq ?_
    let V := trivializationAt (Model n →L[ℝ] ℝ)
      (fun x => TangentSpace (𝓡 n) x →L[ℝ] ℝ) p
    filter_upwards [V.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ _)] with q hq
    let D : Model n →L[ℝ] ℂ := mfderiv (𝓡 n) 𝓘(ℝ, ℂ) f q
    let C := trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) (f p)
    have hc : f q ∈ C.baseSet := by
      change f q ∈ (chartAt ℂ (f p)).source
      rw [chartAt_self_eq]
      exact Set.mem_univ _
    have hC (z : TangentSpace 𝓘(ℝ, ℂ) (f q)) :
        (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) (f p)).continuousLinearMapAt ℝ (f q) z = z :=
      (Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ C hc z).trans
        (congrArg Prod.snd (trivializationAt_model_space_apply ⟨f q, z⟩ (f p)))
    change ContinuousLinearMap.inCoordinates (Model n) (TangentSpace (𝓡 n))
      (Model n →L[ℝ] ℝ) (fun x => TangentSpace (𝓡 n) x →L[ℝ] ℝ)
      p q p q (ambientForm D) =
      ambientForm (inTangentCoordinates (𝓡 n) 𝓘(ℝ, ℂ) id f (mfderiv (𝓡 n) 𝓘(ℝ, ℂ) f) p q)
    ext v w
    simp only [ContinuousLinearMap.inCoordinates, inTangentCoordinates, id_eq,
      ContinuousLinearMap.comp_apply, ambientForm_apply, hC]
    rw [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ V hq,
      hom_trivializationAt_apply]
    simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
      Bundle.Trivial.fiberBundle_trivializationAt', Bundle.Trivial.continuousLinearMapAt_trivialization,
      ContinuousLinearMap.id_apply]
    rfl

private noncomputable def diameterOf (g : SmoothMetric n M) (A : Set M) : ℝ≥0∞ :=
  @Metric.ediam M (metricSpaceOf g).toPseudoEMetricSpace A

private theorem diameterOf_clopen_scale (g h : SmoothMetric n M)
    (A : Set M) (hA : IsClopen A) (c : ℝ≥0) (hc : c ≠ 0)
    (hh : ∀ p ∈ A, ∀ v, h.inner p v v = (c : ℝ) ^ 2 * g.inner p v v) :
    diameterOf h A = (c : ℝ≥0∞) * diameterOf g A := by
  simp only [diameterOf, Metric.ediam, ENNReal.mul_iSup]
  congr 1
  funext x
  congr 1
  funext hx
  simp only [edist_metricSpaceOf_clopen_scale g h A hA c hc hh hx]

private theorem diameterOf_ne_top (g : SmoothMetric n M) {A : Set M}
    (hc : IsCompact A) (hconn : IsConnected A) : diameterOf g A ≠ (⊤ : ℝ≥0∞) := by
  letI := metricSpaceOf g
  have hfinite (x y : M) (hx : x ∈ A) (hy : y ∈ A) : edist x y < (⊤ : ℝ≥0∞) := by
    have hB : IsClopen (Metric.eball x ⊤) := ⟨Metric.isClosed_eball_top, Metric.isOpen_eball⟩
    have hs := hconn.isPreconnected.subset_isClopen hB ⟨x, hx, by simp⟩
    simpa only [Metric.mem_eball, edist_comm] using hs hy
  obtain ⟨⟨x, y⟩, hxy, hmax⟩ := (hc.prod hc).exists_isMaxOn
    (hconn.nonempty.prod hconn.nonempty) (continuous_edist.continuousOn)
  change Metric.ediam A ≠ (⊤ : ℝ≥0∞)
  apply ne_top_of_le_ne_top (hfinite x y hxy.1 hxy.2).ne
  exact Metric.ediam_le (fun a ha b hb => hmax (a := (a, b)) ⟨ha, hb⟩)

end Metric

section Volume

variable {M : Type} [TopologicalSpace M] [T3Space M]
    [ChartedSpace (Model 1) M] [IsManifold (𝓡 1) ∞ M]

private noncomputable def volumeOne (g : SmoothMetric 1 M) (A : Set M) : ℝ≥0∞ :=
  letI := metricSpaceOf g
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  Measure.hausdorffMeasure 1 A

-- The identity on a clopen set gives Lipschitz estimates in both directions.
private theorem volumeOne_clopen_scale (g h : SmoothMetric 1 M)
    (A : Set M) (hA : IsClopen A) (c : ℝ≥0) (hc : c ≠ 0)
    (hh : ∀ p ∈ A, ∀ v, h.inner p v v = (c : ℝ) ^ 2 * g.inner p v v) :
    volumeOne h A = (c : ℝ≥0∞) * volumeOne g A := by
  let G := metricSpaceOf g
  let H := metricSpaceOf h
  let m : MeasurableSpace M := borel M
  let gb : @BorelSpace M G.toPseudoEMetricSpace.toUniformSpace.toTopologicalSpace m := ⟨rfl⟩
  let hb : @BorelSpace M H.toPseudoEMetricSpace.toUniformSpace.toTopologicalSpace m := ⟨rfl⟩
  have h₁ : @LipschitzOnWith M M G.toPseudoEMetricSpace H.toPseudoEMetricSpace c id A :=
    fun x hx y _ => (edist_metricSpaceOf_clopen_scale g h A hA c hc hh (y := y) hx).le
  have h₂ : @LipschitzOnWith M M H.toPseudoEMetricSpace G.toPseudoEMetricSpace c⁻¹ id A := by
    intro x hx y _
    change @edist M G.toEDist x y ≤ (↑c⁻¹ : ℝ≥0∞) * @edist M H.toEDist x y
    rw [edist_metricSpaceOf_clopen_scale g h A hA c hc hh hx, ENNReal.coe_inv hc,
      ENNReal.inv_mul_cancel_left (ENNReal.coe_ne_zero.mpr hc) ENNReal.coe_ne_top]
  exact @hausdorff_one_image_mul M M G m gb H m hb A A id id c hc
    (image_id A) (image_id A) h₁ h₂

private theorem metricVolume_eq_of_clopen_scales (g h : SmoothMetric 1 M)
    (A : Set M) (hA : IsClopen A) (c d : ℝ≥0) (hc : c ≠ 0) (hd : d ≠ 0)
    (h₁ : ∀ p ∈ A, ∀ v, h.inner p v v = (c : ℝ) ^ 2 * g.inner p v v)
    (h₂ : ∀ p ∈ Aᶜ, ∀ v, h.inner p v v = (d : ℝ) ^ 2 * g.inner p v v)
    (heq : volumeOne g Aᶜ = volumeOne g A) :
    metricVolume h = (↑(c + d) : ℝ≥0∞) * volumeOne g A := by
  have hsplit : metricVolume h = volumeOne h A + volumeOne h Aᶜ := by
    letI := metricSpaceOf h
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    change Measure.hausdorffMeasure (↑(1 : ℕ) : ℝ) (univ : Set M) =
      Measure.hausdorffMeasure 1 A + Measure.hausdorffMeasure 1 Aᶜ
    rw [Nat.cast_one, ← union_compl_self A, measure_union disjoint_compl_right
      hA.compl.isOpen.measurableSet]
  rw [hsplit, volumeOne_clopen_scale g h A hA c hc h₁,
    volumeOne_clopen_scale g h Aᶜ hA.compl d hd h₂, heq, ENNReal.coe_add, add_mul]

end Volume

section Circles

private abbrev TwoCircles := Circle ⊕ Circle
private abbrev leftCircle : Set TwoCircles := range Sum.inl

private def circleInclusion (p : Circle) : ℂ := p

private def forgetComponent : TwoCircles → ℂ := Sum.elim circleInclusion circleInclusion

local instance : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'

private theorem forgetComponent_smooth :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ forgetComponent := by
  have h : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ circleInclusion :=
    contMDiff_coe_sphere (E := ℂ) (n := 1)
  exact h.sumElim h

private theorem forgetComponent_mfderiv_inl (p : Circle) :
    mfderiv (𝓡 1) 𝓘(ℝ, ℂ) forgetComponent (Sum.inl p) =
      mfderiv (𝓡 1) 𝓘(ℝ, ℂ) circleInclusion p := by
  have he := mfderiv_comp p
    (forgetComponent_smooth.mdifferentiableAt (by simp) (x := Sum.inl p))
    ((ContMDiff.inl (I := 𝓡 1) (n := 1)).mdifferentiableAt one_ne_zero (x := p))
  have hder : mfderiv (𝓡 1) (𝓡 1) (@Sum.inl Circle Circle) p =
      ContinuousLinearMap.id ℝ (Model 1) :=
    mfderiv_sumInl (p := Sum.inl p)
  rw [hder] at he
  change mfderiv (𝓡 1) 𝓘(ℝ, ℂ) circleInclusion p =
    mfderiv (𝓡 1) 𝓘(ℝ, ℂ) forgetComponent _ at he
  exact he.symm

private theorem forgetComponent_mfderiv_inr (p : Circle) :
    mfderiv (𝓡 1) 𝓘(ℝ, ℂ) forgetComponent (Sum.inr p) =
      mfderiv (𝓡 1) 𝓘(ℝ, ℂ) circleInclusion p := by
  have he := mfderiv_comp p
    (forgetComponent_smooth.mdifferentiableAt (by simp) (x := Sum.inr p))
    ((ContMDiff.inr (I := 𝓡 1) (n := 1)).mdifferentiableAt one_ne_zero (x := p))
  have hder : mfderiv (𝓡 1) (𝓡 1) (@Sum.inr Circle Circle) p =
      ContinuousLinearMap.id ℝ (Model 1) :=
    mfderiv_sumInr
  rw [hder] at he
  change mfderiv (𝓡 1) 𝓘(ℝ, ℂ) circleInclusion p =
    mfderiv (𝓡 1) 𝓘(ℝ, ℂ) forgetComponent _ at he
  exact he.symm

private theorem forgetComponent_mfderiv_injective (p : TwoCircles) :
    Function.Injective (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) forgetComponent p) := by
  cases p with
  | inl p =>
    rw [forgetComponent_mfderiv_inl]
    exact injective_mvfderiv_subtypeVal_sphere (n := 1) p
  | inr p =>
    rw [forgetComponent_mfderiv_inr]
    exact injective_mvfderiv_subtypeVal_sphere (n := 1) p

private noncomputable def baseMetric : SmoothMetric 1 TwoCircles :=
  inducedSmoothMetric forgetComponent forgetComponent_smooth forgetComponent_mfderiv_injective

private theorem baseMetric_swap :
    ∀ p v w, baseMetric.inner p v w =
      baseMetric.inner (Sum.swap p) (mfderiv (𝓡 1) (𝓡 1) Sum.swap p v)
        (mfderiv (𝓡 1) (𝓡 1) Sum.swap p w) := by
  intro p v w
  have hs : mfderiv (𝓡 1) (𝓡 1) (@Sum.swap Circle Circle) p =
      ContinuousLinearMap.id ℝ (Model 1) := mfderiv_sumSwap
  rw [hs]
  change baseMetric.inner p v w = baseMetric.inner (Sum.swap p) v w
  cases p <;> simp [baseMetric, inducedSmoothMetric, forgetComponent_mfderiv_inl,
    forgetComponent_mfderiv_inr] <;> rfl

private theorem leftCircle_conn : IsConnected leftCircle :=
  isConnected_range continuous_inl

private theorem rightCircle_conn : IsConnected leftCircleᶜ := by
  rw [show leftCircleᶜ = range (Sum.inr : Circle → TwoCircles) from compl_range_inl]
  exact isConnected_range continuous_inr

private theorem image_leftCircle (e : TwoCircles ≃ₜ TwoCircles) :
    e '' leftCircle = leftCircle ∨ e '' leftCircle = leftCircleᶜ := by
  have hA : IsClopen leftCircle := isClopen_range_inl
  have aux (B : Set TwoCircles) (hB : IsClopen B) (hBC : IsConnected B)
      (h : (e '' leftCircle ∩ B).Nonempty) : e '' leftCircle = B := by
    refine ((leftCircle_conn.image e e.continuous.continuousOn).isPreconnected.subset_isClopen hB h).antisymm ?_
    obtain ⟨q, ⟨p, hp, rfl⟩, hq⟩ := h
    have hinv : e.symm '' B ⊆ leftCircle :=
      (hBC.image e.symm e.symm.continuous.continuousOn).isPreconnected.subset_isClopen hA
        ⟨p, ⟨e p, hq, e.symm_apply_apply p⟩, hp⟩
    intro y hy
    exact ⟨e.symm y, hinv ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩
  by_cases h : (e '' leftCircle ∩ leftCircle).Nonempty
  · exact Or.inl (aux _ hA leftCircle_conn h)
  · exact Or.inr (aux _ hA.compl rightCircle_conn
      ⟨e (Sum.inl 1), ⟨Sum.inl 1, ⟨1, rfl⟩, rfl⟩, fun he => h
        ⟨e (Sum.inl 1), ⟨Sum.inl 1, ⟨1, rfl⟩, rfl⟩, he⟩⟩)

private noncomputable abbrev swapCircles : TwoCircles ≃ₜ TwoCircles := Homeomorph.sumComm Circle Circle

private theorem swapCircles_image : swapCircles '' leftCircle = leftCircleᶜ := by
  rw [show leftCircleᶜ = range (Sum.inr : Circle → TwoCircles) from compl_range_inl,
    ← range_comp]
  rfl

private theorem baseVolume_symm : volumeOne baseMetric leftCircleᶜ = volumeOne baseMetric leftCircle := by
  letI := metricSpaceOf baseMetric
  letI : MeasurableSpace TwoCircles := borel TwoCircles
  letI : BorelSpace TwoCircles := ⟨rfl⟩
  have hIso : Isometry swapCircles :=
    edist_metricSpaceOf_eq_of_isometric baseMetric baseMetric swapCircles
      ContMDiff.swap ContMDiff.swap baseMetric_swap
  simpa only [swapCircles_image, volumeOne] using
    hIso.hausdorffMeasure_image (d := 1) (Or.inl zero_le_one) leftCircle

private theorem baseDiameter_symm : diameterOf baseMetric leftCircleᶜ = diameterOf baseMetric leftCircle := by
  letI := metricSpaceOf baseMetric
  have hIso : Isometry swapCircles :=
    edist_metricSpaceOf_eq_of_isometric baseMetric baseMetric swapCircles
      ContMDiff.swap ContMDiff.swap baseMetric_swap
  simpa only [swapCircles_image, diameterOf] using hIso.ediam_image leftCircle

private theorem baseDiameter_pos : diameterOf baseMetric leftCircle ≠ 0 := by
  letI := metricSpaceOf baseMetric
  have h := Metric.edist_le_ediam_of_mem (s := leftCircle)
    (mem_range_self (1 : Circle)) (mem_range_self (-1 : Circle))
  intro hz
  change Metric.ediam leftCircle = 0 at hz
  rw [hz, nonpos_iff_eq_zero, edist_eq_zero] at h
  have hcontra := congrArg (fun p : Circle => (p : ℂ)) (Sum.inl.inj h)
  norm_num at hcontra

private theorem baseDiameter_finite : diameterOf baseMetric leftCircle ≠ (⊤ : ℝ≥0∞) :=
  diameterOf_ne_top baseMetric (isCompact_range continuous_inl) leftCircle_conn

private def lscale (t : Time) : ℝ≥0 := ⟨1 + (t : ℝ), by linarith [t.2.1]⟩
private def rscale (t : Time) : ℝ≥0 := ⟨4 - (t : ℝ), by linarith [t.2.2]⟩

private theorem lscale_pos (t : Time) : 0 < (lscale t : ℝ) := by
  change 0 < 1 + (t : ℝ)
  linarith [t.2.1]

private theorem rscale_pos (t : Time) : 0 < (rscale t : ℝ) := by
  change 0 < 4 - (t : ℝ)
  linarith [t.2.2]

private noncomputable def coeff (t : Time) : TwoCircles → ℝ :=
  Sum.elim (fun _ => (lscale t : ℝ) ^ 2) (fun _ => (rscale t : ℝ) ^ 2)

private theorem coeff_pos (t : Time) (p : TwoCircles) : 0 < coeff t p := by
  cases p
  · exact pow_pos (lscale_pos t) _
  · exact pow_pos (rscale_pos t) _

private theorem coeff_smooth (t : Time) : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (coeff t) :=
  contMDiff_const.sumElim contMDiff_const

private noncomputable def metricFamily (t : Time) : SmoothMetric 1 TwoCircles :=
  scaleSmoothMetric baseMetric (coeff t) (coeff_smooth t) (coeff_pos t)

private theorem metricFamily_left (t : Time) (p : TwoCircles) (hp : p ∈ leftCircle) :
    ∀ v w, (metricFamily t).inner p v w = (lscale t : ℝ)^2 * baseMetric.inner p v w := by
  obtain ⟨q, rfl⟩ := hp
  intro v w
  rfl

private theorem metricFamily_right (t : Time) (p : TwoCircles) (hp : p ∈ leftCircleᶜ) :
    ∀ v w, (metricFamily t).inner p v w = (rscale t : ℝ)^2 * baseMetric.inner p v w := by
  rw [show leftCircleᶜ = range (Sum.inr : Circle → TwoCircles) from compl_range_inl] at hp
  obtain ⟨q, rfl⟩ := hp
  intro v w
  rfl

private theorem metricFamily_volume (t : Time) :
    metricVolume (metricFamily t) = 5 * volumeOne baseMetric leftCircle := by
  have hsum : lscale t + rscale t = 5 := by
    apply NNReal.eq
    change (1 + (t : ℝ)) + (4 - (t : ℝ)) = 5
    ring
  rw [metricVolume_eq_of_clopen_scales baseMetric (metricFamily t) leftCircle isClopen_range_inl
    (lscale t) (rscale t) (by exact_mod_cast (lscale_pos t).ne')
    (by exact_mod_cast (rscale_pos t).ne')
    (fun p hp v => metricFamily_left t p hp v v)
    (fun p hp v => metricFamily_right t p hp v v) baseVolume_symm, hsum]
  norm_num

-- An isometry would take the left circle onto one whole component.
private theorem familyNotIsometric (s t : Time) (hst : s ≠ t) :
    ¬ isometricMetrics (metricFamily s) (metricFamily t) := by
  rintro ⟨e, he, he', hinner⟩
  have hi : @Isometry TwoCircles TwoCircles (metricSpaceOf (metricFamily s)).toPseudoEMetricSpace
      (metricSpaceOf (metricFamily t)).toPseudoEMetricSpace e :=
    edist_metricSpaceOf_eq_of_isometric _ _ e he he' hinner
  have hd := @Isometry.ediam_image TwoCircles TwoCircles
    (metricSpaceOf (metricFamily s)).toPseudoEMetricSpace
    (metricSpaceOf (metricFamily t)).toPseudoEMetricSpace e hi leftCircle
  change diameterOf (metricFamily t) (e '' leftCircle) = diameterOf (metricFamily s) leftCircle at hd
  have hinj {a b : ℝ≥0} (hab : ↑a * diameterOf baseMetric leftCircle =
      ↑b * diameterOf baseMetric leftCircle) : (a : ℝ) = (b : ℝ) := by
    have hab' := congrArg ENNReal.toReal hab
    simp only [ENNReal.toReal_mul, ENNReal.coe_toReal] at hab'
    exact mul_right_cancel₀ (ENNReal.toReal_ne_zero.mpr ⟨baseDiameter_pos, baseDiameter_finite⟩) hab'
  have dl (u : Time) : diameterOf (metricFamily u) leftCircle =
      ↑(lscale u) * diameterOf baseMetric leftCircle :=
    diameterOf_clopen_scale _ _ _ isClopen_range_inl (lscale u)
      (by exact_mod_cast (lscale_pos u).ne') (fun p hp v => metricFamily_left u p hp v v)
  have dr (u : Time) : diameterOf (metricFamily u) leftCircleᶜ =
      ↑(rscale u) * diameterOf baseMetric leftCircle := by
    rw [diameterOf_clopen_scale _ _ _ isClopen_range_inl.compl (rscale u)
      (by exact_mod_cast (rscale_pos u).ne') (fun p hp v => metricFamily_right u p hp v v),
      baseDiameter_symm]
  rcases image_leftCircle e with h | h
  · rw [h, dl, dl] at hd
    have hreal := hinj hd
    change 1 + (t : ℝ) = 1 + (s : ℝ) at hreal
    exact hst (Subtype.ext (by linarith))
  · rw [h, dr, dl] at hd
    have hreal := hinj hd
    change 4 - (t : ℝ) = 1 + (s : ℝ) at hreal
    linarith [s.2.2, t.2.2]

private theorem requestedFamily_metricFamily : requestedFamily metricFamily := by
  refine ⟨?_, ⟨0, fun t p => scalar_one _ _⟩, ?_,
    fun s t => (metricFamily_volume s).trans (metricFamily_volume t).symm,
    familyNotIsometric⟩
  · exact smoothTopologyPath_of_clopen_scaling baseMetric metricFamily isClopen_range_inl
      ((continuous_const.add continuous_subtype_val).pow 2)
      ((continuous_const.sub continuous_subtype_val).pow 2)
      metricFamily_left metricFamily_right
  · intro s t
    refine ⟨fun p => coeff t p / coeff s p,
      (coeff_smooth t).div₀ (coeff_smooth s) (fun p => (coeff_pos s p).ne'), ?_⟩
    intro p
    refine ⟨div_pos (coeff_pos t p) (coeff_pos s p), ?_⟩
    intro v w
    change coeff t p * baseMetric.inner p v w =
      (coeff t p / coeff s p) * (coeff s p * baseMetric.inner p v w)
    rw [← mul_assoc, div_mul_cancel₀ _ (coeff_pos s p).ne']

end Circles

end OMA.S_mo_190581


theorem OMA.solution : type_of% @OMA.S_mo_190581.main := by
  open OMA.S_mo_190581 in
  exact ⟨1, TwoCircles, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, metricFamily, requestedFamily_metricFamily⟩
