import OMAStatements.S_mo_103990

-- Problem: An $L^{\infty}$ version of principal component analysis?
-- Upstream: formal-conjectures statements/mo-103990.lean:0 (declaration OMA.S_mo_103990.main)
-- Credit: @UlteriorAI (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

noncomputable section

open scoped BigOperators
open OMA.S_mo_103990

private theorem trace_eq_basis_sum {k : ℕ} (b : OrthonormalBasis (Fin k) ℝ (Space k))
    (A : Space k →ₗ[ℝ] Space k) (U : Space k ≃ₗᵢ[ℝ] Space k) :
    LinearMap.trace ℝ (Space k) (U.toLinearEquiv.toLinearMap.adjoint.comp A) =
      ∑ i, inner ℝ (U (b i)) (A (b i)) := by
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
    OrthonormalBasis.coe_toBasis, LinearMap.comp_apply, LinearMap.adjoint_inner_right,
    LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv]

-- Orthogonal Procrustes: evaluate the trace in an eigenbasis of A* A.
private theorem procrustes {k : ℕ} (A : Space k →ₗ[ℝ] Space k)
    (b₀ : OrthonormalBasis (Fin k) ℝ (Space k)) :
    (∀ U : Space k ≃ₗᵢ[ℝ] Space k,
      (∑ i, inner ℝ (U (b₀ i)) (A (b₀ i))) ≤ ∑ i : Fin k, A.singularValues i.val) ∧
    (∃ U : Space k ≃ₗᵢ[ℝ] Space k,
      (∑ i, inner ℝ (U (b₀ i)) (A (b₀ i))) = ∑ i : Fin k, A.singularValues i.val) := by
  classical
  have hd : Module.finrank ℝ (Space k) = k := finrank_euclideanSpace_fin
  let b := A.isSymmetric_adjoint_comp_self.eigenvectorBasis hd
  let σ (i : Fin k) : ℝ := A.singularValues i.val
  have hσ (i : Fin k) : 0 ≤ σ i := A.singularValues_nonneg _
  have hgram (i j : Fin k) :
      inner ℝ (A (b i)) (A (b j)) = σ j ^ 2 * (if i = j then 1 else 0) := by
    rw [← A.adjoint_inner_right, ← LinearMap.comp_apply]
    rw [show (A.adjoint.comp A) (b j) = σ j ^ 2 • b j by
      simpa only [b, σ, A.sq_singularValues_fin hd, RCLike.ofReal_real_eq_id, id_eq] using
        A.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis hd j]
    rw [real_inner_smul_right, b.inner_eq_ite]
  have hnorm (i : Fin k) : ‖A (b i)‖ = σ i := by
    have hsq := hgram i i
    rw [real_inner_self_eq_norm_sq, if_pos rfl, mul_one] at hsq
    exact (sq_eq_sq₀ (norm_nonneg _) (hσ i)).mp hsq
  have hsum (U : Space k ≃ₗᵢ[ℝ] Space k) :
      (∑ i, inner ℝ (U (b₀ i)) (A (b₀ i))) = ∑ i, inner ℝ (U (b i)) (A (b i)) := by
    rw [← trace_eq_basis_sum b₀, ← trace_eq_basis_sum b]
  refine ⟨fun U => ?_, ?_⟩
  · rw [hsum]
    exact Finset.sum_le_sum fun i _ => by
      simpa only [LinearIsometryEquiv.norm_map, b.norm_eq_one, one_mul, hnorm] using
        real_inner_le_norm (U (b i)) (A (b i))
  -- Extend the normalized nonzero images to cover the zero singular values too.
  let s : Set (Fin k) := {i | σ i ≠ 0}
  let v (i : Fin k) : Space k := (σ i)⁻¹ • A (b i)
  have hv : Orthonormal ℝ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro i j
    change inner ℝ (v i.val) (v j.val) = if i = j then 1 else 0
    simp only [v, real_inner_smul_left, real_inner_smul_right, hgram]
    by_cases hij : i = j
    · subst j
      rw [if_pos rfl, if_pos rfl, mul_one]
      have hi : σ i.val ≠ 0 := i.property
      field_simp
    · rw [if_neg hij, if_neg (fun h => hij (Subtype.ext h))]
      simp
  obtain ⟨d, hdv⟩ := hv.exists_orthonormalBasis_extension_of_card_eq
    (hd.trans (Fintype.card_fin k).symm)
  let U := b.equiv d (Equiv.refl (Fin k))
  refine ⟨U, ?_⟩
  rw [hsum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hU : U (b i) = d i := b.equiv_apply_basis d (Equiv.refl _) i
  rw [hU]
  by_cases hi : σ i = 0
  · have hz : A (b i) = 0 := norm_eq_zero.mp ((hnorm i).trans hi)
    rw [hz, inner_zero_right]
    exact hi.symm
  · rw [hdv i hi]
    change inner ℝ ((σ i)⁻¹ • A (b i)) (A (b i)) = σ i
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hnorm]
    field_simp

private theorem selected_objective {k n : ℕ} (a : Fin (n+1) → Space k) (w : Fin k → ℝ)
    (c : Choice k n) (U : Space k ≃ₗᵢ[ℝ] Space k) :
    (∑ i, inner ℝ (U (EuclideanSpace.basisFun (Fin k) ℝ i))
      (selectedMap a w c (EuclideanSpace.basisFun (Fin k) ℝ i))) =
    ∑ i, (if (c i).2 then w i else -w i) *
      inner ℝ (U (EuclideanSpace.basisFun (Fin k) ℝ i)) (a (c i).1) := by
  simp only [selectedMap, ← OrthonormalBasis.coe_toBasis, Module.Basis.constr_basis,
    vector, real_inner_smul_right]

theorem OMA.solution : type_of% @OMA.S_mo_103990.main := by
  classical
  intro k n a w hw
  let b := EuclideanSpace.basisFun (Fin k) ℝ
  let f (U : Space k ≃ₗᵢ[ℝ] Space k) (i : Fin k) (j : Fin (n+1)) :=
    inner ℝ (U (b i)) (a j)
  let L (c : Choice k n) (U : Space k ≃ₗᵢ[ℝ] Space k) :=
    ∑ i, inner ℝ (U (b i)) (selectedMap a w c (b i))
  let N (c : Choice k n) := ∑ i : Fin k, (selectedMap a w c).singularValues i.val
  let M := Finset.univ.sup' Finset.univ_nonempty N
  change IsGreatest (Set.range (score a w)) M
  have hLle (c : Choice k n) (U : Space k ≃ₗᵢ[ℝ] Space k) : L c U ≤ score a w U := by
    unfold L score
    rw [selected_objective]
    refine Finset.sum_le_sum fun i _ => ?_
    have h := (le_abs_self (f U i (c i).1)).trans
      (Finset.le_sup' (fun j => |f U i j|) (Finset.mem_univ (c i).1))
    have h' := (neg_le_abs (f U i (c i).1)).trans
      (Finset.le_sup' (fun j => |f U i j|) (Finset.mem_univ (c i).1))
    change (if (c i).2 then w i else -w i) * f U i (c i).1 ≤
      w i * Finset.univ.sup' Finset.univ_nonempty (fun j => |f U i j|)
    split
    · exact mul_le_mul_of_nonneg_left h (hw i)
    · rw [neg_mul, ← mul_neg]
      exact mul_le_mul_of_nonneg_left h' (hw i)
  have hchoose (U : Space k ≃ₗᵢ[ℝ] Space k) :
      ∃ c : Choice k n, L c U = score a w U := by
    have hrow (i : Fin k) : ∃ j : Fin (n+1),
        Finset.univ.sup' Finset.univ_nonempty (fun j => |f U i j|) = |f U i j| := by
      obtain ⟨j, _, hj⟩ :=
        Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j => |f U i j|)
      exact ⟨j, hj⟩
    choose j hj using hrow
    let c : Choice k n := fun i => (j i, decide (0 ≤ f U i (j i)))
    refine ⟨c, ?_⟩
    unfold L score
    rw [selected_objective]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (if decide (0 ≤ f U i (j i)) = true then w i else -w i) * f U i (j i) =
      w i * Finset.univ.sup' Finset.univ_nonempty (fun j => |f U i j|)
    rw [hj i]
    by_cases hi : 0 ≤ f U i (j i)
    · simp [hi, abs_of_nonneg hi]
    · simp [hi, abs_of_neg (lt_of_not_ge hi)]
  have hupper (U : Space k ≃ₗᵢ[ℝ] Space k) : score a w U ≤ M := by
    obtain ⟨c, hc⟩ := hchoose U
    rw [← hc]
    exact ((procrustes (selectedMap a w c) b).1 U).trans
      (Finset.le_sup' N (Finset.mem_univ c))
  obtain ⟨c, _, hc⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty N
  obtain ⟨U, hU⟩ := (procrustes (selectedMap a w c) b).2
  have heq : score a w U = M := le_antisymm (hupper U) (by
    calc
      M = N c := hc
      _ = L c U := hU.symm
      _ ≤ score a w U := hLle c U)
  refine ⟨⟨U, heq⟩, ?_⟩
  rintro _ ⟨V, rfl⟩
  exact hupper V
