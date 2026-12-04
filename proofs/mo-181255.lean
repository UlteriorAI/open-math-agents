import OMAStatements.S_mo_181255

-- Problem: Dimension of the sum of images of transpose
-- Upstream: formal-conjectures statements/mo-181255.lean:0 (declaration OMA.S_mo_181255.main)
-- Credit: @UlteriorAI (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.S_mo_181255
open scoped BigOperators
open Matrix
open Classical

variable {K : Type} [Field K] [Fintype K] {n : ℕ}

private theorem card_ker_mul_pow {V W : Type} [AddCommGroup V] [Module K V]
    [Fintype V] [FiniteDimensional K V] [AddCommGroup W] [Module K W]
    (f : V →ₗ[K] W) [Fintype {v // f v = 0}] :
    Fintype.card {v // f v = 0} * Fintype.card K ^ Module.finrank K f.range =
      Fintype.card K ^ Module.finrank K V := by
  classical
  let : Fintype f.ker := Fintype.ofFinite _
  have hcard : Fintype.card {v // f v = 0} = Fintype.card f.ker :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun _ => LinearMap.mem_ker.symm)
  rw [hcard, Module.card_eq_pow_finrank (K := K), ← pow_add, add_comm,
    f.finrank_range_add_finrank_ker]

private def columnForm {ι : Type} [Fintype ι] (v : ι → K) : (ι → K) →ₗ[K] K :=
  ∑ i, v i • LinearMap.proj i

omit [Fintype K] in
private theorem columnForm_apply {ι : Type} [Fintype ι] (v a : ι → K) :
    columnForm v a = ∑ i, v i * a i := by
  simp [columnForm, LinearMap.sum_apply]

omit [Fintype K] in
private theorem columnForm_rank {ι : Type} [Fintype ι] (v : ι → K) :
    Module.finrank K (columnForm v).range = if ∃ i, v i ≠ 0 then 1 else 0 := by
  classical
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    have hs : Function.Surjective (columnForm v) := by
      intro z
      refine ⟨Pi.single i (z / v i), ?_⟩
      rw [columnForm_apply, Finset.sum_eq_single i]
      · simp [hi, mul_div_cancel₀]
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj]
      · simp
    rw [LinearMap.range_eq_top.mpr hs]
    simp
  · have hz : columnForm v = 0 := by
      ext a
      have hv (i : ι) : v i = 0 := by
        by_contra hne
        exact h ⟨i, hne⟩
      simp [columnForm_apply, hv]
    rw [hz, LinearMap.range_zero, finrank_bot]

private noncomputable def weightSupport (v : Fin n → K) : Finset (Fin n) :=
  Finset.univ.filter fun i => v i ≠ 0

omit [Fintype K] in
private theorem mem_weightSupport (v : Fin n → K) (i : Fin n) :
    i ∈ weightSupport v ↔ v i ≠ 0 := by simp [weightSupport]

private theorem card_support_fiber (S : Finset (Fin n)) :
    Fintype.card {v : Fin n → K // weightSupport v = S} =
      (Fintype.card K - 1) ^ S.card := by
  classical
  have h (v : Fin n → K) : weightSupport v = S ↔ ∀ i, (v i ≠ 0 ↔ i ∈ S) := by
    simp only [Finset.ext_iff, mem_weightSupport]
  rw [Fintype.card_congr (Equiv.subtypeEquivRight h),
    Fintype.card_congr (Equiv.subtypePiEquivPi (p := fun (i : Fin n) (a : K) => a ≠ 0 ↔ i ∈ S)), Fintype.card_pi]
  have hfactor (i : Fin n) :
      Fintype.card {a : K // a ≠ 0 ↔ i ∈ S} =
        if i ∈ S then Fintype.card K - 1 else 1 := by
    by_cases hi : i ∈ S
    · simp only [hi, iff_true, if_true]
      rw [Fintype.card_subtype_compl (fun a : K => a = 0), Fintype.card_subtype_eq]
    · simp only [hi, iff_false, not_not, if_false, Fintype.card_subtype_eq]
  simp_rw [hfactor]
  rw [Finset.prod_ite]
  simp

private noncomputable def columnSize (E : Finset (Fin n × Fin n)) (j : Fin n) :=
  Fintype.card {i : Fin n // (i, j) ∈ E}

private theorem sum_columnSize (E : Finset (Fin n × Fin n)) :
    ∑ j, columnSize E j = E.card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro j _
  rw [columnSize]
  calc
    Fintype.card {i : Fin n // (i, j) ∈ E} =
        Fintype.card {p : Fin n × Fin n // p ∈ E ∧ p.2 = j} :=
      Fintype.card_congr {
        toFun := fun i => ⟨(i, j), i.property, rfl⟩
        invFun := fun ⟨⟨i, k⟩, hk, he⟩ => ⟨i, he ▸ hk⟩
        left_inv := fun _ => rfl
        right_inv := by rintro ⟨⟨i, k⟩, hk, rfl⟩; rfl }
    _ = _ := by
      rw [Fintype.card_subtype]
      congr 1
      ext p
      simp

private noncomputable def constrainedColumn {E : Finset (Fin n × Fin n)}
    (v : Fin n → K) (j : Fin n) : ({i : Fin n // (i, j) ∈ E} → K) →ₗ[K] K :=
  columnForm fun i => v i

private theorem card_constrainedColumn (E : Finset (Fin n × Fin n))
    (v : Fin n → K) (j : Fin n) :
    (Fintype.card {a // constrainedColumn (E := E) v j a = 0} : ℚ) =
      (Fintype.card K : ℚ) ^ columnSize E j /
      (Fintype.card K : ℚ) ^ (if j ∈ rowNeighbors E (weightSupport v) then 1 else 0) := by
  classical
  have hactive : (∃ i : {i : Fin n // (i, j) ∈ E}, v i ≠ 0) ↔
      j ∈ rowNeighbors E (weightSupport v) := by
    simp only [rowNeighbors, Finset.mem_filter, Finset.mem_univ, true_and, mem_weightSupport]
    exact ⟨fun ⟨i, hi⟩ => ⟨i, hi, i.property⟩, fun ⟨i, hi, he⟩ => ⟨⟨i, he⟩, hi⟩⟩
  have h := card_ker_mul_pow (constrainedColumn (E := E) v j)
  rw [constrainedColumn, columnForm_rank, if_congr hactive rfl rfl,
    Module.finrank_fintype_fun_eq_card] at h
  apply (eq_div_iff (by positivity)).2
  exact_mod_cast h

private def annihilates {E : Finset (Fin n × Fin n)}
    (v : Fin n → K) (A : PatternMatrices K E) : Prop :=
  ∀ j, constrainedColumn v j (A j) = 0

private theorem count_anns (E : Finset (Fin n × Fin n)) (v : Fin n → K) :
    (Fintype.card {A : PatternMatrices K E // annihilates v A} : ℚ) =
      (Fintype.card K : ℚ) ^ E.card /
        (Fintype.card K : ℚ) ^ (rowNeighbors E (weightSupport v)).card := by
  classical
  have hcard : Fintype.card {A : PatternMatrices K E // annihilates v A} =
      Fintype.card ((j : Fin n) → {a // constrainedColumn (E := E) v j a = 0}) :=
    Fintype.card_congr (Equiv.subtypePiEquivPi (p := fun j a =>
      constrainedColumn (E := E) v j a = 0))
  rw [hcard, Fintype.card_pi, Nat.cast_prod]
  simp_rw [card_constrainedColumn]
  rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, sum_columnSize,
    Finset.prod_pow_eq_pow_sum, Finset.sum_boole]
  simp

omit [Fintype K] in
private theorem col_apply {E : Finset (Fin n × Fin n)} (v : Fin n → K)
    (A : PatternMatrices K E) (j : Fin n) :
    (∑ i, toMatrix A i j * v i) = constrainedColumn v j (A j) := by
  classical
  rw [constrainedColumn, columnForm_apply]
  calc
    _ = ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i, j) ∈ E),
        v i * toMatrix A i j := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : (i, j) ∈ E <;> simp [toMatrix, hi, mul_comm]
    _ = ∑ i : {i : Fin n // (i, j) ∈ E}, v i * toMatrix A i j :=
      Finset.sum_subtype _ (by simp) _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      simp [toMatrix, i.property]

private theorem common_kernel {E : Finset (Fin n × Fin n)}
    (A B : PatternMatrices K E) (v : Fin n → K) :
    (Matrix.fromCols (toMatrix A) (toMatrix B))ᵀ.mulVecLin v = 0 ↔
      annihilates v A ∧ annihilates v B := by
  rw [funext_iff]
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Pi.zero_apply, Sum.forall, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr,
    col_apply, annihilates]

-- Rank-nullity turns each pair’s weight into a normalized left-kernel count.
private theorem card_common_kernel {E : Finset (Fin n × Fin n)} (A B : PatternMatrices K E) :
    1 / (Fintype.card K : ℚ) ^ (Matrix.fromCols (toMatrix A) (toMatrix B)).rank =
    (Fintype.card {v : Fin n → K // annihilates v A ∧ annihilates v B} : ℚ) /
      (Fintype.card K : ℚ) ^ n := by
  classical
  let M := Matrix.fromCols (toMatrix A) (toMatrix B)
  have h := card_ker_mul_pow Mᵀ.mulVecLin
  change _ * Fintype.card K ^ Mᵀ.rank = _ at h
  rw [Matrix.rank_transpose, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
    Fintype.card_congr (Equiv.subtypeEquivRight (common_kernel A B))] at h
  apply (div_eq_div_iff (by positivity) (by positivity)).2
  simpa only [one_mul, mul_one, mul_comm] using (show
    (Fintype.card {v : Fin n → K // annihilates v A ∧ annihilates v B} : ℚ) *
        (Fintype.card K : ℚ) ^ M.rank = (Fintype.card K : ℚ) ^ n by exact_mod_cast h).symm

private theorem sum_indicator {ι : Type} [Fintype ι] (p : ι → Prop)
    [DecidablePred p] :
    (∑ i, if p i then (1 : ℚ) else 0) = (Fintype.card {i // p i} : ℚ) := by
  rw [Finset.sum_boole, Fintype.card_subtype]

private theorem support_sum (E : Finset (Fin n × Fin n)) :
    (∑ v : Fin n → K, 1 / (Fintype.card K : ℚ) ^
      (2 * (rowNeighbors E (weightSupport v)).card)) = patternSum (Fintype.card K) E := by
  classical
  rw [← Fintype.sum_fiberwise weightSupport, patternSum]
  apply Finset.sum_congr rfl
  intro S _
  have hv (v : {v : Fin n → K // weightSupport v = S}) : weightSupport v.val = S :=
    v.property
  simp_rw [hv]
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, card_support_fiber, Nat.cast_pow,
    Nat.cast_sub (by exact Fintype.card_pos), Nat.cast_one, mul_one_div]

private theorem score_eq (E : Finset (Fin n × Fin n)) :
    score K E = (Fintype.card K : ℚ) ^ (2 * E.card) / (Fintype.card K : ℚ) ^ n *
      patternSum (Fintype.card K) E := by
  classical
  let q : ℚ := Fintype.card K
  unfold score
  simp_rw [card_common_kernel, ← Finset.sum_div, ← sum_indicator]
  rw [Finset.sum_comm (f := fun A B => ∑ v : Fin n → K,
    if annihilates v A ∧ annihilates v B then (1 : ℚ) else 0)]
  -- Move the vector sum outside the two matrix sums.
  simp_rw [Finset.sum_comm (f := fun A (v : Fin n → K) =>
    if annihilates v A ∧ annihilates v _ then (1 : ℚ) else 0)]
  rw [Finset.sum_comm]
  have hpair (v : Fin n → K) :
      (∑ B : PatternMatrices K E, ∑ A : PatternMatrices K E,
        if annihilates v A ∧ annihilates v B then (1 : ℚ) else 0) =
      (Fintype.card {A : PatternMatrices K E // annihilates v A} : ℚ) ^ 2 := by
    have term (A B : PatternMatrices K E) :
        (if annihilates v A ∧ annihilates v B then (1 : ℚ) else 0) =
          (if annihilates v A then (1 : ℚ) else 0) *
          (if annihilates v B then (1 : ℚ) else 0) := by
      by_cases hA : annihilates v A <;> by_cases hB : annihilates v B <;> simp [hA, hB]
    simp_rw [term, ← Finset.sum_mul, ← Finset.mul_sum, sum_indicator, pow_two]
  simp_rw [hpair, count_anns, div_pow, ← pow_mul, Nat.mul_comm _ 2]
  calc
    (∑ v : Fin n → K, q ^ (2 * E.card) / q ^ (2 * (rowNeighbors E (weightSupport v)).card)) /
        q ^ n =
      (q ^ (2 * E.card) * ∑ v : Fin n → K,
        1 / q ^ (2 * (rowNeighbors E (weightSupport v)).card)) / q ^ n := by
          rw [Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro v _
          rw [mul_one_div]
    _ = _ := by rw [support_sum]; ring


private theorem score_le_iff (E : Finset (Fin n × Fin n)) :
    score K (transposePattern E) ≤ score K E ↔
      patternSum (Fintype.card K) (transposePattern E) ≤ patternSum (Fintype.card K) E := by
  rw [score_eq, score_eq, show (transposePattern E).card = E.card from Finset.card_map _]
  exact mul_le_mul_iff_right₀ (by positivity)

private theorem transpose_missingRect (R C : Finset (Fin n)) :
    transposePattern (missingRect R C) = missingRect C R := by
  ext ⟨i, j⟩
  simp [transposePattern, Finset.mem_map_equiv, missingRect, or_comm]

private theorem rect_neighbors_of_subset {R C S : Finset (Fin n)}
    (hS : S.Nonempty) (hSR : S ⊆ R) : rowNeighbors (missingRect R C) S = Cᶜ := by
  ext j
  simp only [rowNeighbors, missingRect, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_compl]
  exact ⟨fun ⟨i, hi, hp⟩ => hp.resolve_left (fun hn => hn (hSR hi)),
    fun hj => let ⟨i, hi⟩ := hS; ⟨i, hi, Or.inr hj⟩⟩

private theorem rect_neighbors_of_not_subset {R C S : Finset (Fin n)} (h : ¬ S ⊆ R) :
    rowNeighbors (missingRect R C) S = Finset.univ := by
  classical
  obtain ⟨i, hi, hn⟩ : ∃ i ∈ S, i ∉ R := by simpa [Finset.subset_iff] using h
  ext j
  simp only [rowNeighbors, missingRect, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  exact ⟨i, hi, Or.inl hn⟩

private theorem sum_powerset_weight (q : ℚ) (R : Finset (Fin n)) :
    ∑ S ∈ R.powerset, (q - 1) ^ S.card = q ^ R.card := by
  simpa using (Finset.prod_add (fun _ : Fin n => q - 1) (fun _ => (1 : ℚ)) R).symm

private theorem pattern_sum_rect (q : ℕ) (hq : (0 : ℚ) < q) (R C : Finset (Fin n)) :
    (q : ℚ) ^ (2 * n) * patternSum q (missingRect R C) =
      (q : ℚ) ^ n + ((q : ℚ) ^ R.card - 1) * ((q : ℚ) ^ (2 * C.card) - 1) +
        (q : ℚ) ^ (2 * n) - 1 := by
  classical
  let x : ℚ := q
  have hx : x ≠ 0 := ne_of_gt hq
  let D := x ^ (2 * n)
  let c := x ^ (2 * C.card)
  let w := fun S : Finset (Fin n) => (x - 1) ^ S.card
  -- Start with the full-neighborhood contribution, then correct subsets of R and the empty set.
  have hterm (S : Finset (Fin n)) :
      D * (w S / x ^ (2 * (rowNeighbors (missingRect R C) S).card)) =
        w S + (if S ⊆ R then w S * (c - 1) else 0) + (if S = ∅ then D - c else 0) := by
    by_cases hS : S = ∅
    · subst S
      have he : rowNeighbors (missingRect R C) ∅ = ∅ := by ext; simp [rowNeighbors]
      simp [he, w]
    · by_cases hSR : S ⊆ R
      · have hc : C.card ≤ n := by simpa using C.card_le_univ
        have he : 2 * (n - C.card) + 2 * C.card = 2 * n := by omega
        have hD : D = x ^ (2 * (n - C.card)) * c := by
          dsimp [D, c]
          rw [← pow_add, he]
        rw [rect_neighbors_of_subset (Finset.nonempty_iff_ne_empty.mpr hS) hSR,
          Finset.card_compl, Fintype.card_fin, if_pos hSR, if_neg hS, hD]
        field_simp
        ring
      · rw [rect_neighbors_of_not_subset hSR, Finset.card_univ, Fintype.card_fin,
          if_neg hSR, if_neg hS]
        dsimp [D]
        field_simp
        ring
  have htotal : ∑ S : Finset (Fin n), w S = x ^ n := by
    have he : (Finset.univ : Finset (Fin n)).powerset = Finset.univ := by ext; simp
    simpa [w, he] using sum_powerset_weight x (Finset.univ : Finset (Fin n))
  have hsub : (∑ S : Finset (Fin n), if S ⊆ R then w S * (c - 1) else 0) =
      x ^ R.card * (c - 1) := by
    have he : Finset.univ.filter (fun S : Finset (Fin n) => S ⊆ R) = R.powerset := by
      ext
      simp
    rw [← Finset.sum_filter, he, ← Finset.sum_mul, sum_powerset_weight x R]
  change D * (∑ S : Finset (Fin n), w S / x ^ (2 * (rowNeighbors (missingRect R C) S).card)) =
    x ^ n + (x ^ R.card - 1) * (c - 1) + D - 1
  rw [Finset.mul_sum]
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [htotal, hsub]
  simp
  ring

private theorem rect_pattern_le_iff (q : ℕ) (hq : (1 : ℚ) < q) (R C : Finset (Fin n))
    (hR : R.Nonempty) (hC : C.Nonempty) :
    patternSum q (missingRect C R) ≤ patternSum q (missingRect R C) ↔ R.card ≤ C.card := by
  let x : ℚ := q
  have hx : 0 < x := lt_trans zero_lt_one hq
  have hD : 0 < x ^ (2 * n) := pow_pos hx _
  have hr : 0 < x ^ R.card - 1 :=
    sub_pos.mpr (one_lt_pow₀ hq (Finset.card_pos.mpr hR).ne')
  have hc : 0 < x ^ C.card - 1 :=
    sub_pos.mpr (one_lt_pow₀ hq (Finset.card_pos.mpr hC).ne')
  have hd :
      x ^ (2 * n) * patternSum q (missingRect R C) -
        x ^ (2 * n) * patternSum q (missingRect C R) =
      ((x ^ R.card - 1) * (x ^ C.card - 1)) * (x ^ C.card - x ^ R.card) := by
    rw [pattern_sum_rect q hx R C, pattern_sum_rect q hx C R]
    change x ^ n + (x ^ R.card - 1) * (x ^ (2 * C.card) - 1) + x ^ (2 * n) - 1 -
      (x ^ n + (x ^ C.card - 1) * (x ^ (2 * R.card) - 1) + x ^ (2 * n) - 1) = _
    rw [Nat.mul_comm 2 C.card, Nat.mul_comm 2 R.card, pow_mul, pow_mul]
    ring
  rw [← mul_le_mul_iff_right₀ hD, ← sub_nonneg, hd]
  have hp := mul_pos hr hc
  rw [← mul_zero ((x ^ R.card - 1) * (x ^ C.card - 1)),
    mul_le_mul_iff_right₀ hp, sub_nonneg]
  exact (pow_right_strictMono₀ hq).le_iff_le

end OMA.S_mo_181255

open OMA.S_mo_181255 in
theorem OMA.solution : type_of% @OMA.S_mo_181255.main := by
  intro K _ _ n
  refine ⟨fun E => ⟨score_eq E, score_le_iff E⟩, ?_⟩
  intro R C hR hC
  rw [score_le_iff, transpose_missingRect]
  exact rect_pattern_le_iff _ (by exact_mod_cast Fintype.one_lt_card (α := K)) R C hR hC
