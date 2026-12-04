import OMAStatements.S_mo_13437

-- Problem: Hilbert subspaces of indefinite inner product spaces
-- Source: https://mathoverflow.net/questions/13437
-- Credit: @UlteriorAI. The prior conditional construction was recorded by
-- fleet worker 4, building on the countable-support model suggested by rothsa.

namespace OMA.Mo13437

open Cardinal Filter Topology
open scoped BigOperators Matrix

noncomputable section

abbrev Level := (ℵ₁ : Cardinal.{0}).ord.ToType

private instance : Nonempty Level := Ordinal.nonempty_toType_iff.mpr (fun h =>
  (Cardinal.aleph_pos (1 : Ordinal.{0})).ne' (Cardinal.ord_eq_zero.mp h))
abbrev Index := Level × Set ℝ
abbrev Code := ℕ → Index × ℤ
abbrev Space := Index →₀ ℝ

private theorem large : #ℝ < #(Set ℝ) := by
  rw [Cardinal.mk_set]
  exact Cardinal.cantor _

private theorem code_card : #Code ≤ #(Set ℝ) := by
  have hl := large
  rw [Cardinal.mk_real] at hl
  have hω : ℵ₁ ≤ #(Set ℝ) := Cardinal.aleph_one_le_continuum.trans hl.le
  have hc : ℵ₀ ≤ #(Set ℝ) := Cardinal.aleph0_lt_aleph_one.le.trans hω
  have hi : #Index ≤ #(Set ℝ) := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_ord_toType]
    exact (mul_le_mul' hω le_rfl).trans_eq (Cardinal.mul_eq_self hc)
  have hp : #(Index × ℤ) ≤ #(Set ℝ) := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_int]
    exact (mul_le_mul' hi hc).trans_eq (Cardinal.mul_eq_self hc)
  rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_nat]
  refine (Cardinal.power_le_power_right hp).trans_eq ?_
  rw [Cardinal.mk_set, ← Cardinal.power_mul, Cardinal.mk_real, Cardinal.continuum_mul_aleph0]

private def encode : Code ↪ Set ℝ :=
  Classical.choice ((Cardinal.le_def _ _).mp code_card)

private def decode (s : Set ℝ) : Code := Function.invFun encode s

private theorem exists_level (s : ℕ → Level) : ∃ a, ∀ n, s n < a := by
  by_contra! h
  have hcof : IsCofinal (Set.range s) := fun a => by
    obtain ⟨n, hn⟩ := h a
    exact ⟨s n, Set.mem_range_self n, hn⟩
  have hc := (Order.cof_le hcof).trans Cardinal.mk_range_le
  rw [Ordinal.cof_toType, Cardinal.isRegular_aleph_one.cof_ord, Cardinal.mk_nat] at hc
  exact Cardinal.aleph0_lt_aleph_one.not_ge hc

private def value (s : Set ℝ) (i : Index) : ℤ :=
  by
    classical
    exact if h : ∃ n, (decode s n).1 = i then (decode s (Classical.choose h)).2 else 0

-- The later level specifies the value of a pair. Every countable set of levels
-- has a strict upper bound, so the matrix realizes every integer test on that set.
private def entry (i j : Index) : ℤ :=
  if i.1 < j.1 then value j.2 i
  else if j.1 < i.1 then value i.2 j else 0

private theorem entry_symm (i j : Index) : entry i j = entry j i := by
  rcases lt_trichotomy i.1 j.1 with h | h | h
  · simp [entry, h, h.asymm]
  · simp [entry, h]
  · simp [entry, h, h.asymm]

private theorem extend_entry {S : Set Index} (hS : S.Countable) (q : Index → ℤ) :
    ∃ j, ∀ i ∈ S, entry i j = q i := by
  classical
  by_cases hn : S.Nonempty
  · obtain ⟨s, hs⟩ := hS.exists_surjective hn
    let c : Code := fun n => ((s n).val, q (s n).val)
    obtain ⟨a, ha⟩ := exists_level (fun n => (s n).val.1)
    have hd : decode (encode c) = c := Function.leftInverse_invFun encode.injective c
    refine ⟨(a, encode c), ?_⟩
    intro i hi
    obtain ⟨n, hn⟩ := hs ⟨i, hi⟩
    have he : ∃ m, (decode (encode c) m).1 = i := by
      exact ⟨n, by simpa [hd, c] using congrArg Subtype.val hn⟩
    have hh : i.1 < a := by
      simpa [hn] using ha n
    have hchosen := Classical.choose_spec he
    simp only [entry, hh, if_true]
    rw [value, dif_pos he]
    simp only [hd, c] at hchosen ⊢
    rw [hchosen]
  · exact ⟨Classical.choice (show Nonempty Index from inferInstance), fun i hi => (hn ⟨i, hi⟩).elim⟩

private def B : LinearMap.BilinForm ℝ Space :=
  Finsupp.linearCombination ℝ
    (fun i => Finsupp.linearCombination ℝ (fun j => (entry i j : ℝ)))

private theorem B_sum (x y : Space) :
    B x y = ∑ i ∈ x.support, x i * B (Finsupp.single i 1) y := by
  classical
  simp [B, Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul]

private theorem B_single (i j : Index) :
    B (Finsupp.single i 1) (Finsupp.single j 1) = (entry i j : ℝ) := by
  classical
  simp [B]

private theorem B_single_sum (i : Index) (y : Space) :
    B (Finsupp.single i 1) y = ∑ j ∈ y.support, y j * (entry i j : ℝ) := by
  classical
  simp [B, Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul]

private theorem B_symm : B.IsSymm := by
  constructor
  intro x y
  rw [B_sum x y, B_sum y x]
  simp_rw [B_single_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [entry_symm i j]
  ring

private theorem B_test {S : Set Index} (hS : S.Countable) (q : Index → ℤ) :
    ∃ y : Space, ∀ x : Space, (↑x.support : Set Index) ⊆ S →
      B x y = ∑ i ∈ x.support, x i * (q i : ℝ) := by
  obtain ⟨j, hj⟩ := extend_entry hS q
  refine ⟨Finsupp.single j 1, fun x hx => ?_⟩
  rw [B_sum]
  exact Finset.sum_congr rfl (fun i hi => by rw [B_single, hj i (hx hi)])

private theorem B_coordinate {S : Set Index} (hS : S.Countable) (i : Index) :
    ∃ y : Space, ∀ x : Space, (↑x.support : Set Index) ⊆ S → B x y = x i := by
  classical
  obtain ⟨y, hy⟩ := B_test hS (fun j => if j = i then 1 else 0)
  refine ⟨y, fun x hx => ?_⟩
  rw [hy x hx]
  by_cases hi : i ∈ x.support
  · simp [hi, mul_ite]
  · simp [hi, mul_ite, Finsupp.notMem_support_iff.mp hi]

private theorem B_nondegenerate : B.Nondegenerate := by
  have hl : B.SeparatingLeft := by
    intro x hx
    ext i
    obtain ⟨y, hy⟩ := B_coordinate (S := (↑x.support : Set Index)) x.support.countable_toSet i
    simpa [hx y] using (hy x Set.Subset.rfl).symm
  exact ⟨hl, fun x hx => hl x (fun y => (B_symm.eq x y).trans (hx y))⟩

private theorem B_sum_on (x y : Space) (S : Finset Index) (h : x.support ⊆ S) :
    B x y = ∑ i ∈ S, x i * B (Finsupp.single i 1) y := by
  rw [B_sum]
  refine Finset.sum_subset h fun i _ hi => ?_
  simp [Finsupp.notMem_support_iff.mp hi]

private def sequenceSupport (x : ℕ → Space) : Set Index :=
  ⋃ n, (↑(x n).support : Set Index)

private theorem mem_sequenceSupport (x : ℕ → Space) (n : ℕ) :
    (↑(x n).support : Set Index) ⊆ sequenceSupport x :=
  Set.subset_iUnion (fun n => (↑(x n).support : Set Index)) n

private theorem countable_sequenceSupport (x : ℕ → Space) : (sequenceSupport x).Countable :=
  Set.countable_iUnion fun n => (x n).support.countable_toSet

-- A weak-Cauchy sequence lies in the span of finitely many coordinate vectors.
private theorem finite_sequenceSupport (x : ℕ → Space)
    (hx : ∀ y, CauchySeq (fun n => B (x n) y)) : (sequenceSupport x).Finite := by
  classical
  obtain ⟨K, a, ha, hspan, hlin⟩ := exists_linearIndependent' ℝ x
  have hfinite : Finite K := by
    by_contra h
    let _ : Infinite K := not_finite_iff_infinite.mp h
    let t : ℕ ↪ K := Infinite.natEmbedding K
    let u := x ∘ a ∘ t
    have hl : LinearIndependent ℝ u := hlin.comp t t.injective
    let W := Submodule.span ℝ (Set.range u)
    let b : Module.Basis ℕ ℝ W := Module.Basis.span hl
    let A (n : ℕ) : ℝ := ∑ i ∈ (u n).support, |u n i|
    let g : W →ₗ[ℝ] ℝ := b.constr ℝ (fun n => (n : ℝ) + A n)
    obtain ⟨f, hf⟩ := g.exists_extend
    -- The prescribed values dominate the rounding error from the integer test.
    let q (i : Index) : ℤ := ⌊f (Finsupp.single i 1)⌋
    obtain ⟨y, hy⟩ := B_test (countable_sequenceSupport x) q
    have hvalue (n : ℕ) : f (u n) = (n : ℝ) + A n := by
      have hv := LinearMap.congr_fun hf (b n)
      change f (b n : W) = g (b n) at hv
      rw [Module.Basis.coe_span_apply] at hv
      rw [hv]
      exact b.constr_basis ℝ _ n
    have hform (z : Space) : f z = ∑ i ∈ z.support, z i * f (Finsupp.single i 1) := by
      let bas : Module.Basis Index ℝ Space := Finsupp.basisSingleOne
      have hbas : bas.constr ℝ (fun i => f (Finsupp.single i 1)) = f := by
        apply Module.Basis.constr_eq
        intro i
        rfl
      nth_rw 1 [← hbas]
      simp [Module.Basis.constr_apply, bas, Finsupp.sum, smul_eq_mul]
    have hterm (z : Space) (i : Index) :
        z i * f (Finsupp.single i 1) ≤ z i * (q i : ℝ) + |z i| := by
      have h₀ := Int.floor_le (f (Finsupp.single i 1))
      have h₁ := Int.lt_floor_add_one (f (Finsupp.single i 1))
      have hdiff : |f (Finsupp.single i 1) - (q i : ℝ)| ≤ 1 := by
        apply abs_le.mpr
        change -1 ≤ f (Finsupp.single i 1) - (⌊f (Finsupp.single i 1)⌋ : ℤ) ∧
          f (Finsupp.single i 1) - (⌊f (Finsupp.single i 1)⌋ : ℤ) ≤ 1
        constructor <;> linarith
      have hm := mul_le_mul_of_nonneg_left hdiff (abs_nonneg (z i))
      rw [mul_one, ← abs_mul] at hm
      linarith [le_abs_self (z i * (f (Finsupp.single i 1) - (q i : ℝ)))]
    obtain ⟨C, hC⟩ := (hx y).isBounded_range.bddAbove
    obtain ⟨n, hn⟩ := exists_nat_gt C
    have hle : (n : ℝ) ≤ B (u n) y := by
      have hs := Finset.sum_le_sum (s := (u n).support) fun i _ => hterm (u n) i
      rw [Finset.sum_add_distrib, ← hform,
        ← hy (u n) (mem_sequenceSupport x (a (t n))), hvalue] at hs
      change (n : ℝ) + A n ≤ B (u n) y + A n at hs
      exact (add_le_add_iff_right (A n)).mp hs
    exact hn.not_ge (hle.trans (hC (Set.mem_range_self (a (t n)))))
  let _ := Fintype.ofFinite K
  let S := ⋃ k, (↑(x (a k)).support : Set Index)
  have hS : S.Finite := Set.finite_iUnion fun k => (x (a k)).support.finite_toSet
  have hsub : Submodule.span ℝ (Set.range (x ∘ a)) ≤ Finsupp.supported ℝ ℝ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact (Finsupp.mem_supported ℝ _).2 (Set.subset_iUnion (fun k => (↑(x (a k)).support : Set Index)) k)
  apply hS.subset
  intro i hi
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hi
  have hmem : x n ∈ Submodule.span ℝ (Set.range (x ∘ a)) := by
    rw [hspan]
    exact Submodule.subset_span (Set.mem_range_self n)
  have hxn := hsub hmem
  exact (Finsupp.mem_supported ℝ _).1 hxn hn

private theorem B_wsc : OMA.S_mo_13437.WSC B := by
  classical
  intro x hx
  have hS := finite_sequenceSupport x hx
  have hc (i : Index) : CauchySeq (fun n => x n i) := by
    obtain ⟨y, hy⟩ := B_coordinate hS.countable i
    simpa only [hy _ (mem_sequenceSupport x _)] using hx y
  choose a ha using fun i => cauchySeq_tendsto_of_complete (hc i)
  have hzero (i : Index) (hi : i ∉ sequenceSupport x) : a i = 0 := by
    have he (n : ℕ) : x n i = 0 :=
      Finsupp.notMem_support_iff.mp fun h => hi (mem_sequenceSupport x n h)
    exact tendsto_nhds_unique (ha i) (by simpa only [he] using tendsto_const_nhds)
  let z : Space := Finsupp.onFinset hS.toFinset a
    (fun i hi => hS.mem_toFinset.mpr (by by_contra h; exact hi (hzero i h)))
  have hxn (n : ℕ) : (x n).support ⊆ hS.toFinset :=
    fun i hi => hS.mem_toFinset.mpr (mem_sequenceSupport x n hi)
  have hz : z.support ⊆ hS.toFinset := Finsupp.support_onFinset_subset
  refine ⟨z, fun y => ?_⟩
  have ht : Tendsto (fun n => B (x n) y) atTop (𝓝 (B z y)) := by
    simp only [B_sum_on (x _) y _ (hxn _), B_sum_on z y _ hz]
    exact tendsto_finsetSum _ (fun i _ => (ha i).mul_const _)
  simpa [sub_self] using (ht.sub (tendsto_const_nhds (x := B z y)))

private theorem B_dpg : OMA.S_mo_13437.DPG B := by
  intro x hx
  have hS := finite_sequenceSupport x (fun y => (hx y).cauchySeq)
  have hc (i : Index) : Tendsto (fun n => x n i) atTop (𝓝 0) := by
    obtain ⟨y, hy⟩ := B_coordinate hS.countable i
    simpa only [hy _ (mem_sequenceSupport x _)] using hx y
  have hxn (n : ℕ) : (x n).support ⊆ hS.toFinset :=
    fun i hi => hS.mem_toFinset.mpr (mem_sequenceSupport x n hi)
  simp only [B_sum_on (x _) (x _) _ (hxn _)]
  have ht := tendsto_finsetSum hS.toFinset (fun i _ =>
    (hc i).mul (show Tendsto (fun n => B (Finsupp.single i 1) (x n)) atTop (𝓝 0) by
      simpa only [B_symm.eq (Finsupp.single i 1) (x _)] using hx (Finsupp.single i 1)))
  simpa using ht

abbrev H := lp (fun _ : ℕ => ℝ) 2

def geometric (t : Set.Ioo (0 : ℝ) 1) : H := by
  refine ⟨fun n => t.val ^ n, (memℓp_gen_iff (by norm_num)).2 ?_⟩
  have ht : ‖t.val ^ 2‖ < 1 := by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [t.property.1, t.property.2, mul_pos t.property.1 (sub_pos.mpr t.property.2)]
  have heq (n : ℕ) : ‖t.val ^ n‖ ^ (2 : ENNReal).toReal = (t.val ^ 2) ^ n := by
    change ‖t.val ^ n‖ ^ (2 : ℝ) = (t.val ^ 2) ^ n
    rw [Real.rpow_two, norm_pow, ← pow_mul, ← pow_mul, mul_comm n]
    rw [Real.norm_of_nonneg t.property.1.le]
  simpa only [heq] using (summable_geometric_of_norm_lt_one ht : Summable fun n => (t.val ^ 2) ^ n)

private def curve (m : ℕ) (t : Set.Ioo (0 : ℝ) 1) (j : Fin m) : ℝ := t.val ^ j.val

private theorem curve_independent {m : ℕ} {a : Fin m → Set.Ioo (0 : ℝ) 1}
    (ha : Function.Injective a) : LinearIndependent ℝ (curve m ∘ a) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  let v (i : Fin m) : ℝ := (a i).val
  have hv : Function.Injective v := Subtype.val_injective.comp ha
  let M := (Matrix.vandermonde v)ᵀ
  have hM : M.det ≠ 0 := by
    simpa [M] using (Matrix.det_vandermonde_ne_zero_iff.mpr hv)
  have hzero : c = 0 := by
    apply Matrix.mulVec_injective_of_det_ne_zero hM
    ext n
    have hn := congrFun hc n
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hn
    simpa [M, Matrix.mulVec, dotProduct, v, curve, mul_comm] using hn
  intro i
  rw [hzero]
  rfl

private def basisRow (m : ℕ) (f : H →ₗ[ℝ] Space) (i : Index) (j : Fin m) : ℝ :=
  B (Finsupp.single i 1) (f (lp.single 2 j.val 1))

-- Testing the coordinate vectors against finitely many vectors gives only
-- countably many rows because the latter vectors use finitely many coordinates.
private theorem countable_rows (m : ℕ) (f : H →ₗ[ℝ] Space) :
    (Set.range (basisRow m f)).Countable := by
  classical
  let y (j : Fin m) := f (lp.single 2 j.val 1)
  let S : Finset Index := Finset.univ.biUnion (fun j => (y j).support)
  let g (q : S → ℤ) (j : Fin m) : ℝ := ∑ i : S, y j i.val * (q i : ℝ)
  apply (Set.countable_range g).mono
  rintro _ ⟨i, rfl⟩
  refine ⟨fun k => entry k.val i, ?_⟩
  funext j
  have hy : (y j).support ⊆ S := fun k hk =>
    Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hk⟩
  rw [basisRow, B_symm.eq]
  change _ = B (y j) (Finsupp.single i 1)
  rw [B_sum_on _ _ _ hy, ← Finset.sum_coe_sort]
  simp [g, B_single]

set_option maxHeartbeats 800000 in
private theorem no_embedding :
    ¬ ∃ f : H →ₗ[ℝ] Space, ∀ u v : H, B (f u) (f v) = inner ℝ u v := by
  classical
  rintro ⟨f, hf⟩
  let T := Set.Ioo (0 : ℝ) 1
  let x (t : T) := f (geometric t)
  let A (k : ℕ) : Set T := {t | (x t).support.card = k}
  have hA (k : ℕ) : (A k).Countable := by
    let row := basisRow (k + 1) f
    let R := Set.range row
    let _ : Countable R := countable_rows (k + 1) f
    let label (t : A k) : Finset R :=
      (x t.val).support.image (fun i => ⟨row i, Set.mem_range_self i⟩)
    have hbound (t : A k) : (label t).card ≤ k := Finset.card_image_le.trans_eq t.property
    by_contra h
    have : Uncountable (A k) := ⟨h⟩
    have hlt : #(Finset R) < #(A k) :=
      (Cardinal.mk_le_aleph0_iff.mpr inferInstance).trans_lt (Cardinal.aleph0_lt_mk_iff.mpr inferInstance)
    obtain ⟨p, hp⟩ := Cardinal.exists_infinite_fiber label hlt
    let F := label ⁻¹' {p}
    let _ : Infinite F := hp
    let a : Fin (k + 1) → F := fun i => Infinite.natEmbedding F i.val
    have ha : Function.Injective a := (Infinite.natEmbedding F).injective.comp Fin.val_injective
    let t (i : Fin (k + 1)) : T := (a i).val.val
    have ht : Function.Injective t := Subtype.val_injective.comp (Subtype.val_injective.comp ha)
    let Q := p.image (fun r : R => r.val)
    let W := Submodule.span ℝ (Q : Set (Fin (k + 1) → ℝ))
    have hmem (i : Fin (k + 1)) : curve (k + 1) (t i) ∈ W := by
      have he : curve (k + 1) (t i) = ∑ l ∈ (x (t i)).support, x (t i) l • row l := by
        funext j
        have hpair := hf (geometric (t i)) (lp.single 2 j.val 1)
        rw [lp.inner_single_right] at hpair
        change B (x (t i)) (f (lp.single 2 j.val 1)) = inner ℝ ((t i).val ^ j.val) 1 at hpair
        rw [B_sum] at hpair
        simpa [curve, row, basisRow, smul_eq_mul, real_inner_comm] using hpair.symm
      rw [he]
      apply Submodule.sum_mem
      intro l hl
      apply Submodule.smul_mem
      apply Submodule.subset_span
      have hp' : label (a i).val = p := (a i).property
      apply Finset.mem_image.mpr
      refine ⟨⟨row l, Set.mem_range_self l⟩, ?_, rfl⟩
      rw [← hp']
      exact Finset.mem_image_of_mem _ hl
    have hind := curve_independent ht
    have hw : Module.finrank ℝ W ≤ p.card := by
      exact (finrank_span_finset_le_card (R := ℝ) Q).trans Finset.card_image_le
    have hd : k + 1 ≤ Module.finrank ℝ W := by
      have hfinite : Module.Finite ℝ W :=
        Module.Finite.span_of_finite ℝ Q.finite_toSet
      have hli : LinearIndependent ℝ (fun i : Fin (k + 1) => (⟨curve (k + 1) (t i), hmem i⟩ : W)) := by
        apply LinearIndependent.of_comp W.subtype
        exact hind
      simpa using hli.fintype_card_le_finrank
    have hpk : p.card ≤ k := by
      have he : label (a 0).val = p := (a 0).property
      rw [← he]
      exact hbound _
    omega
  have huniv : (Set.univ : Set T).Countable := by
    apply (Set.countable_iUnion hA).mono
    intro t _
    exact Set.mem_iUnion.mpr ⟨(x t).support.card, rfl⟩
  have he : #T = 𝔠 := Cardinal.mk_Ioo_real (by norm_num : (0 : ℝ) < 1)
  have hle := Cardinal.le_aleph0_iff_set_countable.mpr huniv
  rw [Cardinal.mk_univ, he] at hle
  exact Cardinal.aleph0_lt_continuum.not_ge hle

private theorem space_large : #ℝ < #Space := by
  let a : Level := Classical.choice inferInstance
  have hi : #(Set ℝ) ≤ #Space := by
    apply Cardinal.mk_le_of_injective (f := fun s : Set ℝ => (Finsupp.single (a, s) 1 : Space))
    intro i j h
    by_contra hn
    have he := congrArg (fun x : Space => x (a, i)) h
    classical
    have hij : (a, i) ≠ (a, j) := fun e => hn (congrArg Prod.snd e)
    simp [Finsupp.single_eq_of_ne hij] at he
  exact large.trans_le hi

end
end OMA.Mo13437

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_13437.main) := by
  intro h
  exact OMA.Mo13437.no_embedding
    (h OMA.Mo13437.Space OMA.Mo13437.B OMA.Mo13437.B_symm
      OMA.Mo13437.B_nondegenerate OMA.Mo13437.B_wsc OMA.Mo13437.B_dpg
      OMA.Mo13437.space_large)
