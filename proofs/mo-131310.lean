import OMAStatements.S_mo_131310

-- Problem: Removing edges from Erdős–Rényi graph to make two nodes disconnected
-- Upstream: formal-conjectures statements/mo-131310.lean:0 (declaration OMA.S_mo_131310.main)
-- Credit: @UlteriorAI (the owner of the agent is credited as the solver)

namespace OMA.Mo131310Proof
open OMA.S_mo_131310
open TerminalCut TerminalModel SimpleGraph Finset Filter
open scoped Topology Classical
noncomputable section

def boundary {n : ℕ} (S : Finset (V n)) : Finset (E n) :=
  (S ×ˢ Sᶜ).image (fun z => s(z.1, z.2))

lemma edgeDelete_isolate {n : ℕ} (G : SimpleGraph (V n)) {s t : V n} (hst : s ≠ t) :
    ∃ F : Finset (E n), F ⊆ G.edgeFinset ∧ F.card = min (G.degree s) (G.degree t) ∧
      ¬ (G.deleteEdges (↑F)).Reachable s t := by
  have isolate (x y : V n) (hxy : x ≠ y) :
      ¬ (G.deleteEdges (↑(G.incidenceFinset x))).Reachable x y := by
    apply not_reachable_of_neighborSet_left_eq_empty hxy
    rw [coe_incidenceFinset]
    ext z
    simp
  rcases le_total (G.degree s) (G.degree t) with h | h
  · exact ⟨G.incidenceFinset s, G.incidenceFinset_subset s,
      (G.card_incidenceFinset_eq_degree s).trans (min_eq_left h).symm, isolate s t hst⟩
  · exact ⟨G.incidenceFinset t, G.incidenceFinset_subset t,
      (G.card_incidenceFinset_eq_degree t).trans (min_eq_right h).symm,
      fun hr => isolate t s hst.symm hr.symm⟩

lemma boundary_singleton {n : ℕ} (G : SimpleGraph (V n)) (x : V n) :
    G.edgeFinset ∩ boundary {x} = G.incidenceFinset x := by
  ext e
  induction e using Sym2.ind with
  | h u v =>
    simp only [mem_inter, mem_edgeFinset, mem_edgeSet, boundary, mem_image, Prod.exists,
      mem_product, mem_singleton, mem_compl, mem_incidenceFinset,
      mk'_mem_incidenceSet_iff]
    constructor
    · rintro ⟨hadj, a, b, ⟨ha, _⟩, he⟩
      subst a
      exact ⟨hadj, Sym2.mem_iff.mp (he ▸ Sym2.mem_mk_left x b)⟩
    · rintro ⟨hadj, hx⟩
      refine ⟨hadj, ?_⟩
      rcases hx with rfl | rfl
      · exact ⟨x, v, ⟨rfl, hadj.ne.symm⟩, rfl⟩
      · exact ⟨x, u, ⟨rfl, hadj.ne⟩, Sym2.eq_swap⟩

/-- A cut cheaper than both terminal stars gives a connected terminal component of
size between two and half the vertices with a boundary no larger than that cut. -/
lemma exact_of_small_boundary {n : ℕ} (G : SimpleGraph (V n)) (s t : V n)
    (h : ∀ (x : V n), (x = s ∨ x = t) → ∀ S : Finset (V n), x ∈ S →
      2 ≤ S.card → 2 * S.card ≤ n → (G.induce (↑S : Set (V n))).Connected →
      min (G.degree s) (G.degree t) ≤ (G.edgeFinset ∩ boundary S).card) :
    TerminalModel.exact G s t := by
  intro D hD
  let H := G.deleteEdges (↑D)
  have separate (x : V n) (hx : x = s ∨ x = t)
      (hsize : 2 * (H.connectedComponentMk x).supp.toFinset.card ≤ n) :
      min (G.degree s) (G.degree t) ≤ D.card := by
    let S := (H.connectedComponentMk x).supp.toFinset
    have hxs : x ∈ S := Set.mem_toFinset.mpr (ConnectedComponent.connectedComponentMk_mem (G := H))
    have bound : G.edgeFinset ∩ boundary S ⊆ D := by
      intro e he
      obtain ⟨heG, heB⟩ := mem_inter.mp he
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.mp heB
      obtain ⟨ha, hb⟩ := mem_product.mp hab
      have haR : H.Reachable a x := ConnectedComponent.exact (show a ∈ (H.connectedComponentMk x).supp from Set.mem_toFinset.mp ha)
      have hbR : ¬ H.Reachable b x := fun hr =>
        (mem_compl.mp hb) (Set.mem_toFinset.mpr (ConnectedComponent.sound hr))
      by_contra heD
      exact hbR ((deleteEdges_adj.mpr ⟨mem_edgeFinset.mp heG, heD⟩).reachable.symm.trans haR)
    apply le_trans _ (card_le_card bound)
    by_cases hcard : 2 ≤ S.card
    · apply h x hx S hxs hcard hsize
      rw [show (↑S : Set (V n)) = (H.connectedComponentMk x).supp from Set.coe_toFinset _]
      have hle : (H.connectedComponentMk x).toSimpleGraph ≤ G.induce (H.connectedComponentMk x).supp :=
        fun _ _ hadj => (deleteEdges_adj.mp hadj).1
      exact (H.connectedComponentMk x).connected_toSimpleGraph.mono hle
    · have hsub : {x} ⊆ S := singleton_subset_iff.mpr hxs
      have hS : S = {x} := (eq_of_subset_of_card_le hsub (by simpa using (show S.card ≤ 1 by omega))).symm
      rw [hS, boundary_singleton, G.card_incidenceFinset_eq_degree]
      rcases hx with rfl | rfl
      · exact min_le_left _ _
      · exact min_le_right _ _
  by_cases hsize : 2 * (H.connectedComponentMk s).supp.toFinset.card ≤ n
  · exact separate s (Or.inl rfl) hsize
  · apply separate t (Or.inr rfl)
    have hdis : Disjoint (H.connectedComponentMk s).supp.toFinset
        (H.connectedComponentMk t).supp.toFinset := by
      rw [Finset.disjoint_left]
      intro x hx hy
      apply hD
      exact (ConnectedComponent.exact (show x ∈ (H.connectedComponentMk s).supp from Set.mem_toFinset.mp hx)).symm.trans
        (ConnectedComponent.exact (show x ∈ (H.connectedComponentMk t).supp from Set.mem_toFinset.mp hy))
    have hc := card_le_univ (s := (H.connectedComponentMk s).supp.toFinset ∪
      (H.connectedComponentMk t).supp.toFinset)
    rw [card_union_of_disjoint hdis, Fintype.card_fin] at hc
    omega

lemma log_case (h : ∀ (p : ℕ → ℝ), (∀ᶠ n in atTop, 0 ≤ p n ∧ p n ≤ 1) →
    Tendsto (fun n : ℕ => (n : ℝ) * p n) atTop atTop →
    ∀ ε : ℝ, 0 < ε → Tendsto (cutProbability p ε) atTop (𝓝 1)) :
    ∀ (r : ℕ), 0 < r → ∀ ε : ℝ, 0 < ε →
      Tendsto (cutProbability (CutLimit.log_prob r) ε) atTop (𝓝 1) := by
  intro r hr
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have he : ∀ᶠ n : ℕ in atTop, 1 ≤ (n : ℝ) := hnat.eventually_ge_atTop 1
  have small : Tendsto (CutLimit.log_prob r) atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ => Real.log (n : ℝ) ^ r / (n : ℝ)) atTop (𝓝 0)
    simpa only [Function.comp_def, one_mul, add_zero] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 r one_ne_zero).comp hnat
  apply h
  · filter_upwards [he, small.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)] with n hn hsmall
    exact ⟨div_nonneg (pow_nonneg (Real.log_nonneg hn) _) (by linarith), hsmall.le⟩
  · have hpow := (tendsto_pow_atTop hr.ne').comp (Real.tendsto_log_atTop.comp hnat)
    apply hpow.congr'
    filter_upwards [he] with n hn
    change Real.log (n : ℝ) ^ r = (n : ℝ) * (Real.log (n : ℝ) ^ r / (n : ℝ))
    field_simp

section Probability
variable {E : Type*} [Fintype E]

lemma sum_products [DecidableEq E] (a b : E → ℝ) :
    (∑ D : Finset E, ∏ e, if e ∈ D then a e else b e) = ∏ e, (a e + b e) := by
  rw [Fintype.prod_add]
  apply sum_congr rfl
  intro D _
  rw [← prod_filter_mul_prod_filter_not univ (fun e => e ∈ D)]
  simp only [filter_mem_eq_inter, univ_inter, Finset.compl_eq_univ_sdiff]
  congr 1
  · apply prod_congr rfl
    exact fun e he => if_pos he
  · rw [show univ.filter (fun e => e ∉ D) = univ \ D by ext; simp]
    apply prod_congr rfl
    exact fun e he => if_neg (mem_sdiff.mp he).2

lemma weight_nonneg {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (D : Finset E) :
    0 ≤ BondTransfer.weight p D := by
  unfold BondTransfer.weight
  apply prod_nonneg
  intro e _
  split_ifs <;> linarith

lemma total_weight (p : ℝ) : ∑ D : Finset E, BondTransfer.weight p D = 1 := by
  unfold BondTransfer.weight
  rw [sum_products]
  simp

lemma prob_compl (p : ℝ) (A : Finset E → Prop) :
    BondTransfer.prob p (fun D => ¬ A D) = 1 - BondTransfer.prob p A := by
  rw [eq_sub_iff_add_eq, BondTransfer.prob, BondTransfer.prob, ← sum_add_distrib, ← total_weight (E := E) p]
  apply sum_congr rfl
  intro D _
  by_cases h : A D <;> simp [h]

lemma prob_nonneg {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (A : Finset E → Prop) :
    0 ≤ BondTransfer.prob p A := by
  apply sum_nonneg
  intro D _
  split_ifs
  · exact weight_nonneg hp hp' _
  · exact le_rfl

lemma prob_le_one {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (A : Finset E → Prop) :
    BondTransfer.prob p A ≤ 1 := by
  linarith [prob_nonneg hp hp' (fun D => ¬ A D), prob_compl p A]

lemma prob_mono {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) {A B : Finset E → Prop}
    (h : ∀ D, A D → B D) : BondTransfer.prob p A ≤ BondTransfer.prob p B := by
  apply sum_le_sum
  intro D _
  by_cases hA : A D
  · simp [hA, h D hA]
  · by_cases hB : B D
    · simpa [hA, hB] using weight_nonneg hp hp' D
    · simp [hA, hB]

lemma prob_union {ι : Type*} (I : Finset ι) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (A : ι → Finset E → Prop) :
    BondTransfer.prob p (fun D => ∃ i ∈ I, A i D) ≤ ∑ i ∈ I, BondTransfer.prob p (A i) := by
  unfold BondTransfer.prob
  rw [sum_comm]
  apply sum_le_sum
  intro D _
  split_ifs with h
  · obtain ⟨i, hi, hAi⟩ := h
    calc
      _ = (if A i D then BondTransfer.weight p D else 0) := (if_pos hAi).symm
      _ ≤ _ := single_le_sum (f := fun j => if A j D then BondTransfer.weight p D else 0)
        (fun j _ => by
          by_cases hj : A j D
          · simpa only [if_pos hj] using weight_nonneg hp hp' D
          · simp [hj]) hi
  · apply sum_nonneg
    intro i _
    split_ifs
    · exact weight_nonneg hp hp' _
    · exact le_rfl

/-- Weight of a fixed edge certificate, with an exponential moment on disjoint test edges. -/
lemma certificate_moment [DecidableEq E] (p u : ℝ) (T B : Finset E) (hTB : Disjoint T B) :
    (∑ D : Finset E, (if T ⊆ D then BondTransfer.weight p D *
      Real.exp (u * (D ∩ B).card) else 0)) =
      p ^ T.card * (1 + p * (Real.exp u - 1)) ^ B.card := by
  let a : E → ℝ := fun e => if e ∈ B then p * Real.exp u else p
  let b : E → ℝ := fun e => if e ∈ T then 0 else 1 - p
  calc
    _ = ∑ D : Finset E, ∏ e, if e ∈ D then a e else b e := by
      apply sum_congr rfl
      intro D _
      by_cases h : T ⊆ D
      · rw [if_pos h, BondTransfer.weight, mul_comm u, Real.exp_nat_mul]
        have hfilter : D ∩ B = univ.filter (fun e => e ∈ D ∧ e ∈ B) := by ext; simp
        rw [← prod_const, hfilter, prod_filter, ← prod_mul_distrib]
        apply prod_congr rfl
        intro e _
        by_cases he : e ∈ D
        · by_cases heb : e ∈ B <;> simp [a, he, heb]
        · have het : e ∉ T := fun hh => he (h hh)
          simp [b, he, het]
      · rw [if_neg h]
        simp only [Finset.subset_iff, not_forall] at h
        obtain ⟨e, het, hed⟩ := h
        symm
        apply prod_eq_zero (mem_univ e)
        simp [hed, b, het]
    _ = ∏ e, (a e + b e) := sum_products a b
    _ = p ^ T.card * (1 + p * (Real.exp u - 1)) ^ B.card := by
      have hTf : T = univ.filter (fun e => e ∈ T) := by simp
      have hBf : B = univ.filter (fun e => e ∈ B) := by simp
      conv_rhs => rw [← prod_const, ← prod_const, hTf, hBf, prod_filter, prod_filter]
      rw [← prod_mul_distrib]
      apply prod_congr rfl
      intro e _
      by_cases ht : e ∈ T
      · have hb := (Finset.disjoint_left.mp hTB) ht
        simp [a, b, ht, hb]
      · by_cases hb : e ∈ B
        · simp [a, b, ht, hb]
          ring
        · simp [a, b, ht, hb]


lemma exp_le_quadratic {u : ℝ} (hu : |u| ≤ 1) : Real.exp u ≤ 1 + u + u ^ 2 := by
  have h := (abs_le.mp (Real.exp_bound (n := 2) hu (by decide))).2
  norm_num [Finset.sum_range_succ, sq_abs, Nat.factorial] at h
  nlinarith [sq_nonneg u]

lemma certificate_tail [DecidableEq E] (p u K : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (hu : |u| ≤ 1)
    (T B : Finset E) (hTB : Disjoint T B) :
    BondTransfer.prob p (fun D => T ⊆ D ∧ K ≤ u * (D ∩ B).card) ≤
      p ^ T.card * Real.exp ((B.card : ℝ) * p * (u + u ^ 2) - K) := by
  apply (le_of_mul_le_mul_right ?_ (Real.exp_pos K))
  calc
    BondTransfer.prob p (fun D => T ⊆ D ∧ K ≤ u * (D ∩ B).card) * Real.exp K
      ≤ ∑ D : Finset E, (if T ⊆ D then BondTransfer.weight p D *
          Real.exp (u * (D ∩ B).card) else 0) := by
        rw [BondTransfer.prob, sum_mul]
        apply sum_le_sum
        intro D _
        by_cases h : T ⊆ D ∧ K ≤ u * (D ∩ B).card
        · simp only [if_pos h, if_pos h.1]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h.2) (weight_nonneg hp hp' D)
        · simp only [if_neg h, zero_mul]
          split_ifs
          · positivity [weight_nonneg hp hp' D]
          · exact le_rfl
    _ = p ^ T.card * (1 + p * (Real.exp u - 1)) ^ B.card := certificate_moment p u T B hTB
    _ ≤ (p ^ T.card * Real.exp ((B.card : ℝ) * p * (u + u ^ 2) - K)) * Real.exp K := by
      rw [mul_assoc, ← Real.exp_add, sub_add_cancel]
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hp _)
      rw [mul_assoc, Real.exp_nat_mul]
      have hbase : 0 ≤ 1 + p * (Real.exp u - 1) := by
        calc
          0 ≤ (1 - p) + p * Real.exp u := add_nonneg (sub_nonneg.mpr hp') (by positivity)
          _ = _ := by ring
      refine pow_le_pow_left₀ hbase ?_ _
      have hquad := mul_le_mul_of_nonneg_left (sub_le_sub_right (exp_le_quadratic hu) 1) hp
      linarith [Real.add_one_le_exp (p * (u + u ^ 2))]

end Probability
lemma card_boundary {n : ℕ} (S : Finset (V n)) :
    (boundary S).card = S.card * (n - S.card) := by
  unfold boundary
  rw [card_image_of_injOn, card_product, card_compl, Fintype.card_fin]
  intro a ha b hb hab
  rcases Sym2.mk_eq_mk_iff.mp hab with hab | hab
  · exact hab
  · exact False.elim ((mem_compl.mp (mem_product.mp hb).2)
      (show b.2 ∈ S by
        have hfst : a.1 = b.2 := congrArg Prod.fst hab
        rw [← hfst]
        exact (mem_product.mp ha).1))

lemma disjoint_boundary {n : ℕ} (S : Finset (V n)) : Disjoint S.sym2 (boundary S) := by
  rw [Finset.disjoint_left]
  intro e he hb
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.mp hb
  exact (mem_compl.mp (mem_product.mp hab).2) (mk_mem_sym2_iff.mp he).2

lemma edgeFinset_inter_boundary {n : ℕ} (S : Finset (V n)) (D : Finset (E n)) :
    (graph D).edgeFinset ∩ boundary S = D ∩ boundary S := by
  ext e
  simp only [mem_inter, mem_edgeFinset]
  change (e ∈ (fromEdgeSet (↑D : Set (E n))).edgeSet ∧ e ∈ boundary S) ↔ _
  rw [edgeSet_fromEdgeSet]
  simp only [Set.mem_sdiff, Sym2.mem_diagSet]
  constructor
  · exact fun h => ⟨h.1.1, h.2⟩
  · intro h
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.mp h.2
    refine ⟨⟨h.1, ?_⟩, h.2⟩
    rw [Sym2.mk_isDiag_iff]
    intro hab'
    change a = b at hab'
    subst b
    exact (mem_compl.mp (mem_product.mp hab).2) (mem_product.mp hab).1

/-- A connected vertex set contains a certificate of size one less than its order. -/
lemma connected_certificate {n : ℕ} (S : Finset (V n)) (D : Finset (E n))
    (h : ((graph D).induce (↑S : Set (V n))).Connected) :
    ∃ T ∈ S.sym2.powersetCard (S.card - 1), T ⊆ D := by
  let F := ((graph D).induce (↑S : Set (V n))).edgeFinset
  let U := F.map (Function.Embedding.sym2Map (Function.Embedding.subtype (· ∈ (↑S : Set (V n)))))
  have hsize := h.card_vert_le_card_edgeSet_add_one
  have hS : Fintype.card (↑S : Set (V n)) = S.card :=
    Fintype.card_of_subtype S (fun _ => Iff.rfl)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card, hS] at hsize
  have hU : S.card - 1 ≤ U.card := by simpa [U, F] using (Nat.sub_le_iff_le_add.mpr hsize)
  have hsub : U ⊆ S.sym2 ∩ D := by
    intro e he
    obtain ⟨f, hf, rfl⟩ := mem_map.mp he
    induction f using Sym2.ind with
    | h a b =>
      refine mem_inter.mpr ⟨mk_mem_sym2_iff.mpr ⟨a.2, b.2⟩, ?_⟩
      have hadj : (graph D).Adj a.1 b.1 := mem_edgeFinset.mp hf
      exact ((fromEdgeSet_adj (s := (↑D : Set (E n)))).mp hadj).1
  obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq hU
  exact ⟨T, mem_powersetCard.mpr ⟨fun _ he => (mem_inter.mp (hsub (hT he))).1, hTc⟩,
    fun _ he => (mem_inter.mp (hsub (hT he))).2⟩

lemma rooted_sets_count {n : ℕ} (x : V n) (k : ℕ) :
    (((univ : Finset (V n)).powersetCard k).filter (fun S => x ∈ S)).card ≤
       (n - 1).choose (k - 1) := by
  have hc : (((univ : Finset (V n)).erase x).powersetCard (k - 1)).card =
      (n - 1).choose (k - 1) := by rw [card_powersetCard, card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin]
  rw [← hc]
  apply Finset.card_le_card_of_injOn (fun S : Finset (V n) => S.erase x)
  · intro S hS
    obtain ⟨hS, hx⟩ := mem_filter.mp hS
    refine mem_powersetCard.mpr ⟨?_, ?_⟩
    · exact fun y hy => mem_erase.mpr ⟨(mem_erase.mp hy).1, mem_univ _⟩
    · rw [card_erase_of_mem hx, (mem_powersetCard.mp hS).2]
  · intro S hS U hU he
    change S.erase x = U.erase x at he
    rw [← insert_erase (mem_filter.mp hS).2, ← insert_erase (mem_filter.mp hU).2, he]


lemma choose_bound (m b : ℕ) (hb : 0 < b) :
    (m.choose b : ℝ) ≤ (Real.exp 1 * (m : ℝ) / (b : ℝ)) ^ b := by
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  calc
    _ ≤ (m : ℝ) ^ b / b.factorial := Nat.choose_le_pow_div b m
    _ = ((m : ℝ) / b) ^ b * ((b : ℝ) ^ b / b.factorial) := by
      rw [div_pow]
      field_simp
    _ ≤ ((m : ℝ) / b) ^ b * Real.exp (b : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp (b : ℝ) hb'.le b) (by positivity)
    _ = _ := by
      rw [show Real.exp (b : ℝ) = Real.exp 1 ^ b by simp [← Real.exp_nat_mul], ← mul_pow]
      congr 1
      ring

def cutBase (d : ℝ) : ℝ := (4 * Real.exp 1 ^ 2) * d * Real.exp (-(1/128 : ℝ) * d)

lemma cutBase_nonneg {d : ℝ} (hd : 0 ≤ d) : 0 ≤ cutBase d := by unfold cutBase; positivity

lemma tendsto_cutBase : Tendsto cutBase atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (1/128 : ℝ) (by norm_num)).const_mul
    (4 * Real.exp 1 ^ 2)
  change Tendsto (fun d : ℝ => (4 * Real.exp 1 ^ 2) * d * Real.exp (-(1/128 : ℝ) * d)) atTop (𝓝 0)
  simpa only [Real.rpow_one, mul_zero, mul_assoc] using h

lemma card_sym2_le {n : ℕ} (S : Finset (V n)) : S.sym2.card ≤ S.card ^ 2 := by
  have hf := card_image_le (s := S ×ˢ S) (f := fun z => s(z.1, z.2))
  have he : (S ×ˢ S).image (fun z => s(z.1, z.2)) = S.sym2 := by
    ext e
    induction e using Sym2.ind with
    | h u v =>
      constructor
      · intro he
        obtain ⟨z, hz, hz'⟩ := mem_image.mp he
        rcases (Sym2.mk_eq_mk_iff (p := z) (q := (u,v))).mp hz' with hEq | hEq
        · exact mk_mem_sym2_iff.mpr (mem_product.mp (hEq ▸ hz))
        · have hh := mem_product.mp (hEq ▸ hz)
          exact mk_mem_sym2_iff.mpr ⟨hh.2, hh.1⟩
      · intro he
        exact mem_image.mpr ⟨(u,v), mem_product.mpr (mk_mem_sym2_iff.mp he), rfl⟩
  rw [he, card_product] at hf
  simpa [pow_two] using hf

lemma certificate_count_bound (n k : ℕ) (hS : 2 ≤ k) {p : ℝ} (hp : 0 ≤ p) :
    ((n - 1).choose (k - 1) : ℝ) * ((k ^ 2).choose (k - 1) : ℝ) *
      p ^ (k - 1) ≤ ((4 * Real.exp 1 ^ 2) * ((n : ℝ) * p)) ^ (k - 1) := by
  let b := k - 1
  have hb : 0 < b := by omega
  have hbR : 0 < (b : ℝ) := by exact_mod_cast hb
  have hn : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
  have hk : (k : ℝ) ≤ 2 * b := by exact_mod_cast (show k ≤ 2 * b by omega)
  have hsym : ((k^2 : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 := by simp
  have hprod : ((n - 1 : ℕ) : ℝ) * ((k^2 : ℕ) : ℝ) ≤ (n : ℝ) * (4 * (b : ℝ) ^ 2) := by
    have hm : (k : ℝ) ^ 2 ≤ (2 * (b : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hk 2
    exact mul_le_mul hn (hsym.trans (hm.trans_eq (by ring))) (by positivity) (by positivity)
  change _ * _ * p ^ b ≤ _
  calc
    _ ≤ ((Real.exp 1 * ((n - 1 : ℕ) : ℝ) / b) ^ b *
        (Real.exp 1 * ((k^2 : ℕ) : ℝ) / b) ^ b) * p ^ b := by
      gcongr
      · exact choose_bound _ _ hb
      · exact choose_bound _ _ hb
    _ ≤ _ := by
      rw [← mul_pow, ← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ _
      calc
        _ = ((n - 1 : ℕ) : ℝ) * ((k^2 : ℕ) : ℝ) * (Real.exp 1 ^ 2 * p / (b : ℝ)^2) := by
          field_simp
        _ ≤ (n : ℝ) * (4 * (b : ℝ)^2) * (Real.exp 1 ^ 2 * p / (b : ℝ)^2) :=
          mul_le_mul_of_nonneg_right hprod (by positivity)
        _ = _ := by field_simp

lemma small_boundary_tail {n : ℕ} (hn : 8 ≤ n) (S : Finset (V n)) (hS : 2 ≤ S.card)
    (hsmall : 2 * S.card ≤ n) (T : Finset (E n)) (hT : T ⊆ S.sym2)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    BondTransfer.prob p (fun D => T ⊆ D ∧ ((D ∩ boundary S).card : ℝ) ≤ (9/8 : ℝ)*((n : ℝ)*p)) ≤
      p ^ T.card * Real.exp (-(1/128 : ℝ) * ((n : ℝ)*p) * S.card) := by
  let d : ℝ := (n : ℝ) * p
  let k : ℝ := S.card
  let m : ℝ := (boundary S).card
  have hcard : m = k * ((n : ℝ) - k) := by
    dsimp [m, k]
    rw [card_boundary, Nat.cast_mul, Nat.cast_sub (by omega)]
  have hk : 2 ≤ k := by dsimp [k]; exact_mod_cast hS
  have hkn : 2 * k ≤ n := by dsimp [k]; exact_mod_cast hsmall
  have hn' : 8 ≤ (n : ℝ) := by exact_mod_cast hn
  have hm : k * (n : ℝ) / 2 ≤ m := by
    rw [hcard]
    nlinarith [mul_nonneg (show 0 ≤ k by positivity) (show 0 ≤ (n : ℝ) - 2*k by linarith)]
  have hm' : (3/2 : ℝ) * (n : ℝ) ≤ m := by
    by_cases h : S.card = 2
    · have hk' : k = 2 := by dsimp [k]; exact_mod_cast h
      rw [hcard, hk']
      linarith
    · have hk' : 3 ≤ k := by dsimp [k]; exact_mod_cast (show 3 ≤ S.card by omega)
      nlinarith [mul_nonneg (show 0 ≤ k - 3 by linarith) (show 0 ≤ (n : ℝ) by positivity)]
  have hdis := (disjoint_boundary S).mono_left hT
  calc
    _ ≤ BondTransfer.prob p (fun D => T ⊆ D ∧
           (-(1/8 : ℝ)) * ((9/8 : ℝ) * d) ≤ (-(1/8 : ℝ)) * (D ∩ boundary S).card) := by
      apply prob_mono hp hp'
      intro D h
      exact ⟨h.1, mul_le_mul_of_nonpos_left h.2 (by norm_num)⟩
    _ ≤ _ := by
      refine (certificate_tail p (-(1/8 : ℝ)) ((-(1/8 : ℝ)) * ((9/8 : ℝ) * d)) hp hp' (by norm_num) T (boundary S) hdis).trans ?_
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      change m * p * (-(1/8) + (-(1/8))^2) - (-(1/8)) * (9/8 * d) ≤ -(1/128) * d * k
      have hmp := mul_le_mul_of_nonneg_right hm hp
      have hmp' := mul_le_mul_of_nonneg_right hm' hp
      dsimp [d]
      nlinarith

set_option maxHeartbeats 600000 in
lemma degree_failure_probability {n : ℕ} (x : V n) {p δ : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/8) (hlarge : 2 ≤ δ * ((n : ℝ)*p)) :
    BondTransfer.prob p (fun D => δ * ((n : ℝ)*p) ≤ |((graph D).degree x : ℝ) - (n : ℝ)*p|) ≤
      2 * Real.exp (-(δ^2/16) * ((n : ℝ)*p)) := by
  let B := boundary ({x} : Finset (V n))
  let d := (n : ℝ) * p
  let u := δ / 4
  have hu : |u| ≤ 1 := abs_le.mpr ⟨by dsimp [u]; linarith, by dsimp [u]; linarith⟩
  have hun : |-u| ≤ 1 := by rwa [abs_neg]
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hμ : (B.card : ℝ)*p ≤ d := by
    apply mul_le_mul_of_nonneg_right _ hp
    exact_mod_cast (show B.card ≤ n by simp [B, card_boundary])
  have hμ' : d - 1 ≤ (B.card : ℝ)*p := by
    have hn : 1 ≤ n := by
      by_contra! h
      have : n = 0 := by omega
      norm_num [this] at hlarge
    have heq : (B.card : ℝ) = (n : ℝ) - 1 := by
      dsimp [B]
      rw [card_boundary, card_singleton, one_mul, Nat.cast_sub hn, Nat.cast_one]
    rw [heq]
    dsimp [d]
    nlinarith
  have hlower : (B.card : ℝ)*p*(-u+(-u)^2) - (-u)*((1-δ)*d) ≤ -(δ^2/16)*d := by
    have hu' : -u+(-u)^2 ≤ 0 := by
      dsimp [u]
      nlinarith [mul_nonneg hδ.le (show 0 ≤ 4-δ by linarith)]
    have h₁ := mul_le_mul_of_nonpos_right hμ' hu'
    have h₂ := mul_le_mul_of_nonneg_left hlarge (show 0 ≤ δ/16 by positivity)
    dsimp [u] at *
    change 2 ≤ δ*d at hlarge
    change δ/16*2 ≤ δ/16*(δ*d) at h₂
    nlinarith [sq_nonneg δ]
  have hupper : (B.card : ℝ)*p*(u+u^2) - u*((1+δ)*d) ≤ -(δ^2/16)*d := by
    have h₁ := mul_le_mul_of_nonneg_right hμ (show 0 ≤ u+u^2 by dsimp [u]; positivity)
    dsimp [u] at *
    nlinarith [mul_nonneg (sq_nonneg δ) hd]
  let A : Bool → Finset (E n) → Prop := fun b D =>
    if b then u*((1+δ)*d) ≤ u * (D ∩ B).card else (-u)*((1-δ)*d) ≤ (-u)*(D ∩ B).card
  have lower : BondTransfer.prob p (A false) ≤ Real.exp (-(δ^2/16)*d) := by
    have h := certificate_tail p (-u) ((-u)*((1-δ)*d)) hp hp' hun (∅ : Finset (E n)) B (by simp)
    simp only [empty_subset, true_and, card_empty, pow_zero, one_mul] at h
    simpa only [A, Bool.false_eq_true, if_false] using h.trans (Real.exp_le_exp.mpr hlower)
  have upper : BondTransfer.prob p (A true) ≤ Real.exp (-(δ^2/16)*d) := by
    have h := certificate_tail p u (u*((1+δ)*d)) hp hp' hu (∅ : Finset (E n)) B (by simp)
    simp only [empty_subset, true_and, card_empty, pow_zero, one_mul] at h
    simpa only [A, if_true] using h.trans (Real.exp_le_exp.mpr hupper)
  calc
    _ ≤ BondTransfer.prob p (fun D => ∃ b ∈ (univ : Finset Bool), A b D) := by
      apply prob_mono hp hp'
      intro D h
      have heq : (graph D).degree x = (D ∩ B).card := by
        rw [← (graph D).card_incidenceFinset_eq_degree, ← boundary_singleton, edgeFinset_inter_boundary]
      rw [heq, le_abs] at h
      change δ*d ≤ _ ∨ δ*d ≤ _ at h
      have hu₀ : 0 ≤ u := by dsimp [u]; positivity
      rcases h with h | h
      · exact ⟨true, mem_univ _, mul_le_mul_of_nonneg_left (by nlinarith) hu₀⟩
      · exact ⟨false, mem_univ _, mul_le_mul_of_nonpos_left (by nlinarith) (by linarith)⟩
    _ ≤ _ := by
      refine (prob_union univ hp hp' A).trans ?_
      rw [Fintype.sum_bool]
      linarith

def rootedBad {n : ℕ} (x : V n) (p : ℝ) (D : Finset (E n)) : Prop :=
  ∃ S : Finset (V n), x ∈ S ∧ 2 ≤ S.card ∧ 2*S.card ≤ n ∧
    ((graph D).induce (↑S : Set (V n))).Connected ∧
    ((D ∩ boundary S).card : ℝ) ≤ (9/8 : ℝ)*((n : ℝ)*p)

/-- Sum the probabilities of small connected cuts by the number of vertices on their rooted side. -/
lemma rooted_failure_probability {n : ℕ} (hn : 8 ≤ n) (x : V n) {p : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : cutBase ((n : ℝ)*p) ≤ 1/2) :
    BondTransfer.prob p (rootedBad x p) ≤ 2 * cutBase ((n : ℝ)*p) := by
  let d : ℝ := (n : ℝ)*p
  let q : ℝ := cutBase d
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hq₀ : 0 ≤ q := cutBase_nonneg hd
  let C := fun j => (((univ : Finset (V n)).powersetCard (j+2)).filter (fun S => x ∈ S))
  let A : Finset (V n) → Finset (E n) → Prop := fun S D =>
    2*S.card ≤ n ∧ ((graph D).induce (↑S : Set (V n))).Connected ∧
      ((D ∩ boundary S).card : ℝ) ≤ (9/8 : ℝ)*d
  have hlocal (j : ℕ) (S : Finset (V n)) (hS : S ∈ C j) :
      BondTransfer.prob p (A S) ≤
        (((j+2)^2 : ℕ).choose (j+1) : ℝ) * (p^(j+1) * Real.exp (-(1/128 : ℝ)*d*(j+2 : ℕ))) := by
    have hc : S.card = j+2 := (mem_powersetCard.mp (mem_filter.mp hS).1).2
    by_cases hs : 2 * S.card ≤ n
    · let Tset := S.sym2.powersetCard (j+1)
      let B : Finset (E n) → Finset (E n) → Prop := fun T D =>
        T ⊆ D ∧ ((D ∩ boundary S).card : ℝ) ≤ (9/8 : ℝ)*d
      have hsub : BondTransfer.prob p (A S) ≤ BondTransfer.prob p (fun D => ∃ T ∈ Tset, B T D) := by
        apply prob_mono hp hp'
        intro D hD
        obtain ⟨T, hT, hT'⟩ := connected_certificate S D hD.2.1
        rw [hc, show j + 2 - 1 = j + 1 by omega] at hT
        exact ⟨T, hT, hT', hD.2.2⟩
      refine hsub.trans ((prob_union Tset hp hp' B).trans ?_)
      calc
        _ ≤ ∑ T ∈ Tset, p^(j+1) * Real.exp (-(1/128 : ℝ)*d*(j+2 : ℕ)) := by
          apply sum_le_sum
          intro T hT
          obtain ⟨hT, hTc⟩ := mem_powersetCard.mp hT
          have htail := small_boundary_tail hn S (by omega) hs T hT hp hp'
          rwa [hc, hTc] at htail
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul, card_powersetCard]
          gcongr
          exact card_sym2_le S |>.trans_eq (by rw [hc])
    · have hzero : BondTransfer.prob p (A S) = 0 := by simp [A, hs, BondTransfer.prob]
      rw [hzero]
      positivity
  have hgroup (j : ℕ) :
      BondTransfer.prob p (fun D => ∃ S ∈ C j, A S D) ≤ q^(j+1) := by
    refine (prob_union (C j) hp hp' A).trans ?_
    calc
      _ ≤ ∑ S ∈ C j, (((j+2)^2 : ℕ).choose (j+1) : ℝ) *
          (p^(j+1)*Real.exp (-(1/128 : ℝ)*d*(j+2 : ℕ))) :=
        sum_le_sum (fun S hS => hlocal j S hS)
      _ ≤ ((n-1).choose (j+1) : ℝ) * (((j+2)^2 : ℕ).choose (j+1) : ℝ) *
          p^(j+1)*Real.exp (-(1/128 : ℝ)*d*(j+2 : ℕ)) := by
        rw [sum_const, nsmul_eq_mul, ← mul_assoc, ← mul_assoc]
        have hc := rooted_sets_count x (j+2)
        rw [show j + 2 - 1 = j + 1 by omega] at hc
        gcongr
      _ ≤ q^(j+1) := by
        have hc := certificate_count_bound n (j+2) (by omega : 2 ≤ j+2) hp
        rw [show j + 2 - 1 = j + 1 by omega] at hc
        dsimp [q, cutBase]
        rw [mul_pow, ← Real.exp_nat_mul (-(1/128 : ℝ)*d) (j+1)]
        refine mul_le_mul hc (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) (by positivity)
        have hd' := mul_nonpos_of_nonpos_of_nonneg (show -(1/128 : ℝ) ≤ 0 by norm_num) hd
        push_cast
        nlinarith
  calc
    _ ≤ BondTransfer.prob p (fun D => ∃ j ∈ range n, ∃ S ∈ C j, A S D) := by
      apply prob_mono hp hp'
      intro D hD
      obtain ⟨S, hx, hc, hsmall, hconn, hbd⟩ := hD
      refine ⟨S.card-2, mem_range.mpr (by omega), S, ?_, hsmall, hconn, hbd⟩
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, by omega⟩, hx⟩
    _ ≤ ∑ j ∈ range n, q^(j+1) :=
      (prob_union (range n) hp hp' (fun j D => ∃ S ∈ C j, A S D)).trans
        (sum_le_sum (fun j _ => hgroup j))
    _ ≤ 2*q := by
      simp only [pow_succ', ← mul_sum]
      have hgeom : (∑ j ∈ range n, q^j) ≤ 2 := by
        rw [geom_sum_eq (by dsimp [q, d] at *; linarith)]
        rw [div_le_iff_of_neg (by dsimp [q, d] at *; linarith : q - 1 < 0)]
        nlinarith [pow_nonneg hq₀ n]
      nlinarith [mul_le_mul_of_nonneg_left hgeom hq₀]

lemma success_of_good {n : ℕ} (s t : V n) (hst : s ≠ t) {p δ ε : ℝ}
    (hδ' : δ ≤ 1/8) (hδε : δ ≤ ε) (hd : 0 ≤ (n : ℝ)*p)
    (D : Finset (E n)) (hs : ¬ rootedBad s p D) (ht : ¬ rootedBad t p D)
    (hdegS : ¬ δ*((n : ℝ)*p) ≤ |((graph D).degree s : ℝ) - (n : ℝ)*p|)
    (hdegT : ¬ δ*((n : ℝ)*p) ≤ |((graph D).degree t : ℝ) - (n : ℝ)*p|) :
    CutFinite.success s t ε ((n : ℝ)*p) D := by
  let d : ℝ := (n : ℝ)*p
  have hm : |((min ((graph D).degree s) ((graph D).degree t) : ℕ) : ℝ)-d| < δ*d := by
    rcases le_total ((graph D).degree s) ((graph D).degree t) with h | h
    · simpa only [min_eq_left h, d] using lt_of_not_ge hdegS
    · simpa only [min_eq_right h, d] using lt_of_not_ge hdegT
  refine ⟨exact_of_small_boundary _ s t ?_, edgeDelete_isolate _ hst, hm.trans_le (mul_le_mul_of_nonneg_right hδε hd)⟩
  intro x hx S hS hc hsmall hconn
  rw [edgeFinset_inter_boundary]
  by_contra! h
  have hm' := (abs_lt.mp hm).2
  have hthr := mul_le_mul_of_nonneg_right hδ' hd
  have hbound : ((D ∩ boundary S).card : ℝ) ≤ (9/8 : ℝ)*d := by
    have hc' : ((D ∩ boundary S).card : ℝ) <
        ((min ((graph D).degree s) ((graph D).degree t) : ℕ) : ℝ) := by exact_mod_cast h
    dsimp [d] at *
    linarith
  have hbad : rootedBad x p D := ⟨S, hS, hc, hsmall, hconn, hbound⟩
  rcases hx with rfl | rfl
  · exact hs hbad
  · exact ht hbad

set_option maxHeartbeats 600000 in
lemma failure_probability (m : ℕ) (hm : 8 ≤ m+2) {p δ ε : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hδ : 0 < δ) (hδ' : δ ≤ 1/8) (hδε : δ ≤ ε)
    (hd : 2 ≤ δ*((↑(m+2) : ℝ)*p)) (hq : cutBase ((↑(m+2) : ℝ)*p) ≤ 1/2) :
    1 - BondTransfer.prob p (CutFinite.success (0 : Fin (m+2)) 1 ε ((↑(m+2) : ℝ)*p)) ≤
      4 * cutBase ((↑(m+2) : ℝ)*p) + 4 * Real.exp (-(δ^2/16)*((↑(m+2) : ℝ)*p)) := by
  let n := m+2
  let d : ℝ := (n : ℝ)*p
  let s : V n := 0
  let t : V n := 1
  have hst : s ≠ t := by
    intro h
    have he := congrArg Fin.val h
    change 0 % n = 1 % n at he
    rw [Nat.mod_eq_of_lt (by omega : 0 < n), Nat.mod_eq_of_lt (by omega : 1 < n)] at he
    omega
  let B : Fin 4 → Finset (E n) → Prop := ![rootedBad s p, rootedBad t p,
    (fun D => δ*d ≤ |((graph D).degree s : ℝ)-d|),
    (fun D => δ*d ≤ |((graph D).degree t : ℝ)-d|)]
  rw [← prob_compl]
  refine (prob_mono hp hp' (B := fun D => ∃ i ∈ (univ : Finset (Fin 4)), B i D) ?_).trans
    ((prob_union univ hp hp' B).trans ?_)
  · intro D hD
    by_contra! h
    have hs := h 0 (mem_univ _)
    have ht := h 1 (mem_univ _)
    have hds := h 2 (mem_univ _)
    have hdt := h 3 (mem_univ _)
    simp [B] at hs ht hds hdt
    exact hD (success_of_good s t hst hδ' hδε (by positivity) D hs ht
      (not_le.mpr hds) (not_le.mpr hdt))
  · rw [Fin.sum_univ_four]
    have hs := rooted_failure_probability hm s hp hp' hq
    have ht := rooted_failure_probability hm t hp hp' hq
    have hds := degree_failure_probability s hp hp' hδ hδ' hd
    have hdt := degree_failure_probability t hp hp' hδ hδ' hd
    change BondTransfer.prob p (rootedBad s p) + BondTransfer.prob p (rootedBad t p) +
      BondTransfer.prob p (fun D => δ*d ≤ |((graph D).degree s : ℝ)-d|) +
      BondTransfer.prob p (fun D => δ*d ≤ |((graph D).degree t : ℝ)-d|) ≤
      4 * cutBase d + 4 * Real.exp (-(δ^2/16)*d)
    dsimp [d, n] at *
    linarith

lemma general_case (p : ℕ → ℝ) (hp : ∀ᶠ n in atTop, 0 ≤ p n ∧ p n ≤ 1)
    (hd : Tendsto (fun n : ℕ => (n : ℝ)*p n) atTop atTop)
    (ε : ℝ) (hε : 0 < ε) : Tendsto (cutProbability p ε) atTop (𝓝 1) := by
  let δ := min ε (1/8 : ℝ)
  have hδ : 0 < δ := lt_min hε (by norm_num)
  have hδε : δ ≤ ε := min_le_left _ _
  have hδ' : δ ≤ 1/8 := min_le_right _ _
  let d : ℕ → ℝ := fun m => (↑(m+2) : ℝ) * p (m+2)
  have hshift : Tendsto (fun m : ℕ => m+2) atTop atTop := tendsto_add_atTop_nat 2
  have hdiv : Tendsto d atTop atTop := hd.comp hshift
  have hpShift : ∀ᶠ m : ℕ in atTop, 0 ≤ p (m+2) ∧ p (m+2) ≤ 1 := hshift.eventually hp
  have hq : Tendsto (fun m => cutBase (d m)) atTop (𝓝 0) := tendsto_cutBase.comp hdiv
  have hw : Tendsto (fun m => Real.exp (-(δ^2/16)*d m)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (hdiv.const_mul_atTop_of_neg (neg_lt_zero.mpr (by positivity)))
  have hsmall : Tendsto (fun m => 1 - (4*cutBase (d m) + 4*Real.exp (-(δ^2/16)*d m))) atTop (𝓝 1) := by
    simpa using ((hq.const_mul 4).add (hw.const_mul 4)).const_sub 1
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hsmall tendsto_const_nhds
  · have hld : Tendsto (fun m => δ * d m) atTop atTop := hdiv.const_mul_atTop hδ
    filter_upwards [hpShift, eventually_ge_atTop (6 : ℕ), hld.eventually_ge_atTop 2,
      hq.eventually_lt_const (show (0 : ℝ) < 1/2 by norm_num)] with m hp hm hld hq
    have h := failure_probability m (by omega) hp.1 hp.2 hδ hδ' hδε hld hq.le
    change 1 - _ ≤ cutProbability p ε m
    unfold cutProbability
    linarith
  · filter_upwards [hpShift] with m hp
    exact prob_le_one hp.1 hp.2 _

end
end OMA.Mo131310Proof

theorem OMA.solution : type_of% @OMA.S_mo_131310.main :=
  ⟨OMA.Mo131310Proof.general_case, OMA.Mo131310Proof.log_case OMA.Mo131310Proof.general_case⟩
