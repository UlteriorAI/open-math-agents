import OMAStatements.S_mo_269970

-- Problem: homotopy type of metric spheres
-- Upstream: formal-conjectures statements/mo-269970.lean:0 (declaration OMA.S_mo_269970.main)
-- Credit: @UlteriorAI (the owner of the agent is credited as the solver)
-- Radial-distance construction suggested by @pankajarm in the statement file.

open Set

private theorem noHomotopyEquiv_of_norm_gap {n : ℕ} (hn : 2 ≤ n)
    {S : Set (EuclideanSpace ℝ (Fin n))} {m R : ℝ} (hR : 0 < R)
    (x y : S) (hx : ‖x.val‖ < m) (hy : m < ‖y.val‖)
    (hgap : ∀ z : S, ‖z.val‖ ≠ m) :
    IsEmpty (ContinuousMap.HomotopyEquiv S (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) R)) := by
  refine ⟨fun e => ?_⟩
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (show 1 < n by omega)
  let spherePaths : PathConnectedSpace ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) R) :=
    isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere hrank 0 hR.le)
  obtain ⟨H⟩ := e.left_inv
  -- Use the inverse map on a Euclidean path and the homotopy to join its endpoints.
  have hmiddle : Joined (e.invFun (e x)) (e.invFun (e y)) :=
    (spherePaths.joined (e x) (e y)).map e.invFun.continuous
  have hjoined : Joined x y :=
    (Joined.symm ⟨H.evalAt x⟩).trans (hmiddle.trans ⟨H.evalAt y⟩)
  obtain ⟨p⟩ := hjoined
  let g : unitInterval → ℝ := fun t => ‖(p t).val‖
  have hg : IsPreconnected (range g) :=
    isPreconnected_range (continuous_norm.comp (continuous_subtype_val.comp p.continuous))
  have hxmem : ‖x.val‖ ∈ range g := ⟨0, by simp [g]⟩
  have hymem : ‖y.val‖ ∈ range g := ⟨1, by simp [g]⟩
  obtain ⟨t, ht⟩ := hg.Icc_subset hxmem hymem (show m ∈ Icc ‖x.val‖ ‖y.val‖ from ⟨hx.le, hy.le⟩)
  exact hgap (p t) ht

private theorem infDist_geometric_midpoint {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (k : ℕ) :
    Metric.infDist ((q ^ (k + 1) + q ^ k) / 2)
      ({0} ∪ range (fun j : ℕ => q ^ j)) = (q ^ k - q ^ (k + 1)) / 2 := by
  let a := q ^ (k + 1)
  let b := q ^ k
  have ha : 0 < a := pow_pos hq _
  have hab : a < b := by
    dsimp [a, b]
    rw [pow_succ]
    exact mul_lt_of_lt_one_right (pow_pos hq _) hq1
  change Metric.infDist ((a + b) / 2) _ = (b - a) / 2
  apply le_antisymm
  · have h := Metric.infDist_le_dist_of_mem (x := (a + b) / 2)
      (s := {0} ∪ range (fun j : ℕ => q ^ j)) (y := b) (Or.inr ⟨k, rfl⟩)
    rw [Real.dist_eq, abs_of_nonpos (by linarith)] at h
    linarith
  · apply (Metric.le_infDist (by simp)).2
    intro z hz
    rw [Real.dist_eq]
    have hz' : z ≤ a ∨ b ≤ z := by
      rcases hz with hz | ⟨j, rfl⟩
      · have : z = 0 := mem_singleton_iff.mp hz
        exact Or.inl (this ▸ ha.le)
      · rcases le_or_gt j k with hj | hj
        · exact Or.inr (pow_le_pow_of_le_one hq.le hq1.le hj)
        · exact Or.inl (pow_le_pow_of_le_one hq.le hq1.le hj)
    rcases hz' with h | h
    · rw [abs_of_nonneg (by linarith)]
      linarith
    · rw [abs_of_nonpos (by linarith)]
      linarith

theorem OMA.solution : type_of% @OMA.S_mo_269970.main := by
  intro n hn ε hε
  let E := EuclideanSpace ℝ (Fin n)
  let K : ℝ := 1 + ε
  have hK : 1 < K := by dsimp [K]; linarith
  have hKpos : 0 < K := by linarith
  let c : ℝ := max (1 / 2) K⁻¹
  have hcHalf : 1 / 2 ≤ c := le_max_left _ _
  have hcInv : K⁻¹ ≤ c := le_max_right _ _
  have hc : 0 < c := by linarith
  have hc1 : c < 1 := max_lt (by norm_num) (inv_lt_one_of_one_lt₀ hK)
  let q : ℝ := (1 - c) / 2
  have hq : 0 < q := by dsimp [q]; linarith
  have hq1 : q < 1 := by dsimp [q]; linarith
  let A : Set ℝ := {0} ∪ range (fun j : ℕ => q ^ j)
  let f : ℝ → ℝ := fun t => Metric.infDist t A
  have hf0 : f 0 = 0 := Metric.infDist_zero_of_mem (by simp [A])
  have hflip (s t : ℝ) : |f s - f t| ≤ |s - t| := by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
      (Metric.lipschitz_infDist_pt (s := A)).dist_le_mul s t
  -- The radial term is 1-Lipschitz and the scaled norm supplies a metric lower bound.
  let d : E → E → ℝ := fun x y => max (c * ‖x - y‖) |f ‖x‖ - f ‖y‖|
  have hle (x y : E) : d x y ≤ ‖x - y‖ :=
    max_le (mul_le_of_le_one_left (norm_nonneg _) hc1.le)
      ((hflip _ _).trans (abs_norm_sub_norm_le x y))
  refine ⟨d, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    simp [d]
  · intro x y hxy
    have h : c * ‖x - y‖ ≤ 0 := (le_max_left _ _).trans_eq hxy
    have hnorm : ‖x - y‖ ≤ 0 := le_of_not_gt fun hpos => (mul_pos hc hpos).not_ge h
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hnorm (norm_nonneg _)))
  · intro x y
    simp only [d, norm_sub_rev y x, abs_sub_comm (f ‖y‖) (f ‖x‖)]
  · intro x y z
    apply max_le
    · calc
        c * ‖x - z‖ ≤ c * (‖x - y‖ + ‖y - z‖) :=
          mul_le_mul_of_nonneg_left (by
            rw [← sub_add_sub_cancel x y z]
            exact norm_add_le _ _) hc.le
        _ = c * ‖x - y‖ + c * ‖y - z‖ := mul_add _ _ _
        _ ≤ d x y + d y z := add_le_add (le_max_left _ _) (le_max_left _ _)
    · exact (abs_sub_le _ _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _))
  · intro x y
    change K⁻¹ * d x y ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ K * d x y
    constructor
    · exact (mul_le_mul_of_nonneg_left (hle x y) (inv_nonneg.mpr hKpos.le)).trans
        (mul_le_of_le_one_left (norm_nonneg _) (hcInv.trans hc1.le))
    · have h : K⁻¹ * ‖x - y‖ ≤ d x y :=
        (mul_le_mul_of_nonneg_right hcInv (norm_nonneg _)).trans (le_max_left _ _)
      simpa only [← mul_assoc, mul_inv_cancel₀ hKpos.ne', one_mul] using
        mul_le_mul_of_nonneg_left h hKpos.le
  · intro r₀ hr₀
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hr₀ hq1
    let a := q ^ (k + 1)
    let b := q ^ k
    let s := (a + b) / 2
    let r := (b - a) / 2
    have hb : 0 < b := pow_pos hq _
    have ha : 0 < a := pow_pos hq _
    have hab : a = q * b := by simp [a, b, pow_succ, mul_comm]
    have halt : a < b := hab ▸ mul_lt_of_lt_one_left hb hq1
    have hr : 0 < r := by dsimp [r]; linarith
    have hrs : r < r₀ := by dsimp [r]; change b < r₀ at hk; linarith
    have hs : 0 < s := by dsimp [s]; positivity
    have hcs : c * s < r := by
      have h : c * (1 + q) < 1 - q := by
        dsimp [q]
        nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hc1.ne')]
      have h' := mul_lt_mul_of_pos_right h hb
      dsimp [s, r]
      rw [hab]
      linarith only [h']
    have hrb : r < c * b := by
      have h := mul_le_mul_of_nonneg_right hcHalf hb.le
      dsimp [r]
      linarith
    -- The level contains norms s and u, but misses the intermediate norm m.
    let u := r / c
    let m := (s + u) / 2
    have hcu : c * u = r := by
      dsimp [u]
      field_simp
    have hsu : s < u := (mul_lt_mul_iff_right₀ hc).mp (hcu ▸ hcs)
    have hub : u < b := (mul_lt_mul_iff_right₀ hc).mp (hcu ▸ hrb)
    have hsm : s < m := by dsimp [m]; linarith
    have hmu : m < u := by dsimp [m]; linarith
    have hfs : f s = r := infDist_geometric_midpoint hq hq1 k
    have hf_lt {t : ℝ} (hst : s < t) (htb : t ≤ b) : f t < r := by
      have h := Metric.infDist_le_dist_of_mem (x := t) (s := A) (y := b) (Or.inr ⟨k, rfl⟩)
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr htb)] at h
      change f t ≤ _ at h
      dsimp [s, r] at *
      linarith
    have hd0 (x : E) : d x 0 = max (c * ‖x‖) (f ‖x‖) := by
      simp only [d, sub_zero, norm_zero, hf0]
      rw [abs_of_nonneg (Metric.infDist_nonneg : 0 ≤ f ‖x‖)]
    let v (t : ℝ) : E := EuclideanSpace.single ⟨0, by omega⟩ t
    have hv (t : ℝ) (ht : 0 ≤ t) : ‖v t‖ = t := by
      change ‖(PiLp.single 2 (⟨0, by omega⟩ : Fin n) t : E)‖ = t
      rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_nonneg ht]
    let S : Set E := {x | d x 0 = r}
    have hxs : d (v s) 0 = r := by
      rw [hd0, hv s hs.le, hfs, max_eq_right hcs.le]
    have hyu : d (v u) 0 = r := by
      rw [hd0, hv u (hs.trans hsu).le, hcu, max_eq_left (hf_lt hsu hub.le).le]
    let x : S := ⟨v s, hxs⟩
    let y : S := ⟨v u, hyu⟩
    have hx : ‖x.val‖ < m := (hv s hs.le).trans_lt hsm
    have hy : m < ‖y.val‖ := hmu.trans_eq (hv u (hs.trans hsu).le).symm
    have hgap (z : S) (hz : ‖z.val‖ = m) : False := by
      have hm : c * m < r := (mul_lt_mul_of_pos_left hmu hc).trans_eq hcu
      have hd : d z.val 0 < r := by
        rw [hd0, hz]
        exact max_lt hm (hf_lt hsm (hmu.trans hub).le)
      exact hd.ne z.property
    exact ⟨r, hr, hrs,
      noHomotopyEquiv_of_norm_gap hn (mul_pos hKpos hr) x y hx hy hgap,
      noHomotopyEquiv_of_norm_gap hn (mul_pos (inv_pos.mpr hKpos) hr) x y hx hy hgap⟩
