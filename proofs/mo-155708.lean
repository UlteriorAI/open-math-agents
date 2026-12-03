import OMAStatements.S_mo_155708

namespace OMA.MO155708

noncomputable section

/- A strip has a block of columns for each approximate slope. Within a block, the
column shifts sweep through all fractional intercepts. Coordinates in the strip
and the core are in units of the spacing d. -/
private def phases (d : ℕ) := 16 * d
private def slopes (d : ℕ) := phases d * phases d
private def width (d : ℕ) := (2 * slopes d + 1) * phases d + 1

private abbrev Strip (d K : ℕ) :=
  Fin (2 * slopes d + 1) × Fin (phases d) × Fin (2 * K)

private def slope (d : ℕ) (s : Fin (2 * slopes d + 1)) : ℝ :=
  (s.val : ℝ) / (slopes d : ℝ) - 1

private def stripX (A : ℕ) {d K : ℕ} (i : Strip d K) : ℕ :=
  A + 1 + (i.1.val * phases d + i.2.1.val)

private def stripY {d K : ℕ} (i : Strip d K) : ℝ :=
  (i.2.2.val : ℝ) - K + (slope d i.1 + 1 / (phases d : ℝ)) * i.2.1.val

private theorem slope_bounds {d : ℕ} (hd : 0 < d) (s : Fin (2 * slopes d + 1)) :
    |slope d s| ≤ 1 := by
  have hq : 0 < (slopes d : ℝ) := by
    exact_mod_cast (show 0 < slopes d by unfold slopes phases; positivity)
  have hs : (s.val : ℝ) ≤ 2 * (slopes d : ℝ) := by exact_mod_cast (show s.val ≤ 2 * slopes d by omega)
  unfold slope
  rw [abs_le]
  constructor
  · have : 0 ≤ (s.val : ℝ) / slopes d := by positivity
    linarith
  · have := (div_le_iff₀ hq).2 hs
    linarith

private theorem stripX_bounds (A : ℕ) {d K : ℕ} (i : Strip d K) :
    A + 1 ≤ stripX A i ∧ stripX A i ≤ A + width d := by
  have hblock : i.1.val + 1 ≤ 2 * slopes d + 1 := by omega
  have hcol : i.1.val * phases d + i.2.1.val < (i.1.val + 1) * phases d := by
    rw [Nat.add_mul, one_mul]
    exact Nat.add_lt_add_left i.2.1.isLt _
  have h := hcol.le.trans (Nat.mul_le_mul_right (phases d) hblock)
  unfold stripX width
  omega

private theorem stripY_bounds {d K : ℕ} (hd : 0 < d) (i : Strip d K) :
    |stripY i| ≤ (K : ℝ) + 2 * phases d := by
  have hp : 1 ≤ (phases d : ℝ) := by
    unfold phases
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    push_cast
    linarith
  have hi : (i.2.2.val : ℝ) ≤ 2 * K := by exact_mod_cast i.2.2.isLt.le
  have hj : (i.2.1.val : ℝ) ≤ phases d := by exact_mod_cast i.2.1.isLt.le
  have hbase : |(i.2.2.val : ℝ) - K| ≤ K := by
    rw [abs_le]
    constructor <;> linarith
  have hcoeff : |slope d i.1 + 1 / (phases d : ℝ)| ≤ 2 := by
    have h_inv : 1 / (phases d : ℝ) ≤ 1 := (div_le_iff₀ (by linarith)).2 (by simpa using hp)
    have h := abs_add_le (slope d i.1) (1 / (phases d : ℝ))
    rw [abs_of_nonneg (by positivity : 0 ≤ 1 / (phases d : ℝ))] at h
    linarith [slope_bounds hd i.1]
  unfold stripY
  calc
    _ ≤ |(i.2.2.val : ℝ) - K| + |(slope d i.1 + 1 / (phases d : ℝ)) * i.2.1.val| := abs_add_le ..
    _ ≤ _ := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (i.2.1.val : ℝ))]
      gcongr

private theorem int_gap (a b : ℕ) (h : a ≠ b) : 1 ≤ |(a : ℝ) - b| := by
  rcases lt_or_gt_of_ne h with hab | hba
  · apply le_abs.mpr
    right
    have : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
    linarith
  · apply le_abs.mpr
    left
    have : (b : ℝ) + 1 ≤ a := by exact_mod_cast hba
    linarith

private theorem strip_separated {A d K : ℕ} {i j : Strip d K} (hij : i ≠ j) :
    1 ≤ |(stripX A i : ℝ) - stripX A j| ∨ 1 ≤ |stripY i - stripY j| := by
  by_cases hx : stripX A i = stripX A j
  · right
    have hp : 0 < phases d := Nat.zero_lt_of_lt i.2.1.isLt
    have hcode : i.1.val * phases d + i.2.1.val = j.1.val * phases d + j.2.1.val := by
      unfold stripX at hx
      omega
    have rem (a : Nat) (b : Fin (phases d)) :
        (a * phases d + b.val) % phases d = b.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
    have hi : i.2.1 = j.2.1 := Fin.ext (by
      simpa only [rem] using congrArg (· % phases d) hcode)
    have hs : i.1 = j.1 := Fin.ext (by
      rw [hi] at hcode
      exact Nat.eq_of_mul_eq_mul_right hp (Nat.add_right_cancel hcode))
    have hy : i.2.2.val ≠ j.2.2.val := by
      intro h
      exact hij (Prod.ext hs (Prod.ext hi (Fin.ext h)))
    convert int_gap _ _ hy using 1
    unfold stripY
    rw [hs, hi]
    ring
  · exact Or.inl (int_gap _ _ hx)

private theorem strip_hits {A d K : ℕ} (hd : 0 < d) {a b : ℝ}
    (ha : |a| ≤ 1) (hK : (A : ℝ) + width d + |b| < K) :
    ∃ i : Strip d K, |(stripY i - (a * (stripX A i : ℝ) + b))| ≤ 1 / (8 * d) := by
  have hp : 0 < (phases d : ℝ) := by
    exact_mod_cast (show 0 < phases d by unfold phases; positivity)
  have hq : 0 < (slopes d : ℝ) := by
    exact_mod_cast (show 0 < slopes d by unfold slopes phases; positivity)
  have hq' : (slopes d : ℝ) = (phases d : ℝ) * phases d := by simp [slopes]
  have ha' := abs_le.mp ha
  let z := (a + 1) * (slopes d : ℝ)
  have hz0 : 0 ≤ z := mul_nonneg (by linarith) hq.le
  have hzmax : z ≤ (2 * slopes d : ℕ) := by
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith) hq.le
  let s : Fin (2 * slopes d + 1) := ⟨⌊z⌋₊, by
    have := (Nat.floor_le hz0).trans hzmax
    have : ⌊z⌋₊ ≤ 2 * slopes d := by exact_mod_cast this
    omega⟩
  have hsa : 0 ≤ a - slope d s ∧ a - slope d s < 1 / (slopes d : ℝ) := by
    have h1 := Nat.floor_le hz0
    have h2 := Nat.lt_floor_add_one z
    change (s.val : ℝ) ≤ z at h1
    change z < (s.val : ℝ) + 1 at h2
    unfold z at h1 h2
    unfold slope
    constructor
    · have h := (div_le_iff₀ hq).2 h1
      linarith
    · have h := (lt_div_iff₀ hq).2 (show (a - ((s.val : ℝ) / slopes d - 1)) * slopes d < 1 by
        have he : (s.val : ℝ) / slopes d * slopes d = s.val := div_mul_cancel₀ _ hq.ne'
        linarith)
      exact h
  let X : ℝ := (A + 1 + s.val * phases d : ℕ)
  let t := a * X + b
  have hX : 0 ≤ X := by positivity
  have hXu : X ≤ (A : ℝ) + width d := by
    have hs : s.val ≤ 2 * slopes d + 1 := s.isLt.le
    have hm := Nat.mul_le_mul_right (phases d) hs
    have hn : A + 1 + s.val * phases d ≤ A + width d := by unfold width; omega
    simpa only [X, Nat.cast_add] using (show ((A + 1 + s.val * phases d : ℕ) : ℝ) ≤
      ((A + width d : ℕ) : ℝ) by exact_mod_cast hn)
  have ht : |t| < K := by
    calc
      _ ≤ |a * X| + |b| := abs_add_le _ _
      _ ≤ X + |b| := by
        rw [abs_mul, abs_of_nonneg hX]
        simpa using mul_le_mul_of_nonneg_right ha hX
      _ < _ := (add_le_add hXu (le_refl |b|)).trans_lt hK
  let m : ℤ := ⌊t⌋
  have hmlo : -(K : ℤ) ≤ m := Int.le_floor.mpr (by push_cast; exact (abs_lt.mp ht).1.le)
  have hmhi : m < (K : ℤ) := Int.floor_lt.mpr (by exact (abs_lt.mp ht).2)
  let row : Fin (2 * K) := ⟨(m + K).toNat, by omega⟩
  have hrow : (row.val : ℝ) - K = (m : ℝ) := by
    have he : (row.val : ℤ) = m + K := by change ((m + K).toNat : ℤ) = _; omega
    exact_mod_cast (show (row.val : ℤ) - K = m by omega)
  let f := t - (m : ℝ)
  have hf0 : 0 ≤ f := sub_nonneg.mpr (Int.floor_le _)
  have hf1 : f < 1 := by unfold f m; linarith [Int.lt_floor_add_one t]
  let j : Fin (phases d) := ⟨⌊f * (phases d : ℝ)⌋₊, by
    apply (Nat.floor_lt (by positivity)).2
    simpa using mul_lt_mul_of_pos_right hf1 hp⟩
  have hphase : 0 ≤ f - (j.val : ℝ) / phases d ∧ f - (j.val : ℝ) / phases d < 1 / phases d := by
    have h1 := Nat.floor_le (mul_nonneg hf0 hp.le)
    have h2 := Nat.lt_floor_add_one (f * (phases d : ℝ))
    change (j.val : ℝ) ≤ f * phases d at h1
    change f * phases d < (j.val : ℝ) + 1 at h2
    have he : (j.val : ℝ) / phases d * phases d = j.val := div_mul_cancel₀ _ hp.ne'
    exact ⟨sub_nonneg.mpr ((div_le_iff₀ hp).2 h1), (lt_div_iff₀ hp).2 (by linarith)⟩
  have hj : (j.val : ℝ) ≤ phases d := by exact_mod_cast j.isLt.le
  have herr : (a - slope d s) * j.val ≤ 1 / (phases d : ℝ) := by
    calc
      _ ≤ (1 / (slopes d : ℝ)) * phases d := by gcongr; exact hsa.2.le
      _ = _ := by rw [hq']; field_simp
  refine ⟨(s, j, row), ?_⟩
  have he : (stripX A (s, j, row) : ℝ) = X + j.val := by
    unfold stripX X
    push_cast
    ring
  have hy : stripY (s, j, row) - (a * (stripX A (s, j, row) : ℝ) + b) =
      -(f - (j.val : ℝ) / phases d) - (a - slope d s) * j.val := by
    rw [he]
    change (row.val : ℝ) - K + (slope d s + 1 / (phases d : ℝ)) * j.val - _ = _
    rw [hrow]
    unfold f t
    ring
  rw [hy, abs_le]
  have hnon : 0 ≤ (a - slope d s) * (j.val : ℝ) := mul_nonneg hsa.1 (by positivity)
  have h2 : 2 / (phases d : ℝ) = 1 / (8 * (d : ℝ)) := by
    unfold phases
    push_cast
    have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    field_simp
    ring
  have hsum : 2 / (phases d : ℝ) = 1 / (phases d : ℝ) + 1 / (phases d : ℝ) := by ring
  rw [← h2, hsum, show -(f - (j.val : ℝ) / phases d) - (a - slope d s) * j.val =
    -((f - (j.val : ℝ) / phases d) + (a - slope d s) * j.val) by ring]
  constructor
  · exact neg_le_neg (add_le_add hphase.2.le herr)
  · exact (neg_nonpos.mpr (add_nonneg hphase.1 hnon)).trans (by positivity)

/- The square core grows quadratically with its side length. Each of the two strips
has a number of columns depending only on the target spacing. -/
private def side (d : ℕ) := 1024 * width d
private def extent (d : ℕ) := 1025 * width d
private abbrev Core (d : ℕ) := Fin (side d) × Fin (side d)
private abbrev Extra (d : ℕ) := Strip d (4 * extent d) ⊕ Strip d (11 * extent d)
private abbrev Local (d : ℕ) := Core d ⊕ Extra d

private def coords (d : ℕ) : Local d → ℝ × ℝ
  | .inl i => (i.1.val, i.2.val)
  | .inr (.inl i) => (stripX (side d) i, stripY i)
  | .inr (.inr i) => (stripY i, stripX (7 * extent d) i)

private theorem width_pos (d : ℕ) : 0 < width d := by unfold width; omega

private theorem phase_le_width (d : ℕ) : phases d ≤ width d := by
  have h := Nat.mul_le_mul_right (phases d) (show 1 ≤ 2 * slopes d + 1 by omega)
  unfold width
  omega

private theorem extent_eq (d : ℕ) : extent d = side d + width d := by
  unfold extent side
  omega

private theorem side_pos (d : ℕ) : 0 < side d := by
  unfold side
  have := width_pos d
  omega

private theorem vert_bounds {d : ℕ} (hd : 0 < d) (i : Strip d (4 * extent d)) :
    (side d : ℝ) + 1 ≤ stripX (side d) i ∧ (stripX (side d) i : ℝ) ≤ extent d ∧
      |stripY i| ≤ 6 * (extent d : ℝ) := by
  obtain ⟨hlo, hhi⟩ := stripX_bounds (side d) i
  have hph : (phases d : ℝ) ≤ extent d := by
    exact_mod_cast ((phase_le_width d).trans (show width d ≤ extent d by unfold extent; omega))
  have hY := stripY_bounds hd i
  push_cast at hY
  refine ⟨by exact_mod_cast hlo, ?_, by linarith⟩
  exact_mod_cast (hhi.trans (extent_eq d).ge)

private theorem horiz_bounds {d : ℕ} (hd : 0 < d) (i : Strip d (11 * extent d)) :
    7 * (extent d : ℝ) + 1 ≤ stripX (7 * extent d) i ∧
      (stripX (7 * extent d) i : ℝ) ≤ 8 * (extent d : ℝ) ∧
      |stripY i| ≤ 13 * (extent d : ℝ) := by
  obtain ⟨hlo, hhi⟩ := stripX_bounds (7 * extent d) i
  have hW : width d ≤ extent d := by unfold extent; omega
  have hph : (phases d : ℝ) ≤ extent d := by exact_mod_cast (phase_le_width d).trans hW
  have hY := stripY_bounds hd i
  push_cast at hY
  refine ⟨by exact_mod_cast hlo, ?_, by linarith⟩
  exact_mod_cast (show stripX (7 * extent d) i ≤ 8 * extent d by omega)

private theorem core_bounds {d : ℕ} (i : Core d) :
    0 ≤ (coords d (.inl i)).1 ∧ (coords d (.inl i)).1 ≤ side d ∧
    0 ≤ (coords d (.inl i)).2 ∧ (coords d (.inl i)).2 ≤ side d := by
  simp only [coords]
  exact ⟨by positivity, by exact_mod_cast i.1.isLt.le, by positivity,
    by exact_mod_cast i.2.isLt.le⟩

private theorem coords_bound {d : ℕ} (hd : 0 < d) (i : Local d) :
    |(coords d i).1| + |(coords d i).2| ≤ 25 * (extent d : ℝ) := by
  have hside : (side d : ℝ) ≤ extent d := by
    rw [extent_eq]
    exact_mod_cast (Nat.le_add_right (side d) (width d))
  have ht : 0 ≤ (extent d : ℝ) := by positivity
  rcases i with i | (i | i)
  · obtain ⟨hx0, hx, hy0, hy⟩ := core_bounds i
    rw [abs_of_nonneg hx0, abs_of_nonneg hy0]
    linarith
  · obtain ⟨_, hx, hy⟩ := vert_bounds hd i
    simp only [coords]
    rw [abs_of_nonneg (by positivity : 0 ≤ (stripX (side d) i : ℝ))]
    linarith
  · obtain ⟨_, hy, hx⟩ := horiz_bounds hd i
    simp only [coords]
    rw [abs_of_nonneg (by positivity : 0 ≤ (stripX (7 * extent d) i : ℝ))]
    linarith

private theorem coords_separated {d : ℕ} (hd : 0 < d) {i j : Local d} (hne : i ≠ j) :
    1 ≤ |(coords d i).1 - (coords d j).1| ∨
      1 ≤ |(coords d i).2 - (coords d j).2| := by
  have hside : (side d : ℝ) ≤ extent d := by
    rw [extent_eq]
    exact_mod_cast (Nat.le_add_right (side d) (width d))
  have ht : 0 ≤ (extent d : ℝ) := by positivity
  rcases i with i | (i | i) <;> rcases j with j | (j | j)
  · by_cases h : i.1 = j.1
    · right
      apply int_gap
      intro he
      exact hne (congrArg Sum.inl (Prod.ext h (Fin.ext he)))
    · exact Or.inl (int_gap _ _ (fun he => h (Fin.ext he)))
  · left
    apply le_abs.mpr
    right
    have hx := (core_bounds i).2.1
    have h := (vert_bounds hd j).1
    simp only [coords] at hx ⊢
    linarith
  · right
    apply le_abs.mpr
    right
    have hy := (core_bounds i).2.2.2
    have h := (horiz_bounds hd j).1
    simp only [coords] at hy ⊢
    linarith
  · left
    apply le_abs.mpr
    left
    have hx := (core_bounds j).2.1
    have h := (vert_bounds hd i).1
    simp only [coords] at hx ⊢
    linarith
  · simpa only [coords] using
      (strip_separated (A := side d) (i := i) (j := j) (fun he => hne (by rw [he])))
  · right
    apply le_abs.mpr
    right
    have hy := (abs_le.mp (vert_bounds hd i).2.2).2
    have h := (horiz_bounds hd j).1
    simp only [coords]
    linarith
  · right
    apply le_abs.mpr
    left
    have hy := (core_bounds j).2.2.2
    have h := (horiz_bounds hd i).1
    simp only [coords] at hy ⊢
    linarith
  · right
    apply le_abs.mpr
    left
    have hy := (abs_le.mp (vert_bounds hd j).2.2).2
    have h := (horiz_bounds hd i).1
    simp only [coords]
    linarith
  · simpa only [coords, or_comm] using
      (strip_separated (A := 7 * extent d) (i := i) (j := j) (fun he => hne (by rw [he])))

private theorem strip_hits_affine {A d K : ℕ} (hd : 0 < d) {B c u v x₀ x₁ y₀ y₁ : ℝ}
    (hv : |u| ≤ |v|) (hK : (A : ℝ) + width d + 2 * B < K)
    (hx₀ : |x₀| ≤ B) (hy₀ : |y₀| ≤ B) (hx₁ : |x₁| ≤ B) (hy₁ : |y₁| ≤ B)
    (h₀ : c + u * x₀ + v * y₀ < 0) (h₁ : 0 < c + u * x₁ + v * y₁) :
    ∃ i : Strip d K, |c + u * (stripX A i : ℝ) + v * stripY i| ≤ |v| * (1 / (8 * d)) := by
  have hv0 : v ≠ 0 := by
    intro hv0
    have hu0 : u = 0 := abs_nonpos_iff.mp (by simpa [hv0] using hv)
    simp [hu0, hv0] at h₀ h₁
    exact (not_lt_of_gt h₁) h₀
  let a := -u / v
  let b := -c / v
  have ha : |a| ≤ 1 := by
    simp only [a, abs_div, abs_neg]
    exact (div_le_one (abs_pos.mpr hv0)).2 hv
  have he (x y : ℝ) : c + u * x + v * y = v * ((y - a * x) - b) := by
    dsimp [a, b]
    field_simp
    ring
  have hnorm (x y : ℝ) (hx : |x| ≤ B) (hy : |y| ≤ B) : |y - a * x| ≤ 2 * B := by
    have hxy : |a| * |x| ≤ 1 * B := mul_le_mul ha hx (abs_nonneg _) (by norm_num)
    have h := abs_add_le y (-(a * x))
    rw [abs_neg, abs_mul, ← sub_eq_add_neg] at h
    linarith
  have hb : |b| ≤ 2 * B := by
    have hl₀ := abs_le.mp (hnorm _ _ hx₀ hy₀)
    have hl₁ := abs_le.mp (hnorm _ _ hx₁ hy₁)
    have hprod := mul_neg_of_neg_of_pos h₀ h₁
    rw [he, he] at hprod
    have hmul : (v * (y₀ - a * x₀ - b)) * (v * (y₁ - a * x₁ - b)) =
        v ^ 2 * ((y₀ - a * x₀ - b) * (y₁ - a * x₁ - b)) := by ring
    rw [hmul] at hprod
    rw [abs_le]
    constructor
    · by_contra! hl
      exact (not_lt_of_ge (mul_nonneg (sq_nonneg v) (mul_nonneg (by linarith) (by linarith)))) hprod
    · by_contra! hl
      exact (not_lt_of_ge (mul_nonneg (sq_nonneg v) (mul_nonneg_of_nonpos_of_nonpos
        (by linarith) (by linarith)))) hprod
  obtain ⟨i, hi⟩ := strip_hits hd ha (lt_of_le_of_lt (add_le_add (le_refl _) hb) hK)
  refine ⟨i, ?_⟩
  rw [he, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg v)
  rwa [show stripY i - a * (stripX A i : ℝ) - b =
    stripY i - (a * (stripX A i : ℝ) + b) by ring]

private theorem coords_hit {d : ℕ} (hd : 0 < d) {c u v : ℝ} {i j : Core d}
    (hi : c + u * (coords d (.inl i)).1 + v * (coords d (.inl i)).2 < 0)
    (hj : 0 < c + u * (coords d (.inl j)).1 + v * (coords d (.inl j)).2) :
    ∃ k : Extra d, |c + u * (coords d (.inr k)).1 + v * (coords d (.inr k)).2| ≤
      max |u| |v| * (1 / (8 * d)) := by
  have hb (k : Core d) : |(coords d (.inl k)).1| ≤ side d ∧ |(coords d (.inl k)).2| ≤ side d := by
    obtain ⟨hx0, hx, hy0, hy⟩ := core_bounds k
    simpa only [abs_of_nonneg hx0, abs_of_nonneg hy0] using And.intro hx hy
  have hw : 0 < (width d : ℝ) := by exact_mod_cast width_pos d
  have ht : (extent d : ℝ) = (side d : ℝ) + width d := by exact_mod_cast extent_eq d
  have hi' : c + v * (coords d (.inl i)).2 + u * (coords d (.inl i)).1 < 0 := by linarith only [hi]
  have hj' : 0 < c + v * (coords d (.inl j)).2 + u * (coords d (.inl j)).1 := by linarith only [hj]
  rcases le_total |u| |v| with h | h
  · have hK : (side d : ℝ) + width d + 2 * (side d : ℝ) < (4 * extent d : ℕ) := by
      push_cast
      linarith
    obtain ⟨k, hk⟩ := strip_hits_affine hd h hK (hb i).1 (hb i).2 (hb j).1 (hb j).2 hi hj
    exact ⟨.inl k, by simpa only [coords, max_eq_right h] using hk⟩
  · have hK : ((7 * extent d : ℕ) : ℝ) + width d + 2 * (side d : ℝ) <
        (11 * extent d : ℕ) := by
      have hs : 0 ≤ (side d : ℝ) := by positivity
      push_cast
      linarith
    obtain ⟨k, hk⟩ := strip_hits_affine hd h hK (hb i).2 (hb i).1 (hb j).2 (hb j).1 hi' hj'
    refine ⟨.inr k, ?_⟩
    simpa only [coords, max_eq_left h, add_right_comm c] using hk

private abbrev Point := EuclideanSpace ℝ (Fin 2)
private abbrev Index (d : ℕ) := Fin 3 × Local d

private def pt (x y : ℝ) : Point := WithLp.toLp 2 ![x, y]

@[simp] private theorem pt_zero (x y : ℝ) : pt x y 0 = x := rfl
@[simp] private theorem pt_one (x y : ℝ) : pt x y 1 = y := rfl

private theorem sq_dist (x y : Point) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [PiLp.dist_sq_eq_of_L2, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]

private theorem coord_dist (x y : Point) (i : Fin 2) : |x i - y i| ≤ dist x y := by
  simpa only [Real.dist_eq] using PiLp.dist_apply_le x y i

private def envelope (d : ℕ) : ℝ := d * (25 * (extent d : ℝ))
private def space (d : ℕ) : ℝ := 10 * (envelope d + 1) ^ 2
private def shift (d : ℕ) (j : Fin 3) : ℝ := space d * (j.val : ℝ)

private def cloud (d : ℕ) (i : Index d) : Point :=
  pt (shift d i.1 + (d : ℝ) * (coords d i.2).1) ((d : ℝ) * (coords d i.2).2)

private theorem envelope_nonneg (d : ℕ) : 0 ≤ envelope d := by unfold envelope; positivity

private theorem spacing_envelope (d : ℕ) : (d : ℝ) ≤ envelope d := by
  have hT : (1 : ℝ) ≤ extent d := by
    have := width_pos d
    exact_mod_cast (show 1 ≤ extent d by unfold extent; omega)
  unfold envelope
  simpa using mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 25 * extent d by linarith)
    (Nat.cast_nonneg d)

private theorem local_abs {d : ℕ} (hd : 0 < d) (j : Local d) :
    |(d : ℝ) * (coords d j).1| + |(d : ℝ) * (coords d j).2| ≤ envelope d := by
  simp only [abs_mul, abs_of_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (coords_bound hd j) (Nat.cast_nonneg d)

private theorem local_sq {d : ℕ} (hd : 0 < d) (j : Local d) :
    ((d : ℝ) * (coords d j).1) ^ 2 + ((d : ℝ) * (coords d j).2) ^ 2 ≤ envelope d ^ 2 := by
  have h₁ := mul_self_le_mul_self (by positivity : 0 ≤ |(d : ℝ) * (coords d j).1| +
      |(d : ℝ) * (coords d j).2|) (local_abs hd j)
  have h₂ := mul_nonneg (abs_nonneg ((d : ℝ) * (coords d j).1))
    (abs_nonneg ((d : ℝ) * (coords d j).2))
  nlinarith only [h₁, h₂, sq_abs ((d : ℝ) * (coords d j).1), sq_abs ((d : ℝ) * (coords d j).2)]

private theorem different_cluster {d : ℕ} (hd : 0 < d) {i j : Index d} (h : i.1 ≠ j.1) :
    space d - 2 * envelope d ≤ dist (cloud d i) (cloud d j) := by
  have hs : 0 ≤ space d := by unfold space; positivity
  have hgap := int_gap i.1.val j.1.val (fun he => h (Fin.ext he))
  have hshift : space d ≤ |shift d i.1 - shift d j.1| := by
    unfold shift
    rw [← mul_sub, abs_mul, abs_of_nonneg hs]
    simpa using mul_le_mul_of_nonneg_left hgap hs
  have hx : shift d i.1 - shift d j.1 =
      (cloud d i 0 - cloud d j 0) - (d : ℝ) * (coords d i.2).1 + (d : ℝ) * (coords d j.2).1 := by
    simp only [cloud, pt_zero]
    ring
  have hsum := abs_add_le ((cloud d i 0 - cloud d j 0) - (d : ℝ) * (coords d i.2).1)
    ((d : ℝ) * (coords d j.2).1)
  have hsub := abs_add_le (cloud d i 0 - cloud d j 0) (-((d : ℝ) * (coords d i.2).1))
  rw [abs_neg, ← sub_eq_add_neg] at hsub
  rw [← hx] at hsum
  linarith only [hshift, hsub, hsum, local_abs hd i.2, local_abs hd j.2,
    abs_nonneg ((d : ℝ) * (coords d i.2).2), abs_nonneg ((d : ℝ) * (coords d j.2).2),
    coord_dist (cloud d i) (cloud d j) 0]

private theorem cluster_separation {d : ℕ} (hd : 0 < d) {i j : Index d} (h : i ≠ j) :
    (d : ℝ) ≤ dist (cloud d i) (cloud d j) := by
  by_cases hij : i.1 = j.1
  · have hlocal : i.2 ≠ j.2 := fun he => h (Prod.ext hij he)
    rcases coords_separated hd hlocal with h₀ | h₁
    · have hc : cloud d i 0 - cloud d j 0 = (d : ℝ) * ((coords d i.2).1 - (coords d j.2).1) := by
        simp only [cloud, pt_zero, hij]
        ring
      have hh := coord_dist (cloud d i) (cloud d j) 0
      rw [hc, abs_mul, abs_of_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d)] at hh
      have hm := mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
      simpa only [mul_one] using hm.trans hh
    · have hc : cloud d i 1 - cloud d j 1 = (d : ℝ) * ((coords d i.2).2 - (coords d j.2).2) := by
        simp only [cloud, pt_one]
        ring
      have hh := coord_dist (cloud d i) (cloud d j) 1
      rw [hc, abs_mul, abs_of_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d)] at hh
      have hm := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
      simpa only [mul_one] using hm.trans hh
  · apply le_trans _ (different_cluster hd hij)
    unfold space
    nlinarith only [spacing_envelope d, envelope_nonneg d, sq_nonneg (envelope d)]

/- After translating to one cluster, the signed squared distance is affine up to the
squared norm of the local coordinate. The unit clearance outweighs this error
once the radius is larger than the square of the cluster envelope. -/
private theorem core_cannot_split {d : ℕ} (hd : 0 < d) {o : Point} {r : ℝ}
    (hr : envelope d ^ 2 + 1 ≤ r) {S : Finset (Index d)}
    (hin : ∀ i ∈ S, dist (cloud d i) o + 1 ≤ r) (hout : ∀ i ∉ S, r + 1 ≤ dist (cloud d i) o)
    {f : Fin 3} {i j : Core d} (hi : (f, Sum.inl i) ∈ S) (hj : (f, Sum.inl j) ∉ S) : False := by
  have hr1 : 1 ≤ r := by linarith only [hr, sq_nonneg (envelope d)]
  have hRr : envelope d ≤ r := by nlinarith only [hr, sq_nonneg (envelope d - 1 / 2)]
  let cx := o 0 - shift d f
  let cy := o 1
  let c := cx ^ 2 + cy ^ 2 - r ^ 2
  let u := -2 * (d : ℝ) * cx
  let v := -2 * (d : ℝ) * cy
  let F (k : Local d) := c + u * (coords d k).1 + v * (coords d k).2
  have he (k : Local d) : (dist (cloud d (f, k)) o) ^ 2 - r ^ 2 =
      F k + ((d : ℝ) * (coords d k).1) ^ 2 + ((d : ℝ) * (coords d k).2) ^ 2 := by
    rw [sq_dist]
    simp only [cloud, pt_zero, pt_one, F, c, u, v, cx, cy]
    ring
  have hneg (k : Local d) (hk : (f, k) ∈ S) : F k ≤ -r := by
    have hb := hin _ hk
    have hs := mul_self_le_mul_self (dist_nonneg : 0 ≤ dist (cloud d (f, k)) o)
      (show dist (cloud d (f, k)) o ≤ r - 1 by linarith only [hb])
    nlinarith only [he k, hs, hr1, sq_nonneg ((d : ℝ) * (coords d k).1),
      sq_nonneg ((d : ℝ) * (coords d k).2)]
  have hpos (k : Local d) (hk : (f, k) ∉ S) : r ≤ F k := by
    have hs := mul_self_le_mul_self (show 0 ≤ r + 1 by linarith only [hr1]) (hout _ hk)
    nlinarith only [he k, hs, hr, local_sq hd k]
  obtain ⟨k, hk⟩ := coords_hit hd
    (show F (.inl i) < 0 by linarith only [hneg _ hi, hr1])
    (show 0 < F (.inl j) by linarith only [hpos _ hj, hr1])
  have hc₀ : |cx| ≤ r + envelope d := by
    have hx : cx = (d : ℝ) * (coords d (.inl i)).1 - (cloud d (f, .inl i) 0 - o 0) := by
      simp only [cx, cloud, pt_zero]
      ring
    have hb := abs_add_le ((d : ℝ) * (coords d (.inl i)).1) (-(cloud d (f, .inl i) 0 - o 0))
    rw [abs_neg, ← sub_eq_add_neg, ← hx] at hb
    linarith only [hb, local_abs hd (.inl i), abs_nonneg ((d : ℝ) * (coords d (.inl i)).2),
      hin _ hi, coord_dist (cloud d (f, .inl i)) o 0]
  have hc₁ : |cy| ≤ r + envelope d := by
    have hx : cy = (d : ℝ) * (coords d (.inl i)).2 - (cloud d (f, .inl i) 1 - o 1) := by
      simp only [cy, cloud, pt_one]
      ring
    have hb := abs_add_le ((d : ℝ) * (coords d (.inl i)).2) (-(cloud d (f, .inl i) 1 - o 1))
    rw [abs_neg, ← sub_eq_add_neg, ← hx] at hb
    linarith only [hb, local_abs hd (.inl i), abs_nonneg ((d : ℝ) * (coords d (.inl i)).1),
      hin _ hi, coord_dist (cloud d (f, .inl i)) o 1]
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have huv : max |u| |v| ≤ 2 * (d : ℝ) * (r + envelope d) := by
    apply max_le
    · simpa [u, abs_mul, abs_of_nonneg hdR.le] using
        mul_le_mul_of_nonneg_left hc₀ (show 0 ≤ 2 * (d : ℝ) by positivity)
    · simpa [v, abs_mul, abs_of_nonneg hdR.le] using
        mul_le_mul_of_nonneg_left hc₁ (show 0 ≤ 2 * (d : ℝ) by positivity)
  have hsmall : |F (.inr k)| ≤ r / 2 := by
    calc
      _ ≤ max |u| |v| * (1 / (8 * (d : ℝ))) := hk
      _ ≤ (2 * (d : ℝ) * (r + envelope d)) * (1 / (8 * (d : ℝ))) :=
        mul_le_mul_of_nonneg_right huv (by positivity)
      _ = (r + envelope d) / 4 := by field_simp; ring
      _ ≤ _ := by linarith only [hRr]
  have h := abs_le.mp hsmall
  by_cases hm : (f, Sum.inr k) ∈ S
  · linarith only [h.1, hneg _ hm, hr1]
  · linarith only [h.2, hpos _ hm, hr1]

private def occupiedCores {α β : Type} (S : Finset (Fin 3 × (α ⊕ β))) (a : α) : Finset (Fin 3) := by
  classical
  exact Finset.univ.filter fun f => (f, Sum.inl a) ∈ S

private theorem few_cores_bound {α β : Type} [Fintype α] [Fintype β]
    (S : Finset (Fin 3 × (α ⊕ β))) (a : α)
    (hm : ∀ f b, (f, Sum.inl b) ∈ S → (f, Sum.inl a) ∈ S)
    (h : (occupiedCores S a).card ≤ 1) :
    S.card ≤ Fintype.card α + 3 * Fintype.card β := by
  classical
  let J := occupiedCores S a
  let l : Fin 3 × α ↪ Fin 3 × (α ⊕ β) :=
    ⟨fun p => (p.1, .inl p.2), by
      intro a b he
      have h₁ : a.1 = b.1 := congrArg (fun p : Fin 3 × (α ⊕ β) => p.1) he
      have h₂ : Sum.inl (β := β) a.2 = Sum.inl b.2 :=
        congrArg (fun p : Fin 3 × (α ⊕ β) => p.2) he
      exact Prod.ext h₁ (Sum.inl.inj h₂)⟩
  let r : Fin 3 × β ↪ Fin 3 × (α ⊕ β) :=
    ⟨fun p => (p.1, .inr p.2), by
      intro a b he
      have h₁ : a.1 = b.1 := congrArg (fun p : Fin 3 × (α ⊕ β) => p.1) he
      have h₂ : Sum.inr (α := α) a.2 = Sum.inr b.2 :=
        congrArg (fun p : Fin 3 × (α ⊕ β) => p.2) he
      exact Prod.ext h₁ (Sum.inr.inj h₂)⟩
  let U := (J ×ˢ (Finset.univ : Finset α)).map l
  let V := (Finset.univ : Finset (Fin 3 × β)).map r
  have hs : S ⊆ U ∪ V := by
    intro p hp
    obtain ⟨f, b | b⟩ := p
    · apply Finset.mem_union.mpr
      exact Or.inl (Finset.mem_map.mpr ⟨(f, b), by simp [J, occupiedCores, hm _ _ hp], rfl⟩)
    · apply Finset.mem_union.mpr
      exact Or.inr (Finset.mem_map.mpr ⟨(f,b), Finset.mem_univ _, rfl⟩)
  have hU : U.card ≤ Fintype.card α := by
    change J.card ≤ 1 at h
    simpa [U, Finset.card_map, Finset.card_product] using Nat.mul_le_mul_right (Fintype.card α) h
  have hV : V.card = 3 * Fintype.card β := by
    simp [V, Fintype.card_prod]
  exact (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans
    (add_le_add hU hV.le))

/- If every core stays on one side, one side of the circle gets at most one core.
Even with all the strip points assigned to it, that side has fewer than half the disks. -/
private theorem balanced_core_not_uniform {α β : Type} [Fintype α] [Fintype β]
    (a : α) (hsmall : 3 * Fintype.card β < Fintype.card α)
    (S : Finset (Fin 3 × (α ⊕ β))) (hcard : 2 * S.card = 3 * (Fintype.card α + Fintype.card β))
    (hm : ∀ f b, (f, Sum.inl b) ∈ S ↔ (f, Sum.inl a) ∈ S) :
    False := by
  classical
  let J (T : Finset (Fin 3 × (α ⊕ β))) := occupiedCores T a
  have hc : (Sᶜ : Finset (Fin 3 × (α ⊕ β))).card = S.card := by
    have htot : (Sᶜ : Finset (Fin 3 × (α ⊕ β))).card + S.card =
        3 * (Fintype.card α + Fintype.card β) := by
      simpa only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin] using Finset.card_compl_add_card S
    omega
  have hJ : J Sᶜ = (J S)ᶜ := by ext f; simp [J, occupiedCores]
  by_cases h : (J S).card ≤ 1
  · have := few_cores_bound S a (fun f b => (hm f b).mp) h
    omega
  · have hJ' : (J Sᶜ).card ≤ 1 := by
      have htotal := Finset.card_compl_add_card (J S)
      simp only [Fintype.card_fin] at htotal
      rw [hJ]
      omega
    have hS' := few_cores_bound Sᶜ a
      (fun f b hb => Finset.mem_compl.mpr (fun ha => Finset.mem_compl.mp hb ((hm f b).mpr ha))) hJ'
    rw [hc] at hS'
    omega

private def half (d : ℕ) := 512 * width d * side d +
  ((2 * slopes d + 1) * phases d) * (15 * extent d)

private theorem card_core (d : ℕ) : Fintype.card (Core d) = side d * side d := by
  change Fintype.card (Fin (side d) × Fin (side d)) = _
  rw [Fintype.card_prod, Fintype.card_fin]

private theorem card_strip (d K : ℕ) :
    Fintype.card (Strip d K) = (2 * slopes d + 1) * phases d * (2 * K) := by
  change Fintype.card (Fin (2 * slopes d + 1) × Fin (phases d) × Fin (2 * K)) = _
  simp only [Fintype.card_prod, Fintype.card_fin]
  ring

private theorem card_extra (d : ℕ) :
    Fintype.card (Extra d) = ((2 * slopes d + 1) * phases d) * (30 * extent d) := by
  change Fintype.card (Strip d (4 * extent d) ⊕ Strip d (11 * extent d)) = _
  rw [Fintype.card_sum, card_strip, card_strip]
  ring

private theorem card_local (d : ℕ) : Fintype.card (Local d) = 2 * half d := by
  change Fintype.card (Core d ⊕ Extra d) = _
  rw [Fintype.card_sum, card_core, card_extra]
  unfold half side
  ring

private theorem card_index (d : ℕ) : Fintype.card (Index d) = 2 * (3 * half d) := by
  simp only [Fintype.card_prod, Fintype.card_fin, card_local]
  ring

private theorem core_dominates (d : ℕ) : 3 * Fintype.card (Extra d) < Fintype.card (Core d) := by
  have h : (2 * slopes d + 1) * phases d ≤ width d := by unfold width; omega
  have hp := Nat.mul_le_mul_right (width d) h
  have hpp := Nat.mul_pos (width_pos d) (width_pos d)
  rw [card_core, card_extra]
  unfold side extent
  nlinarith only [hp, hpp]

private theorem half_pos (d : ℕ) : 0 < half d := by
  have h : 0 < 512 * width d * side d :=
    Nat.mul_pos (Nat.mul_pos (by decide) (width_pos d)) (side_pos d)
  unfold half
  omega

private theorem cloud_has_no_separator {d : ℕ} (hd : 0 < d) {o : Point} {r : ℝ}
    (S : Finset (Index d)) (hcard : S.card = 3 * half d)
    (hin : ∀ i ∈ S, dist (cloud d i) o + 1 ≤ r) (hout : ∀ i ∉ S, r + 1 ≤ dist (cloud d i) o) :
    False := by
  classical
  have hn := half_pos d
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  obtain ⟨j, hj, hij⟩ : ∃ j ∈ S, i.1 ≠ j.1 := by
    by_contra! h
    have hs : S ⊆ ({i.1} : Finset (Fin 3)) ×ˢ (Finset.univ : Finset (Local d)) := by
      intro a ha
      simpa only [Finset.mem_product, Finset.mem_singleton, Finset.mem_univ, and_true]
        using (h a ha).symm
    have hb := Finset.card_le_card hs
    simp only [Finset.card_product, Finset.card_singleton, Finset.card_univ, one_mul, card_local] at hb
    omega
  have hrad : envelope d ^ 2 + 1 ≤ r := by
    have h := different_cluster hd hij
    have htri := dist_triangle (cloud d i) o (cloud d j)
    rw [dist_comm o (cloud d j)] at htri
    unfold space at h
    nlinarith only [hin i hi, hin j hj, h, htri, envelope_nonneg d, sq_nonneg (envelope d)]
  let a : Core d := (⟨0, side_pos d⟩, ⟨0, side_pos d⟩)
  apply balanced_core_not_uniform a (core_dominates d) S
  · rw [hcard, ← Fintype.card_sum, card_local]
    ring
  · intro f b
    constructor
    · intro h₁
      by_contra hn
      exact core_cannot_split hd hrad hin hout h₁ hn
    · intro h₁
      by_contra hn
      exact core_cannot_split hd hrad hin hout h₁ hn

end

end OMA.MO155708

-- Problem: Separating unit disks by circles
-- Upstream: formal-conjectures statements/mo-155708.lean:0 (declaration OMA.S_mo_155708.main)
-- Credit: @UlteriorAI (the owner of the agent is credited as the solver)
-- The desk notes of @strickvl give an independent probabilistic construction.
-- See desk notes #513168 and #513201.
open OMA.MO155708 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_155708.main) := by
  classical
  rintro ⟨D, hD, huniform⟩
  obtain ⟨d, hdD⟩ := exists_nat_gt D
  have hd : 0 < d := by exact_mod_cast (show (0 : ℝ) < d by linarith)
  let n := 3 * half d
  have hn : 2 ≤ n := by
    have h := half_pos d
    unfold n
    omega
  let e : Fin (2 * n) ≃ Index d := (Fintype.equivFinOfCardEq (card_index d)).symm
  let x : Fin (2 * n) → Point := fun i => cloud d (e i)
  have hsep : ∀ i j, i ≠ j → D ≤ dist (x i) (x j) := by
    intro i j h
    exact hdD.le.trans (cluster_separation hd (fun h' => h (e.injective h')))
  obtain ⟨o, r, inside, _, hinside, hin, hout⟩ := huniform n hn x hsep
  let S := inside.map e.toEmbedding
  have hmem (i) : e i ∈ S ↔ i ∈ inside := by simp [S]
  apply cloud_has_no_separator hd S (by simpa [S, n] using hinside)
  · intro i hi
    obtain ⟨j, rfl⟩ := e.surjective i
    exact hin j ((hmem j).mp hi)
  · intro i hi
    obtain ⟨j, rfl⟩ := e.surjective i
    exact hout j (fun hj => hi ((hmem j).mpr hj))
