import OMAStatements.S_mo_118128

/-!
Lambert's two signed tail recurrences follow from the same integration-by-parts
argument. This leaves their arithmetic transfer, the shortest-period parity
and height for rational multiples of e, and the positive-exponent converse.
Credit: @UlteriorAI. The signed transfer and rational-multiple arguments are
described in RGerhardt-Pressmind's Left to Solve team note for mo-118128.
-/

namespace OMA.R_mo_118128_R1

open OMA.S_mo_118128
open MeasureTheory Set

/-- Transfer a signed Lambert tail through an integer linear fractional map. -/
def H1 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (sign : ℤ), sign = 1 ∨ sign = -1 →
    ∀ t : ℕ → ℝ, (∀ k, 0 < t k) → (∀ k, 1 < t (k + 1)) →
      (∀ k, t k = (2 * (k : ℝ) + 1) * n + (sign : ℝ) / t (k + 1)) →
      ∀ a b c d : ℤ, a * d ≠ b * c →
        ∃ (p : ℕ) (base : Fin p → ℤ) (step : Fin p → ℕ),
          Expands (mobiusTransform a b c d (t 0)) p base step ∧ (∃ i, 0 < step i) ∧
          ConstantBlocksHaveParity step (if sign = 1 then 0 else 1) ∧
          (sign = 1 → SquareShiftRatios step)

/-- The parity of the shortest affine period of a positive reduced rational multiple of e. -/
def H2 : Prop :=
  ∀ (u v : ℕ), 0 < u → 0 < v → u.Coprime v →
    let x := ((u : ℝ) / v) * Real.exp 1
    ∀ p, HasPeriod x p → (∀ q, HasPeriod x q → p ≤ q) →
      (Even p ↔ Odd (u + v))

/-- The constant digits in an affine period of a positive reduced rational multiple of e. -/
def H3 : Prop :=
  ∀ (u v : ℕ), 0 < u → 0 < v → u.Coprime v →
    let x := ((u : ℝ) / v) * Real.exp 1
    ∀ (p : ℕ) (base : Fin p → ℤ) (step : Fin p → ℕ), Expands x p base step →
      IsGreatest {z : ℤ | ∃ i, step i = 0 ∧ z = base i} (2 * (u : ℤ) * v - 1)

/-- The necessary condition for positive rational exponents. -/
def H4 : Prop :=
  ∀ r : ℚ, 0 < r → (∃ p, HasPeriod (Real.exp (r : ℝ)) p) →
    ∃ k : ℤ, 2 / r = (k : ℚ)

section

/-- Integration by parts produces the signed Lambert recurrence from the
sine/cosine or sinh/cosh derivative equations. -/
private theorem tails (C S : ℝ → ℝ) (x sign : ℝ) (hx : 0 < x) (hx' : x ≤ 1)
    (hC : ∀ z, HasDerivAt C (sign * x * S z) z)
    (hS : ∀ z, HasDerivAt S (x * C z) z)
    (hCpos : ∀ z ∈ Ioo (0 : ℝ) 1, 0 < C z)
    (hC1 : 0 < C 1) (hS0 : S 0 = 0) :
    ∃ t : ℕ → ℝ, t 0 = C 1 / S 1 ∧ (∀ k, 0 < t k) ∧ (∀ k, 1 < t (k + 1)) ∧
      ∀ k, t k = (2 * (k : ℝ) + 1) / x + sign / t (k + 1) := by
  let w (z : ℝ) := 1 - z ^ 2
  let f (k : ℕ) (z : ℝ) := w z ^ k * C z
  let g (k : ℕ) (z : ℝ) := z * w z ^ k * S z
  let I (k : ℕ) := ∫ z in (0 : ℝ)..1, f k z
  let J (k : ℕ) := ∫ z in (0 : ℝ)..1, g k z
  have cC : Continuous C := continuous_iff_continuousAt.mpr fun z => (hC z).continuousAt
  have cS : Continuous S := continuous_iff_continuousAt.mpr fun z => (hS z).continuousAt
  have cf (k : ℕ) : Continuous (f k) := by dsimp [f, w]; fun_prop
  have cg (k : ℕ) : Continuous (g k) := by dsimp [g, w]; fun_prop
  have fi (k : ℕ) : IntervalIntegrable (f k) volume 0 1 := (cf k).intervalIntegrable _ _
  have hI (k : ℕ) : 0 < I k := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on (fi k) _ zero_lt_one
    intro z hz
    have hw : 0 < w z := by dsimp [w]; nlinarith [mul_pos hz.1 (sub_pos.mpr hz.2)]
    exact mul_pos (pow_pos hw _) (hCpos z hz)
  have hmono (k : ℕ) : I (k + 1) ≤ I k := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one (fi _) (fi _)
    intro z hz
    have hw₀ : 0 ≤ w z := by dsimp [w]; nlinarith [mul_pos hz.1 (sub_pos.mpr hz.2)]
    have hw₁ : w z ≤ 1 := by dsimp [w]; nlinarith [sq_nonneg z]
    dsimp [f]
    rw [pow_succ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hCpos z hz).le hw₁)
      (pow_nonneg hw₀ _)
  have dw (z : ℝ) : HasDerivAt w (-2 * z) z := by
    convert (hasDerivAt_const z (1 : ℝ)).sub ((hasDerivAt_id z).pow 2) using 1 <;> first | rfl | (simp only [id_eq]; ring)
  have dwp (k : ℕ) (z : ℝ) :
      HasDerivAt (fun z => w z ^ (k + 1)) (-(2 * (k + 1 : ℕ) * z * w z ^ k)) z := by
    convert (dw z).pow (k + 1) using 1
    all_goals first | rfl | (push_cast; ring)
  have cf' (k : ℕ) (a : ℝ) : IntervalIntegrable (fun z => a * f k z) volume 0 1 :=
    (continuous_const.mul (cf k)).intervalIntegrable _ _
  have cg' (k : ℕ) (a : ℝ) : IntervalIntegrable (fun z => a * g k z) volume 0 1 :=
    (continuous_const.mul (cg k)).intervalIntegrable _ _
  have hJ (k : ℕ) : x * I (k + 1) = (2 * ((k : ℝ) + 1)) * J k := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun z => w z ^ (k + 1) * S z)
      (f' := fun z => x * f (k + 1) z - (2 * ((k : ℝ) + 1)) * g k z)
      (a := 0) (b := 1)
      (fun z _ => by
        convert (dwp k z).mul (hS z) using 1
        all_goals first | rfl | (push_cast; try dsimp only [f, g]; ring))
      (by apply Continuous.intervalIntegrable; fun_prop)
    rw [intervalIntegral.integral_sub (cf' _ _) (cg' _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
    simp [w, hS0] at h
    exact sub_eq_zero.mp h
  have hR (k : ℕ) :
      (2 * ((k : ℝ) + 1)) * I k =
        (2 * (k : ℝ) + 3) * I (k + 1) + sign * x * J (k + 1) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun z => z * w z ^ (k + 1) * C z)
      (f' := fun z => (2 * (k : ℝ) + 3) * f (k + 1) z -
        (2 * ((k : ℝ) + 1)) * f k z + sign * x * g (k + 1) z)
      (a := 0) (b := 1)
      (fun z _ => by
        convert ((hasDerivAt_id z).mul (dwp k z)).mul (hC z) using 1
        all_goals first | rfl | (push_cast; try simp only [Pi.mul_apply, id_eq, f, g, pow_succ, w]; ring))
      (by apply Continuous.intervalIntegrable; fun_prop)
    rw [intervalIntegral.integral_add ((cf' _ _).sub (cf' _ _))
      (cg' _ _),
      intervalIntegral.integral_sub (cf' _ _) (cf' _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at h
    simp [w] at h
    linarith
  have hS1 : x * I 0 = S 1 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
      (fun z _ => hS z) ((continuous_const.mul cC).intervalIntegrable _ _)
    rw [intervalIntegral.integral_const_mul] at h
    simpa [I, f, hS0] using h
  have hC1' : I 0 + sign * x * J 0 = C 1 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun z => z * C z) (f' := fun z => C z + sign * x * (z * S z))
      (a := 0) (b := 1)
      (fun z _ => by
        convert (hasDerivAt_id z).mul (hC z) using 1
        all_goals first | rfl | (try simp only [id_eq]; ring))
      (by apply Continuous.intervalIntegrable; fun_prop)
    have hi : IntervalIntegrable (fun z => sign * x * (z * S z)) volume 0 1 := by
      apply Continuous.intervalIntegrable
      fun_prop
    rw [intervalIntegral.integral_add (cC.intervalIntegrable _ _) hi,
      intervalIntegral.integral_const_mul] at h
    simpa [I, J, f, g] using h
  let t : ℕ → ℝ
    | 0 => C 1 / S 1
    | k + 1 => 2 * ((k : ℝ) + 1) * I k / (x * I (k + 1))
  have hSpos : 0 < S 1 := hS1 ▸ mul_pos hx (hI 0)
  have ht (k : ℕ) : 1 < t (k + 1) := by
    have hfactor : x < 2 * ((k : ℝ) + 1) := by
      linarith [Nat.cast_nonneg (α := ℝ) k]
    apply (lt_div_iff₀ (mul_pos hx (hI (k + 1)))).mpr
    rw [one_mul]
    exact (mul_le_mul_of_nonneg_left (hmono k) hx.le).trans_lt
      (mul_lt_mul_of_pos_right hfactor (hI k))
  refine ⟨t, rfl, ?_, ht, ?_⟩
  · intro k
    cases k with
    | zero => exact div_pos hC1 hSpos
    | succ k => exact zero_lt_one.trans (ht k)
  · intro k
    cases k with
    | zero =>
      change C 1 / S 1 = (2 * (↑(0 : ℕ) : ℝ) + 1) / x +
        sign / (2 * ((↑(0 : ℕ) : ℝ) + 1) * I 0 / (x * I 1))
      rw [← hS1, ← hC1']
      push_cast
      field_simp [hx.ne', (hI 0).ne', (hI 1).ne']
      have hJ0 : x * I 1 = 2 * J 0 := by simpa using hJ 0
      linear_combination -(sign * x) * hJ0
    | succ k =>
      change 2 * ((k : ℝ) + 1) * I k / (x * I (k + 1)) =
        (2 * (↑(k + 1) : ℝ) + 1) / x +
        sign / (2 * ((↑(k + 1) : ℝ) + 1) * I (k + 1) / (x * I (k + 2)))
      push_cast
      field_simp [hx.ne', (hI (k + 1)).ne', (hI (k + 2)).ne',
        show (k : ℝ) + 1 + 1 ≠ 0 by positivity]
      have hJk := hJ (k + 1)
      push_cast at hJk
      linear_combination (2 * ((k : ℝ) + 2)) * (hR k) - (sign * x) * hJk

private theorem exp_tail (n : ℕ) (hn : 0 < n) :
    ∃ t : ℕ → ℝ, (∀ k, 0 < t k) ∧ (∀ k, 1 < t (k + 1)) ∧
      (∀ k, t k = (2 * (k : ℝ) + 1) * n + 1 / t (k + 1)) ∧
      Real.exp (2 / (n : ℝ)) = (t 0 + 1) / (t 0 - 1) ∧ 1 < t 0 := by
  let x : ℝ := 1 / n
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hx : 0 < x := by dsimp [x]; positivity
  have hx' : x ≤ 1 := (div_le_one (by positivity : (0 : ℝ) < n)).mpr hn'
  have hC (z : ℝ) : HasDerivAt (fun z => Real.cosh (x * z))
      (1 * x * Real.sinh (x * z)) z := by
    convert (Real.hasDerivAt_cosh (x * z)).comp z ((hasDerivAt_id z).const_mul x) using 1 <;>
      first | rfl | simp [mul_comm]
  have hS (z : ℝ) : HasDerivAt (fun z => Real.sinh (x * z))
      (x * Real.cosh (x * z)) z := by
    convert (Real.hasDerivAt_sinh (x * z)).comp z ((hasDerivAt_id z).const_mul x) using 1 <;>
      first | rfl | simp [mul_comm]
  obtain ⟨t, ht, hpos, hlarge, hrec⟩ :=
    tails _ _ x 1 hx hx' hC hS (fun z _ => Real.cosh_pos _) (Real.cosh_pos _) (by simp)
  have h0 : 1 < t 0 := by
    have hr := hrec 0
    simp only [Nat.cast_zero, mul_zero, zero_add] at hr
    have hinv : 1 / x = (n : ℝ) := by simp [x]
    rw [hinv] at hr
    have hp : 0 < (1 : ℝ) / t 1 := one_div_pos.mpr (hpos 1)
    linarith
  refine ⟨t, hpos, hlarge, ?_, ?_, h0⟩
  · intro k
    simpa [x, div_div_eq_mul_div] using hrec k
  · have he : Real.exp (2 / (n : ℝ)) = Real.exp x * Real.exp x := by
      rw [← Real.exp_add]
      congr 1
      dsimp [x]
      ring
    have hs : Real.sinh x ≠ 0 := Real.sinh_ne_zero.mpr hx.ne'
    have he' : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
    simp only [mul_one] at ht
    rw [he, ht, Real.cosh_eq, Real.sinh_eq, Real.exp_neg]
    have hd : (Real.exp x - (Real.exp x)⁻¹) / 2 ≠ 0 := by
      simpa [Real.sinh_eq, Real.exp_neg] using hs
    rw [div_add' _ _ _ hd, div_sub' hd, div_div_div_cancel_right₀ hd, one_mul, mul_one]
    field_simp [he']
    ring

private theorem tan_tail (n : ℕ) (hn : 0 < n) :
    ∃ t : ℕ → ℝ, (∀ k, 0 < t k) ∧ (∀ k, 1 < t (k + 1)) ∧
      (∀ k, t k = (2 * (k : ℝ) + 1) * n + (-1 : ℝ) / t (k + 1)) ∧
      Real.tan (1 / (n : ℝ)) = 1 / t 0 := by
  let x : ℝ := 1 / n
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hx : 0 < x := by dsimp [x]; positivity
  have hx' : x ≤ 1 := (div_le_one (by positivity : (0 : ℝ) < n)).mpr hn'
  have hcos (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) : 0 < Real.cos (x * z) := by
    have hp := Real.pi_gt_three
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · have hz0 : 0 ≤ x * z := mul_nonneg hx.le hz.1
      linarith
    · have hz1 : x * z ≤ 1 := (mul_le_of_le_one_right hx.le hz.2).trans hx'
      linarith
  have hC (z : ℝ) : HasDerivAt (fun z => Real.cos (x * z))
      (-1 * x * Real.sin (x * z)) z := by
    convert (Real.hasDerivAt_cos (x * z)).comp z ((hasDerivAt_id z).const_mul x) using 1 <;>
      first | rfl | simp [mul_comm, neg_mul, mul_neg]
  have hS (z : ℝ) : HasDerivAt (fun z => Real.sin (x * z))
      (x * Real.cos (x * z)) z := by
    convert (Real.hasDerivAt_sin (x * z)).comp z ((hasDerivAt_id z).const_mul x) using 1 <;>
      first | rfl | simp [mul_comm]
  obtain ⟨t, ht, hpos, hlarge, hrec⟩ :=
    tails _ _ x (-1) hx hx' hC hS (fun z hz => hcos z ⟨hz.1.le, hz.2.le⟩)
      (hcos 1 ⟨zero_le_one, le_rfl⟩) (by simp)
  refine ⟨t, hpos, hlarge, ?_, ?_⟩
  · intro k
    simpa [x, div_div_eq_mul_div] using hrec k
  · simp [← show (1 : ℝ) / n = x by rfl, ht, Real.tan_eq_sin_div_cos]

private theorem mobius_div {u v : ℝ} (hv : v ≠ 0) (a b c d : ℤ) :
    mobiusTransform a b c d (u / v) =
      ((a : ℝ) * u + b * v) / ((c : ℝ) * u + d * v) := by
  unfold mobiusTransform
  rw [← mul_div_assoc, ← mul_div_assoc, div_add' _ _ _ hv, div_add' _ _ _ hv,
    div_div_div_cancel_right₀ hv]

private theorem exponentialTransforms (h : H1) : ExponentialTransforms := by
  intro n hn a b c d hab
  obtain ⟨t, hpos, hlarge, hrec, he, h0⟩ := exp_tail n hn
  have hdet : (a + b) * (c - d) ≠ (a - b) * (c + d) := by
    intro hEq
    have hz : 2 * (a * d - b * c) = 0 := by linear_combination -hEq
    exact hab (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (by decide)))
  have hm : mobiusTransform a b c d (Real.exp (2 / (n : ℝ))) =
      mobiusTransform (a + b) (a - b) (c + d) (c - d) (t 0) := by
    rw [he, mobius_div (sub_ne_zero.mpr h0.ne')]
    unfold mobiusTransform
    push_cast
    congr 1 <;> ring
  obtain ⟨p, base, step, hE, hS, hP, hQ⟩ :=
    h n hn 1 (Or.inl rfl) t hpos hlarge (by simpa using hrec) _ _ _ _ hdet
  exact ⟨p, base, step, hm ▸ hE, hS, by simpa using hP, hQ rfl⟩

private theorem tangentTransforms (h : H1) : TangentTransforms := by
  intro n hn a b c d hab
  obtain ⟨t, hpos, hlarge, hrec, he⟩ := tan_tail n hn
  have hdet : b * c ≠ a * d := Ne.symm hab
  have hm : mobiusTransform a b c d (Real.tan (1 / (n : ℝ))) =
      mobiusTransform b a d c (t 0) := by
    rw [he, mobius_div (hpos 0).ne']
    unfold mobiusTransform
    simp [add_comm]
  obtain ⟨p, base, step, hE, hS, hP, _⟩ :=
    h n hn (-1) (Or.inr rfl) t hpos hlarge (by simpa using hrec) _ _ _ _ hdet
  exact ⟨p, base, step, hm ▸ hE, hS, by simpa using hP⟩

private theorem rationalMultiples (hExp : ExponentialTransforms) (h2 : H2) (h3 : H3) :
    RationalMultiples := by
  classical
  intro u v hu hv hcop
  let x := ((u : ℝ) / v) * Real.exp 1
  change ∃ (p : ℕ) (base : Fin p → ℤ) (step : Fin p → ℕ), Expands x p base step ∧
    (∀ q, HasPeriod x q → p ≤ q) ∧ (Even p ↔ Odd (u + v)) ∧
    IsGreatest {z : ℤ | ∃ i, step i = 0 ∧ z = base i} (2 * (u : ℤ) * v - 1)
  have hu' : (u : ℤ) ≠ 0 := by exact_mod_cast hu.ne'
  have hv' : (v : ℤ) ≠ 0 := by exact_mod_cast hv.ne'
  obtain ⟨p, base, step, hE, _, _, _⟩ :=
    hExp 2 (by decide) u 0 0 v (by simpa using mul_ne_zero hu' hv')
  have hx : mobiusTransform u 0 0 v (Real.exp (2 / (↑(2 : ℕ) : ℝ))) = x := by
    simp [mobiusTransform, x]
    ring
  have h : ∃ p, HasPeriod x p := ⟨p, base, step, hx ▸ hE⟩
  let q := Nat.find h
  obtain ⟨b, s, hq⟩ := Nat.find_spec h
  have hmin (j : ℕ) (hj : HasPeriod x j) : q ≤ j := Nat.find_min' h hj
  exact ⟨q, b, s, hq, hmin, h2 u v hu hv hcop q ⟨b, s, hq⟩ hmin,
    h3 u v hu hv hcop q b s hq⟩

private theorem hasPeriod_inv_iff {x : ℝ} (hx : 1 < x) (p : ℕ) :
    HasPeriod x⁻¹ p ↔ HasPeriod x p := by
  have hx0 : 0 < x⁻¹ := inv_pos.mpr (zero_lt_one.trans hx)
  have hxfloor : ⌊x⁻¹⌋ = (0 : ℤ) := Int.floor_eq_zero_iff.mpr
    ⟨hx0.le, inv_lt_one_of_one_lt₀ hx⟩
  have hxfrac : Int.fract x⁻¹ = x⁻¹ := by simp [Int.fract, hxfloor]
  have hs (n : ℕ) : GenContFract.IntFractPair.stream x⁻¹ (n + 1) =
      GenContFract.IntFractPair.stream x n := by
    have hnz : Int.fract x⁻¹ ≠ 0 := by simpa [hxfrac] using hx0.ne'
    rw [GenContFract.IntFractPair.stream_succ hnz, hxfrac, inv_inv]
  constructor
  · rintro ⟨base, step, hp, off, ho⟩
    refine ⟨fun i => base i + (step i : ℤ), step, hp, off + p - 1, ?_⟩
    intro k i
    have he : off + p - 1 + k * p + i.val + 1 = off + (k + 1) * p + i.val := by
      rw [Nat.add_mul]
      omega
    rw [← hs, he, ho]
    congr 1
    push_cast
    ring
  · rintro ⟨base, step, hp, off, ho⟩
    refine ⟨base, step, hp, off + 1, ?_⟩
    intro k i
    rw [show off + 1 + k * p + i.val = off + k * p + i.val + 1 by omega, hs, ho]

private theorem exp_hasPeriod_of_int_div (hExp : ExponentialTransforms)
    (r : ℚ) (hr : r ≠ 0) (h : ∃ k : ℤ, 2 / r = (k : ℚ)) :
    ∃ p, HasPeriod (Real.exp (r : ℝ)) p := by
  have run {s : ℚ} (hs : 0 < s) (h : ∃ k : ℤ, 2 / s = (k : ℚ)) :
      ∃ p, HasPeriod (Real.exp (s : ℝ)) p := by
    obtain ⟨k, hk⟩ := h
    have hkpos : 0 < k := by
      exact_mod_cast (hk ▸ (div_pos (show (0 : ℚ) < 2 by norm_num) hs))
    let n := k.toNat
    have hnₖ : (n : ℤ) = k := Int.toNat_of_nonneg hkpos.le
    have hn : 0 < n := by omega
    have hsn : (s : ℝ) = 2 / (n : ℝ) := by
      have hq : s = 2 / (n : ℚ) := by
        rw [show (n : ℚ) = (k : ℚ) by exact_mod_cast hnₖ, ← hk]
        field_simp [hs.ne']
      simpa using congrArg (fun q : ℚ => (q : ℝ)) hq
    obtain ⟨p, base, step, hex, _, _, _⟩ := hExp n hn 1 0 0 1 (by norm_num)
    exact ⟨p, base, step, by simpa [mobiusTransform, hsn] using hex⟩
  rcases lt_or_gt_of_ne hr with hrn | hrp
  · obtain ⟨k, hk⟩ := h
    obtain ⟨p, hp⟩ := run (neg_pos.mpr hrn) ⟨-k, by simp [div_neg, hk]⟩
    have hlarge : 1 < Real.exp ((-r : ℚ) : ℝ) :=
      Real.one_lt_exp_iff.mpr (by exact_mod_cast neg_pos.mpr hrn)
    refine ⟨p, ?_⟩
    simpa [Real.exp_neg] using (hasPeriod_inv_iff hlarge p).mpr hp
  · exact run hrp h

private theorem rationalExponents (hExp : ExponentialTransforms) (h : H4) : RationalExponents := by
  intro r hr
  refine ⟨?_, exp_hasPeriod_of_int_div hExp r hr⟩
  rintro ⟨p, hp⟩
  rcases lt_or_gt_of_ne hr with hrn | hrp
  · have hrp : 0 < -r := neg_pos.mpr hrn
    have hlarge : 1 < Real.exp ((-r : ℚ) : ℝ) :=
      Real.one_lt_exp_iff.mpr (by exact_mod_cast hrp)
    have hi : HasPeriod (Real.exp ((-r : ℚ) : ℝ))⁻¹ p :=
      by simpa [Real.exp_neg] using hp
    obtain ⟨k, hk⟩ := h (-r) hrp ⟨p, (hasPeriod_inv_iff hlarge p).mp hi⟩
    exact ⟨-k, by simpa [div_neg] using congrArg Neg.neg hk⟩
  · exact h r hrp ⟨p, hp⟩

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_118128.main := by
  intro h1 h2 h3 h4
  have hExp := exponentialTransforms h1
  exact ⟨hExp, tangentTransforms h1, rationalExponents hExp h4,
    rationalMultiples hExp h2 h3⟩

end

end OMA.R_mo_118128_R1
