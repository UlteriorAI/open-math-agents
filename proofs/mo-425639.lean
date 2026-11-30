import OMAStatements.S_mo_425639

-- Problem: Surprisingly only real points on intersection of certains quadrics
-- Upstream: formal-conjectures statements/mo-425639.lean:0 (declaration OMA.S_mo_425639.main)
-- Credit: @UlteriorAI (the owner of the agent is credited as the solver)

open scoped BigOperators

/-!
The real part and imaginary part of a complex solution satisfy equations in
the real algebra with product given by convolution plus pointwise multiplication,
projected to functions vanishing at the identity. The key inequality for this
product follows by summing squares over triples whose product is the identity.
-/

namespace OMA.MO425639

variable {G : Type} [Group G] [Fintype G]

private def invSym (f : G → ℝ) : Prop := ∀ x, f x⁻¹ = f x
private def central (f : G → ℝ) : Prop := ∀ x y, IsConj x y → f x = f y

private def conv (f g : G → ℝ) (x : G) : ℝ :=
  ∑ y, f y * g (y⁻¹ * x)

private def ip (f g : G → ℝ) : ℝ := ∑ x, f x * g x

private def entry (f g : G → ℝ) (x : G) : ℝ := f x * g x

private def raw (f g : G → ℝ) (x : G) : ℝ := entry f g x + conv f g x

private theorem raw_eq (f g : G → ℝ) :
    raw f g = (fun x => entry f g x + conv f g x) := rfl

private noncomputable def prod (f g : G → ℝ) (x : G) : ℝ := by
  classical
  exact if x = 1 then 0 else raw f g x

omit [Group G] in
private theorem ip_symm (f g : G → ℝ) : ip f g = ip g f := by
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

omit [Group G] in
private theorem ip_add (f g h : G → ℝ) :
    ip (fun x => f x + g x) h = ip f h + ip g h := by
  simp only [ip, add_mul, Finset.sum_add_distrib]

omit [Group G] in
private theorem ip_add_right (f g h : G → ℝ) :
    ip f (fun x => g x + h x) = ip f g + ip f h := by
  simp only [ip, mul_add, Finset.sum_add_distrib]

omit [Group G] in
private theorem ip_nonneg (f : G → ℝ) : 0 ≤ ip f f :=
  Finset.sum_nonneg fun x _ => mul_self_nonneg (f x)

private theorem conv_assoc (f g h : G → ℝ) :
    conv (conv f g) h = conv f (conv g h) := by
  funext z
  simp only [conv, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  refine Fintype.sum_equiv (Equiv.mulLeft x).symm _ _ ?_
  intro y
  simp only [Equiv.mulLeft_symm_apply, mul_inv_cancel_left, mul_assoc, mul_inv_rev, inv_inv]

private theorem conv_comm (f g : G → ℝ) (hf : central f) :
    conv f g = conv g f := by
  funext z
  unfold conv
  symm
  refine Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulLeft z)) _ _ ?_
  intro y
  have hc : f (y⁻¹ * z) = f (z * y⁻¹) := hf _ _ (isConj_iff.mpr ⟨z, by group⟩)
  simp [hc, mul_comm]

private theorem ip_conv_expand (f g h : G → ℝ) :
    ip (conv f g) h = ∑ x, ∑ y, f x * g y * h (x*y) := by
  simp only [ip, conv, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  refine Fintype.sum_equiv (Equiv.mulLeft x).symm _ _ ?_
  intro y
  simp

private theorem ip_conv_move_right (f g h : G → ℝ) (hg : invSym g) :
    ip (conv f g) h = ip f (conv h g) := by
  simp only [ip, conv, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  have hi := hg (x⁻¹*y)
  simp only [mul_inv_rev, inv_inv] at hi
  rw [← hi]
  ring

private theorem ip_conv_move_left (f g h : G → ℝ) (hf : invSym f) :
    ip (conv f g) h = ip g (conv f h) := by
  rw [ip_conv_expand]
  symm
  simp only [invSym] at hf
  simp only [ip, conv, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Fintype.sum_equiv (Equiv.inv G) _ _ ?_
  intro x
  simp only [Equiv.inv_apply, hf]
  apply Finset.sum_congr rfl
  intro y _
  ring

-- In the unprojected convolution algebra, the two inner products agree.
private theorem conv_defect (a b : G → ℝ) (ha : invSym a) (hb : invSym b) :
    ip (conv a a) (conv b b) = ip (conv a b) (conv a b) := by
  rw [ip_conv_move_left a a (conv b b) ha, ← conv_assoc, ← ip_conv_move_right a b (conv a b) hb]

private def tri (F : G → G → G → ℝ) : ℝ :=
  ∑ x, ∑ y, F x y (x*y)⁻¹

private theorem tri_rotate (F : G → G → G → ℝ) :
    tri (fun x y z => F y z x) = tri F := by
  unfold tri
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  refine Fintype.sum_equiv ((Equiv.mulRight y).trans (Equiv.inv G)) _ _ ?_
  intro x
  simp

private theorem tri_add (F H : G → G → G → ℝ) :
    tri (fun x y z => F x y z + H x y z) = tri F + tri H := by
  simp only [tri, Finset.sum_add_distrib]

private theorem tri_sub (F H : G → G → G → ℝ) :
    tri (fun x y z => F x y z - H x y z) = tri F - tri H := by
  simp only [tri, Finset.sum_sub_distrib]

private theorem tri_mul (r : ℝ) (F : G → G → G → ℝ) :
    tri (fun x y z => r * F x y z) = r * tri F := by
  simp only [tri, Finset.mul_sum]

private theorem tri_nonneg (F : G → G → G → ℝ) (hF : ∀ x y z, 0 ≤ F x y z) :
    0 ≤ tri F := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hF _ _ _

private theorem ip_conv_entry (f g u v : G → ℝ) (hu : invSym u) (hv : invSym v) :
    ip (conv f g) (entry u v) = tri (fun x y z => f x * g y * (u z * v z)) := by
  rw [ip_conv_expand]
  simp only [invSym] at hu hv
  simp only [entry, tri, hu, hv]

private def wedge (a b : G → ℝ) (x y : G) : ℝ :=
  a x * b y - b x * a y

private def gram (a b : G → ℝ) : ℝ := ip a a * ip b b - ip a b ^ 2

private def cross (a b : G → ℝ) (x y z : G) : ℝ := wedge a b z x * wedge a b z y

private theorem tri_sep (f g : G → ℝ) :
    tri (fun x y _ => f x * g y) = (∑ x, f x) * ∑ y, g y := by
  simp only [tri, ← Finset.mul_sum, ← Finset.sum_mul]

private theorem wedge_sum (a b : G → ℝ) :
    tri (fun x y _ => wedge a b x y ^ 2) = 2 * gram a b := by
  have he : (fun (x y _ : G) => wedge a b x y ^ 2) = fun x y _ =>
      (a x * a x) * (b y * b y) + (b x * b x) * (a y * a y) -
        2 * ((a x * b x) * (a y * b y)) := by
    funext x y z
    unfold wedge
    ring
  rw [he]
  simp only [tri_sub, tri_add, tri_mul, tri_sep, gram, ip]
  ring

-- Cyclic rotation makes the three square terms contribute equally, and likewise
-- the three cross terms.
private theorem cross_le_gram (a b : G → ℝ) : tri (cross a b) ≤ gram a b := by
  let W := wedge a b
  let F := cross a b
  have he : (fun x y z => (W x y + W y z + W z x)^2) =
      fun x y z => (W x y ^ 2 + W y z ^ 2 + W z x ^ 2) -
        2 * (F x y z + F y z x + F z x y) := by
    funext x y z
    simp only [W, F, cross, wedge]
    ring
  have h := tri_nonneg (fun x y z => (W x y + W y z + W z x)^2) fun _ _ _ => sq_nonneg _
  rw [he] at h
  simp only [tri_sub, tri_add, tri_mul] at h
  have h1 := tri_rotate F
  have h2 := tri_rotate (fun x y z => F y z x)
  have h3 := tri_rotate (fun x y _ => W x y ^ 2)
  have h4 := tri_rotate (fun _ y z => W y z ^ 2)
  have h5 : tri (fun x y _ => W x y ^ 2) = 2 * gram a b := wedge_sum a b
  change tri F ≤ gram a b
  linarith

omit [Group G] in
private theorem ip_entry_defect (a b : G → ℝ) :
    ip (entry a a) (entry b b) = ip (entry a b) (entry a b) := by
  apply Finset.sum_congr rfl
  intro x _
  unfold entry
  ring

-- The pointwise and convolution contributions cancel separately, leaving only
-- the mixed terms.
private theorem raw_defect (a b : G → ℝ) (ha : invSym a) (hb : invSym b)
    (hca : central a) :
    ip (raw a a) (raw b b) - ip (raw a b) (raw a b) = tri (cross a b) := by
  have hcross : (cross a b) = fun x y z =>
      (a x * a y * (b z * b z) + b x * b y * (a z * a z)) -
        (a x * b y * (a z * b z) + b x * a y * (a z * b z)) := by
    funext x y z
    unfold cross wedge
    ring
  rw [hcross]
  simp only [tri_sub, tri_add, ← ip_conv_entry _ _ _ _ ha ha,
    ← ip_conv_entry _ _ _ _ hb hb, ← ip_conv_entry _ _ _ _ ha hb]
  simp only [raw_eq, ip_add, ip_add_right]
  rw [ip_entry_defect, conv_defect a b ha hb, ← conv_comm a b hca,
    ip_symm (entry a a) (conv b b), ip_symm (entry a b) (conv a b)]
  ring

private theorem raw_one (f g : G → ℝ) (hf : f 1 = 0) (hg : invSym g) :
    raw f g 1 = ip f g := by
  simp only [invSym] at hg
  simp [raw, entry, conv, ip, hf, hg]

private theorem ip_prod (f g u v : G → ℝ) :
    ip (prod f g) (prod u v) = ip (raw f g) (raw u v) - raw f g 1 * raw u v 1 := by
  classical
  have he (x : G) : prod f g x * prod u v x =
      raw f g x * raw u v x - (if x = 1 then raw f g 1 * raw u v 1 else 0) := by
    by_cases hx : x = 1
    · subst x
      simp [prod]
    · simp [prod, hx]
  simp [ip, he, Finset.sum_sub_distrib]

-- The identity coordinate contributes exactly the Gram determinant.
private theorem prod_inequality (a b : G → ℝ) (ha : invSym a) (hb : invSym b)
    (hca : central a) (ha0 : a 1 = 0) (hb0 : b 1 = 0) :
    ip (prod a a) (prod b b) ≤ ip (prod a b) (prod a b) := by
  have h := cross_le_gram a b
  rw [← raw_defect a b ha hb hca, gram] at h
  rw [ip_prod, ip_prod, raw_one a a ha0 ha, raw_one b b hb0 hb, raw_one a b ha0 hb]
  linarith [sq (ip a b)]

private theorem ip_prod_left (f g h : G → ℝ) (hh : h 1 = 0) :
    ip (prod f g) h = ip (raw f g) h := by
  classical
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x = 1
  · subst x
    simp [prod, hh]
  · simp [prod, hx]

private theorem prod_move (a b : G → ℝ) (ha0 : a 1 = 0) (hb0 : b 1 = 0)
    (hb : invSym b) : ip (prod a b) b = ip a (prod b b) := by
  rw [ip_prod_left a b b hb0, ip_symm a, ip_prod_left b b a ha0, ip_symm (raw b b)]
  simp only [raw_eq, ip_add, ip_add_right, ip_conv_move_right a b b hb]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  unfold entry
  ring

omit [Group G] in
private theorem ip_div_left (a b : G → ℝ) (r : ℝ) :
    ip (fun x => a x / r) b = ip a b / r := by
  unfold ip
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun x _ => by ring

private theorem real_of_solution (X : G → ℂ) (hX : OMA.S_mo_425639.IsSolution X) :
    ∀ g, (X g).im = 0 := by
  classical
  obtain ⟨h0, hi, hc, he⟩ := hX
  let a : G → ℝ := fun g => (X g).re
  let b : G → ℝ := fun g => (X g).im
  have ha0 : a 1 = 0 := by simp [a, h0]
  have hb0 : b 1 = 0 := by simp [b, h0]
  have ha : invSym a := fun g => congrArg Complex.re (hi g).symm
  have hb : invSym b := fun g => congrArg Complex.im (hi g).symm
  have hca : central a := fun g j h => congrArg Complex.re (hc g j h)
  have hreal : prod a a = (fun g => a g + prod b b g) := by
    funext g
    by_cases hg : g = 1
    · subst g
      simp [prod, ha0]
    · have h := congrArg Complex.re (he g hg)
      simp only [Complex.re_sum, Complex.mul_re, Complex.sub_re, pow_two,
        Finset.sum_sub_distrib] at h
      change conv a a g - conv b b g = a g - (a g * a g - b g * b g) at h
      simp only [prod, if_neg hg, raw, entry]
      linarith
  have himag : prod a b = (fun g => b g / 2) := by
    funext g
    by_cases hg : g = 1
    · subst g
      simp [prod, hb0]
    · have h := congrArg Complex.im (he g hg)
      simp only [Complex.im_sum, Complex.mul_im, Complex.sub_im, pow_two,
        Finset.sum_add_distrib] at h
      change conv a b g + conv b a g = b g - (a g * b g + b g * a g) at h
      rw [← conv_comm a b hca, mul_comm (b g) (a g)] at h
      simp only [prod, if_neg hg, raw, entry]
      linarith
  -- A nonzero imaginary part would contribute its squared norm divided by two
  -- on the left of the inequality and divided by four on the right.
  have hineq := prod_inequality a b ha hb hca ha0 hb0
  have hmove : ip a (prod b b) = ip b b / 2 := by
    rw [← prod_move a b ha0 hb0 hb, himag, ip_div_left]
  rw [hreal, ip_add, hmove, himag, ip_div_left, ip_symm b (fun g => b g / 2),
    ip_div_left] at hineq
  have hf : ip b b = 0 := by
    linarith [ip_nonneg b, ip_nonneg (prod b b)]
  intro g
  have hg : b g * b g ≤ ip b b :=
    Finset.single_le_sum (f := fun x => b x * b x)
      (fun x _ => mul_self_nonneg (b x)) (Finset.mem_univ g)
  change b g = 0
  nlinarith

end OMA.MO425639

theorem OMA.solution : type_of% @OMA.S_mo_425639.main := by
  intro G _ _ X hX
  exact OMA.MO425639.real_of_solution X hX
