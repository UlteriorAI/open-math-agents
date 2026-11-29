import OMAStatements.S_mo_472583
import Mathlib

/-!
# Six-link cube paths with unit Gram determinant

Rinaldi and Ripà, arXiv:2212.11216v2, Lemma 2.1, give the three-link capacity bound.
We prove it here, shorten each half of the chain, and eliminate flat quadruples and
regular tetrahedra. The two hypotheses concern ordered cube tetrahedra of volume `1/6`.
The near-extremal rectangular configuration comes from Marco Ripà's MathOverflow 472583.

Contributor: @UlteriorAI.
-/
namespace OMA.R_mo_472583_R1

open scoped Classical
open AffineMap

/-- Ordered tetrahedra of volume `1/6` with a body diagonal. -/
def H1 : Prop :=
  let E := EuclideanSpace ℝ (Fin 3)
  let corner (v : Fin 3 → Bool) : E :=
    (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun i => if v i then 1 else 0)
  let tip (a b c d : E) (s t u : ℝ) :=
    d + (s*t*u) • (b-a) + (t*u) • (b-c) + u • (d-c)
  let cost (a b c d : E) (s t u : ℝ) :=
    let q := b-a; let r := c-b; let k := d-c
    (1+s)*‖q‖ + (1+t)*‖r-s • q‖ + (1+u)*‖k-t • (r-s • q)‖
  ∀ a b c d e f g h : E,
    ({a,b,c,d} ∪ {e,f,g,h} : Finset E) = Finset.univ.image corner →
    let q := b-a; let r := c-b; let k := d-c
    ‖q‖^2*‖r‖^2*‖k‖^2 + 2*inner ℝ q r*inner ℝ q k*inner ℝ r k -
      ‖q‖^2*(inner ℝ r k)^2 - ‖r‖^2*(inner ℝ q k)^2 - ‖k‖^2*(inner ℝ q r)^2 = 1 →
    (∃ x ∈ ({a,b,c,d} : Finset E), ∃ y ∈ ({a,b,c,d} : Finset E), dist x y ^ 2 = 3) →
    ∀ s t u s' t' u' : ℝ, 0 ≤ s → 0 ≤ t → 0 ≤ u → 0 ≤ s' → 0 ≤ t' → 0 ≤ u' →
      tip a b c d s t u = tip e f g h s' t' u' →
      (11.105 : ℝ) ≤ cost a b c d s t u + cost e f g h s' t' u'

/-- Ordered tetrahedra of volume `1/6` without a body diagonal. -/
def H2 : Prop :=
  let E := EuclideanSpace ℝ (Fin 3)
  let corner (v : Fin 3 → Bool) : E :=
    (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun i => if v i then 1 else 0)
  let tip (a b c d : E) (s t u : ℝ) :=
    d + (s*t*u) • (b-a) + (t*u) • (b-c) + u • (d-c)
  let cost (a b c d : E) (s t u : ℝ) :=
    let q := b-a; let r := c-b; let k := d-c
    (1+s)*‖q‖ + (1+t)*‖r-s • q‖ + (1+u)*‖k-t • (r-s • q)‖
  ∀ a b c d e f g h : E,
    ({a,b,c,d} ∪ {e,f,g,h} : Finset E) = Finset.univ.image corner →
    let q := b-a; let r := c-b; let k := d-c
    ‖q‖^2*‖r‖^2*‖k‖^2 + 2*inner ℝ q r*inner ℝ q k*inner ℝ r k -
      ‖q‖^2*(inner ℝ r k)^2 - ‖r‖^2*(inner ℝ q k)^2 - ‖k‖^2*(inner ℝ q r)^2 = 1 →
    ¬ (∃ x ∈ ({a,b,c,d} : Finset E), ∃ y ∈ ({a,b,c,d} : Finset E), dist x y ^ 2 = 3) →
    ∀ s t u s' t' u' : ℝ, 0 ≤ s → 0 ≤ t → 0 ≤ u → 0 ≤ s' → 0 ≤ t' → 0 ≤ u' →
      tip a b c d s t u = tip e f g h s' t' u' →
      (11.105 : ℝ) ≤ cost a b c d s t u + cost e f g h s' t' u'

/-- The coordinate balance at a proposed fifth corner of three links is impossible. -/
lemma no_balance {ι : Type} (a b d e : ι → Bool) (bpos : ∃ k, b k = true)
    (dpos : ∃ k, d k = true) (had : a ≠ d) (heb : e ≠ b) (hae : a ≠ e)
    {X Y I J : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hi : X < I) (hj : Y < J)
    (bal : ∀ k, (if b k then I else 0) + (if d k then J else 0) =
      (if a k then X else 0) + (if e k then Y else 0)) : False := by
  obtain ⟨kb,hb⟩ := bpos
  obtain ⟨kd,hd⟩ := dpos
  have xpos : 0 < X := by
    have h := bal kd
    rw [hd] at h
    cases h₁ : b kd <;> cases h₂ : a kd <;> cases h₃ : e kd <;> simp [h₁,h₂,h₃] at h <;> linarith
  have ypos : 0 < Y := by
    have h := bal kb
    rw [hb] at h
    cases h₁ : d kb <;> cases h₂ : a kb <;> cases h₃ : e kb <;> simp [h₁,h₂,h₃] at h <;> linarith
  have ixy : I = X + Y := by
    by_contra hn
    apply had; funext k
    have h := bal k
    cases ha : a k <;> cases hd : d k <;> try rfl
    all_goals cases hb : b k <;> cases he : e k <;> simp [ha,hb,hd,he] at h <;> exfalso <;> apply hn <;> linarith
  have jxy : J = X + Y := by
    by_contra hn
    apply heb; funext k
    have h := bal k
    cases he : e k <;> cases hb : b k <;> try rfl
    all_goals cases hd : d k <;> cases ha : a k <;> simp [ha,hb,hd,he] at h <;> exfalso <;> apply hn <;> linarith
  apply hae; funext k
  have h := bal k
  cases ha : a k <;> cases he : e k <;> try rfl
  all_goals cases hb : b k <;> cases hd : d k <;> simp [ha,hb,hd,he] at h <;> exfalso <;> linarith

/-- A rational supporting line gives the needed bound for the symmetric rectangle family. -/
lemma rectangle_min {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (htu : t*u = 1/2) :
    5.5525 ≤ 1 + (1+t)*Real.sqrt 2 + (1+u)*Real.sqrt (1+2*t^2) := by
  have h₂ : 1.414213 ≤ Real.sqrt 2 := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _); rw [Real.sq_sqrt (by norm_num)]; norm_num
  have he : 0.750232*t + 0.847688 ≤ Real.sqrt (1+2*t^2) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _); rw [Real.sq_sqrt (by positivity)]
    nlinarith only [sq_nonneg ((2-(0.750232:ℝ)^2)*t-0.750232*0.847688)]
  have ham : (1.915483 : ℝ) ≤ (1.414213+0.750232)*t + 0.847688*u := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [sq_nonneg ((1.414213+0.750232)*t-0.847688*u),htu]
  nlinarith only [mul_nonneg (show 0 ≤ 1+t by positivity) (sub_nonneg.mpr h₂),
    mul_nonneg (show 0 ≤ 1+u by positivity) (sub_nonneg.mpr he), ham, htu]

lemma rectangle_tilt {s t u : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (htu : t*u = 1/2) :
    5.5525 ≤ 1+s + (1+t)*Real.sqrt (2+s^2) + (1+u)*Real.sqrt (2*t^2+(1-s*t)^2) := by
  let E := Real.sqrt (1+2*t^2)
  let W := Real.sqrt (2*t^2+(1-s*t)^2)
  have epos : 0 < E := Real.sqrt_pos.mpr (by positivity)
  have wpos : 0 ≤ W := Real.sqrt_nonneg _
  have es : E^2 = 1+2*t^2 := Real.sq_sqrt (by positivity)
  have ws : W^2 = 2*t^2+(1-s*t)^2 := Real.sq_sqrt (by positivity)
  have hangle : 1+2*t^2-s*t ≤ E*W := by
    apply le_of_sq_le_sq _ (mul_nonneg epos.le wpos)
    rw [mul_pow,es,ws]
    nlinarith only [sq_nonneg (s*t^2)]
  have hproj : t+1/2 ≤ E := by
    apply le_of_sq_le_sq _ epos.le; rw [es]; nlinarith only [sq_nonneg (t-1/2)]
  have tilt : (1+u)*E ≤ s+(1+u)*W := by
    apply le_of_mul_le_mul_left (a := E) _ epos
    nlinarith only [mul_nonneg (show 0 ≤ 1+u by positivity) (sub_nonneg.mpr hangle),
      mul_nonneg hs (sub_nonneg.mpr hproj), congrArg (fun x => s*x) htu,
      congrArg (fun x => (1+u)*x) es]
  have hroot : Real.sqrt 2 ≤ Real.sqrt (2+s^2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg s])
  have hmin := rectangle_min ht hu htu
  change 5.5525 ≤ 1+(1+t)*Real.sqrt 2+(1+u)*E at hmin
  change 5.5525 ≤ 1+s+(1+t)*Real.sqrt (2+s^2)+(1+u)*W
  linarith [mul_nonneg (show 0 ≤ 1+t by positivity) (sub_nonneg.mpr hroot)]


lemma product_sum {s t u : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : 0 ≤ u) (h : 1/2 ≤ s*t*u) :
    2 ≤ s+t+u := by
  by_contra! hsum
  have h₁ : 4*s*t ≤ (s+t)^2 := by nlinarith only [sq_nonneg (s-t)]
  have h₂ : (s+t)^2 ≤ (2-u)^2 := (sq_le_sq₀ (by positivity) (by linarith)).mpr (by linarith)
  nlinarith only [h,mul_nonneg hu (sub_nonneg.mpr (h₁.trans h₂)),
    mul_nonneg (show 0 ≤ 8/3-u by linarith) (sq_nonneg (u-2/3))]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
/-- One, two, and three consecutive links can cover at most two, three, and four corners. -/
lemma cube_capacities :
  let Point := EuclideanSpace ℝ (Fin 3)

  let corner (c : Fin 3 → Bool) : Point :=
    (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun j => if c j then 1 else 0)

  let cube : Finset Point := Finset.univ.image corner

  let hits (x y : Point) : Finset Point := cube.filter (· ∈ segment ℝ x y)

  (∀ x y : Point, (hits x y).card ≤ 2) ∧ (∀ x y z : Point, (hits x y ∪ hits y z).card ≤ 3) ∧
  (∀ x y z o : Point, ((hits x y ∪ hits y z) ∪ hits z o).card ≤ 4) := by
  let Point := EuclideanSpace ℝ (Fin 3)

  let corner (c : Fin 3 → Bool) : Point :=
    (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun j => if c j then 1 else 0)

  let cube : Finset Point := Finset.univ.image corner

  let hits (x y : Point) : Finset Point := cube.filter (· ∈ segment ℝ x y)

  have mem_hits {p x y : Point} : p ∈ hits x y ↔ p ∈ cube ∧ p ∈ segment ℝ x y :=
    Finset.mem_filter

  let ThreeLinkCapacity : Prop := ∀ x y z o : Point, ((hits x y ∪ hits y z) ∪ hits z o).card ≤ 4

  let extend (x y : Point) (s : ℝ) : Point := lineMap x y (1 + s)

  have extend_zero (x y : Point) : extend x y 0 = y := by simp [extend]

  have ray {a b y : Point} (hab : a ≠ b) (hb : Wbtw ℝ a b y) :
      ∃ s : ℝ, 0 ≤ s ∧ extend a b s = y := by
    obtain ⟨k,hk,he⟩ := hb.right_mem_image_Ici_of_left_ne hab
    exact ⟨k-1, sub_nonneg.mpr hk, by simpa [extend] using he⟩

  have ordered {x y a b : Point} (ha : a ∈ segment ℝ x y) (hb : b ∈ segment ℝ x y) :
      Wbtw ℝ a b y ∨ Wbtw ℝ b a y := by
    obtain ⟨m,hm,rfl⟩ := mem_segment_iff_wbtw.mp ha
    obtain ⟨n,hn,rfl⟩ := mem_segment_iff_wbtw.mp hb
    rcases le_total m n with h | h
    · exact Or.inl (by simpa using (Wbtw.of_le_of_le h hn.2).map (lineMap x y))
    · exact Or.inr (by simpa using (Wbtw.of_le_of_le h hm.2).map (lineMap x y))

  have ordered_pair {S : Finset Point} {x y : Point} (hc : S.card = 2)
      (hh : ∀ z ∈ S, z ∈ segment ℝ x y) :
      ∃ a b, S = {a,b} ∧ a ≠ b ∧ a ∈ segment ℝ x y ∧ Wbtw ℝ a b y := by
    obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp hc
    have ha := hh a (by simp)
    have hb := hh b (by simp)
    rcases ordered ha hb with h | h
    · exact ⟨a,b,rfl,hab,ha,h⟩
    · exact ⟨b,a,Finset.pair_comm _ _,hab.symm,hb,h⟩

  have corner_apply (a : Fin 3 → Bool) (j : Fin 3) :
      corner a j = (if a j then (1 : ℝ) else 0) := rfl

  have extend_apply (x y : Point) (s : ℝ) (i : Fin 3) :
      extend x y s i = (1+s) * y i - s * x i := by
    dsimp only [extend]; rw [lineMap_apply]
    change (1+s) * (y i - x i) + x i = _
    ring

  let rounded (z : Point) : Point := corner (fun i => decide (1/2 < z i))

  have rounded_extend (a b : Fin 3 → Bool) {s : ℝ} (hs : 0 ≤ s) :
      rounded (extend (corner a) (corner b) s) = corner b := by
    apply congrArg corner
    funext j
    rw [extend_apply, corner_apply, corner_apply]
    cases ha : a j <;> cases hb : b j <;> simp <;> linarith

  have rounded_of_ray {a b : Point} (ha : a ∈ cube) (hb : b ∈ cube) {s : ℝ} (hs : 0 ≤ s) :
      rounded (extend a b s) = b := by
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hb
    exact rounded_extend a b hs

  have rounded_corner (a : Fin 3 → Bool) : rounded (corner a) = corner a := by
    simpa [extend_zero] using rounded_extend a a (s := 0) le_rfl

  have other_corner (x y : Point) : ((hits x y).erase (rounded y)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    obtain ⟨ha',ha⟩ := Finset.mem_erase.mp ha
    obtain ⟨hb',hb⟩ := Finset.mem_erase.mp hb
    obtain ⟨hca,hsa⟩ := mem_hits.mp ha
    obtain ⟨hcb,hsb⟩ := mem_hits.mp hb
    by_contra hne
    rcases ordered hsa hsb with h | h
    · obtain ⟨s,hs,rfl⟩ := ray hne h
      exact hb' (rounded_of_ray hca hcb hs).symm
    · obtain ⟨s,hs,rfl⟩ := ray (Ne.symm hne) h
      exact ha' (rounded_of_ray hcb hca hs).symm

  have hits_comm (x y : Point) : hits x y = hits y x := by
    ext p; rw [mem_hits,mem_hits,segment_symm ℝ x y]

  have one_capacity (x y : Point) : (hits x y).card ≤ 2 := by
    have h := other_corner x y
    by_cases hm : rounded y ∈ hits x y
    · have := Finset.card_erase_add_one hm; omega
    · rw [Finset.erase_eq_of_notMem hm] at h; omega

  have two_capacity (x y z : Point) : (hits x y ∪ hits y z).card ≤ 3 := by
    let F := hits x y ∪ hits y z
    have he : (F.erase (rounded y)).card ≤ 2 := by
      dsimp [F]; rw [Finset.erase_union_distrib]
      have h := Finset.card_union_le ((hits x y).erase (rounded y)) ((hits y z).erase (rounded y))
      have h₁ := other_corner x y
      have h₂ := other_corner z y
      rw [hits_comm z y] at h₂
      omega
    change F.card ≤ 3
    by_cases hm : rounded y ∈ F
    · have := Finset.card_erase_add_one hm; omega
    · rw [Finset.erase_eq_of_notMem hm] at he; omega

  /- At a corner taken as the origin, the two incoming positive barycentric coefficients
  are strictly larger than the respective extensions. Each coordinate is a bit. -/

  let relative (c a : Fin 3 → Bool) : Fin 3 → Bool := fun i => xor (a i) (c i)

  have relative_inj (c : Fin 3 → Bool) : Function.Injective (relative c) := by
    intro a b h; funext i; have he := congrFun h i
    cases ha : a i <;> cases hb : b i <;> cases hc : c i <;> simp [relative,ha,hb,hc] at he ⊢

  have relative_pos {a c : Fin 3 → Bool} (h : corner a ≠ corner c) :
      ∃ i, relative c a i = true := by
    by_contra! hn
    apply h; apply congrArg corner; funext i
    have hi := hn i
    cases ha : a i <;> cases hc : c i <;> simp [relative,ha,hc] at hi ⊢

  have no_bridge {a b c d e : Point} (ha : a ∈ cube) (hb : b ∈ cube) (hc : c ∈ cube)
      (hd : d ∈ cube) (he : e ∈ cube) (hbc : b ≠ c) (hdc : d ≠ c)
      (had : a ≠ d) (heb : e ≠ b) (hae : a ≠ e) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
      (bridge : c ∈ segment ℝ (extend a b s) (extend e d t)) : False := by
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨l,r,hl,hr,hsum,h⟩ := bridge
    obtain hl | hl := hl.eq_or_lt
    · have hr1 : r = 1 := by linarith
      simp [←hl,hr1] at h
      exact hdc (by simpa [rounded_extend e d ht,rounded_corner] using congrArg rounded h)
    obtain hr | hr := hr.eq_or_lt
    · have hl1 : l = 1 := by linarith
      simp [←hr,hl1] at h
      exact hbc (by simpa [rounded_extend a b hs,rounded_corner] using congrArg rounded h)
    apply no_balance (relative c a) (relative c b) (relative c d) (relative c e)
      (relative_pos hbc) (relative_pos hdc) (fun h => had (congrArg corner (relative_inj c h)))
      (fun h => heb (congrArg corner (relative_inj c h))) (fun h => hae (congrArg corner (relative_inj c h)))
      (X := l*s) (Y := r*t) (I := l*(1+s)) (J := r*(1+t)) (by positivity) (by positivity)
      (by nlinarith) (by nlinarith)
    intro i
    have hh := congrArg (fun v : Point => v i) h
    change l * (extend _ _ s i) + r * (extend _ _ t i) = corner c i at hh
    simp only [extend_apply, corner_apply] at hh
    cases ha : a i <;> cases hb : b i <;> cases hc : c i <;> cases hd : d i <;> cases he : e i <;>
      simp only [relative, ha, hb, hc, hd, he, show xor false false = false by decide, show xor false true = true by decide,
        show xor true false = true by decide, show xor true true = false by decide,
        Bool.false_eq_true, if_false, if_true] at hh ⊢ <;>
      first | linear_combination hh | linear_combination hsum - hh

  /- Rinaldi and Ripà's three-link capacity lemma for the eight vertices of the cube. -/
  have three_link_capacity : ThreeLinkCapacity := by
    intro x y z o
    let F := hits x y
    let M := hits y z
    let T := hits z o
    change ((F ∪ M) ∪ T).card ≤ 4
    by_contra! h
    have hF : F.card ≤ 2 := one_capacity x y
    have hT : T.card ≤ 2 := one_capacity z o
    have hFM : (F ∪ M).card ≤ 3 := two_capacity x y z
    have hMT : (M ∪ T).card ≤ 3 := two_capacity y z o
    have cF : (F \ (M ∪ T)).card = 2 := by
      have h₁ := Finset.card_sdiff_add_card F (M ∪ T)
      rw [← Finset.union_assoc] at h₁
      have h₂ := Finset.card_le_card (Finset.sdiff_subset : F \ (M ∪ T) ⊆ F)
      omega
    have cT : (T \ (F ∪ M)).card = 2 := by
      have h₁ := Finset.card_sdiff_add_card T (F ∪ M)
      rw [Finset.union_comm T] at h₁
      have h₂ := Finset.card_le_card (Finset.sdiff_subset : T \ (F ∪ M) ⊆ T)
      omega
    have hM : M.Nonempty := by
      by_contra! hm
      rw [hm, Finset.union_empty] at h
      have := Finset.card_union_le F T; omega
    obtain ⟨c,hc⟩ := hM
    obtain ⟨a,b,hs,hab,_,hby⟩ := ordered_pair cF
      (fun _ h => (mem_hits.mp (Finset.mem_sdiff.mp h).1).2)
    obtain ⟨e,d,ht,hed,_,hdz⟩ := ordered_pair cT (x := o) (y := z) (fun p hp => by
      have hv : p ∈ hits z o := (Finset.mem_sdiff.mp hp).1
      rw [segment_symm]; exact (mem_hits.mp hv).2)
    have hA := Finset.mem_sdiff.mp (show a ∈ F \ (M ∪ T) by simp [hs])
    have hB := Finset.mem_sdiff.mp (show b ∈ F \ (M ∪ T) by simp [hs])
    have hD := Finset.mem_sdiff.mp (show d ∈ T \ (F ∪ M) by simp [ht])
    have hE := Finset.mem_sdiff.mp (show e ∈ T \ (F ∪ M) by simp [ht])
    obtain ⟨s,hsp,hey⟩ := ray hab hby
    obtain ⟨t,htp,hez⟩ := ray hed hdz
    apply no_bridge (mem_hits.mp hA.1).1 (mem_hits.mp hB.1).1 (mem_hits.mp hc).1
      (mem_hits.mp hD.1).1 (mem_hits.mp hE.1).1
      (fun heq => hB.2 (heq ▸ Finset.mem_union_left _ hc))
      (fun heq => hD.2 (heq ▸ Finset.mem_union_right _ hc))
      (fun heq => hA.2 (heq ▸ Finset.mem_union_right _ hD.1))
      (fun heq => hE.2 (heq ▸ Finset.mem_union_left _ hB.1))
      (fun heq => hA.2 (heq ▸ Finset.mem_union_right _ hE.1)) hsp htp
    rw [hey,hez]; exact (mem_hits.mp hc).2

  exact ⟨one_capacity,two_capacity,three_link_capacity⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
/-- The two remaining volume cases imply the bound for two normalized halves. -/
lemma normalized_bound (h₁ : H1) (h₂ : H2) :
  let Point := EuclideanSpace ℝ (Fin 3)

  let corner (c : Fin 3 → Bool) : Point :=
    (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun j => if c j then 1 else 0)

  let cube : Finset Point := Finset.univ.image corner

  let extend (x y : Point) (s : ℝ) : Point := lineMap x y (1 + s)

  /- Three links starting at `a` and passing successively through `b`, `c`, and `d`. -/
  let Half := Point × Point × Point × Point × ℝ × ℝ × ℝ
  let ptA (p : Half) := p.1
  let ptB (p : Half) := p.2.1
  let ptC (p : Half) := p.2.2.1
  let ptD (p : Half) := p.2.2.2.1
  let extS (p : Half) := p.2.2.2.2.1
  let extT (p : Half) := p.2.2.2.2.2.1
  let extU (p : Half) := p.2.2.2.2.2.2

  let firstBend (p : Half) := extend (ptA p) (ptB p) (extS p)
  let secondBend (p : Half) := extend (firstBend p) (ptC p) (extT p)
  let tip (p : Half) := extend (secondBend p) (ptD p) (extU p)
  let length (p : Half) :=
    dist (ptA p) (firstBend p) + dist (firstBend p) (secondBend p) + dist (secondBend p) (tip p)

  let forward (p : Half) : Prop := 0 ≤ (extS p) ∧ 0 ≤ (extT p) ∧ 0 ≤ (extU p)
  let corners (p : Half) : Finset Point := {(ptA p), (ptB p), (ptC p), (ptD p)}

  ∀ l r : Half, corners l ∪ corners r = cube → forward l → forward r → tip l = tip r → 11.105 ≤ length l + length r := by
  let Point := EuclideanSpace ℝ (Fin 3)

  let corner (c : Fin 3 → Bool) : Point :=
    (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun j => if c j then 1 else 0)

  let cube : Finset Point := Finset.univ.image corner

  have cube_card : cube.card = 8 := by
    have inj : Function.Injective corner := by
      intro a b h
      have h' := congrArg (WithLp.equiv 2 (Fin 3 → ℝ)) h
      funext i
      have hi := congrFun h' i
      change (if a i then (1 : ℝ) else 0) = (if b i then 1 else 0) at hi
      cases ha : a i <;> cases hb : b i <;> simp [ha,hb] at hi ⊢
    dsimp only [cube]; rw [Finset.card_image_of_injective _ inj, Finset.card_univ]
    norm_num

  let extend (x y : Point) (s : ℝ) : Point := lineMap x y (1 + s)

  /- Three links starting at `a` and passing successively through `b`, `c`, and `d`. -/
  let Half := Point × Point × Point × Point × ℝ × ℝ × ℝ
  let ptA (p : Half) := p.1
  let ptB (p : Half) := p.2.1
  let ptC (p : Half) := p.2.2.1
  let ptD (p : Half) := p.2.2.2.1
  let extS (p : Half) := p.2.2.2.2.1
  let extT (p : Half) := p.2.2.2.2.2.1
  let extU (p : Half) := p.2.2.2.2.2.2

  let firstBend (p : Half) := extend (ptA p) (ptB p) (extS p)
  let secondBend (p : Half) := extend (firstBend p) (ptC p) (extT p)
  let tip (p : Half) := extend (secondBend p) (ptD p) (extU p)
  let length (p : Half) :=
    dist (ptA p) (firstBend p) + dist (firstBend p) (secondBend p) + dist (secondBend p) (tip p)

  let forward (p : Half) : Prop := 0 ≤ (extS p) ∧ 0 ≤ (extT p) ∧ 0 ≤ (extU p)
  let corners (p : Half) : Finset Point := {(ptA p), (ptB p), (ptC p), (ptD p)}

  /- The common endpoint is affine in `s*t*u`, `t*u`, and `u`. -/
  have tipFormula (p : Half) : (tip p) = (ptD p) + ((extS p) * (extT p) * (extU p)) • ((ptB p) - (ptA p)) +
      ((extT p) * (extU p)) • ((ptB p) - (ptC p)) + (extU p) • ((ptD p) - (ptC p)) := by
    simp only [tip, secondBend, firstBend, extend, lineMap_apply, vsub_eq_sub, vadd_eq_add]
    module

  have extend_apply (x y : Point) (s : ℝ) (i : Fin 3) :
      extend x y s i = (1+s) * y i - s * x i := by
    dsimp only [extend]; rw [lineMap_apply]
    change (1+s) * (y i - x i) + x i = _
    ring

  /- The six inner products of the consecutive displacements of four corners. -/
  let Gram (R : Type) := R × R × R × R × R × R
  let qq {R : Type} (v : Gram R) := v.1
  let rr {R : Type} (v : Gram R) := v.2.1
  let kk {R : Type} (v : Gram R) := v.2.2.1
  let qr {R : Type} (v : Gram R) := v.2.2.2.1
  let qk {R : Type} (v : Gram R) := v.2.2.2.2.1
  let rk {R : Type} (v : Gram R) := v.2.2.2.2.2

  letI : DecidableEq (Gram ℤ) := inferInstanceAs (DecidableEq (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ))

  let gram (p : Half) : Gram ℝ :=
    let q := (ptB p) - (ptA p)
    let r := (ptC p) - (ptB p)
    let k := (ptD p) - (ptC p)
    ⟨‖q‖^2, ‖r‖^2, ‖k‖^2, inner ℝ q r, inner ℝ q k, inner ℝ r k⟩

  let energy (g : Gram ℝ) (s t u : ℝ) : ℝ :=
    let m := (rr g) - 2*s*(qr g) + s^2*(qq g)
    (1+s)*Real.sqrt (qq g) + (1+t)*Real.sqrt m +
      (1+u)*Real.sqrt ((kk g) - 2*t*(rk g) + 2*s*t*(qk g) + t^2*m)

  have extend_vec (x y : Point) (s : ℝ) : extend x y s = y + s • (y-x) := by
    simp only [extend, lineMap_apply, vsub_eq_sub, vadd_eq_add]; module

  have length_extend (x y : Point) {s : ℝ} (hs : 0 ≤ s) :
      dist x (extend x y s) = (1+s)*‖y-x‖ := by
    rw [dist_comm,dist_eq_norm,extend_vec]
    have h : y + s • (y-x) - x = (1+s) • (y-x) := by module
    rw [h,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith)]

  have lengthEqEnergy (p : Half) (fwd : (forward p)) :
      (length p) = (energy (gram p)) (extS p) (extT p) (extU p) := by
    obtain ⟨hs,ht,hu⟩ := fwd
    let q := (ptB p)-(ptA p)
    let r := (ptC p)-(ptB p)
    let k := (ptD p)-(ptC p)
    have h₂ : (ptC p) - (firstBend p) = r - (extS p) • q := by dsimp only [firstBend]; rw [extend_vec]; dsimp [r,q]; abel
    have h₃ : (ptD p) - (secondBend p) = k - (extT p) • (r - (extS p) • q) := by
      dsimp only [secondBend]; rw [extend_vec,h₂]; dsimp [k]; abel
    have m : ‖r - (extS p) • q‖^2 = ‖r‖^2 - 2*(extS p)*inner ℝ q r + (extS p)^2*‖q‖^2 := by
      rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm r q, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg hs]; ring
    have n : ‖k - (extT p) • (r - (extS p) • q)‖^2 = ‖k‖^2 - 2*(extT p)*inner ℝ r k +
        2*(extS p)*(extT p)*inner ℝ q k + (extT p)^2*(‖r‖^2 - 2*(extS p)*inner ℝ q r + (extS p)^2*‖q‖^2) := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht,
        real_inner_smul_right, inner_sub_right, real_inner_smul_right, real_inner_comm k r,
        real_inner_comm k q, mul_pow, m]; ring
    change dist (ptA p) (extend (ptA p) (ptB p) (extS p)) + dist (firstBend p) (extend (firstBend p) (ptC p) (extT p)) +
      dist (secondBend p) (extend (secondBend p) (ptD p) (extU p)) = _
    rw [length_extend _ _ hs,length_extend _ _ ht,length_extend _ _ hu,h₂,h₃]
    change (1+(extS p))*‖q‖ + (1+(extT p))*‖r-(extS p) • q‖ + (1+(extU p))*‖k-(extT p) • (r-(extS p) • q)‖ = _
    dsimp [energy, gram, qq, rr, kk, qr, qk, rk]
    change _ = (1+(extS p))*Real.sqrt (‖q‖^2) + (1+(extT p))*Real.sqrt _ + (1+(extU p))*Real.sqrt _
    rw [← n, ← m, Real.sqrt_sq (norm_nonneg q), Real.sqrt_sq (norm_nonneg (r-(extS p) • q)),
      Real.sqrt_sq (norm_nonneg (k-(extT p) • (r-(extS p) • q)))]

  /- The Gram determinant vanishes exactly when the three displacements are dependent. -/
  let det {R : Type} [CommRing R] (g : Gram R) : R :=
    (qq g)*(rr g)*(kk g) + 2*(qr g)*(qk g)*(rk g) - (qq g)*(rk g)^2 - (rr g)*(qk g)^2 - (kk g)*(qr g)^2

  let Triple := ℤ × ℤ × ℤ

  let minus (a b : Triple) : Triple := ⟨a.1-b.1, a.2.1-b.2.1, a.2.2-b.2.2⟩
  let dot (a b : Triple) : ℤ := a.1*b.1 + a.2.1*b.2.1 + a.2.2*b.2.2

  let vertices : Fin 8 → Triple :=
    ![⟨0,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨1,0,0⟩,⟨1,0,1⟩,⟨1,1,0⟩,⟨1,1,1⟩]

  let gramOf (a b c d : Fin 8) : Gram ℤ :=
    let q := minus (vertices b) (vertices a)
    let r := minus (vertices c) (vertices b)
    let k := minus (vertices d) (vertices c)
    ⟨dot q q,dot r r,dot k k,dot q r,dot q k,dot r k⟩

  let Plane := Triple × ℤ

  letI : DecidableEq Plane := inferInstanceAs (DecidableEq ((ℤ × ℤ × ℤ) × ℤ))

  let atVertex (p : Plane) (i : Fin 8) := dot p.1 (vertices i) + p.2

  let planes : List Plane := [
    ⟨⟨1,0,0⟩,0⟩, ⟨⟨-1,0,0⟩,1⟩, ⟨⟨0,1,0⟩,0⟩, ⟨⟨0,-1,0⟩,1⟩,
    ⟨⟨0,0,1⟩,0⟩, ⟨⟨0,0,-1⟩,1⟩,
    ⟨⟨1,1,0⟩,-1⟩, ⟨⟨-1,-1,0⟩,1⟩, ⟨⟨1,-1,0⟩,0⟩, ⟨⟨-1,1,0⟩,0⟩,
    ⟨⟨1,0,1⟩,-1⟩, ⟨⟨-1,0,-1⟩,1⟩, ⟨⟨1,0,-1⟩,0⟩, ⟨⟨-1,0,1⟩,0⟩,
    ⟨⟨0,1,1⟩,-1⟩, ⟨⟨0,-1,-1⟩,1⟩, ⟨⟨0,-1,1⟩,0⟩, ⟨⟨0,1,-1⟩,0⟩]

  let planarCases (a b c d : Fin 8) (p : Plane) : Prop :=
    (∀ j : Fin 8, j ≠ a → j ≠ b → j ≠ c → j ≠ d → (atVertex p) j = 0) ∧
    let A := (atVertex p) a; let B := (atVertex p) b; let C := (atVertex p) c; let D := (atVertex p) d
    (A = 1 ∧ B = 1 ∧ C = 1 ∧ D = 1) ∨ (A = -1 ∧ B = 1 ∧ C = -1 ∧ D = 1) ∨
    (A = -1 ∧ B = -1 ∧ C = 1 ∧ D = 1 ∧
      (gramOf a b c d = ⟨1,2,1,0,-1,0⟩ ∨ gramOf a b c d = ⟨1,3,1,-1,1,-1⟩)) ∨
    (A = -1 ∧ B = 1 ∧ C = 1 ∧ D = -1 ∧
      (gramOf a b c d = ⟨2,1,2,0,-2,0⟩ ∨ gramOf a b c d = ⟨3,1,3,-1,-1,-1⟩))

  letI planarCasesDecidable (a b c d : Fin 8) (p : Plane) : Decidable (planarCases a b c d p) := by
    unfold planarCases; infer_instance

  have planar_table : ∀ a b c d : Fin 8, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      (det (gramOf a b c d)) = 1 ∨ (det (gramOf a b c d)) = 4 ∨ ∃ p ∈ planes, planarCases a b c d p := by decide

  have short_side {g : Gram ℝ} {s t u : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : 0 ≤ u)
      (htu : t*u = 1/2) (hg : g = ⟨1,2,1,0,-1,0⟩ ∨ g = ⟨1,3,1,-1,1,-1⟩) :
      5.5525 ≤ (energy g) s t u := by
    let m := (rr g) - 2*s*(qr g) + s^2*(qq g)
    have h₁ : Real.sqrt (qq g) = 1 := by rcases hg with rfl | rfl <;> exact Real.sqrt_one
    have h₂ : 2+s^2 ≤ m := by rcases hg with rfl | rfl <;> dsimp [m] <;> nlinarith
    have h₃ : 2*t^2+(1-s*t)^2 ≤ (kk g)-2*t*(rk g)+2*s*t*(qk g)+t^2*m := by
      rcases hg with rfl | rfl <;> dsimp [m] <;>
        nlinarith only [hs,ht,mul_nonneg hs ht,sq_nonneg t,mul_nonneg hs (sq_nonneg t)]
    apply (rectangle_tilt hs ht hu htu).trans
    change _ ≤ (1+s)*Real.sqrt (qq g)+(1+t)*Real.sqrt m+(1+u)*Real.sqrt _
    rw [h₁,mul_one]
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h₂) (show 0 ≤ 1+t by positivity)))
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h₃) (by positivity))

  have long_side {g : Gram ℝ} {s t u : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : 0 ≤ u)
      (hst : 1 ≤ s*t) (hg : g = ⟨2,1,2,0,-2,0⟩ ∨ g = ⟨3,1,3,-1,-1,-1⟩) :
      5.5525 ≤ (energy g) s t u := by
    let m := (rr g) - 2*s*(qr g) + s^2*(qq g)
    have h₁ : 1.4 ≤ Real.sqrt (qq g) := by
      rcases hg with rfl | rfl <;> apply le_of_sq_le_sq _ (Real.sqrt_nonneg _) <;> norm_num
    have h₂ : 1 ≤ Real.sqrt m := by
      apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
      have h : 1 ≤ m := by rcases hg with rfl | rfl <;> dsimp [m] <;> nlinarith [sq_nonneg s]
      rw [Real.sq_sqrt (by linarith)]; linarith
    have h₃ : t ≤ Real.sqrt ((kk g)-2*t*(rk g)+2*s*t*(qk g)+t^2*m) := by
      have h : t^2 ≤ (kk g)-2*t*(rk g)+2*s*t*(qk g)+t^2*m := by
        rcases hg with rfl | rfl <;> dsimp [m] <;>
          nlinarith only [sq_nonneg (1-s*t),sq_nonneg (s*t),mul_nonneg hs (sq_nonneg t),ht]
      apply le_of_sq_le_sq _ (Real.sqrt_nonneg _); rwa [Real.sq_sqrt ((sq_nonneg t).trans h)]
    have ham : (3.2 : ℝ) ≤ 1.4*s+2*t := by
      apply le_of_sq_le_sq _ (by positivity); nlinarith only [sq_nonneg (1.4*s-2*t),hst]
    change _ ≤ (1+s)*Real.sqrt (qq g)+(1+t)*Real.sqrt m+(1+u)*Real.sqrt _
    nlinarith only [ham,mul_nonneg (show 0 ≤ 1+s by positivity) (sub_nonneg.mpr h₁),
      mul_nonneg (show 0 ≤ 1+t by positivity) (sub_nonneg.mpr h₂),
      mul_nonneg (show 0 ≤ 1+u by positivity) (sub_nonneg.mpr h₃),mul_nonneg hu ht]

  let point (v : Triple) : Point :=
    (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![(v.1 : ℝ),(v.2.1 : ℝ),(v.2.2 : ℝ)]

  have cube_label {p : Point} (hp : p ∈ cube) : ∃ i, p = (point (vertices i)) := by
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hp
    cases h₀ : c 0 <;> cases h₁ : c 1 <;> cases h₂ : c 2
    case' false.false.false => refine ⟨0,?_⟩
    case' false.false.true => refine ⟨1,?_⟩
    case' false.true.false => refine ⟨2,?_⟩
    case' false.true.true => refine ⟨3,?_⟩
    case' true.false.false => refine ⟨4,?_⟩
    case' true.false.true => refine ⟨5,?_⟩
    case' true.true.false => refine ⟨6,?_⟩
    case' true.true.true => refine ⟨7,?_⟩
    all_goals
      apply (WithLp.equiv 2 (Fin 3 → ℝ)).injective; funext j; fin_cases j <;>
        simp [corner,point,vertices,h₀,h₁,h₂]

  have dot_point (a b c d : Triple) :
      inner ℝ ((point a)-(point b)) ((point c)-(point d)) = ((dot (minus a b) (minus c d) : ℤ) : ℝ) := by
    rw [PiLp.inner_apply]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero, RCLike.inner_apply']
    change ((a.1:ℝ)-b.1)*(c.1-d.1) + (((a.2.1:ℝ)-b.2.1)*(c.2.1-d.2.1) + ((a.2.2:ℝ)-b.2.2)*(c.2.2-d.2.2)) = _
    simp [dot, minus]; ring

  let castReal (g : Gram ℤ) : Gram ℝ := ⟨((qq (R := ℤ) g : ℤ) : ℝ),((rr (R := ℤ) g : ℤ) : ℝ),((kk (R := ℤ) g : ℤ) : ℝ),((qr (R := ℤ) g : ℤ) : ℝ),((qk (R := ℤ) g : ℤ) : ℝ),((rk (R := ℤ) g : ℤ) : ℝ)⟩

  have norm_point (a b : Triple) : ‖point a-point b‖^2 = ((dot (minus a b) (minus a b) : ℤ) : ℝ) :=
    (real_inner_self_eq_norm_sq _).symm.trans (dot_point a b a b)

  have gram_labels (l : Half) {a b c d : Fin 8} (ha : (ptA l) = (point (vertices a)))
      (hb : (ptB l) = (point (vertices b))) (hc : (ptC l) = (point (vertices c))) (hd : (ptD l) = (point (vertices d))) :
      (gram l) = (castReal (gramOf a b c d)) := by
    simp only [gram, ha,hb,hc,hd, norm_point, dot_point]; rfl

  have det_cast (g : Gram ℤ) : (det (castReal g)) = ((det (R := ℤ) g : ℤ) : ℝ) := by
    simp [castReal,det,qq,rr,kk,qr,qk,rk]

  let value (p : Plane) (x : Point) : ℝ :=
    p.1.1*x 0 + p.1.2.1*x 1 + p.1.2.2*x 2 + p.2

  have valueVertex (p : Plane) (i : Fin 8) : (value p) (point (vertices i)) = (atVertex p) i := by
    simp [value,point,atVertex,dot]

  have valueTip (p : Plane) (l : Half) : (value p) (tip l) = (value p) (ptD l) +
      (extS l)*(extT l)*(extU l)*((value p) (ptB l)-(value p) (ptA l)) + (extT l)*(extU l)*((value p) (ptB l)-(value p) (ptC l)) +
      (extU l)*((value p) (ptD l)-(value p) (ptC l)) := by
    simp only [tip,secondBend,firstBend,value,extend_apply]; ring

  have distinct4 {a b c d : Point} (h : ({a,b,c,d} : Finset Point).card = 4) :
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
    simp only [Finset.card_insert_eq_ite, Finset.card_singleton, Finset.mem_insert,
      Finset.mem_singleton] at h
    clear * - h
    grind

  have labels_disjoint (l r : Half) (cover : (corners l) ∪ (corners r) = cube) :
      (∃ a b c d : Fin 8, ptA l = point (vertices a) ∧ ptB l = point (vertices b) ∧
        ptC l = point (vertices c) ∧ ptD l = point (vertices d) ∧
        a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) ∧ Disjoint (corners l) (corners r) := by
    have hl : (corners l).card ≤ 4 := Finset.card_le_four
    have hr : (corners r).card ≤ 4 := Finset.card_le_four
    have count := Finset.card_union_add_card_inter (corners l) (corners r)
    rw [cover,cube_card] at count
    refine ⟨?_, Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by omega))⟩
    have left_mem {x} (hx : x ∈ (corners l)) : x ∈ cube := cover ▸ Finset.mem_union_left _ hx
    obtain ⟨a,ha⟩ := cube_label (left_mem (show (ptA l) ∈ (corners l) by simp [corners]))
    obtain ⟨b,hb⟩ := cube_label (left_mem (show (ptB l) ∈ (corners l) by simp [corners]))
    obtain ⟨c,hc⟩ := cube_label (left_mem (show (ptC l) ∈ (corners l) by simp [corners]))
    obtain ⟨d,hd⟩ := cube_label (left_mem (show (ptD l) ∈ (corners l) by simp [corners]))
    obtain ⟨hab,hac,had,hbc,hbd,hcd⟩ := distinct4 (a:=(ptA l)) (b:=(ptB l)) (c:=(ptC l)) (d:=(ptD l))
      (show (corners l).card=4 by omega)
    rw [ha,hb] at hab; rw [ha,hc] at hac; rw [ha,hd] at had
    rw [hb,hc] at hbc; rw [hb,hd] at hbd; rw [hc,hd] at hcd
    exact ⟨a,b,c,d,ha,hb,hc,hd,fun h => hab (h ▸ rfl),fun h => hac (h ▸ rfl),
      fun h => had (h ▸ rfl),fun h => hbc (h ▸ rfl),fun h => hbd (h ▸ rfl),fun h => hcd (h ▸ rfl)⟩

  /- For a flat quadruple the other four corners lie on the zero plane of an integer affine
  functional. Its value at the common bend fixes the product of the extension parameters, or
  forces it above one. The estimate is uniform over all orders of the flat quadruple. -/
  have classify_half (l r : Half) (cover : (corners l) ∪ (corners r) = cube)
      (fl : (forward l)) (joined : (tip l) = (tip r)) :
      (det (gram l)) = 1 ∨ (det (gram l)) = 4 ∨ 5.5525 ≤ (energy (gram l)) (extS l) (extT l) (extU l) := by
    obtain ⟨⟨a,b,c,d,ha,hb,hc,hd,hab,hac,had,hbc,hbd,hcd⟩,disjoint⟩ := labels_disjoint l r cover
    have right_mem {x} (hx : x ∈ (corners r)) : x ∈ cube := cover ▸ Finset.mem_union_right _ hx
    have hg := gram_labels l ha hb hc hd
    rcases planar_table a b c d hab hac had hbc hbd hcd with one | four | ⟨p,_,other,pat⟩
    · left; rw [hg,det_cast,one]; norm_num
    · right; left; rw [hg,det_cast,four]; norm_num
    right; right
    have zero {x} (hx : x ∈ (corners r)) : (value p) x = 0 := by
      obtain ⟨i,hi⟩ := cube_label (right_mem hx)
      have notleft := Finset.disjoint_right.mp disjoint hx
      dsimp only [corners] at notleft; rw [ha,hb,hc,hd,hi] at notleft
      have neq : i ≠ a ∧ i ≠ b ∧ i ≠ c ∧ i ≠ d := by
        refine ⟨?_,?_,?_,?_⟩ <;> rintro rfl <;> apply notleft <;> simp
      rw [hi,(valueVertex p),other i neq.1 neq.2.1 neq.2.2.1 neq.2.2.2,Int.cast_zero]
    have joinedValue := congrArg (value p) joined
    rw [(valueTip p),(valueTip p)] at joinedValue
    simp only [zero (show (ptA r) ∈ (corners r) by simp [corners]),
      zero (show (ptB r) ∈ (corners r) by simp [corners]), zero (show (ptC r) ∈ (corners r) by simp [corners]),
      zero (show (ptD r) ∈ (corners r) by simp [corners]), sub_self, mul_zero, add_zero,
      ha,hb,hc,hd,(valueVertex p)] at joinedValue
    obtain ⟨hs,ht,hu⟩ := fl
    rcases pat with ⟨ha',hb',hc',hd'⟩ | ⟨ha',hb',hc',hd'⟩ | ⟨ha',hb',hc',hd',g⟩ | ⟨ha',hb',hc',hd',g⟩
    · norm_num [ha',hb',hc',hd'] at joinedValue
    · norm_num [ha',hb',hc',hd'] at joinedValue
      nlinarith only [joinedValue, mul_nonneg (mul_nonneg hs ht) hu, mul_nonneg ht hu, hu]
    · norm_num [ha',hb',hc',hd'] at joinedValue
      apply short_side hs ht hu (by linarith) (by rcases g with g | g <;> rw [hg,g] <;> norm_num [castReal,qq,rr,kk,qr,qk,rk])
    · norm_num [ha',hb',hc',hd'] at joinedValue
      have hst : 1 ≤ (extS l)*(extT l) := by
        by_contra! h
        nlinarith only [joinedValue, mul_nonneg (sub_nonneg.mpr h.le) hu]
      apply long_side hs ht hu hst (by rcases g with g | g <;> rw [hg,g] <;> norm_num [castReal,qq,rr,kk,qr,qk,rk])

  let parity (i : Fin 8) : Bool :=
    ((vertices i).1 + (vertices i).2.1 + (vertices i).2.2) % 2 == 1

  /- Two minus the Hamming distance from the fixed cube vertex, extended affinely. -/
  let tetraPlane (a : Fin 8) : Plane :=
    let v := vertices a
    ⟨⟨2*v.1-1,2*v.2.1-1,2*v.2.2-1⟩,2-v.1-v.2.1-v.2.2⟩

  let regularGram (R : Type) [Ring R] : Gram R := ⟨2,2,2,-1,0,-1⟩

  have tetra_table : ∀ a b c d : Fin 8, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      (det (gramOf a b c d)) = 4 → gramOf a b c d = regularGram ℤ ∧
      (atVertex (tetraPlane a)) a = 2 ∧ (atVertex (tetraPlane a)) b = 0 ∧
      (atVertex (tetraPlane a)) c = 0 ∧ (atVertex (tetraPlane a)) d = 0 ∧
      ∀ i : Fin 8, i ≠ a → i ≠ b → i ≠ c → i ≠ d → parity i ≠ parity a := by decide

  have same_parity_tetra : ∀ a b c d : Fin 8,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      parity b = parity a → parity c = parity a → parity d = parity a → (det (gramOf a b c d)) = 4 := by
    decide

  have tetra_score : ∀ a i : Fin 8, parity i ≠ parity a →
      (atVertex (tetraPlane a)) i = (if i = 7-a then -1 else 1) := by decide

  have regular_side (l r : Half) (cover : corners l ∪ corners r = cube)
      (fl : (forward l)) (fr : (forward r)) (joined : (tip l) = (tip r)) (reg : (det (gram l)) = 4) :
      (gram l) = regularGram ℝ ∧ (det (gram r)) = 4 ∧
      (1/2 ≤ (extS l)*(extT l)*(extU l) ∨ (extS r)*(extT r)*(extU r)+(extT r)*(extU r) = (extS l)*(extT l)*(extU l)+1/2) := by
    obtain ⟨⟨a,b,c,d,la,lb,lc,ld,ab,ac,ad,bc,bd,cd⟩,disjoint⟩ := labels_disjoint l r cover
    obtain ⟨⟨e,f,g,h₀,ra,rb,rc,rd,ef,eg,eh,fg,fh,gh⟩,_⟩ := labels_disjoint r l (by rwa [Finset.union_comm])
    have hl := gram_labels l la lb lc ld
    have hr := gram_labels r ra rb rc rd
    rw [hl,det_cast] at reg
    obtain ⟨hg,ha,hb,hc,hd,out⟩ := tetra_table _ _ _ _ ab ac ad bc bd cd (by exact_mod_cast reg)
    have parityOpp {i : Fin 8} (hi : (point (vertices i)) ∈ (corners r)) : parity i ≠ parity a := by
      have hm := Finset.disjoint_right.mp disjoint hi
      dsimp only [corners] at hm; rw [la,lb,lc,ld] at hm
      apply out i <;> intro hj <;> rw [hj] at hm <;> apply hm <;> simp
    have oa := parityOpp (show (point (vertices e)) ∈ (corners r) by rw [← ra]; simp [corners])
    have ob := parityOpp (show (point (vertices f)) ∈ (corners r) by rw [← rb]; simp [corners])
    have oc := parityOpp (show (point (vertices g)) ∈ (corners r) by rw [← rc]; simp [corners])
    have od := parityOpp (show (point (vertices h₀)) ∈ (corners r) by rw [← rd]; simp [corners])
    have eqParity {i : Fin 8} (hi : parity i ≠ parity a) : parity i = parity e := by
      cases x : parity a <;> cases y : parity e <;> cases z : parity i <;> simp [x,y,z] at hi oa ⊢
    have detR := same_parity_tetra _ _ _ _ ef eg eh fg fh gh (eqParity ob) (eqParity oc) (eqParity od)
    refine ⟨by rw [hl,hg]; norm_num [regularGram,castReal,qq,rr,kk,qr,qk,rk], by rw [hr,det_cast,detR]; norm_num,?_⟩
    have h := congrArg (value (tetraPlane a)) joined
    rw [valueTip,valueTip,la,lb,lc,ld,ra,rb,rc,rd] at h
    simp only [valueVertex,ha,hb,hc,hd,tetra_score a _ oa,tetra_score a _ ob,
      tetra_score a _ oc,tetra_score a _ od] at h
    obtain ⟨ls,lt,lu⟩ := fl; obtain ⟨rs,rt,ru⟩ := fr
    have H := mul_nonneg (mul_nonneg ls lt) lu
    have H' := mul_nonneg (mul_nonneg rs rt) ru
    have V' := mul_nonneg rt ru
    have distinct := And.intro ef (And.intro eg (And.intro eh (And.intro fg (And.intro fh gh))))
    clear * - h H H' V' distinct ls lt lu rs rt ru
    split_ifs at h <;> push_cast at h <;> first | (exfalso; grind) | (left; linarith) | (right; linarith)

  have regular_base {s t u : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : 0 ≤ u) :
      1.4*(3+s+t+u) ≤ (energy (regularGram ℝ)) s t u := by
    let m : ℝ := 2-2*s*(-1)+s^2*2
    have mge : 2 ≤ m := by dsimp [m]; nlinarith [sq_nonneg s]
    have nge : 2 ≤ 2-2*t*(-1)+2*s*t*0+t^2*m := by nlinarith only [ht, mul_nonneg (sq_nonneg t) (by linarith : 0 ≤ m)]
    have root {x : ℝ} (hx : 2 ≤ x) : 1.4 ≤ Real.sqrt x := by
      apply le_of_sq_le_sq _ (Real.sqrt_nonneg _); rw [Real.sq_sqrt (by linarith)]; linarith
    change _ ≤ (1+s)*Real.sqrt 2+(1+t)*Real.sqrt m+(1+u)*Real.sqrt (2-2*t*(-1)+2*s*t*0+t^2*m)
    nlinarith only [mul_nonneg (show 0 ≤ 1+s by positivity) (sub_nonneg.mpr (root (show (2:ℝ) ≤ 2 by rfl))),
      mul_nonneg (show 0 ≤ 1+t by positivity) (sub_nonneg.mpr (root mge)),
      mul_nonneg (show 0 ≤ 1+u by positivity) (sub_nonneg.mpr (root nge))]

  have regular_bound (l r : Half) (cover : (corners l) ∪ (corners r) = cube)
      (fl : (forward l)) (fr : (forward r)) (joined : (tip l) = (tip r)) (reg : (det (gram l)) = 4) :
      11.105 ≤ (energy (gram l)) (extS l) (extT l) (extU l) + (energy (gram r)) (extS r) (extT r) (extU r) := by
    obtain ⟨hg,regR,h⟩ := regular_side l r cover fl fr joined reg
    obtain ⟨hg',_,h'⟩ := regular_side r l (by rwa [Finset.union_comm]) fr fl joined.symm regR
    rw [hg,hg']
    obtain ⟨ls,lt,lu⟩ := fl; obtain ⟨rs,rt,ru⟩ := fr
    have sum : 2 ≤ (extS l)+(extT l)+(extU l)+((extS r)+(extT r)+(extU r)) := by
      rcases h with h | h
      · linarith [product_sum ls lt lu h]
      rcases h' with h' | h'
      · linarith [product_sum rs rt ru h']
      have bound : 2 ≤ ((extT l)+(extU l))+((extT r)+(extU r)) := by
        apply le_of_sq_le_sq _ (by positivity)
        nlinarith only [sq_nonneg ((extT l)-(extU l)),sq_nonneg ((extT r)-(extU r)),
          mul_nonneg (add_nonneg lt lu) (add_nonneg rt ru),h,h']
      linarith
    linarith [regular_base ls lt lu,regular_base rs rt ru]

  have normCost (p : Half) (fwd : forward p) :
      length p = (1+extS p)*‖ptB p-ptA p‖ + (1+extT p)*‖ptC p-ptB p-(extS p) • (ptB p-ptA p)‖ +
      (1+extU p)*‖ptD p-ptC p-(extT p) • (ptC p-ptB p-(extS p) • (ptB p-ptA p))‖ := by
    obtain ⟨hs,ht,hu⟩ := fwd
    have h₂ : ptC p - firstBend p = ptC p-ptB p-(extS p) • (ptB p-ptA p) := by dsimp only [firstBend]; rw [extend_vec]; abel
    have h₃ : ptD p - secondBend p = ptD p-ptC p-(extT p) • (ptC p-ptB p-(extS p) • (ptB p-ptA p)) := by
      dsimp only [secondBend]; rw [extend_vec,h₂]; abel
    change dist (ptA p) (extend (ptA p) (ptB p) (extS p)) + dist (firstBend p) (extend (firstBend p) (ptC p) (extT p)) +
      dist (secondBend p) (extend (secondBend p) (ptD p) (extU p)) = _
    rw [length_extend _ _ hs,length_extend _ _ ht,length_extend _ _ hu,h₂,h₃]

  have unit_bound (l r : Half) (cover : corners l ∪ corners r = cube) (fl : forward l) (fr : forward r)
      (joined : tip l = tip r) (unit : det (gram l) = 1) : 11.105 ≤ length l + length r := by
    have meet := (tipFormula l).symm.trans (joined.trans (tipFormula r))
    rw [normCost l fl, normCost r fr]
    by_cases hd : ∃ x ∈ corners l, ∃ y ∈ corners l, dist x y ^ 2 = 3
    · exact h₁ _ _ _ _ _ _ _ _ cover unit hd _ _ _ _ _ _ fl.1 fl.2.1 fl.2.2 fr.1 fr.2.1 fr.2.2 meet
    · exact h₂ _ _ _ _ _ _ _ _ cover unit hd _ _ _ _ _ _ fl.1 fl.2.1 fl.2.2 fr.1 fr.2.1 fr.2.2 meet
  change ∀ l r : Half, corners l ∪ corners r = cube → forward l → forward r → tip l = tip r → 11.105 ≤ length l + length r
  intro l r cover fl fr joined
  have rev : corners r ∪ corners l = cube := by rwa [Finset.union_comm]
  rcases classify_half l r cover fl joined with u | reg | half
  · exact unit_bound l r cover fl fr joined u
  · rw [lengthEqEnergy l fl,lengthEqEnergy r fr]; exact regular_bound l r cover fl fr joined reg
  rcases classify_half r l rev fr joined.symm with u | reg | half'
  · rw [add_comm]; exact unit_bound r l rev fr fl joined.symm u
  · rw [add_comm,lengthEqEnergy l fl,lengthEqEnergy r fr]; exact regular_bound r l rev fr fl joined.symm reg
  rw [lengthEqEnergy l fl,lengthEqEnergy r fr]; linarith


set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem main : H1 → H2 → type_of% @OMA.S_mo_472583.main := by
  let Point := EuclideanSpace ℝ (Fin 3)

  let corner (c : Fin 3 → Bool) : Point :=
    (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun j => if c j then 1 else 0)

  let cube : Finset Point := Finset.univ.image corner

  have cube_card : cube.card = 8 := by
    have inj : Function.Injective corner := by
      intro a b h
      have h' := congrArg (WithLp.equiv 2 (Fin 3 → ℝ)) h
      funext i
      have hi := congrFun h' i
      change (if a i then (1 : ℝ) else 0) = (if b i then 1 else 0) at hi
      cases ha : a i <;> cases hb : b i <;> simp [ha,hb] at hi ⊢
    dsimp only [cube]; rw [Finset.card_image_of_injective _ inj, Finset.card_univ]
    norm_num

  let hits (x y : Point) : Finset Point := cube.filter (· ∈ segment ℝ x y)

  have mem_hits {p x y : Point} : p ∈ hits x y ↔ p ∈ cube ∧ p ∈ segment ℝ x y :=
    Finset.mem_filter

  let extend (x y : Point) (s : ℝ) : Point := lineMap x y (1 + s)

  have extend_zero (x y : Point) : extend x y 0 = y := by simp [extend]

  /- Three links starting at `a` and passing successively through `b`, `c`, and `d`. -/
  let Half := Point × Point × Point × Point × ℝ × ℝ × ℝ
  let ptA (p : Half) := p.1
  let ptB (p : Half) := p.2.1
  let ptC (p : Half) := p.2.2.1
  let ptD (p : Half) := p.2.2.2.1
  let extS (p : Half) := p.2.2.2.2.1
  let extT (p : Half) := p.2.2.2.2.2.1
  let extU (p : Half) := p.2.2.2.2.2.2

  let firstBend (p : Half) := extend (ptA p) (ptB p) (extS p)
  let secondBend (p : Half) := extend (firstBend p) (ptC p) (extT p)
  let tip (p : Half) := extend (secondBend p) (ptD p) (extU p)
  let length (p : Half) :=
    dist (ptA p) (firstBend p) + dist (firstBend p) (secondBend p) + dist (secondBend p) (tip p)

  let forward (p : Half) : Prop := 0 ≤ (extS p) ∧ 0 ≤ (extT p) ∧ 0 ≤ (extU p)
  let corners (p : Half) : Finset Point := {(ptA p), (ptB p), (ptC p), (ptD p)}

  have split_last {F T : Finset Point} {n : ℕ} (total : (F ∪ T).card = n+1)
      (front : F.card ≤ n) (last : T.card ≤ 2) :
      (F.card = n ∧ ∃ d, T \ F = {d}) ∨
      (F.card + 1 = n ∧ ∃ c d, c ≠ d ∧ T \ F = {c,d}) := by
    have hs := Finset.card_sdiff_add_card T F
    rw [Finset.union_comm T F] at hs
    have hb := (Finset.card_le_card (Finset.sdiff_subset : T \ F ⊆ T)).trans last
    by_cases he : F.card = n
    · exact Or.inl ⟨he, Finset.card_eq_one.mp (by omega)⟩
    · exact Or.inr ⟨by omega, Finset.card_eq_two.mp (by omega)⟩

  have ray {a b y : Point} (hab : a ≠ b) (hb : Wbtw ℝ a b y) :
      ∃ s : ℝ, 0 ≤ s ∧ extend a b s = y := by
    obtain ⟨k,hk,he⟩ := hb.right_mem_image_Ici_of_left_ne hab
    exact ⟨k-1, sub_nonneg.mpr hk, by simpa [extend] using he⟩

  have ordered {x y a b : Point} (ha : a ∈ segment ℝ x y) (hb : b ∈ segment ℝ x y) :
      Wbtw ℝ a b y ∨ Wbtw ℝ b a y := by
    obtain ⟨m,hm,rfl⟩ := mem_segment_iff_wbtw.mp ha
    obtain ⟨n,hn,rfl⟩ := mem_segment_iff_wbtw.mp hb
    rcases le_total m n with h | h
    · exact Or.inl (by simpa using (Wbtw.of_le_of_le h hn.2).map (lineMap x y))
    · exact Or.inr (by simpa using (Wbtw.of_le_of_le h hm.2).map (lineMap x y))

  have ordered_pair {S : Finset Point} {x y : Point} (hc : S.card = 2)
      (hh : ∀ z ∈ S, z ∈ segment ℝ x y) :
      ∃ a b, S = {a,b} ∧ a ≠ b ∧ a ∈ segment ℝ x y ∧ Wbtw ℝ a b y := by
    obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp hc
    have ha := hh a (by simp)
    have hb := hh b (by simp)
    rcases ordered ha hb with h | h
    · exact ⟨a,b,rfl,hab,ha,h⟩
    · exact ⟨b,a,Finset.pair_comm _ _,hab.symm,hb,h⟩

  have caps : (∀ x y : Point, (hits x y).card ≤ 2) ∧ (∀ x y z : Point, (hits x y ∪ hits y z).card ≤ 3) ∧
      (∀ x y z o : Point, ((hits x y ∪ hits y z) ∪ hits z o).card ≤ 4) := cube_capacities
  obtain ⟨one_capacity,two_capacity,three_link_capacity⟩ := caps
  have from_one {x y a : Point} (ha : a ∈ segment ℝ x y) : dist a y ≤ dist x y := by
    linarith [dist_add_dist_of_mem_segment ha, dist_nonneg (x := x) (y := a)]

  have from_two {x y z a b : Point} (ha : a ∈ hits x y ∪ hits y z)
      (hb : b ∈ hits x y ∪ hits y z) :
      dist a b + min (dist a z) (dist b z) ≤ dist x y + dist y z := by
    have same {p q i j : Point} (hp : p ∈ segment ℝ i j) (hq : q ∈ segment ℝ i j) :
        dist p q + min (dist p z) (dist q z) ≤ dist i j + dist j z := by
      rcases ordered hp hq with h | h
      · have := dist_triangle q j z
        linarith [h.dist_add_dist, from_one hp, min_le_right (dist p z) (dist q z)]
      · rw [dist_comm p q]
        have := dist_triangle p j z
        linarith [h.dist_add_dist, from_one hq, min_le_left (dist p z) (dist q z)]
    have across {p q : Point} (hp : p ∈ hits x y) (hq : q ∈ hits y z) :
        dist p q + dist q z ≤ dist x y + dist y z := by
      linarith [dist_triangle p y q, from_one (mem_hits.mp hp).2,
        dist_add_dist_of_mem_segment (mem_hits.mp hq).2]
    rcases Finset.mem_union.mp ha with h | h <;> rcases Finset.mem_union.mp hb with k | k
    · exact same (mem_hits.mp h).2 (mem_hits.mp k).2
    · linarith [across h k, min_le_right (dist a z) (dist b z)]
    · rw [dist_comm a b]
      linarith [across k h, min_le_left (dist a z) (dist b z)]
    · have := same (mem_hits.mp h).2 (mem_hits.mp k).2
      rw [dist_self, add_zero] at this
      linarith [dist_nonneg (x := x) (y := y)]

  have union_new (S T : Finset Point) : S ∪ T = S ∪ (T \ S) :=
    Finset.union_sdiff_self_eq_union.symm

  have two_links {x y z : Point} (total : (hits x y ∪ hits y z).card = 3) :
      ∃ a b c : Point, ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ hits x y ∪ hits y z = {a,b,c} ∧
        extend (extend a b s) c t = z ∧
        dist a (extend a b s) + dist (extend a b s) z ≤ dist x y + dist y z := by
    rcases split_last (n := 2) total (one_capacity x y) (one_capacity y z) with
      ⟨hF,c,hc⟩ | ⟨hF,b₀,c₀,hbc,hpair⟩
    · have hc' := Finset.mem_sdiff.mp (show c ∈ hits y z \ hits x y by simp [hc])
      have hyc : y ≠ c := by
        rintro rfl
        exact hc'.2 (mem_hits.mpr ⟨(mem_hits.mp hc'.1).1, right_mem_segment ..⟩)
      obtain ⟨a,b,hpair,hab,ha,hb⟩ := ordered_pair hF (fun _ h => (mem_hits.mp h).2)
      obtain ⟨s,hs,hes⟩ := ray hab hb
      obtain ⟨t,ht,het⟩ := ray hyc (mem_segment_iff_wbtw.mp (mem_hits.mp hc'.1).2)
      refine ⟨a,b,c,s,t,hs,ht,?_,by rwa [hes],?_⟩
      · rw [union_new, hc, hpair]; ext p; simp
      · rw [hes]; linarith [from_one ha]
    · obtain ⟨a,ha⟩ := Finset.card_eq_one.mp (show (hits x y).card = 1 by omega)
      have hA : a ∈ segment ℝ x y := (mem_hits.mp (show a ∈ hits x y by simp [ha])).2
      have hcard : (hits y z \ hits x y).card = 2 := by simp [hpair,hbc]
      obtain ⟨b,c,hs,hne,hb,hc⟩ := ordered_pair hcard
        (fun _ h => (mem_hits.mp (Finset.mem_sdiff.mp h).1).2)
      obtain ⟨t,ht,het⟩ := ray hne hc
      refine ⟨a,b,c,0,t,le_rfl,ht,?_,by simpa [extend_zero] using het,?_⟩
      · rw [union_new, hs, ha]; ext p; simp [or_left_comm]
      · simp only [extend_zero]
        linarith [dist_triangle a y b, from_one hA, dist_add_dist_of_mem_segment hb]

  have three_links {x y z o : Point}
      (total : ((hits x y ∪ hits y z) ∪ hits z o).card = 4) :
      ∃ p : Half, (hits x y ∪ hits y z) ∪ hits z o = (corners p) ∧ (forward p) ∧ (tip p) = o ∧
        (length p) ≤ dist x y + dist y z + dist z o := by
    rcases split_last (n := 3) total (two_capacity x y z) (one_capacity z o) with
      ⟨hF,d,hd⟩ | ⟨hF,c₀,d₀,hcd,hpair⟩
    · have hd' := Finset.mem_sdiff.mp (show d ∈ hits z o \ (hits x y ∪ hits y z) by simp [hd])
      have hzd : z ≠ d := by
        rintro rfl
        exact hd'.2 (Finset.mem_union_right _ (mem_hits.mpr ⟨(mem_hits.mp hd'.1).1, right_mem_segment ..⟩))
      obtain ⟨a,b,c,s,t,hs,ht,hcorn,he,hlen⟩ := two_links hF
      obtain ⟨u,hu,heu⟩ := ray hzd (mem_segment_iff_wbtw.mp (mem_hits.mp hd'.1).2)
      refine ⟨⟨a,b,c,d,s,t,u⟩,?_,⟨hs,ht,hu⟩,?_,?_⟩
      · change _ = {a,b,c,d}; rw [union_new, hd, hcorn]; ext p; simp
      · change extend (extend (extend a b s) c t) d u = o; rwa [he]
      · change dist a (extend a b s) + dist (extend a b s) (extend (extend a b s) c t) +
          dist (extend (extend a b s) c t) (extend (extend (extend a b s) c t) d u) ≤ _
        rw [he, heu]
        linarith only [hlen]
    · obtain ⟨a₀,b₀,_,hab⟩ := Finset.card_eq_two.mp (show (hits x y ∪ hits y z).card = 2 by omega)
      have orderedFront : ∃ a b, hits x y ∪ hits y z = {a,b} ∧
          dist a b + dist b z ≤ dist x y + dist y z := by
        have bound := from_two (show a₀ ∈ hits x y ∪ hits y z by simp [hab])
          (show b₀ ∈ hits x y ∪ hits y z by simp [hab])
        rcases le_total (dist b₀ z) (dist a₀ z) with h | h
        · exact ⟨a₀,b₀,hab,by simpa [min_eq_right h] using bound⟩
        · exact ⟨b₀,a₀,hab.trans (Finset.pair_comm _ _),by rwa [min_eq_left h, dist_comm a₀ b₀] at bound⟩
      obtain ⟨a,b,hfront,hlen⟩ := orderedFront
      have hcard : (hits z o \ (hits x y ∪ hits y z)).card = 2 := by simp [hpair,hcd]
      obtain ⟨c,d,hnew,hne,hc,hd⟩ := ordered_pair hcard
        (fun _ h => (mem_hits.mp (Finset.mem_sdiff.mp h).1).2)
      obtain ⟨u,hu,heu⟩ := ray hne hd
      refine ⟨⟨a,b,c,d,0,0,u⟩,?_,⟨le_rfl,le_rfl,hu⟩,?_,?_⟩
      · change _ = {a,b,c,d}; rw [union_new, hnew, hfront]; ext p; simp [or_left_comm]
      · simpa [tip, secondBend, firstBend, ptA, ptB, ptC, ptD, extS, extT, extU, extend_zero] using heu
      · simp only [length, tip, secondBend, firstBend, ptA, ptB, ptC, ptD, extS, extT, extU, extend_zero, heu]
        linarith only [hlen, dist_triangle b z c, dist_add_dist_of_mem_segment hc]

  intro h₁ h₂ v covered
  let L := (hits (v 0) (v 1) ∪ hits (v 1) (v 2)) ∪ hits (v 2) (v 3)
  let R := (hits (v 6) (v 5) ∪ hits (v 5) (v 4)) ∪ hits (v 4) (v 3)
  have full : L ∪ R = cube := by
    ext p
    constructor
    · clear * - L R mem_hits; simp only [L,R,Finset.mem_union,mem_hits]; tauto
    · intro hp
      obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨i,hi⟩ := covered c
      change corner c ∈ segment ℝ (v i.castSucc) (v i.succ) at hi
      simp only [L,R,Finset.mem_union,mem_hits]
      have hc : corner c ∈ cube := Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩
      fin_cases i
      all_goals first
        | exact Or.inl (Or.inl (Or.inl ⟨hc,hi⟩))
        | exact Or.inl (Or.inl (Or.inr ⟨hc,hi⟩))
        | exact Or.inl (Or.inr ⟨hc,hi⟩)
        | exact Or.inr (Or.inr ⟨hc,by rwa [segment_symm]⟩)
        | exact Or.inr (Or.inl (Or.inr ⟨hc,by rwa [segment_symm]⟩))
        | exact Or.inr (Or.inl (Or.inl ⟨hc,by rwa [segment_symm]⟩))
  have hL : L.card ≤ 4 := three_link_capacity _ _ _ _
  have hR : R.card ≤ 4 := three_link_capacity _ _ _ _
  have count := Finset.card_union_le L R
  rw [full, cube_card] at count
  obtain ⟨l,hcl,hl,hel,hll⟩ := three_links (show L.card = 4 by omega)
  obtain ⟨r,hcr,hr,her,hlr⟩ := three_links (show R.card = 4 by omega)
  have bound := normalized_bound h₁ h₂ l r (by change corners l ∪ corners r = cube; rwa [← hcl, ← hcr]) hl hr (hel.trans her.symm)
  change (11.105 : ℝ) ≤ length l + length r at bound
  simp only [Fin.sum_univ_succ, Fin.castSucc_zero, Fin.succ_zero_eq_one]
  change (11.105 : ℝ) ≤ dist (v 1) (v 0) + (dist (v 2) (v 1) + (dist (v 3) (v 2) +
    (dist (v 4) (v 3) + (dist (v 5) (v 4) + (dist (v 6) (v 5) + 0)))))
  rw [dist_comm (v 1) (v 0), dist_comm (v 2) (v 1), dist_comm (v 3) (v 2)]
  linarith only [bound, hll, hlr]


end OMA.R_mo_472583_R1
