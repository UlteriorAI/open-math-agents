import OMAStatements.S_mo_108265
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
The finite Bernoulli sum gives an exact cylinder probability. A union bound
controls finite covers of the event, and a second-moment bound controls
disjoint placements. The hypotheses state the graph certificates for applying
these bounds to the free square and cubic boxes.
-/

open scoped BigOperators

namespace OMA.R_mo_108265_R1

variable {E : Type*} [DecidableEq E]

private def weight (B : Finset E) (p : ℝ) (S : Finset E) : ℝ :=
  p ^ S.card * (1 - p) ^ (B.card - S.card)

private noncomputable def probability (B : Finset E) (p : ℝ) (A : Finset E → Prop) : ℝ := by
  classical
  exact ∑ S ∈ B.powerset, if A S then weight B p S else 0

private def agrees (O C S : Finset E) : Prop := O ⊆ S ∧ Disjoint C S

private theorem probability_agrees (B O C : Finset E) (p : ℝ)
    (hO : O ⊆ B) (hC : C ⊆ B) (hOC : Disjoint O C) :
    probability B p (agrees O C) = p ^ O.card * (1 - p) ^ C.card := by
  classical
  let f (e : E) : ℝ := if e ∈ C then 0 else p
  let g (e : E) : ℝ := if e ∈ O then 0 else 1 - p
  calc
    _ = ∑ S ∈ B.powerset, (∏ e ∈ S, f e) * ∏ e ∈ B \ S, g e := by
      unfold probability
      apply Finset.sum_congr rfl
      intro S hS
      have hSB := Finset.mem_powerset.mp hS
      by_cases h : agrees O C S
      · rw [if_pos h]
        have hf : ∏ e ∈ S, f e = ∏ _e ∈ S, p := by
          apply Finset.prod_congr rfl
          intro e he
          have : e ∉ C := fun hc => Finset.disjoint_left.mp h.2 hc he
          simp [f, this]
        have hg : ∏ e ∈ B \ S, g e = ∏ _e ∈ B \ S, (1 - p) := by
          apply Finset.prod_congr rfl
          intro e he
          have : e ∉ O := fun ho => (Finset.mem_sdiff.mp he).2 (h.1 ho)
          simp [g, this]
        simp [hf, hg, weight, Finset.card_sdiff_of_subset hSB]
      · rw [if_neg h]
        by_cases hOS : O ⊆ S
        · have hn : ¬ Disjoint C S := fun hd => h ⟨hOS, hd⟩
          rw [Finset.disjoint_left] at hn
          push Not at hn
          obtain ⟨e, heC, heS⟩ := hn
          rw [Finset.prod_eq_zero heS (by simp [f, heC]), zero_mul]
        · rw [Finset.subset_iff] at hOS
          push Not at hOS
          obtain ⟨e, heO, heS⟩ := hOS
          rw [Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨hO heO, heS⟩)
            (by simp [g, heO]), mul_zero]
    _ = ∏ e ∈ B, (f e + g e) := (Finset.prod_add f g B).symm
    _ = ∏ e ∈ O ∪ C, (f e + g e) := by
      symm
      apply Finset.prod_subset (Finset.union_subset hO hC)
      intro e _ he
      simp only [Finset.mem_union, not_or] at he
      simp [f, g, he.1, he.2]
    _ = _ := by
      rw [Finset.prod_union hOC]
      have hf : ∏ e ∈ O, (f e + g e) = ∏ _e ∈ O, p := by
        apply Finset.prod_congr rfl
        intro e he
        have : e ∉ C := fun hc => Finset.disjoint_left.mp hOC he hc
        simp [f, g, he, this]
      have hg : ∏ e ∈ C, (f e + g e) = ∏ _e ∈ C, (1 - p) := by
        apply Finset.prod_congr rfl
        intro e he
        have : e ∉ O := fun ho => Finset.disjoint_left.mp hOC ho he
        simp [f, g, he, this]
      simp [hf, hg]

private theorem probability_le_one (B : Finset E) (p : ℝ) (hp : 0 ≤ p)
    (hp' : p ≤ 1) (A : Finset E → Prop) : probability B p A ≤ 1 := by
  classical
  have hnorm := probability_agrees B ∅ ∅ p (by simp) (by simp) (by simp)
  simp [probability, agrees] at hnorm
  unfold probability
  rw [← hnorm]
  apply Finset.sum_le_sum
  intro S _
  split_ifs
  · exact le_rfl
  · dsimp [weight]; positivity


omit [DecidableEq E] in
private theorem probability_nonneg (B : Finset E) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (A : Finset E → Prop) : 0 ≤ probability B p A := by
  classical
  apply Finset.sum_nonneg
  intro S _
  split_ifs
  · unfold weight
    positivity
  · rfl

omit [DecidableEq E] in
private theorem probability_mono (B : Finset E) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    {A D : Finset E → Prop} (h : ∀ S ⊆ B, A S → D S) :
    probability B p A ≤ probability B p D := by
  classical
  apply Finset.sum_le_sum
  intro S hS
  by_cases hA : A S
  · simp [hA, h S (Finset.mem_powerset.mp hS) hA]
  · simp only [hA, if_false]
    split_ifs
    · unfold weight
      positivity
    · rfl

omit [DecidableEq E] in
private theorem probability_union_le {ι : Type*} (B : Finset E) (p : ℝ)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (I : Finset ι) (D : ι → Finset E → Prop) :
    probability B p (fun S => ∃ i ∈ I, D i S) ≤ ∑ i ∈ I, probability B p (D i) := by
  classical
  unfold probability
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro S _
  have hw : 0 ≤ weight B p S := by unfold weight; positivity
  split_ifs with h
  · obtain ⟨i, hi, hD⟩ := h
    exact (by simp [hD] : weight B p S ≤ if D i S then weight B p S else 0).trans
      (Finset.single_le_sum (f := fun j => if D j S then weight B p S else 0)
        (fun j _ => by split_ifs <;> first | exact hw | exact le_rfl) hi)
  · exact Finset.sum_nonneg fun j _ => by split_ifs <;> first | exact hw | exact le_rfl

private theorem probability_agrees_pair (B : Finset E) (p : ℝ) {O₁ C₁ O₂ C₂ : Finset E}
    (h₁ : O₁ ∪ C₁ ⊆ B) (h₂ : O₂ ∪ C₂ ⊆ B)
    (h₁' : Disjoint O₁ C₁) (h₂' : Disjoint O₂ C₂)
    (h₁₂ : Disjoint (O₁ ∪ C₁) (O₂ ∪ C₂)) :
    probability B p (fun S => agrees O₁ C₁ S ∧ agrees O₂ C₂ S) =
      (p ^ O₁.card * (1 - p) ^ C₁.card) * (p ^ O₂.card * (1 - p) ^ C₂.card) := by
  classical
  have hOO : Disjoint O₁ O₂ := h₁₂.mono Finset.subset_union_left Finset.subset_union_left
  have hOC : Disjoint O₁ C₂ := h₁₂.mono Finset.subset_union_left Finset.subset_union_right
  have hCO : Disjoint O₂ C₁ := h₁₂.symm.mono Finset.subset_union_left Finset.subset_union_right
  have hCC : Disjoint C₁ C₂ := h₁₂.mono Finset.subset_union_right Finset.subset_union_right
  have hprob : (fun S => agrees O₁ C₁ S ∧ agrees O₂ C₂ S) = agrees (O₁ ∪ O₂) (C₁ ∪ C₂) := by
    funext S
    simp only [agrees, Finset.union_subset_iff, Finset.disjoint_union_left]
    apply propext
    tauto
  rw [hprob, probability_agrees B _ _ p, Finset.card_union_of_disjoint hOO,
    Finset.card_union_of_disjoint hCC, pow_add, pow_add]
  · ring
  · exact Finset.union_subset (Finset.subset_union_left.trans h₁) (Finset.subset_union_left.trans h₂)
  · exact Finset.union_subset (Finset.subset_union_right.trans h₁) (Finset.subset_union_right.trans h₂)
  · simp [Finset.disjoint_union_left, Finset.disjoint_union_right, h₁', h₂', hOC, hCO]

private theorem probability_packing {ι : Type*} (B : Finset E) (p : ℝ) (hp : 0 ≤ p)
    (hp' : p ≤ 1) (I : Finset ι) (O C : ι → Finset E) (a b : ℕ)
    (hB : ∀ i ∈ I, O i ∪ C i ⊆ B)
    (hOC : ∀ i ∈ I, Disjoint (O i) (C i))
    (hcard : ∀ i ∈ I, (O i).card = a ∧ (C i).card = b)
    (hpair : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (O i ∪ C i) (O j ∪ C j)) :
    let μ := (I.card : ℝ) * (p ^ a * (1 - p) ^ b)
    μ ^ 2 ≤ probability B p (fun S => ∃ i ∈ I, agrees (O i) (C i) S) * (μ + μ ^ 2) := by
  classical
  let r : ℝ := p ^ a * (1 - p) ^ b
  let w := weight B p
  let x (i : ι) (S : Finset E) : ℝ := if agrees (O i) (C i) S then 1 else 0
  let X (S : Finset E) : ℝ := ∑ i ∈ I, x i S
  let U (S : Finset E) : Prop := ∃ i ∈ I, agrees (O i) (C i) S
  have hw (S : Finset E) : 0 ≤ w S := by dsimp [w, weight]; positivity
  have hx (i : ι) (hi : i ∈ I) : ∑ S ∈ B.powerset, w S * x i S = r := by
    have h := probability_agrees B (O i) (C i) p
      (Finset.subset_union_left.trans (hB i hi)) (Finset.subset_union_right.trans (hB i hi)) (hOC i hi)
    simpa [probability, x, w, mul_ite, (hcard i hi).1, (hcard i hi).2, r] using h
  have hxy (i : ι) (hi : i ∈ I) (j : ι) (hj : j ∈ I) (hne : i ≠ j) :
      ∑ S ∈ B.powerset, w S * (x i S * x j S) = r ^ 2 := by
    have h := probability_agrees_pair B p (hB i hi) (hB j hj)
      (hOC i hi) (hOC j hj) (hpair i hi j hj hne)
    rw [(hcard i hi).1, (hcard i hi).2, (hcard j hj).1, (hcard j hj).2, ← sq] at h
    rw [← show probability B p (fun S => agrees (O i) (C i) S ∧ agrees (O j) (C j) S) =
      r ^ 2 from h]
    apply Finset.sum_congr rfl
    intro S _
    by_cases hiS : agrees (O i) (C i) S <;>
      by_cases hjS : agrees (O j) (C j) S <;> simp [w, x, hiS, hjS]
  have hXX : (∑ S ∈ B.powerset, w S * (X S) ^ 2) ≤ I.card * r + (I.card * r) ^ 2 := by
    have hr : 0 ≤ r := by dsimp [r]; positivity
    calc
      _ = ∑ i ∈ I, ∑ j ∈ I, ∑ S ∈ B.powerset, w S * (x i S * x j S) := by
        simp_rw [X, pow_two, Finset.sum_mul_sum, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
      _ ≤ ∑ i ∈ I, (r + ∑ j ∈ I, r ^ 2) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [← Finset.sum_erase_add _ _ hi, add_comm]
        gcongr
        · have hdiag (S : Finset E) : x i S * x i S = x i S := by
            unfold x
            split_ifs <;> norm_num
          simp_rw [hdiag]
          exact (hx i hi).le
        · calc
            _ = ∑ _j ∈ I.erase i, r ^ 2 := by
              apply Finset.sum_congr rfl
              intro j hj
              have hj' := Finset.mem_erase.mp hj
              exact hxy i hi j hj'.2 hj'.1.symm
            _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => sq_nonneg _)
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
  have hX : ∑ S ∈ B.powerset, w S * X S = I.card * r := by
    simp only [X, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∑ i ∈ I, ∑ S ∈ B.powerset, w S * x i S = ∑ _i ∈ I, r :=
      Finset.sum_congr rfl hx
    rw [this, Finset.sum_const, nsmul_eq_mul]
  have hCS := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul B.powerset
    (r := fun S => w S * X S) (f := fun S => if U S then w S else 0)
    (g := fun S => w S * (X S) ^ 2)
    (fun S _ => by split_ifs <;> first | exact hw S | exact le_rfl)
    (fun S _ => mul_nonneg (hw S) (sq_nonneg _))
    (fun S _ => by
      by_cases hU : U S
      · rw [if_pos hU]; exact le_of_eq (by ring)
      · have hzero : X S = 0 := Finset.sum_eq_zero fun i hi => by
          have hh : ¬ agrees (O i) (C i) S := fun ha => hU ⟨i, hi, ha⟩
          simp [x, hh]
        simp [if_neg hU, hzero])
  rw [hX] at hCS
  have hUprob : (∑ S ∈ B.powerset, if U S then w S else 0) = probability B p U := by
    unfold probability
    apply Finset.sum_congr rfl
    intro S _
    by_cases h : U S <;> simp [h, w]
  rw [hUprob] at hCS
  change (I.card * r) ^ 2 ≤ probability B p U * _
  exact hCS.trans (mul_le_mul_of_nonneg_left hXX (probability_nonneg B p hp hp' U))


open Filter
open scoped Topology

/-- A cover certifies an event by prescribing either open bonds or closed bonds.
The families are stratified so the exponent can differ by stratum. -/
private def Cover {ι : Type*} (I : Finset ι) (B : Finset E)
    (A : Finset E → Prop) (closed : Bool) (e : ι → ℕ) (n : ι → ℝ) : Prop :=
  ∃ F : ι → Finset (Finset E),
    (∀ i ∈ I, ((F i).card : ℝ) ≤ n i) ∧
    (∀ i ∈ I, ∀ W ∈ F i, W ⊆ B ∧ e i ≤ W.card) ∧
    ∀ S ⊆ B, A S → ∃ i ∈ I, ∃ W ∈ F i,
      if closed then Disjoint W S else W ⊆ S

private theorem Cover.upper {ι : Type*} {I : Finset ι} {B : Finset E} {A : Finset E → Prop}
    {closed : Bool} {e : ι → ℕ} {n : ι → ℝ} (h : Cover I B A closed e n)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    probability B p A ≤ ∑ i ∈ I, n i * (if closed then 1 - p else p) ^ e i := by
  classical
  obtain ⟨F, hcard, hpow, hcover⟩ := h
  let P (W : Finset E) (S : Finset E) := if closed then Disjoint W S else W ⊆ S
  refine (probability_mono B p hp hp' hcover).trans
    ((probability_union_le B p hp hp' I (fun i S => ∃ W ∈ F i, P W S)).trans ?_)
  apply Finset.sum_le_sum
  intro i hi
  refine (probability_union_le B p hp hp' (F i) P).trans ?_
  calc
    _ ≤ ∑ W ∈ F i, (if closed then 1 - p else p) ^ e i := by
      apply Finset.sum_le_sum
      intro W hW
      obtain ⟨hWsub, hWe⟩ := hpow i hi W hW
      cases closed
      · have h : P W = agrees W ∅ := by
          funext S
          apply propext
          simp [P, agrees]
        rw [h, probability_agrees B W ∅ p hWsub (by simp) (by simp)]
        simpa using pow_le_pow_of_le_one hp hp' hWe
      · have h : P W = agrees ∅ W := by
          funext S
          apply propext
          simp [P, agrees]
        rw [h, probability_agrees B ∅ W p (by simp) hWsub (by simp)]
        simpa using pow_le_pow_of_le_one (sub_nonneg.mpr hp') (by linarith : 1-p ≤ 1) hWe
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hcard i hi) (pow_nonneg (by split <;> linarith) _)

/-- A packing certifies an event by disjoint placements of finite bond patterns. -/
private def Packing (B : Finset E) (A : Finset E → Prop) (a b : ℕ) (n : ℝ) : Prop :=
  ∃ I : Finset (Finset E × Finset E), n ≤ I.card ∧
    (∀ i ∈ I, i.1 ∪ i.2 ⊆ B ∧ Disjoint i.1 i.2 ∧ i.1.card = a ∧ i.2.card = b) ∧
    (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (i.1 ∪ i.2) (j.1 ∪ j.2)) ∧
    ∀ S ⊆ B, (∃ i ∈ I, agrees i.1 i.2 S) → A S

private theorem Packing.lower {B : Finset E} {A : Finset E → Prop} {a b : ℕ} {n : ℝ}
    (h : Packing B A a b n) (hn : 0 ≤ n) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    1 - probability B p A ≤ (1 + n * (p ^ a * (1-p) ^ b))⁻¹ := by
  classical
  obtain ⟨I, hcard, hdata, hpair, hcover⟩ := h
  let r : ℝ := p ^ a * (1-p) ^ b
  have hr : 0 ≤ r := by dsimp [r]; positivity
  let μ : ℝ := I.card * r
  have hμ : n * r ≤ μ := mul_le_mul_of_nonneg_right hcard hr
  let P := probability B p A
  have hP : P ≤ 1 := probability_le_one B p hp hp' A
  have hU : probability B p (fun S => ∃ i ∈ I, agrees i.1 i.2 S) ≤ P :=
    probability_mono B p hp hp' hcover
  have hMoment := probability_packing B p hp hp' I Prod.fst Prod.snd a b
    (fun i hi => (hdata i hi).1) (fun i hi => (hdata i hi).2.1)
    (fun i hi => (hdata i hi).2.2) hpair
  change μ ^ 2 ≤ probability B p (fun S => ∃ i ∈ I, agrees i.1 i.2 S) * (μ + μ ^ 2) at hMoment
  have hStep : μ ≤ P * (1 + μ) := by
    have hμ₀ : 0 ≤ μ := (mul_nonneg hn hr).trans hμ
    obtain hEq | hPos := hμ₀.eq_or_lt
    · rw [← hEq, add_zero, mul_one]
      exact probability_nonneg B p hp hp' A
    · apply le_of_mul_le_mul_right _ hPos
      calc
        μ * μ = μ ^ 2 := by ring
        _ ≤ P * (μ + μ ^ 2) := hMoment.trans
          (mul_le_mul_of_nonneg_right hU (by positivity))
        _ = P * (1 + μ) * μ := by ring
  change 1 - P ≤ (1 + n * r)⁻¹
  rw [← one_div, le_div_iff₀ (by positivity : 0 < 1 + n * r)]
  calc
    _ ≤ (1 - P) * (1 + μ) := mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hP)
    _ ≤ 1 := by nlinarith

open OMA.S_mo_108265

private abbrev Bond (d L : ℕ) := Sym2 (Vertex d L)

private noncomputable def bonds (d L : ℕ) : Finset (Bond d L) := by
  classical
  exact (lattice d L).edgeFinset

private def event {d L : ℕ} (k : Kind) (size : ℕ → Prop) (S : Finset (Bond d L)) : Prop :=
  occurs k size (SimpleGraph.fromEdgeSet (S : Set (Bond d L)))

private theorem occurrence_eq (d : ℕ) (p : ℕ → ℝ) (k : Kind) (size : ℕ → ℕ → Prop) (L : ℕ) :
    occurrence d p k size L = probability (bonds d L) (p L) (event k (size L)) := by
  rfl


private theorem tendsto_of_upper {P U : ℕ → ℝ} (hP : ∀ L, 0 ≤ P L)
    (h : ∀ᶠ L in atTop, P L ≤ U L) (hU : Tendsto U atTop (𝓝 0)) :
    Tendsto P atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro x hx
    exact Filter.Eventually.of_forall fun L => hx.trans_le (hP L)
  · intro x hx
    filter_upwards [h, (tendsto_order.1 hU).2 x hx] with L hLU hL
    exact hLU.trans_lt hL

private theorem growing_mul {u v : ℕ → ℝ} (hu : Tendsto u atTop atTop)
    {c : ℝ} (hc : 0 < c) (hv : ∀ᶠ L in atTop, c ≤ v L) :
    Tendsto (fun L => u L * v L) atTop atTop := by
  apply tendsto_atTop_mono' atTop _ ((tendsto_mul_const_atTop_of_pos hc).2 hu)
  filter_upwards [hv, (tendsto_atTop.1 hu) 0] with L hL hL₀
  exact mul_le_mul_of_nonneg_left hL hL₀

private theorem growing_with_factor {u v : ℕ → ℝ} (hu : Tendsto u atTop atTop)
    (hv : Tendsto v atTop (𝓝 1)) :
    Tendsto (fun L => u L * v L) atTop atTop :=
  growing_mul hu (by norm_num : 0 < (1/2 : ℝ))
    (((tendsto_order.1 hv).1 (1/2) (by norm_num)).mono fun _ h => h.le)

private theorem power_stratum {d e s b : ℕ} (hse : s * e ≤ d * b) (hb : 0 < b)
    {q : ℕ → ℝ} (hq : ∀ L, 0 ≤ q L ∧ q L ≤ 1) (hq₀ : Tendsto q atTop (𝓝 0))
    (hscale : Tendsto (fun L : ℕ => (L : ℝ)^d * (q L)^e) atTop (𝓝 0)) :
    Tendsto (fun L : ℕ => (L : ℝ)^s * (q L)^b) atTop (𝓝 0) := by
  by_cases hs : s = 0
  · subst s
    simpa [zero_pow hb.ne'] using hq₀.pow b
  · have hpow : Tendsto (fun L : ℕ => ((L : ℝ)^d * (q L)^e)^s) atTop (𝓝 0) := by
      simpa [zero_pow hs] using hscale.pow s
    refine tendsto_order.2 ⟨?_, ?_⟩
    · intro x hx
      exact Filter.Eventually.of_forall fun L => hx.trans_le (by have := (hq L).1; positivity)
    · intro x hx
      filter_upwards [(tendsto_order.1 hpow).2 (x^d) (pow_pos hx _)] with L hL
      apply lt_of_pow_lt_pow_left₀ d hx.le
      refine lt_of_le_of_lt ?_ hL
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm s d]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (hq L).1 (hq L).2 (by simpa only [Nat.mul_comm] using hse))
        (by positivity)

private theorem probability_one_of_packing {E : ℕ → Type*}
    [∀ L, DecidableEq (E L)] (B : ∀ L, Finset (E L)) (A : ∀ L, Finset (E L) → Prop)
    (p : ℕ → ℝ) (hp : ∀ L, 0 ≤ p L ∧ p L ≤ 1) {c : ℝ} (hc : 0 < c) (d a b : ℕ)
    (h : ∀ᶠ L in atTop, Packing (B L) (A L) a b (c * (L : ℝ)^d))
    (hscale : Tendsto (fun L : ℕ => (L : ℝ)^d * ((p L)^a * (1-p L)^b)) atTop atTop) :
    Tendsto (fun L => probability (B L) (p L) (A L)) atTop (𝓝 1) := by
  have hcs : Tendsto (fun L : ℕ => c * (L : ℝ)^d * ((p L)^a * (1-p L)^b)) atTop atTop := by
    simpa only [mul_assoc] using (tendsto_const_mul_atTop_of_pos hc).2 hscale
  have hPlus := tendsto_atTop_add_const_left atTop (1 : ℝ) hcs
  have hInv := hPlus.inv_tendsto_atTop
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro x hx
    filter_upwards [h, (tendsto_order.1 hInv).2 (1-x) (sub_pos.mpr hx)] with L hL hSmall
    have hb := hL.lower (by positivity) (hp L).1 (hp L).2
    change (1 + c * (L : ℝ)^d * ((p L)^a * (1-p L)^b))⁻¹ < 1 - x at hSmall
    linarith
  · intro x hx
    exact Filter.Eventually.of_forall fun L =>
      (probability_le_one (B L) (p L) (hp L).1 (hp L).2 (A L)).trans_lt hx

private theorem Packing.mono {B : Finset E} {A D : Finset E → Prop} {a b : ℕ} {n : ℝ}
    (h : Packing B A a b n) (hAD : ∀ S, A S → D S) : Packing B D a b n := by
  obtain ⟨I, hcard, hdata, hdisj, hevent⟩ := h
  exact ⟨I, hcard, hdata, hdisj, fun S hSB hI => hAD S (hevent S hSB hI)⟩


omit [DecidableEq E] in
private theorem probability_or_le (B : Finset E) (p : ℝ) (hp : 0 ≤ p)
    (hp' : p ≤ 1) (A D : Finset E → Prop) :
    probability B p (fun S => A S ∨ D S) ≤ probability B p A + probability B p D := by
  classical
  unfold probability
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro S _
  have hW : 0 ≤ weight B p S := by unfold weight; positivity
  by_cases hA : A S <;> by_cases hD : D S <;> simp [hA, hD, hW]

private abbrev Half (d : ℕ) (L size : ℕ) : Prop := 2 * size ≤ L^d

private abbrev SparseCover (d : ℕ) (k : Kind) (size : ℕ → ℕ → Prop) (e : ℕ) : Prop :=
  ∃ c : ℝ, ∀ᶠ L in atTop, Cover (Finset.univ : Finset Unit)
    (bonds d L) (event k (size L)) false (fun _ => e) (fun _ => c * (L : ℝ)^d)

private abbrev LocalPacking (d : ℕ) (k : Kind) (size : ℕ → ℕ → Prop) (a b : ℕ) : Prop := by
  classical
  exact ∃ c : ℝ, 0 < c ∧ ∀ᶠ L in atTop,
    Packing (bonds d L) (event k (size L)) a b (c * (L : ℝ)^d)

private theorem sparse_limit {d e : ℕ} {k : Kind} {size : ℕ → ℕ → Prop}
    (h : SparseCover d k size e) {p : ℕ → ℝ} (hp : ∀ L, 0 ≤ p L ∧ p L ≤ 1)
    (hscale : Tendsto (fun L : ℕ => (L : ℝ)^d * (p L)^e) atTop (𝓝 0)) :
    Tendsto (occurrence d p k size) atTop (𝓝 0) := by
  classical
  obtain ⟨c, hc⟩ := h
  apply tendsto_of_upper
    (fun L => by rw [occurrence_eq]; exact probability_nonneg _ _ (hp L).1 (hp L).2 _)
    (U := fun L : ℕ => c * ((L : ℝ)^d * (p L)^e))
  · filter_upwards [hc] with L hL
    rw [occurrence_eq]
    simpa [mul_assoc] using hL.upper (hp L).1 (hp L).2
  · simpa using hscale.const_mul c

private theorem packing_limit {d a b : ℕ} {k : Kind} {size : ℕ → ℕ → Prop}
    (h : LocalPacking d k size a b) {p : ℕ → ℝ} (hp : ∀ L, 0 ≤ p L ∧ p L ≤ 1)
    (hscale : Tendsto (fun L : ℕ => (L : ℝ)^d * ((p L)^a * (1-p L)^b)) atTop atTop) :
    Tendsto (occurrence d p k size) atTop (𝓝 1) := by
  classical
  obtain ⟨c, hc, h⟩ := h
  exact (probability_one_of_packing (bonds d)
    (fun L => event k (size L)) p hp hc d a b h hscale).congr
    (fun L => (occurrence_eq d p k size L).symm)

private theorem packing_weaken {d a b : ℕ} {k : Kind} {sz sz' : ℕ → ℕ → Prop}
    (h : LocalPacking d k sz a b) (hs : ∀ L n, sz L n → sz' L n) :
    LocalPacking d k sz' a b := by
  classical
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c, hc, h.mono fun L hL => hL.mono ?_⟩
  intro S hS
  obtain ⟨v, hr, hv⟩ := hS
  exact ⟨v, hr, hs _ _ hv⟩

/-- Sparse upper certificates with the requisite number of open bonds. -/
def H1 : Prop :=
  ∀ d : ℕ, d = 2 ∨ d = 3 →
    (∀ k : Kind, k ≠ .tree → SparseCover d k (fun _ _ => True) (sparseExponent k)) ∧
    (∀ t : ℕ, 2 ≤ t → SparseCover d .tree (fun _ size => size = t) (t-1))

/-- Disjoint placements of isolated witnesses with the listed numbers of open and closed bonds. -/
def H2 : Prop :=
  ∀ d : ℕ, d = 2 ∨ d = 3 →
    (∀ k : Kind, LocalPacking d k (Half d) (sparseExponent k) (denseExponent d k)) ∧
    (∀ t : ℕ, 2 ≤ t → ∃ b, LocalPacking d .tree (fun _ size => size = t) (t-1) b)

/-- Certificates for bounded components, stratified by the number of free translation axes. -/
def H3 : Prop :=
  ∀ d : ℕ, d = 2 ∨ d = 3 → ∀ k : Kind, ∀ K : ℕ,
    ∃ (c : Fin (d+1) → ℝ) (b : Fin (d+1) → ℕ),
    (∀ i, 0 < b i ∧ i.val * denseExponent d k ≤ d * b i) ∧
    ∀ᶠ L in atTop, Cover Finset.univ (bonds d L)
      (event k (fun size => size ≤ K ∧ Half d L size))
      true b (fun i => c i * (L : ℝ)^i.val)

/-- A component in the indicated size range forces 22 closed bonds in one of
only O(L^d) possible prescribed sets. -/
def H4 : Prop :=
  ∀ d : ℕ, d = 2 ∨ d = 3 → ∃ (K : ℕ) (c : ℝ),
    ∀ᶠ L in atTop, Cover (Finset.univ : Finset Unit) (bonds d L)
      (fun S => ∃ v : Vertex d L,
        let card := (component (SimpleGraph.fromEdgeSet (S : Set (Bond d L))) v).card
        K < card ∧ Half d L card)
      true (fun _ => 22) (fun _ => c * (L : ℝ)^d)

section

private theorem dense_exponent_le (d : ℕ) (k : Kind) : denseExponent d k ≤ 22 := by
  cases k <;> simp [denseExponent] <;> split <;> decide

private theorem dense_limit (h3 : H3) (h4 : H4) (d : ℕ) (hd : d = 2 ∨ d = 3) (k : Kind)
    (p : ℕ → ℝ) (hp : ∀ L, 0 ≤ p L ∧ p L ≤ 1)
    (hq : Tendsto (fun L => 1-p L) atTop (𝓝 0))
    (hscale : Tendsto (fun L : ℕ => (L : ℝ)^d * (1-p L)^denseExponent d k) atTop (𝓝 0)) :
    Tendsto (occurrence d p k (Half d)) atTop (𝓝 0) := by
  classical
  obtain ⟨K, M, hM⟩ := h4 d hd
  obtain ⟨c, b, hs, hC⟩ := h3 d hd k K
  let u (L : ℕ) := (∑ i : Fin (d+1), c i * (L : ℝ)^i.val * (1-p L)^b i) +
    M * (L : ℝ)^d * (1-p L)^22
  have hqI (L : ℕ) : 0 ≤ 1-p L ∧ 1-p L ≤ 1 := ⟨by linarith [(hp L).2], by linarith [(hp L).1]⟩
  have hU : Tendsto u atTop (𝓝 0) := by
    have hl (i : Fin (d+1)) :
        Tendsto (fun L : ℕ => c i * (L : ℝ)^i.val * (1-p L)^b i) atTop (𝓝 0) := by
      simpa [mul_assoc] using (power_stratum (hs i).2 (hs i).1 hqI hq hscale).const_mul (c i)
    have hsum : Tendsto (fun L : ℕ => ∑ i : Fin (d+1), c i * (L : ℝ)^i.val * (1-p L)^b i)
        atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ (fun i _ => hl i)
    have hright : Tendsto (fun L : ℕ => M * (L : ℝ)^d * (1-p L)^22) atTop (𝓝 0) := by
      simpa [mul_assoc] using
        (power_stratum (Nat.mul_le_mul_left d (dense_exponent_le d k)) (by decide : 0 < 22)
          hqI hq hscale).const_mul M
    simpa [u] using hsum.add hright
  apply tendsto_of_upper
    (fun L => by rw [occurrence_eq]; exact probability_nonneg _ _ (hp L).1 (hp L).2 _)
    (U := u) ?_ hU
  filter_upwards [hM, hC] with L hML hCL
  let A : Finset (Bond d L) → Prop := event k (fun size => size ≤ K ∧ Half d L size)
  let D (S : Finset (Bond d L)) : Prop := ∃ v : Vertex d L,
    let card := (component (SimpleGraph.fromEdgeSet (S : Set (Bond d L))) v).card
    K < card ∧ Half d L card
  have hcases (S : Finset (Bond d L)) (_ : S ⊆ bonds d L) (hS : event k (Half d L) S) :
      A S ∨ D S := by
    obtain ⟨v, hr, hv⟩ := hS
    by_cases hk : (component (SimpleGraph.fromEdgeSet (S : Set (Bond d L))) v).card ≤ K
    · exact Or.inl ⟨v, hr, hk, hv⟩
    · exact Or.inr ⟨v, lt_of_not_ge hk, hv⟩
  rw [occurrence_eq]
  exact (probability_mono _ _ (hp L).1 (hp L).2 hcases).trans
    ((probability_or_le _ _ (hp L).1 (hp L).2 A D).trans
      (add_le_add (by simpa [A] using hCL.upper (hp L).1 (hp L).2)
        (by simpa [D] using hML.upper (hp L).1 (hp L).2)))

private theorem both_weights_growing_sparse {d a b : ℕ} {p : ℕ → ℝ}
    (hp : Tendsto p atTop (𝓝 0))
    (hs : Tendsto (fun L : ℕ => (L : ℝ)^d * (p L)^a) atTop atTop) :
    Tendsto (fun L : ℕ => (L : ℝ)^d * ((p L)^a * (1-p L)^b)) atTop atTop := by
  have hq : Tendsto (fun L => (1-p L)^b) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hp).pow b
  simpa only [mul_assoc] using growing_with_factor hs hq

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_108265.main := by
  intro h1 h2 h3 h4 d hd p hp
  have hdpos : 0 < d := by omega
  obtain ⟨hCycleCover, hTreeCover⟩ := h1 d hd
  obtain ⟨hPack, hTreePack⟩ := h2 d hd
  refine ⟨?_, ?_, ?_⟩
  · intro hp₀
    constructor
    · intro k hk
      constructor
      · exact sparse_limit (hCycleCover k hk) hp
      · intro hs
        exact packing_limit (packing_weaken (hPack k) (fun _ _ _ => trivial)) hp
          (both_weights_growing_sparse hp₀ hs)
    · intro t ht
      constructor
      · exact sparse_limit (hTreeCover t ht) hp
      · intro hs
        obtain ⟨b, hb⟩ := hTreePack t ht
        exact packing_limit hb hp (both_weights_growing_sparse hp₀ hs)
  · intro hp₁ k
    constructor
    · have hq : Tendsto (fun L => 1-p L) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hp₁
      exact dense_limit h3 h4 d hd k p hp hq
    · intro hs
      have hpp : Tendsto (fun L => (p L)^sparseExponent k) atTop (𝓝 1) := by
        simpa using hp₁.pow (sparseExponent k)
      apply packing_limit (hPack k) hp
      convert growing_with_factor hs hpp using 1
      ext L
      ring
  · rintro ⟨ε, hε, hBounds⟩ k
    have hL : Tendsto (fun L : ℕ => (L : ℝ)^d) atTop atTop :=
      (tendsto_pow_atTop hdpos.ne').comp tendsto_natCast_atTop_atTop
    apply packing_limit (hPack k) hp
    apply growing_mul hL (c := ε^sparseExponent k * ε^denseExponent d k) (by positivity)
    filter_upwards [hBounds] with L hL
    exact mul_le_mul (pow_le_pow_left₀ hε.le hL.1 _) (pow_le_pow_left₀ hε.le (by linarith [hL.2]) _)
      (by positivity) (pow_nonneg (hp L).1 _)

end

end OMA.R_mo_108265_R1
