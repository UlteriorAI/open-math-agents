import OMAReductions.R_mo_380680_R1

/-!
# Quotients of discrete Følner groups

For a finite subset upstairs, count the points in each fiber of the quotient map.
The sets of fibers of size greater than a given level decompose its cardinality.
Some level therefore has small boundary for all the required translations.
The union estimate for the lifted translations follows UlteriorAI's subgroup
argument for mo-128865.R1. For the role of fiber multiplicities see YCor at
https://math.stackexchange.com/questions/1283824.
-/

namespace OMA.Mo380680Quotient

open OMA.S_mo_380680

private theorem sum_layer_card {G H : Type} [DecidableEq H] (q : G → H)
    (A : Finset G) (m : ℕ) (hm : A.card ≤ m) :
    ∑ k ∈ Finset.range m,
      ((A.image q).filter (fun y => k < (A.filter (fun x => q x = y)).card)).card =
      A.card := by
  let count (y : H) := (A.filter (fun x => q x = y)).card
  calc
    _ = ∑ k ∈ Finset.range m, ∑ y ∈ A.image q, (if k < count y then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro k _
      exact Finset.card_filter _ _
    _ = ∑ y ∈ A.image q, ∑ k ∈ Finset.range m, (if k < count y then 1 else 0) :=
      Finset.sum_comm
    _ = ∑ y ∈ A.image q, count y := by
      apply Finset.sum_congr rfl
      intro y _
      rw [← Finset.card_filter]
      have hle : count y ≤ m := (Finset.card_filter_le ..).trans hm
      have heq : (Finset.range m).filter (fun k => k < count y) = Finset.range (count y) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨And.right, fun hk => ⟨hk.trans_le hle, hk⟩⟩
      rw [heq, Finset.card_range]
    _ = A.card := (Finset.card_eq_sum_card_image q A).symm

theorem folner_of_surjective {G H : Type} [Group G] [Group H] (q : G →* H)
    (hq : Function.Surjective q) (hG : Folner G) : Folner H := by
  classical
  intro S ε hε
  choose lift hlift using hq
  let δ := ε / (S.card + 1 : ℝ)
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨F, hF, hboundary⟩ := hG (S.image lift) δ hδ
  let out (s : H) := (F.image (fun x => lift s * x)) \ F
  let E := F ∪ S.biUnion out
  have hFE : F ⊆ E := Finset.subset_union_left
  have hmove (s : H) (hs : s ∈ S) (x : G) (hx : x ∈ F) : lift s * x ∈ E := by
    by_cases hin : lift s * x ∈ F
    · exact hFE hin
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨s, hs, Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ hx, hin⟩⟩)
  have hout (s : H) (hs : s ∈ S) : ((out s).card : ℝ) ≤ δ * F.card := by
    simpa only [out, ← Finset.coe_image, ← Finset.coe_sdiff, Set.ncard_coe_finset] using
      (hboundary (lift s) (Finset.mem_image_of_mem lift hs)).le
  have hsmall : (S.card : ℝ) * δ < ε := by
    calc
      (S.card : ℝ) * δ < (S.card + 1 : ℝ) * δ := by linarith
      _ = ε := by dsimp [δ]; field_simp
  have hgrowth : (E.card : ℝ) < (1 + ε) * F.card := by
    calc
      (E.card : ℝ) ≤ F.card + ((S.biUnion out).card : ℝ) := by exact_mod_cast Finset.card_union_le ..
      _ ≤ F.card + ∑ s ∈ S, ((out s).card : ℝ) := by
        gcongr
        exact_mod_cast Finset.card_biUnion_le
      _ ≤ F.card + ∑ _s ∈ S, δ * F.card := by gcongr with s hs; exact hout s hs
      _ = F.card + ((S.card : ℝ) * δ) * F.card := by simp [mul_assoc]
      _ < (1 + ε) * F.card := by
        rw [add_mul, one_mul]
        have hpos : 0 < (F.card : ℝ) := by exact_mod_cast hF.card_pos
        linarith only [mul_lt_mul_of_pos_right hsmall hpos]
  let count (A : Finset G) (y : H) := (A.filter (fun x => q x = y)).card
  let layer (A : Finset G) (k : ℕ) := (A.image q).filter (fun y => k < count A y)
  have mem_layer (A : Finset G) (k : ℕ) (y : H) : y ∈ layer A k ↔ k < count A y := by
    refine ⟨fun hy => (Finset.mem_filter.mp hy).2, fun h => Finset.mem_filter.mpr ⟨?_, h⟩⟩
    obtain ⟨x, hx⟩ := Finset.card_pos.mp ((Nat.zero_le k).trans_lt h)
    exact Finset.mem_image.mpr ⟨x, (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩
  have mass (A : Finset G) (hA : A.card ≤ E.card) :
      ∑ k ∈ Finset.range E.card, ((layer A k).card : ℝ) = (A.card : ℝ) := by
    exact_mod_cast sum_layer_card (q : G → H) A E.card hA
  have hsum : ∑ k ∈ Finset.range E.card, ((layer E k).card : ℝ) <
      ∑ k ∈ Finset.range E.card, (1+ε) * (layer F k).card := by
    rw [← Finset.mul_sum, mass E le_rfl, mass F (Finset.card_le_card hFE)]
    exact hgrowth
  obtain ⟨k, _, hk⟩ := Finset.exists_lt_of_sum_lt hsum
  have nonempty : (layer F k).Nonempty := by
    by_contra! hempty
    rw [hempty, Finset.card_empty, Nat.cast_zero, mul_zero] at hk
    exact (Nat.cast_nonneg (layer E k).card).not_gt hk
  have incl : layer F k ⊆ layer E k := by
    intro y hy
    apply (mem_layer ..).mpr
    apply ((mem_layer ..).mp hy).trans_le
    exact Finset.card_le_card (Finset.filter_subset_filter _ hFE)
  refine ⟨layer F k, nonempty, ?_⟩
  intro s hs
  have translate : (layer F k).image (fun y => s * y) ⊆ layer E k := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    apply (mem_layer ..).mpr
    apply ((mem_layer ..).mp hy).trans_le
    apply Finset.card_le_card_of_injOn (fun x => lift s * x) _ (mul_right_injective _).injOn
    intro x hx
    obtain ⟨hx, hqx⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hmove s hs x hx, by rw [map_mul, hlift, hqx]⟩
  simp only [← Finset.coe_image, ← Finset.coe_sdiff, Set.ncard_coe_finset]
  have hdiff := Finset.card_le_card (Finset.sdiff_subset_sdiff_left (u := layer F k) translate)
  have heq := Finset.card_sdiff_add_card_eq_card incl
  have hbound : (((layer F k).image (fun y => s * y) \ layer F k).card : ℝ) +
      (layer F k).card ≤ (layer E k).card := by exact_mod_cast (Nat.add_le_add_right hdiff _).trans_eq heq
  linarith

end OMA.Mo380680Quotient

theorem OMA.solution : OMA.R_mo_380680_R1.H2 := by
  intro G _ N _ hG
  exact OMA.Mo380680Quotient.folner_of_surjective (QuotientGroup.mk' N)
    (QuotientGroup.mk'_surjective N) hG
