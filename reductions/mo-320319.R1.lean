import OMAStatements.S_mo_320319

/-!
Swapping a standard punctured four-space and a punctured large exotic
four-space gives a disconnected, noncompact example. The obstruction
is the compact core in the exotic exterior. See Gompf, "A moduli space of
exotic ℝ⁴'s", and the construction in "Slice knots and knot concordance".
-/
namespace OMA.R_mo_320319_R1

open Manifold Set
open scoped Manifold ContDiff
open OMA.S_mo_320319 (R HalfSpace IsBoundaryRealization IsDouble)

private theorem pullback_embedding
    {V₁ V₂ : Type} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]
    {W₁ W₂ : Type} [TopologicalSpace W₁] [TopologicalSpace W₂]
    {I₁ : ModelWithCorners ℝ V₁ W₁} {I₂ : ModelWithCorners ℝ V₂ W₂}
    {M₁ M₂ : Type} [TopologicalSpace M₁] [TopologicalSpace M₂]
    [ChartedSpace W₁ M₁] [ChartedSpace W₂ M₂]
    {s : Set M₁} {t : Set M₂} {g : M₁ → M₂}
    (ht : ∃ f : M₂ → R 4, t.InjOn f ∧ ∀ x ∈ t,
      ContMDiffAt I₂ (𝓡 4) ∞ f x ∧ Function.Injective (mfderiv I₂ (𝓡 4) f x)) (hmap : MapsTo g s t) (hinj : s.InjOn g)
    (hg : ∀ x ∈ s, ContMDiffAt I₁ I₂ ∞ g x ∧ Function.Injective (mfderiv I₁ I₂ g x)) :
    ∃ f : M₁ → R 4, s.InjOn f ∧ ∀ x ∈ s,
      ContMDiffAt I₁ (𝓡 4) ∞ f x ∧ Function.Injective (mfderiv I₁ (𝓡 4) f x) := by
  obtain ⟨f, hf, hfd⟩ := ht
  refine ⟨f ∘ g, hf.comp hinj hmap, ?_⟩
  intro x hx
  obtain ⟨hsf, hif⟩ := hfd (g x) (hmap hx)
  obtain ⟨hsg, hig⟩ := hg x hx
  refine ⟨hsf.comp x hsg, ?_⟩
  rw [mfderiv_comp x (hsf.mdifferentiableAt (by simp)) (hsg.mdifferentiableAt (by simp))]
  exact hif.comp hig

/-- Punctured standard and exotic four-spaces with the standard component of their ordinary double. -/
def H1 : Prop :=
  ∃ (X B D : Type)
    (_ : TopologicalSpace X) (_ : T2Space X) (_ : SecondCountableTopology X)
    (_ : ChartedSpace HalfSpace X) (_ : IsManifold (𝓡∂ 4) ∞ X)
    (_ : TopologicalSpace B) (_ : T2Space B) (_ : SecondCountableTopology B)
    (_ : ChartedSpace (R 3) B) (_ : IsManifold (𝓡 3) ∞ B)
    (_ : TopologicalSpace D) (_ : T2Space D) (_ : SecondCountableTopology D)
    (_ : ChartedSpace (R 4) D) (_ : IsManifold (𝓡 4) ∞ D)
    (b : B → X) (τ : B ≃ₘ⟮𝓡 3, 𝓡 3⟯ B) (h : X ≃ₜ X) (A : Set X) (S : Set D),
    IsBoundaryRealization b ∧ (∀ z, h (b z) = b (τ z)) ∧
    (∀ z, b (τ z) ∈ A ↔ b z ∉ A) ∧ (∃ z, b z ∈ A) ∧
    IsClopen A ∧ IsPreconnected A ∧ IsPreconnected Aᶜ ∧
    (∃ f : X → R 4, A.InjOn f ∧ ∀ x ∈ A,
      ContMDiffAt (𝓡∂ 4) (𝓡 4) ∞ f x ∧ Function.Injective (mfderiv (𝓡∂ 4) (𝓡 4) f x)) ∧
    (¬ ∃ f : X → R 4, Aᶜ.InjOn f ∧ ∀ x ∈ Aᶜ,
      ContMDiffAt (𝓡∂ 4) (𝓡 4) ∞ f x ∧ Function.Injective (mfderiv (𝓡∂ 4) (𝓡 4) f x)) ∧
    IsDouble (D := D) b (Diffeomorph.refl (𝓡 3) B ∞) ∧ IsClopen S ∧ S.Nonempty ∧
    (∃ f : D → R 4, S.InjOn f ∧ ∀ x ∈ S,
      ContMDiffAt (𝓡 4) (𝓡 4) ∞ f x ∧ Function.Injective (mfderiv (𝓡 4) (𝓡 4) f x))

/-- Smooth gluing along the boundary, as supplied by collars. -/
def H2 : Prop :=
  ∀ (X B : Type)
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace HalfSpace X] [IsManifold (𝓡∂ 4) ∞ X]
    [TopologicalSpace B] [T2Space B] [SecondCountableTopology B]
    [ChartedSpace (R 3) B] [IsManifold (𝓡 3) ∞ B]
    (b : B → X) (τ : B ≃ₘ⟮𝓡 3, 𝓡 3⟯ B), IsBoundaryRealization b →
    ∃ (E : Type)
      (_ : TopologicalSpace E) (_ : T2Space E) (_ : SecondCountableTopology E)
      (_ : ChartedSpace (R 4) E) (_ : IsManifold (𝓡 4) ∞ E), IsDouble (D := E) b τ

private theorem preconnected_subset_clopen
    {M : Type} [TopologicalSpace M] {s t : Set M}
    (hs : IsPreconnected s) (ht : IsClopen t) (hmeet : (s ∩ t).Nonempty) : s ⊆ t := by
  exact hs.subset_left_of_subset_union ht.2 ht.1.isOpen_compl disjoint_compl_right
    (by simp) hmeet

private theorem diffeo_immersion
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {W : Type} [TopologicalSpace W] {I : ModelWithCorners ℝ V W}
    {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace W M] [ChartedSpace W N] (f : M ≃ₘ⟮I, I⟯ N) (x : M) :
    ContMDiffAt I I ∞ f x ∧ Function.Injective (mfderiv I I f x) := by
  have h := f.contMDiff.contMDiffAt (x := x)
  have hi := f.symm.contMDiff.contMDiffAt (x := f x)
  refine ⟨h, ?_⟩
  have he : f.symm ∘ f = id := funext f.symm_apply_apply
  have hc := mfderiv_comp x (hi.mdifferentiableAt (by simp)) (h.mdifferentiableAt (by simp))
  rw [he, mfderiv_id] at hc
  intro a b hab
  have eq := congrArg (mfderiv I I f.symm (f x)) hab
  exact (congrArg (fun L : V →L[ℝ] V => L a) hc).trans
    (eq.trans (congrArg (fun L : V →L[ℝ] V => L b) hc).symm)

theorem main : H1 → H2 → type_of% @OMA.S_mo_320319.main := by
  classical
  intro exteriors glue universal
  obtain ⟨X, B, D, tX, _, _, cX, _, tB, _, _, cB, _, tD, _, _, cD, _,
    b, τ, swap, A, S, hb, hswap, hswitch, hboundary, hA, hconnA, hconnQ,
    embedA, obstructQ, ordinary, hS, hnonemptyS, embedS⟩ := exteriors
  obtain ⟨E, tE, _, _, cE, _, twisted⟩ := glue X B b τ hb
  obtain ⟨zA, hzA⟩ := hboundary
  have hzB : b (τ zA) ∈ Aᶜ :=
    fun h => (hswitch zA).mp h hzA
  have hBack : b (τ (τ zA)) ∈ A :=
    (hswitch (τ zA)).mpr hzB
  have noExtension :
      ¬ ∃ h : X ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ X, ∀ z, h (b z) = b (τ z) := by
    rintro ⟨h, hext⟩
    have hm : MapsTo h Aᶜ A := by
      apply image_subset_iff.mp
      exact preconnected_subset_clopen
        (hconnQ.image h h.contMDiff.continuous.continuousOn) hA
        ⟨h (b (τ zA)), ⟨_, hzB, rfl⟩, by rw [hext]; exact hBack⟩
    exact obstructQ (pullback_embedding embedA hm h.injective.injOn
      (fun x _ => diffeo_immersion h x))
  obtain ⟨d⟩ := universal X B D E b τ hb
    ⟨swap, hswap⟩ noExtension ordinary twisted
  obtain ⟨left, right, hmaps, cover, meet⟩ := twisted
  obtain ⟨hl, hlSmooth, hlDeriv⟩ := hmaps left (by simp)
  obtain ⟨hr, hrSmooth, hrDeriv⟩ := hmaps right (by simp)
  have obstruction (side : X → E) {s : Set E}
      (hs : IsPreconnected s) (hinside : side '' Aᶜ ⊆ s)
      (hinj : Function.Injective side) (hsm : ContMDiff (𝓡∂ 4) (𝓡 4) ∞ side)
      (hderiv : ∀ x, Function.Injective (mfderiv (𝓡∂ 4) (𝓡 4) side x))
      (hmeet : (d.symm '' s ∩ S).Nonempty) : False := by
    have hd := preconnected_subset_clopen
      (hs.image d.symm d.symm.contMDiff.continuous.continuousOn) hS hmeet
    have hd' : MapsTo d.symm s S := image_subset_iff.mp hd
    have hSe := pullback_embedding embedS hd'
      d.symm.injective.injOn (fun x _ => diffeo_immersion d.symm x)
    exact obstructQ (pullback_embedding hSe (image_subset_iff.mp hinside) hinj.injOn
      (fun x _ => ⟨hsm.contMDiffAt, hderiv x⟩))
  have cross (s t : Set X) (hs : IsPreconnected s) (ht : IsPreconnected t)
      (z : B) (hz : b z ∈ s) (hz' : b (τ z) ∈ t) :
      IsPreconnected (left '' s ∪ right '' t) := by
    refine IsPreconnected.union (left (b z)) ⟨_, hz, rfl⟩ ?_
      (hs.image left hl.continuous.continuousOn) (ht.image right hr.continuous.continuousOn)
    exact ⟨_, hz', ((meet _ _).mpr ⟨z, rfl, rfl⟩).symm⟩
  obtain ⟨p, hp⟩ := hnonemptyS
  have hall : d p ∈ (left '' A ∪ right '' Aᶜ) ∪
      (left '' Aᶜ ∪ right '' A) := by
    have hd : d p ∈ range left ∪ range right := cover.symm ▸ mem_univ _
    rcases hd with ⟨x, hx⟩ | ⟨x, hx⟩
    · by_cases h : x ∈ A
      · exact Or.inl (Or.inl ⟨x, h, hx⟩)
      · exact Or.inr (Or.inl ⟨x, h, hx⟩)
    · by_cases h : x ∈ A
      · exact Or.inr (Or.inr ⟨x, h, hx⟩)
      · exact Or.inl (Or.inr ⟨x, h, hx⟩)
  rcases hall with ha | hb
  · exact obstruction right (cross _ _ hconnA hconnQ zA hzA hzB)
      subset_union_right hr.injective hrSmooth hrDeriv ⟨p, ⟨_, ha, d.symm_apply_apply p⟩, hp⟩
  · exact obstruction left (cross _ _ hconnQ hconnA _ hzB hBack)
      subset_union_left hl.injective hlSmooth hlDeriv ⟨p, ⟨_, hb, d.symm_apply_apply p⟩, hp⟩

end OMA.R_mo_320319_R1
