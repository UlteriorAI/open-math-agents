import OMAStatements.S_mo_256448

-- Problem: Distance measures between Boolean algebra homomorphisms
-- Upstream: formal-conjectures statements/mo-256448.lean:0 (declaration OMA.S_mo_256448.main)
-- Credit: @UlteriorAI (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_256448.main := by
  classical
  intro A B _ _ _ h x y b
  constructor
  · rintro ⟨g, hg, hgb⟩
    have hgxy : g (x \ y) = ⊥ := by
      rw [map_sdiff, sdiff_eq_bot_iff]
      exact hg
    refine ⟨?_, ?_⟩
    · intro hxy
      rw [hxy, map_top] at hgxy
      exact top_ne_bot hgxy
    · simpa only [hgxy, symmDiff_bot] using hgb (x \ y)
  · rintro ⟨hxy, hdb⟩
    -- A proper ideal containing the violation extends to a prime ideal.
    obtain ⟨I, hI, hmax⟩ :=
      (Order.Ideal.isProper_principal_iff.mpr hxy).exists_le_maximal
    letI : I.IsMaximal := hmax
    have hprime : I.IsPrime := inferInstance
    have hmem : x \ y ∈ I := hI Order.Ideal.mem_principal_self
    have hsup (u v : A) : u ⊔ v ∈ I ↔ u ∈ I ∧ v ∈ I :=
      Order.Ideal.sup_mem_iff
    have hinf (u v : A) : u ⊓ v ∈ I ↔ u ∈ I ∨ v ∈ I :=
      ⟨hprime.mem_or_mem, fun hu => hu.elim (I.lower inf_le_left) (I.lower inf_le_right)⟩
    let k : BoundedLatticeHom A B :=
      { toFun := fun z => if z ∈ I then ⊥ else ⊤
        map_sup' := by
          intro u v
          by_cases hu : u ∈ I <;> by_cases hv : v ∈ I <;> simp [hsup, hu, hv]
        map_inf' := by
          intro u v
          by_cases hu : u ∈ I <;> by_cases hv : v ∈ I <;> simp [hinf, hu, hv]
        map_top' := if_neg hmax.toIsProper.top_notMem
        map_bot' := if_pos I.bot_mem }
    let d := h (x \ y)
    -- Keep the original homomorphism outside d and use k on d.
    let f (z : A) := (h z ⊓ dᶜ) ⊔ (k z ⊓ d)
    have hfCompl (z : A) : f z ⊓ dᶜ = h z ⊓ dᶜ := by
      simp only [f, inf_sup_right, inf_assoc, inf_idem, inf_compl_eq_bot, inf_bot_eq,
        sup_bot_eq]
    have hfInside (z : A) : f z ⊓ d = k z ⊓ d := by
      simp only [f, inf_sup_right, inf_assoc, inf_idem, compl_inf_eq_bot, inf_bot_eq,
        bot_sup_eq]
    have eqOfCuts {u v : B} (h₁ : u ⊓ d = v ⊓ d) (h₂ : u ⊓ dᶜ = v ⊓ dᶜ) :
        u = v := by
      rw [← sup_inf_inf_compl (x := u) (y := d), h₁, h₂, sup_inf_inf_compl]
    have cutInf (u v m : B) : (u ⊓ v) ⊓ m = (u ⊓ m) ⊓ (v ⊓ m) := by
      simpa only [inf_comm] using (inf_inf_distrib_left m u v)
    let g : BoundedLatticeHom A B :=
      { toFun := f
        map_sup' := by
          intro u v
          apply eqOfCuts
          · simp only [inf_sup_right, hfInside, map_sup]
          · simp only [inf_sup_right, hfCompl, map_sup]
        map_inf' := by
          intro u v
          apply eqOfCuts
          · rw [cutInf (f u), hfInside, hfInside, hfInside, map_inf, cutInf]
          · rw [cutInf (f u), hfCompl, hfCompl, hfCompl, map_inf, cutInf]
        map_top' := by simp [f, sup_comm]
        map_bot' := by simp [f] }
    refine ⟨g, ?_, ?_⟩
    · have hkxy : k (x \ y) = ⊥ := if_pos hmem
      have hgxy : g (x \ y) = ⊥ := by
        change f (x \ y) = ⊥
        simp [f, hkxy, d]
      rwa [map_sdiff, sdiff_eq_bot_iff] at hgxy
    · intro z
      apply le_trans _ hdb
      change symmDiff (h z) (f z) ≤ d
      apply disjoint_compl_right_iff.mp
      rw [disjoint_iff, inf_symmDiff_distrib_right, hfCompl, symmDiff_self]
