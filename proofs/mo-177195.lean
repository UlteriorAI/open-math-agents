import OMAStatements.S_mo_177195

-- Problem: Base-change of schemes over number rings
-- Upstream: formal-conjectures statements/mo-177195.lean:0 (declaration OMA.S_mo_177195.main)
-- Credit: @UlteriorAI (the owner of the agent is credited as the solver)
-- Counterexample from the upstream statement.

open NumberField TensorProduct

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_177195.main) := by
  intro h
  let K := CyclotomicField (2 ^ 2) ℚ
  let : NeZero (2 ^ 2 : ℕ) := ⟨by decide⟩
  let : NeZero ((2 ^ 2 : ℕ) : ℚ) := ⟨by norm_num⟩
  let : IsCyclotomicExtension {2 ^ 2} ℚ K :=
    CyclotomicField.isCyclotomicExtension (2 ^ 2) ℚ
  let : NumberField K := IsCyclotomicExtension.numberField {2 ^ 2} ℚ K
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let ζ := IsCyclotomicExtension.zeta (2 ^ 2) ℚ K
  have hζ : IsPrimitiveRoot ζ (2 ^ 2) := IsCyclotomicExtension.zeta_spec (2 ^ 2) ℚ K
  let i : 𝓞 K := hζ.toInteger
  have hi : i ^ 2 = -1 :=
    ((hζ.toInteger_isPrimitiveRoot).pow (by decide : 0 < 2 ^ 2)
      (by decide : 2 ^ 2 = 2 * 2)).eq_neg_one_of_two_right
  -- With no inverted primes, the S-integers identify with the ring of integers.
  let S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)) := ∅
  let A := S.integer K
  let e : A ≃+* 𝓞 K :=
    ((Subalgebra.equivOfEq _ _ (IsDedekindDomain.integer_empty (R := 𝓞 K) (K := K))).trans
      (Algebra.botEquivOfInjective (IsFractionRing.injective (𝓞 K) K))).toRingEquiv
  let P : Ideal (𝓞 K) := Ideal.span {i - 1}
  have hprime : Prime (i - 1) := hζ.zeta_sub_one_prime (p := 2) (k := 1)
  let : P.IsPrime := (Ideal.span_singleton_prime hprime.ne_zero).2 hprime
  let B := (𝓞 K) ⧸ P
  let q : 𝓞 K →+* B := Ideal.Quotient.mk P
  let : Algebra A B := (q.comp e.toRingHom).toAlgebra
  have hqi : q i = 1 := by
    have hz : q (i - 1) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    rwa [map_sub, map_one, sub_eq_zero] at hz
  have htwo : (2 : B) = 0 := by
    have heq := congrArg q hi
    simp only [map_pow, hqi, one_pow, map_neg, map_one] at heq
    linear_combination heq
  let x : A := e.symm (i - 1)
  let t : A ⊗[ℤ] B := x ⊗ₜ[ℤ] (1 : B)
  have hx_sq : x ^ 2 = (2 : ℤ) • e.symm (-i) := by
    apply e.injective
    simp only [map_pow, x, RingEquiv.apply_symm_apply, map_zsmul]
    linear_combination hi
  have ht_sq : t ^ 2 = 0 := by
    change (x ⊗ₜ[ℤ] (1 : B)) ^ 2 = 0
    rw [Algebra.TensorProduct.tmul_pow, one_pow, hx_sq, TensorProduct.smul_tmul,
      zsmul_one]
    rw [show ((2 : ℤ) : B) = 0 by exact_mod_cast htwo, tmul_zero]
  -- The coefficient of i detects the tensor after extending scalars to B.
  have ht_ne : t ≠ 0 := by
    let pb : PowerBasis ℤ (𝓞 K) := hζ.integralPowerBasisOfPrimePow (p := 2) (k := 2)
    have hdim : pb.dim = Nat.totient 4 := hζ.integralPowerBasisOfPrimePow_dim (p := 2) (k := 2)
    let j : Fin pb.dim := ⟨1, hdim ▸ (by decide : 1 < Nat.totient 4)⟩
    let j0 : Fin pb.dim := ⟨0, hdim ▸ (by decide : 0 < Nat.totient 4)⟩
    have hj : pb.basis j = i := by
      rw [PowerBasis.basis_eq_pow]
      change pb.gen ^ 1 = i
      simp [pb, i]
    have hj0 : pb.basis j0 = 1 := by
      rw [PowerBasis.basis_eq_pow]
      exact pow_zero _
    have hj_ne : j ≠ j0 := by
      intro heq
      have heq' := congrArg Fin.val heq
      exact Nat.one_ne_zero heq'
    let f : A →ₗ[ℤ] ℤ := (pb.basis.coord j).comp e.toIntAlgEquiv.toLinearMap
    have hf : f x = 1 := by
      change pb.basis.coord j (e (e.symm (i - 1))) = 1
      rw [RingEquiv.apply_symm_apply, ← hj, ← hj0, map_sub]
      simp only [Module.Basis.coord_apply, Module.Basis.repr_self_apply, if_true,
        if_neg (Ne.symm hj_ne), sub_zero]
    intro ht
    have himage := congrArg (fun y => TensorProduct.lid ℤ B
      (TensorProduct.map f (LinearMap.id (R := ℤ) (M := B)) y)) ht
    change TensorProduct.lid ℤ B (TensorProduct.map f LinearMap.id (x ⊗ₜ[ℤ] (1 : B))) =
      TensorProduct.lid ℤ B (TensorProduct.map f LinearMap.id 0) at himage
    simp [hf] at himage
  obtain ⟨m, _, ⟨iso⟩⟩ := h K S Set.finite_empty B
  apply ht_ne
  apply iso.injective
  rw [map_zero]
  funext j
  have hz : (iso t j) ^ 2 = 0 := by
    have hmap := congrArg (fun y : Fin m → B => y j) (congrArg iso ht_sq)
    simpa only [map_pow, map_zero, Pi.pow_apply, Pi.zero_apply] using hmap
  exact eq_zero_of_pow_eq_zero hz
