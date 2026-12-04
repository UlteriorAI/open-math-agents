import OMAStatements.S_mo_181220

/-!
The maximal chirp estimate follows from a bound on a family of finite
cyclotomic matrices. Credit: @UlteriorAI.
-/

namespace OMA.R_mo_181220_R1

open MeasureTheory Finset
open scoped BigOperators

noncomputable section

private theorem grid_floor {q : ℕ} (hq : 0 < q) {v : ℝ} (hv₀ : 0 ≤ v) (hv₁ : v < 1) :
    ∃ k : Fin q, (k.val : ℝ) / (q : ℝ) ≤ v ∧
      v - (k.val : ℝ) / (q : ℝ) ≤ 1 / (q : ℝ) := by
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  let k := ⌊v * (q : ℝ)⌋₊
  have hlow : (k : ℝ) ≤ v * (q : ℝ) := Nat.floor_le (by positivity)
  have hhigh : v * (q : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hk : k < q := by
    exact_mod_cast (show (k : ℝ) < (q : ℝ) from
      hlow.trans_lt (by nlinarith only [mul_lt_mul_of_pos_right hv₁ hqr]))
  refine ⟨⟨k, hk⟩, (div_le_iff₀ hqr).2 hlow, ?_⟩
  apply (le_div_iff₀ hqr).2
  rw [sub_mul, div_mul_cancel₀ _ hqr.ne']
  linarith

private theorem matrix_bound_implies_target (h :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0 < n →
      let q : ℕ := n ^ 3 + n ^ 2 + 1
      let ζ := Complex.exp (Complex.I * ((-2 * Real.pi * (1 / (q : ℝ)) : ℝ) : ℂ))
      ∀ (x : EuclideanSpace ℂ (Fin n)), ‖x‖ = 1 →
      ∀ σ : Fin q → Fin q,
        (∑ j : Fin q, Complex.normSq
          (∑ a : Fin n, ζ ^ (a.val * (σ j).val + j.val * a.val ^ 2) * x a)) ≤
          (q : ℝ) * (C * (1 + Real.log (n : ℝ)))) :
    type_of% @OMA.S_mo_181220.main := by
  classical
  obtain ⟨C, hC, hmatrix⟩ := h
  refine ⟨2 * C + 8 * Real.pi ^ 2, by positivity, ?_⟩
  intro n N hn hN x hx
  let phase (u : ℝ) : ℂ := Complex.exp (Complex.I * ((-2 * Real.pi * u : ℝ) : ℂ))
  let chirp (t v : ℝ) : ℂ :=
    ∑ a : Fin n, phase ((a.val : ℝ) * v + t * (a.val : ℝ) ^ 2) * x a
  have phase_norm (u : ℝ) : ‖phase u‖ = 1 := by
    dsimp only [phase]
    rw [mul_comm]
    exact Complex.norm_exp_ofReal_mul_I _

  have phase_add (u v : ℝ) : phase (u + v) = phase u * phase v := by
    dsimp only [phase]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring

  have phase_nat_mul (u : ℝ) (m : ℕ) : phase ((m : ℝ) * u) = phase u ^ m := by
    dsimp only [phase]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring

  have phase_sub_le (u v : ℝ) : ‖phase u - phase v‖ ≤ 2 * Real.pi * |u - v| := by
    have he : phase u = phase (u - v) * phase v := by
      rw [← phase_add, sub_add_cancel]
    rw [he, ← sub_one_mul, norm_mul, phase_norm, mul_one]
    dsimp only [phase]
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_pos Real.pi_pos]

  have continuous_chirp (v : ℝ) :
      Continuous (fun t => chirp t v) := by
    dsimp only [chirp, phase]
    fun_prop

  have chirp_grid (j k : Fin ((n ^ 3 + n ^ 2 + 1 : ℕ))) :
      chirp ((j.val : ℝ) / ((n ^ 3 + n ^ 2 + 1 : ℕ) : ℝ)) ((k.val : ℝ) / ((n ^ 3 + n ^ 2 + 1 : ℕ) : ℝ)) =
        ∑ a : Fin n, phase (1 / ((n ^ 3 + n ^ 2 + 1 : ℕ) : ℝ)) ^
          (a.val * k.val + j.val * a.val ^ 2) * x a := by
    dsimp only [chirp]
    apply Finset.sum_congr rfl
    intro a _
    rw [← phase_nat_mul]
    congr 2
    push_cast
    ring

  have chirp_approx {t t₀ v v₀ : ℝ}
      (ht₀ : t₀ ≤ t) (ht : t - t₀ ≤ 1 / ((n ^ 3 + n ^ 2 + 1 : ℕ) : ℝ))
      (hv₀ : v₀ ≤ v) (hv : v - v₀ ≤ 1 / ((n ^ 3 + n ^ 2 + 1 : ℕ) : ℝ)) :
      Complex.normSq (chirp t v) ≤
        2 * Complex.normSq (chirp t₀ v₀) + 8 * Real.pi ^ 2 := by
    have hq : 0 < ((n ^ 3 + n ^ 2 + 1 : ℕ) : ℝ) := by positivity
    have hd : ‖chirp t v - chirp t₀ v₀‖ ≤ 2 * Real.pi := by
      dsimp only [chirp]
      rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _a : Fin n, 2 * Real.pi * (((n : ℝ) + (n : ℝ) ^ 2) / ((n ^ 3 + n ^ 2 + 1 : ℕ) : ℝ)) := by
          apply Finset.sum_le_sum
          intro a _
          have ha : (a.val : ℝ) ≤ n := by exact_mod_cast a.isLt.le
          have ha₀ : 0 ≤ (a.val : ℝ) := by positivity
          have hd₀ : 0 ≤ (a.val : ℝ) * (v - v₀) + (t - t₀) * (a.val : ℝ) ^ 2 :=
            add_nonneg (mul_nonneg ha₀ (sub_nonneg.mpr hv₀))
              (mul_nonneg (sub_nonneg.mpr ht₀) (sq_nonneg _))
          rw [← sub_mul, norm_mul]
          calc
            _ ≤ ‖phase ((a.val : ℝ) * v + t * (a.val : ℝ) ^ 2) -
                phase ((a.val : ℝ) * v₀ + t₀ * (a.val : ℝ) ^ 2)‖ * 1 := by
                  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
                  simpa only [hx] using PiLp.norm_apply_le (p := (2 : ENNReal)) x a
            _ ≤ 2 * Real.pi * |(a.val : ℝ) * v + t * (a.val : ℝ) ^ 2 -
                ((a.val : ℝ) * v₀ + t₀ * (a.val : ℝ) ^ 2)| := by
                  simpa only [mul_one] using phase_sub_le
                    ((a.val : ℝ) * v + t * (a.val : ℝ) ^ 2)
                    ((a.val : ℝ) * v₀ + t₀ * (a.val : ℝ) ^ 2)
            _ ≤ _ := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              rw [show (a.val : ℝ) * v + t * (a.val : ℝ) ^ 2 -
                ((a.val : ℝ) * v₀ + t₀ * (a.val : ℝ) ^ 2) =
                (a.val : ℝ) * (v - v₀) + (t - t₀) * (a.val : ℝ) ^ 2 by ring,
                abs_of_nonneg hd₀, add_div]
              have ha₂ : (a.val : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by gcongr
              have hr : 0 ≤ 1 / ((n ^ 3 + n ^ 2 + 1 : ℕ) : ℝ) := by positivity
              calc
                _ ≤ (n : ℝ) * (1 / ((n ^ 3 + n ^ 2 + 1 : ℕ) : ℝ)) +
                  (1 / ((n ^ 3 + n ^ 2 + 1 : ℕ) : ℝ)) * (n : ℝ) ^ 2 :=
                  add_le_add
                    (mul_le_mul ha hv (sub_nonneg.mpr hv₀) (by positivity))
                    (mul_le_mul ht ha₂ (sq_nonneg _) hr)
                _ = _ := by ring
        _ ≤ _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          calc
            _ = 2 * Real.pi * (((n : ℝ) ^ 3 + (n : ℝ) ^ 2) / ((n ^ 3 + n ^ 2 + 1 : ℕ) : ℝ)) := by ring
            _ ≤ 2 * Real.pi * 1 := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              apply (div_le_one hq).2
              push_cast
              linarith
            _ = _ := mul_one _
    rw [← Complex.sq_norm, ← Complex.sq_norm]
    have hnorm : ‖chirp t v‖ ≤ ‖chirp t₀ v₀‖ + 2 * Real.pi := by
      have := norm_add_le (chirp t v - chirp t₀ v₀) (chirp t₀ v₀)
      rw [sub_add_cancel] at this
      linarith
    calc
      _ ≤ (‖chirp t₀ v₀‖ + 2 * Real.pi) ^ 2 := by gcongr
      _ ≤ _ := by nlinarith [sq_nonneg (‖chirp t₀ v₀‖ - 2 * Real.pi)]

  let q := (n ^ 3 + n ^ 2 + 1 : ℕ)
  have hq : 0 < q := by dsimp [q]; positivity
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  have hNr : 0 < (N : ℝ) := by
    have : 0 < (n : ℝ) := by exact_mod_cast hn
    linarith
  let z (j : ℕ) : ℝ := (j : ℝ) / (q : ℝ)
  let v (k : Fin n) : ℝ := (k.val : ℝ) / (N : ℝ)
  have hn' : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, mem_univ _⟩
  have hq' : (Finset.univ : Finset (Fin q)).Nonempty := ⟨⟨0, hq⟩, mem_univ _⟩
  let f (t : ℝ) := Finset.univ.sup' hn' (fun k => Complex.normSq (chirp t (v k)))
  have cf : Continuous f := by
    apply Continuous.finset_sup'_apply
    intro k _
    exact Complex.continuous_normSq.comp (continuous_chirp (v k))
  have hform : (fun t : ℝ =>
      Finset.univ.sup' hn' (fun k => Complex.normSq
        (∑ a : Fin n, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
          Complex.ofReal ((a.val : ℝ) * (k.val : ℝ) / (N : ℝ) + t * (a.val : ℝ) ^ 2)) *
          x a))) = f := by
    funext t
    apply congrArg (Finset.univ.sup' hn')
    funext k
    congr 1
    dsimp only [chirp, phase, v]
    apply Finset.sum_congr rfl
    intro a _
    congr 2
    push_cast
    ring
  have heq := congrArg (fun g : ℝ → ℝ => ∫ t in (0 : ℝ)..1, g t) hform
  rw [heq]
  let sample (j : ℕ) (k : Fin q) := Complex.normSq (chirp (z j) (z k.val))
  choose σ hσ using fun j : Fin q => Finset.exists_mem_eq_sup' hq' (sample j.val)
  have hcell : ∀ j : Fin q, (∫ t in z j.val..z (j.val + 1), f t) ≤
      (2 * sample j.val (σ j) + 8 * Real.pi ^ 2) / (q : ℝ) := by
    intro j
    have hz : z j.val ≤ z (j.val + 1) := by dsimp [z]; gcongr; omega
    have hb : z (j.val + 1) - z j.val = 1 / (q : ℝ) := by
      dsimp [z]
      push_cast
      ring
    calc
      _ ≤ ∫ _t in z j.val..z (j.val + 1), 2 * sample j.val (σ j) + 8 * Real.pi ^ 2 := by
        apply intervalIntegral.integral_mono_on hz (cf.intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _)
        intro t ht
        apply (Finset.sup'_le_iff _ _).2
        intro k _
        have hv : v k < 1 := by
          have hk : (k.val : ℝ) < n := by exact_mod_cast k.isLt
          exact (div_lt_one hNr).2 (by linarith)
        obtain ⟨l, hl₀, hl⟩ := grid_floor hq (show 0 ≤ v k by dsimp [v]; positivity) hv
        have hh : sample j.val l ≤ sample j.val (σ j) := by
          rw [← (hσ j).2]
          exact Finset.le_sup' (sample j.val) (mem_univ l)
        have hp := chirp_approx ht.1 (show t - z j.val ≤ 1 / ((n ^ 3 + n ^ 2 + 1 : ℕ) : ℝ) by
          change t - z j.val ≤ 1 / (q : ℝ)
          linarith [ht.2]) hl₀ hl
        change Complex.normSq (chirp t (v k)) ≤ _
        change Complex.normSq (chirp t (v k)) ≤
          2 * sample j.val l + 8 * Real.pi ^ 2 at hp
        linarith
      _ = _ := by rw [intervalIntegral.integral_const, hb, smul_eq_mul]; ring
  have hsplit := intervalIntegral.sum_integral_adjacent_intervals
    (a := z) (n := q) (f := f) (μ := volume) fun j _ => cf.intervalIntegrable _ _
  have hsplit' : (∫ t in (0 : ℝ)..1, f t) =
      ∑ j : Fin q, ∫ t in z j.val..z (j.val + 1), f t := by
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => ∫ t in z j..z (j + 1), f t)]
    simpa [z, hqr.ne'] using hsplit.symm
  have hfinite : ∑ j : Fin q, sample j.val (σ j) ≤
      (q : ℝ) * (C * (1 + Real.log (n : ℝ))) := by
    refine (le_of_eq ?_).trans (hmatrix n hn x hx σ)
    exact Finset.sum_congr rfl fun j _ => congrArg Complex.normSq
      (chirp_grid j (σ j))
  have hlog : 0 ≤ Real.log (n : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn.ne'
  rw [hsplit']
  calc
    _ ≤ ∑ j : Fin q, (2 * sample j.val (σ j) + 8 * Real.pi ^ 2) / (q : ℝ) :=
      Finset.sum_le_sum (fun j _ => hcell j)
    _ = 2 * (∑ j : Fin q, sample j.val (σ j)) / (q : ℝ) + 8 * Real.pi ^ 2 := by
      simp only [add_div, Finset.sum_add_distrib, ← Finset.sum_div,
        ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    _ ≤ 2 * (C * (1 + Real.log (n : ℝ))) + 8 * Real.pi ^ 2 := by
      have := (div_le_iff₀ hqr).2
        (show 2 * (∑ j : Fin q, sample j.val (σ j)) ≤
          (2 * (C * (1 + Real.log (n : ℝ)))) * (q : ℝ) by linarith)
      linarith
    _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg Real.pi) hlog]

/-- The matrix estimate on times within (1/(dn)) of (b/d) for some
1 ≤ d ≤ (log₂ n)² + 1. -/
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0 < n →
    let q : ℕ := n ^ 3 + n ^ 2 + 1
    let ζ := Complex.exp (Complex.I * ((-2 * Real.pi * (1 / (q : ℝ)) : ℝ) : ℂ))
    let A := (Finset.univ : Finset (Fin q)).filter (fun j =>
      ∃ d : Fin (Nat.log 2 n ^ 2 + 1), ∃ b : Fin (d.val + 2),
        n * Nat.dist ((d.val + 1) * j.val) (b.val * q) ≤ q)
    ∀ (x : EuclideanSpace ℂ (Fin n)), ‖x‖ = 1 →
    ∀ σ : Fin q → Fin q,
      (∑ j ∈ A, Complex.normSq
        (∑ a : Fin n, ζ ^ (a.val * (σ j).val + j.val * a.val ^ 2) * x a)) ≤
        (q : ℝ) * (C * (1 + Real.log (n : ℝ)))

/-- The matrix estimate on the complementary set of times. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0 < n →
    let q : ℕ := n ^ 3 + n ^ 2 + 1
    let ζ := Complex.exp (Complex.I * ((-2 * Real.pi * (1 / (q : ℝ)) : ℝ) : ℂ))
    let A := (Finset.univ : Finset (Fin q)).filter (fun j =>
      ¬ ∃ d : Fin (Nat.log 2 n ^ 2 + 1), ∃ b : Fin (d.val + 2),
        n * Nat.dist ((d.val + 1) * j.val) (b.val * q) ≤ q)
    ∀ (x : EuclideanSpace ℂ (Fin n)), ‖x‖ = 1 →
    ∀ σ : Fin q → Fin q,
      (∑ j ∈ A, Complex.normSq
        (∑ a : Fin n, ζ ^ (a.val * (σ j).val + j.val * a.val ^ 2) * x a)) ≤
        (q : ℝ) * (C * (1 + Real.log (n : ℝ)))

theorem main : H1 → H2 → type_of% @OMA.S_mo_181220.main := by
  rintro ⟨C₁, hC₁, h₁⟩ ⟨C₂, hC₂, h₂⟩
  apply matrix_bound_implies_target
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, ?_⟩
  intro n hn
  dsimp only
  intro x hx σ
  let q := (n ^ 3 + n ^ 2 + 1 : ℕ)
  let major (j : Fin q) := ∃ d : Fin (Nat.log 2 n ^ 2 + 1), ∃ b : Fin (d.val + 2),
    n * Nat.dist ((d.val + 1) * j.val) (b.val * q) ≤ q
  let ζ := Complex.exp (Complex.I * ((-2 * Real.pi * (1 / (q : ℝ)) : ℝ) : ℂ))
  let f (j : Fin q) := Complex.normSq (∑ a : Fin n, ζ ^
    (a.val * (σ j).val + j.val * a.val ^ 2) * x a)
  have hadj := Finset.sum_filter_add_sum_filter_not (s := Finset.univ) major f
  change (∑ j, f j) ≤ _
  rw [← hadj]
  calc
    _ ≤ (q : ℝ) * (C₁ * (1 + Real.log (n : ℝ))) +
        (q : ℝ) * (C₂ * (1 + Real.log (n : ℝ))) :=
      add_le_add (h₁ n hn x hx σ) (h₂ n hn x hx σ)
    _ = _ := by ring

end

end OMA.R_mo_181220_R1
