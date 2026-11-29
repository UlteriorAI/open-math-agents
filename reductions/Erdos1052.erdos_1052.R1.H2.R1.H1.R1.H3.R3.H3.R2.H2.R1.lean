import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H3_R2
import Mathlib

/-!
# An explicit bound for the repeated primes in the three-free branch

For a unitary perfect number coprime to three, write S for its repeated odd
primes and k for their count. If the exponent of two is at least ten and
every prime in S exceeds k, then k is strictly below 2^50. The primes in
S up to 54k contribute more than 1/6 to the sum of reciprocals.

The reciprocal lower bound 5/27 and its signed Euler product are due to
@Saevarl (merged PR #71042). The proof below specializes that argument
using the simple-prime closure in @novnski's parent reduction #71402 and
the path estimates of @adammcarter. @Thunfischpirat's PR #87500 gives an
existential cardinality bound using Chebyshev. The four finite binomial
estimates below give the numerical cutoff and a finite choice of cores.
-/

open scoped BigOperators
open Nat

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H3_R2_H2_R1.Harmonic

private theorem one_sub_sum {ι : Type*} [DecidableEq ι] (S : Finset ι) (w : ι → ℝ)
    (hw : ∀ x ∈ S, 0 ≤ w x ∧ w x ≤ 1) :
    1 - ∑ x ∈ S, w x ≤ ∏ x ∈ S, (1-w x) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have h := hw a (by simp)
    have ht (x) (hx : x ∈ S) := hw x (Finset.mem_insert_of_mem hx)
    have hs : 0 ≤ ∑ x ∈ S, w x := Finset.sum_nonneg (fun x hx ↦ (ht x hx).1)
    rw [Finset.sum_insert ha,Finset.prod_insert ha]
    apply le_trans _ (mul_le_mul_of_nonneg_left (ih ht) (by linarith : 0 ≤ 1-w a))
    nlinarith [mul_nonneg h.1 hs]

theorem inverse_budget {ι : Type*} [DecidableEq ι] (S : Finset ι) (w : ι → ℝ)
    (hw : ∀ x ∈ S, 0 ≤ w x ∧ w x ≤ 1) (small : ∑ x ∈ S, w x < 1) :
    ∏ x ∈ S, (1-w x)⁻¹ ≤ (1-∑ x ∈ S, w x)⁻¹ := by
  rw [Finset.prod_inv_distrib]
  exact inv_anti₀ (by linarith) (one_sub_sum S w hw)

set_option maxHeartbeats 2500000 in
theorem nonMersenne_path_product {B L : Finset ℕ} (h3 : 3 ∉ B)
    (primes : ∀ p ∈ B, p.Prime) (large : ∀ r ∈ L, 1 < r)
    (source : ∀ p ∈ L, 2 ∣ p+1 ∧ p%3 = 1 ∧
      ∀ q, q.Prime → q ≠ 2 → q ∣ p+1 → q ∈ B)
    (nmp : ∀ p ∈ L, ∀ k : ℕ, p+1 ≠ 2^k)
    {H : ℝ} (mass : ∑ p ∈ B, (p:ℝ)⁻¹ = H) (small : H < 3/7) :
    ∏ p ∈ L, (((p:ℝ)+1)/(p-1)) ≤ (1-H)/(1-7*H/3) := by
  let signThree (n : ℕ) : ℝ := if n%3 = 0 then 0 else if n%3 = 1 then 1 else -1
  have sign_mul (m n : ℕ) : signThree (m*n) = signThree m * signThree n := by
    unfold signThree
    rw [Nat.mul_mod]
    have hm := Nat.mod_lt m (by decide : 0 < 3)
    have hn := Nat.mod_lt n (by decide : 0 < 3)
    interval_cases hm' : m % 3 <;> interval_cases hn' : n % 3 <;> norm_num
  let reciprocal : ℕ →* ℝ := {
    toFun := fun n ↦ (n:ℝ)⁻¹
    map_one' := by simp
    map_mul' := fun m n ↦ by simp [mul_comm] }
  let twisted : ℕ →* ℝ := {
    toFun := fun n ↦ signThree n * (n:ℝ)⁻¹
    map_one' := by norm_num [signThree]
    map_mul' := fun m n ↦ by simp [sign_mul]; ring }
  have reciprocal_lt {p : ℕ} (hp : p.Prime) : ‖reciprocal p‖ < 1 := by
    have h : (1:ℝ) < p := by exact_mod_cast hp.one_lt
    change ‖(p:ℝ)⁻¹‖ < 1
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ h
  have twisted_lt {p : ℕ} (hp : p.Prime) : ‖twisted p‖ < 1 := by
    have h := reciprocal_lt hp
    change ‖(p:ℝ)⁻¹‖ < 1 at h
    change ‖signThree p * (p:ℝ)⁻¹‖ < 1
    unfold signThree
    split_ifs <;> simp_all
  let euler (B : Finset ℕ) (f : ℕ →* ℝ) : ℝ :=
    ∏ p ∈ B with p.Prime, (1-f p)⁻¹
  have odd_part_mass (B : Finset ℕ) :
      HasSum (fun u : factoredNumbers B ↦ reciprocal u.val + (1/3:ℝ)*twisted u.val)
        (euler B reciprocal + (1/3:ℝ)*euler B twisted) := by
    have h := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
      (f := reciprocal) (fun hp ↦ reciprocal_lt hp) B).2
    have h' := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
      (f := twisted) (fun hp ↦ twisted_lt hp) B).2
    exact h.add (h'.mul_left _)
  let label (u i : ℕ) : ℕ := 2^(2*i+(if u%3=1 then 1 else 2))*u
  have label_eq {u : ℕ} (h : u%3 ≠ 0) (i : ℕ) :
      2/(label u i : ℝ) = (3/4:ℝ)*(reciprocal u + (1/3:ℝ)*twisted u)*(1/4:ℝ)^i := by
    unfold label
    push_cast
    change _ = (3/4:ℝ)*((u:ℝ)⁻¹ + (1/3:ℝ)*(signThree u * (u:ℝ)⁻¹))*(1/4:ℝ)^i
    have eqn : (2:ℝ)^(2*i) = 4^i := by rw [pow_mul]; norm_num
    by_cases h1 : u%3 = 1
    all_goals simp [h,h1,signThree,pow_add,eqn]
    all_goals ring
  have dyadic_mass (B : Finset ℕ) (h3 : 3 ∉ B) :
      HasSum (fun x : factoredNumbers B × ℕ ↦ 2/(label x.1.val x.2 : ℝ))
        (euler B reciprocal + (1/3:ℝ)*euler B twisted) := by
    have hg : HasSum (fun i : ℕ ↦ (1/4:ℝ)^i) (4/3:ℝ) := by
      have g := hasSum_geometric_of_norm_lt_one (ξ := (1/4:ℝ)) (by norm_num)
      norm_num at g ⊢
      exact g
    have h := (odd_part_mass B).mul_left (3/4:ℝ)
    have H := h.mul hg (summable_mul_of_summable_norm h.summable.norm hg.summable.norm)
    rw [show (3/4:ℝ)*(euler B reciprocal + (1/3:ℝ)*euler B twisted)*(4/3) =
      euler B reciprocal + (1/3:ℝ)*euler B twisted by ring] at H
    apply H.congr_fun
    intro ⟨u,i⟩
    apply label_eq
    intro hu
    apply h3
    exact (Nat.mem_factoredNumbers.mp u.property).2 _ (Nat.mem_primeFactorsList'.mpr
      ⟨Nat.prime_three, Nat.dvd_of_mod_eq_zero hu, Nat.ne_zero_of_mem_factoredNumbers u.property⟩)
  have nonMersenne_mass (B : Finset ℕ) (h3 : 3 ∉ B) :
      HasSum (fun x : factoredNumbers B × ℕ ↦
        if x.1.val = 1 then 0 else 2/(label x.1.val x.2 : ℝ))
        (euler B reciprocal + (1/3:ℝ)*euler B twisted - 4/3) := by
    classical
    let one : factoredNumbers B := ⟨1,by simp [Nat.mem_factoredNumbers]⟩
    have atOne : HasSum (fun u : factoredNumbers B ↦ if u.val = 1 then (1:ℝ) else 0) 1 := by
      refine (hasSum_ite_eq one (1:ℝ)).congr_fun (fun u ↦ ?_)
      have iff : u.val = 1 ↔ u = one := ⟨fun h ↦ Subtype.ext (show u.val = one.val from h),fun h ↦ h ▸ rfl⟩
      simp only [iff]
    have g := hasSum_geometric_of_norm_lt_one (ξ := (1/4:ℝ)) (by norm_num)
    have hg : HasSum (fun i : ℕ ↦ (1/4:ℝ)^i) (4/3:ℝ) := by
      norm_num at g ⊢
      exact g
    have row := atOne.mul hg (summable_mul_of_summable_norm atOne.summable.norm hg.summable.norm)
    rw [one_mul] at row
    refine ((dyadic_mass B h3).sub row).congr_fun (fun x ↦ ?_)
    by_cases h : x.1.val = 1
    · simp only [h,if_pos,one_mul]
      rw [label_eq (by decide : 1%3 ≠ 0)]
      norm_num [reciprocal,twisted,signThree]
    · simp [h]
  have euler_twisted_le (B : Finset ℕ) : euler B twisted ≤ euler B reciprocal := by
    apply Finset.prod_le_prod
    · intro p hp
      have h := (le_abs_self _).trans_lt (twisted_lt (Finset.mem_filter.mp hp).2)
      exact inv_nonneg.mpr (by linarith)
    · intro p hp
      have h := (le_abs_self _).trans_lt (reciprocal_lt (Finset.mem_filter.mp hp).2)
      apply inv_anti₀ (by linarith)
      apply sub_le_sub_left
      change signThree p*(p:ℝ)⁻¹ ≤ (p:ℝ)⁻¹
      have hs : signThree p ≤ 1 := by unfold signThree; split_ifs <;> norm_num
      simpa using mul_le_mul_of_nonneg_right hs (by positivity : (0:ℝ) ≤ (p:ℝ)⁻¹)
  have even_pow_mod_three (i : ℕ) : (2:ℕ)^(2*i)%3 = 1 := by
    induction i with
    | zero => decide
    | succ i ih =>
      rw [Nat.mul_succ, pow_add, Nat.mul_mod, ih]
      decide
  have exists_label {p : ℕ} {B : Finset ℕ} (two : 2 ∣ p+1) (res : p%3 = 1)
      (parents : ∀ q, q.Prime → q ≠ 2 → q ∣ p+1 → q ∈ B) :
      ∃ x : factoredNumbers B × ℕ, label x.1.val x.2 = p+1 := by
    obtain ⟨k,u,odd,eqn⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : p+1 ≠ 0)
    have un : u ≠ 0 := by rintro rfl; simp at eqn
    have ud : u ∣ p+1 := eqn ▸ dvd_mul_left _ _
    have support : u ∈ factoredNumbers B := by
      refine Nat.mem_factoredNumbers.mpr ⟨un,fun q hq ↦ ?_⟩
      obtain ⟨pq,dq,-⟩ := Nat.mem_primeFactorsList'.mp hq
      apply parents q pq _ (dq.trans ud)
      rintro rfl
      exact odd.not_two_dvd_nat dq
    have kpos : k ≠ 0 := by
      rintro rfl
      simp at eqn
      exact odd.not_two_dvd_nat (eqn ▸ two)
    have rem : (2^k*u)%3 = 2 := by omega
    have hu := Nat.mod_lt u (by decide : 0 < 3)
    by_cases he : k%2=0
    · have ke : k = 2*(k/2) := by omega
      rw [ke, Nat.mul_mod, even_pow_mod_three] at rem
      simp at rem
      refine ⟨(⟨u,support⟩,k/2-1),?_⟩
      have h1 : u%3 ≠ 1 := by omega
      change label u (k/2-1) = p+1
      simp only [label,if_neg h1]
      rw [show 2*(k/2-1)+2=k by omega,← eqn]
    · have ke : k = 2*(k/2)+1 := by omega
      have ep : 2^k%3 = 2 := by
        rw [ke,pow_succ,Nat.mul_mod,even_pow_mod_three]
      rw [Nat.mul_mod,ep] at rem
      have h1 : u%3=1 := by omega
      refine ⟨(⟨u,support⟩,k/2),?_⟩
      change label u (k/2) = p+1
      simp only [label,if_pos h1,←ke,←eqn]
  have compare_labels {B L : Finset ℕ} (cost : factoredNumbers B × ℕ → ℝ)
      {total : ℝ} (series : HasSum cost total) (hn : ∀ x, 0 ≤ cost x)
      (ex : ∀ p : ↥L, ∃ x : factoredNumbers B × ℕ,
        label x.1.val x.2 = p.val+1 ∧ cost x = (2:ℝ)/(p.val+1)) :
      ∑ p ∈ L, (2:ℝ)/(p+1) ≤ total := by
    classical
    choose f hf hc using ex
    have inj : Function.Injective f := by
      intro i j hij
      have h1 := hf i
      rw [hij,hf j] at h1
      apply Subtype.ext
      omega
    let S := L.attach.image f
    have upper : ∑ x ∈ S, cost x ≤ total := by
      rw [← series.tsum_eq]
      exact series.summable.sum_le_tsum _ (fun x _ ↦ hn x)
    rw [← Finset.sum_attach L (fun p : ℕ ↦ (2:ℝ)/(p+1))]
    apply le_trans _ upper
    dsimp [S]
    rw [Finset.sum_image inj.injOn]
    exact le_of_eq (Finset.sum_congr rfl fun p _ ↦ (hc p).symm)
  have finite_nonMersenne_mass {B L : Finset ℕ} (h3 : 3 ∉ B)
      (source : ∀ p ∈ L, 2 ∣ p+1 ∧ p%3 = 1 ∧
        ∀ q, q.Prime → q ≠ 2 → q ∣ p+1 → q ∈ B)
      (nmp : ∀ p ∈ L, ∀ k : ℕ, p+1 ≠ 2^k) :
      ∑ p ∈ L, (2:ℝ)/(p+1) ≤ (4/3:ℝ)*(euler B reciprocal-1) := by
    have h := euler_twisted_le B
    apply le_trans _ (show euler B reciprocal+1/3*euler B twisted-4/3 ≤ _ by linarith)
    apply compare_labels _ (nonMersenne_mass B h3) (fun x ↦ by split_ifs <;> positivity)
    intro p
    obtain ⟨x,hx⟩ := exists_label (source p p.property).1 (source p p.property).2.1
      (source p p.property).2.2
    have hn : x.1.val ≠ 1 := by
      intro eq
      apply nmp p p.property (2*x.2+1)
      simpa [label,eq] using hx.symm
    exact ⟨x,hx,by simp [hx,hn]⟩
  have euler_budget {B : Finset ℕ} (primes : ∀ p ∈ B, p.Prime)
      (small : ∑ p ∈ B, (p:ℝ)⁻¹ < 1) :
      euler B reciprocal ≤ (1-∑ p ∈ B, (p:ℝ)⁻¹)⁻¹ := by
    unfold euler
    rw [Finset.filter_true_of_mem primes]
    apply inverse_budget B (fun p ↦ (p:ℝ)⁻¹) _ small
    intro p hp
    have h : (1:ℝ) < p := by exact_mod_cast (primes p hp).one_lt
    exact ⟨by positivity,(inv_lt_one_of_one_lt₀ h).le⟩
  have ub := euler_budget primes (show ∑ p ∈ B, (p:ℝ)⁻¹ < 1 by rw [mass]; linarith)
  rw [mass] at ub
  have h := finite_nonMersenne_mass h3 source nmp
  have bound : ∑ p ∈ L, (2:ℝ)/(p+1) ≤ (4/3)*(H/(1-H)) := by
    apply h.trans
    have eqn : (1-H)⁻¹-1 = H/(1-H) := by
      field_simp [show 1-H ≠ 0 by linarith]; ring
    rw [← eqn]
    linarith
  have sub : (4/3:ℝ)*(H/(1-H)) < 1 := by
    rw [← mul_div_assoc,div_lt_iff₀ (by linarith)]; linarith
  have budget := inverse_budget L (fun p : ℕ ↦ (2:ℝ)/(p+1))
    (by intro x hx; have hp : (1:ℝ)<x := by exact_mod_cast large x hx
        exact ⟨by positivity,(div_le_iff₀ (by linarith)).mpr (by linarith)⟩) (bound.trans_lt sub)
  calc
    _ = ∏ p ∈ L, (1-(2:ℝ)/(p+1))⁻¹ := by
      apply Finset.prod_congr rfl
      intro p hp
      have hp' : (1:ℝ)<p := by exact_mod_cast large p hp
      rw [one_sub_div (by linarith)]
      field_simp [show (p:ℝ)-1 ≠ 0 by linarith, show (p:ℝ)+1-2 ≠ 0 by linarith]
      ring
    _ ≤ _ := budget
    _ ≤ (1-(4/3:ℝ)*(H/(1-H)))⁻¹ := inv_anti₀ (by linarith) (by linarith)
    _ = _ := by
      rw [← mul_div_assoc,one_sub_div (by linarith),inv_div]
      congr 1
      ring

theorem repeated_power_product {B : Finset ℕ} {e : ℕ → ℕ}
    (primes : ∀ p ∈ B, p.Prime) (repeated : ∀ p ∈ B, 2 ≤ e p)
    {H : ℝ} (mass : ∑ p ∈ B, (p:ℝ)⁻¹ = H) (small : H < 1) :
    ∏ p ∈ B, (1+((p:ℝ)^e p)⁻¹) ≤ (1-H^2)⁻¹ := by
  let v := fun p : ℕ ↦ ((p:ℝ)^e p)⁻¹
  have pos (p : ℕ) : 0 ≤ v p := by dsimp [v]; positivity
  have hH : 0 ≤ H := mass ▸ Finset.sum_nonneg (fun _ _ ↦ by positivity)
  have little : H^2 < 1 := by nlinarith [mul_pos (show 0 < 1-H by linarith) (show 0 < 1+H by linarith)]
  have bnd : ∑ p ∈ B, v p ≤ H^2 := by
    calc
      _ ≤ ∑ p ∈ B, (p:ℝ)⁻¹*H := by
        apply Finset.sum_le_sum
        intro p hp
        have hp' : (1:ℝ)<p := by exact_mod_cast (primes p hp).one_lt
        have single : (p:ℝ)⁻¹ ≤ H := by
          rw [← mass]
          exact Finset.single_le_sum (fun (i : ℕ) _ ↦ (show (0:ℝ) ≤ (i:ℝ)⁻¹ by positivity)) hp
        calc
          v p ≤ ((p:ℝ)^2)⁻¹ := inv_anti₀ (by positivity)
            (pow_le_pow_right₀ hp'.le (repeated p hp))
          _ = (p:ℝ)⁻¹*(p:ℝ)⁻¹ := by rw [pow_two,mul_inv_rev]
          _ ≤ _ := mul_le_mul_of_nonneg_left single (by positivity)
      _ = _ := by rw [← Finset.sum_mul,mass,pow_two]
  have each (p : ℕ) (hp : p ∈ B) : v p < 1 :=
    (Finset.single_le_sum (fun i _ ↦ pos i) hp).trans_lt (bnd.trans_lt little)
  calc
    _ ≤ ∏ p ∈ B, (1-v p)⁻¹ := by
      apply Finset.prod_le_prod (fun _ _ ↦ by positivity)
      intro p hp
      change 1+v p ≤ (1-v p)⁻¹
      rw [← one_div, le_div_iff₀ (by linarith [each p hp])]
      nlinarith [sq_nonneg (v p)]
    _ ≤ _ := inverse_budget B v (fun p hp ↦ ⟨pos p,(each p hp).le⟩) (bnd.trans_lt little)
    _ ≤ _ := inv_anti₀ (by linarith) (by linarith)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (master_gen mersenne_bound B_anti one_add_le_B two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (kernel_balance)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H3_R2 (simple_facts)

set_option maxHeartbeats 2500000 in
/-- The repeated-prime reciprocal estimate of PR #71042, in the present branch. -/
theorem missing_three {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (absent : ¬3 ∣ n) (ha : 10 ≤ padicValNat 2 n)
    (spec : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) :
    5/27 < ∑ p ∈ S, (p:ℝ)⁻¹ := by
  classical
  let cap (p : ℕ) : ℚ :=
    if p = 3 then 1
    else if p = 7 then 64/51
    else if p = 13 then (14/13)*(104/102)
    else if p = 31 then 256/243
    else if p = 61 then (62/61)*(488/486)
    else ((p:ℚ)+1)/(p-1)
  have special {p} (h : cap p ≠ ((p:ℚ)+1)/(p-1)) :
      p=3 ∨ p=7 ∨ p=13 ∨ p=31 ∨ p=61 := by
    by_contra hn
    push Not at hn
    simp [cap,hn.1,hn.2.1,hn.2.2.1,hn.2.2.2.1,hn.2.2.2.2] at h
  have bounds {p : ℕ} (hp : 2 ≤ p) (h3 : p ≠ 3) :
      1+1/(p:ℚ) ≤ cap p ∧ cap p ≤ ((p:ℚ)+1)/(p-1) := by
    by_cases h : cap p = ((p:ℚ)+1)/(p-1)
    · rw [h]; exact ⟨one_add_le_B hp,le_rfl⟩
    rcases special h with rfl | rfl | rfl | rfl | rfl
    · exact (h3 rfl).elim
    all_goals norm_num [cap]
  have step_cut {c p T : ℕ}
      (ht : 2 ≤ T) (big : T ≤ p) (bound : cap p ≤ ((p:ℚ)+1)/(p-1))
      (num : (1+1/(c:ℚ))*(((T:ℚ)+1)/(T-1)) ≤ cap c) :
      (1+1/(c:ℚ))*cap p ≤ cap c :=
    (mul_le_mul_of_nonneg_left (bound.trans (B_anti ht big)) (by positivity)).trans num
  have weight_step {p c : ℕ} (prime : p.Prime) (odd : p%2=1)
      (mod3 : p%3=1) (allow : p ≠ 3) (dvd : c ∣ p+1)
      (spec : cap c ≠ ((c:ℚ)+1)/(c-1)) :
      (1+1/(c:ℚ))*cap p ≤ cap c := by
    have up := (bounds prime.two_le allow).2
    rcases special spec with rfl | rfl | rfl | rfl | rfl
    · omega
    · by_cases h : p=13
      · subst p; norm_num [cap]
      · apply step_cut (T := 55) (by decide) (by omega) up
        norm_num [cap]
    · have ne : p ≠ 25 := by rintro rfl; norm_num at prime
      apply step_cut (T := 103) (by decide) (by omega) up
      norm_num [cap]
    · by_cases h : p=61
      · subst p; norm_num [cap]
      · apply step_cut (T := 247) (by decide) (by omega) up
        norm_num [cap]
    · have ne : p ≠ 121 := by rintro rfl; norm_num at prime
      apply step_cut (T := 487) (by decide) (by omega) up
      norm_num [cap]

  have leaf_bound {P B : Finset ℕ} {m K K' : ℕ}
      (pr : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (bp : ∀ p ∈ B, p.Prime)
      (b3 : 3 ∉ B) (mod3 : ∀ p ∈ P, p%3=1) (no3 : 3 ∉ P)
      (factors : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ B) (pos : 0 < K)
      (bal : (2^m+1)*K'*∏ p ∈ P, (p+1) = 2^(m+1)*K*∏ p ∈ P,p)
      {H : ℝ} (mass : ∑ q ∈ B, (q:ℝ)⁻¹=H) (small : H < 3/7) :
      (2:ℝ) ≤ (1+1/(2:ℝ)^m)*((K':ℝ)/K)*((168/125)*((1-H)/(1-7*H/3))) := by
    have hb {p : ℕ} (hp : p ∈ P) := bounds (pr p hp).1.two_le (fun e ↦ no3 (e ▸ hp))
    obtain ⟨L,sub,source,upper⟩ := master_gen pr factors pos bal cap
      (fun _ hp ↦ hb hp) (fun p hp c _ hd _ hne ↦
        weight_step (pr p hp).1 (Nat.odd_iff.mp ((pr p hp).1.odd_of_ne_two (pr p hp).2))
          (mod3 p hp) (fun e ↦ no3 (e ▸ hp)) hd hne)
    let isM := fun p : ℕ ↦ ∃ k : ℕ, p+1=2^k
    let M := L.filter isM
    let T := L.filter (fun p ↦ ¬isM p)
    have ms {p} (hp : p ∈ M) : p ∈ L := (Finset.mem_filter.mp hp).1
    have ts {p} (hp : p ∈ T) : p ∈ L := (Finset.mem_filter.mp hp).1
    have mp := mersenne_bound cap M (fun p hp ↦ (pr p (sub (ms hp))).1)
      (fun _ hp ↦ (Finset.mem_filter.mp hp).2)
      (fun _ hp ↦ ⟨lt_of_lt_of_le (by positivity) (hb (sub (ms hp))).1,(hb (sub (ms hp))).2⟩)
      (by norm_num [cap])
    have mup : (∏ p ∈ M, cap p : ℚ) ≤ (168/125) := by
      apply mp.trans
      norm_num [cap]
    have tu := nonMersenne_path_product b3 bp
      (L := T) (fun p hp ↦ (pr p (sub (ts hp))).1.one_lt)
      (fun p hp ↦ by
        have pm := pr p (sub (ts hp))
        have odd := Nat.odd_iff.mp (pm.1.odd_of_ne_two pm.2)
        exact ⟨by omega,mod3 p (sub (ts hp)),source p (ts hp)⟩)
      (fun _ hp k he ↦ (Finset.mem_filter.mp hp).2 ⟨k,he⟩) mass small
    have tup : ∏ p ∈ T, ((cap p:ℚ):ℝ) ≤ (1-H)/(1-7*H/3) := by
      apply le_trans _ tu
      apply Finset.prod_le_prod
      · intro p hp
        exact_mod_cast (le_trans (by positivity : (0:ℚ) ≤ 1+1/(p:ℚ)) (hb (sub (ts hp))).1)
      · intro p hp
        exact_mod_cast (hb (sub (ts hp))).2
    have mreal : ∏ p ∈ M, ((cap p:ℚ):ℝ) ≤ 168/125 := by
      have mr := (Rat.cast_le (K := ℝ)).mpr mup
      norm_num [Rat.cast_prod] at mr ⊢
      exact mr
    have split := Finset.prod_filter_mul_prod_filter_not L isM (fun p ↦ ((cap p:ℚ):ℝ))
    have lp : ∏ p ∈ L, ((cap p:ℚ):ℝ) ≤ (168/125)*((1-H)/(1-7*H/3)) := by
      rw [←split]
      apply mul_le_mul mreal tup
      · apply Finset.prod_nonneg
        intro p hp
        exact_mod_cast (le_trans (by positivity : (0:ℚ) ≤ 1+1/(p:ℚ)) (hb (sub (ts hp))).1)
      · norm_num
    have u : (2:ℝ) ≤ (1+1/(2:ℝ)^m)*((K':ℝ)/K)*∏ p ∈ L, ((cap p:ℚ):ℝ) := by
      have ur := (Rat.cast_le (K := ℝ)).mpr upper
      push_cast at ur
      exact ur
    exact u.trans (mul_le_mul_of_nonneg_left lp (by positivity))

  let P := (n.primeFactors.erase 2).filter (fun p ↦ p ∉ S)
  have hn := h.2.ne'
  have smem {p : ℕ} (hp : p ∈ S) : p ∈ n.primeFactors.erase 2 := by
    obtain ⟨pr,ne,dv⟩ := (spec p).mp hp
    exact Finset.mem_erase.mpr ⟨ne,Nat.mem_primeFactors.mpr
      ⟨pr,(dvd_pow_self p (by decide : 2≠0)).trans dv,hn⟩⟩
  have ps (p : ℕ) (hp : p ∈ P) : p.Prime ∧ p ≠ 2 := by
    have pf := (Finset.mem_filter.mp hp).1
    exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase pf), Finset.ne_of_mem_erase pf⟩
  have s3 : 3 ∉ S := fun hp ↦ absent (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (smem hp)))
  have p3 : 3 ∉ P := fun hp ↦ absent (Nat.dvd_of_mem_primeFactors
    (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1))
  have simple (p : ℕ) (hp : p ∈ n.primeFactors) (ne : p ≠ 2) (out : p ∉ S) :
      n.factorization p = 1 := by
    have pr := Nat.prime_of_mem_primeFactors hp
    have pos := pr.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
    have no : ¬ 2 ≤ n.factorization p := fun e ↦ out ((spec p).mpr
      ⟨pr,ne,(pr.pow_dvd_iff_le_factorization hn).mpr e⟩)
    omega
  have closed := (simple_facts h spec (two_dvd_of_isUnitaryPerfect h)).2.1
  have mod3 (p : ℕ) (hp : p ∈ P) : p%3 = 1 := by
    obtain ⟨mem,out⟩ := Finset.mem_filter.mp hp
    have pf := Finset.mem_of_mem_erase mem
    have h0 : ¬ 3 ∣ p := fun dv ↦ absent (dv.trans (Nat.dvd_of_mem_primeFactors pf))
    have h2 : ¬ 3 ∣ p+1 := fun dv ↦ absent (Nat.dvd_of_mem_primeFactors
      (closed 3 Nat.prime_three (by decide) s3 p pf (ps p hp).2 out dv))
    omega
  let H := ∑ p ∈ S, (p:ℝ)⁻¹
  by_contra! small
  change H ≤ 5/27 at small
  have h0 : 0 ≤ H := Finset.sum_nonneg (fun p _ ↦ by positivity)
  let K := ∏ p ∈ S, p^n.factorization p
  let K' := ∏ p ∈ S, (1+p^n.factorization p)
  have eqS : (n.primeFactors.erase 2).filter (fun p ↦ p ∈ S) = S := by
    ext p
    exact ⟨fun hp ↦ (Finset.mem_filter.mp hp).2,fun hp ↦ Finset.mem_filter.mpr ⟨smem hp,hp⟩⟩
  have bal := kernel_balance (N := S) h (two_dvd_of_isUnitaryPerfect h) simple
  rw [eqS] at bal
  have prime (p : ℕ) (hp : p ∈ S) := ((spec p).mp hp).1
  have factors (c : ℕ) (hc : c.Prime) (hd : c ∣ K) : c ∈ S := by
    obtain ⟨p,hp,hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp hd
    rwa [(Nat.prime_dvd_prime_iff_eq hc (prime p hp)).mp (hc.dvd_of_dvd_pow hcp)]
  have pos : 0 < K := Finset.prod_pos (fun p hp ↦ pow_pos (prime p hp).pos _)
  have bound := leaf_bound (P := P) (K' := K') ps prime s3 mod3 p3 factors pos bal
    (H := H) rfl (by linarith)
  have budget := repeated_power_product (B := S) (e := n.factorization) prime
    (fun p hp ↦ ((prime p hp).pow_dvd_iff_le_factorization hn).mp ((spec p).mp hp).2.2)
    (H := H) rfl (by linarith)
  have ratio : (K':ℝ)/K = ∏ p ∈ S, (1+((p:ℝ)^n.factorization p)⁻¹) := by
    dsimp [K,K']
    push_cast
    rw [←Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hp' : (0:ℝ)<p := by exact_mod_cast (prime p hp).pos
    field_simp; ring
  rw [ratio] at bound
  have den : 0 < 1-7*H/3 := by linarith
  have one : 0 < 1-H := by linarith
  have posF : 0 ≤ (168/125:ℝ)*((1-H)/(1-7*H/3)) := by positivity
  have dyadic := one_div_le_one_div_of_le (by positivity : (0:ℝ) < 2^10)
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show 10 ≤ n.factorization 2 by rwa [Nat.factorization_def n Nat.prime_two]))
  have seed : 1+1/(2:ℝ)^n.factorization 2 ≤ 1+1/(2:ℝ)^10 := by linarith
  have coeff := mul_le_mul seed budget
    (Finset.prod_nonneg (fun (p : ℕ) (_ : p ∈ S) ↦ by positivity)) (by positivity)
  have u := bound.trans (mul_le_mul_of_nonneg_right coeff posF)
  have eq : (1+1/(2:ℝ)^10)*(1-H^2)⁻¹*((168/125)*((1-H)/(1-7*H/3))) =
      ((1+1/(2:ℝ)^10)*(168/125))/((1+H)*(1-7*H/3)) := by
    rw [show 1-H^2=(1-H)*(1+H) by ring]
    field_simp [one.ne',den.ne',show 1+H≠0 by linarith]
  rw [eq] at u
  have key := (le_div_iff₀ (mul_pos (by linarith) den)).mp u
  have mono : (1+(5/27:ℝ))*(1-7*(5/27)/3) ≤ (1+H)*(1-7*H/3) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr small) (show 0 ≤ 4+7*(5/27+H) by linarith)]
  norm_num at key mono
  linarith

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H3_R2_H2_R1.Harmonic

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H3_R2_H2_R1

/-- Every prime from (m,2m] contributes a factor to the central binomial coefficient. -/
private theorem band_count {m : ℕ} {T : Finset ℕ} (lower : 2^50 ≤ m)
    (members : ∀ p ∈ T, p.Prime ∧ m < p ∧ p ≤ m+m) :
    50*T.card ≤ m+m := by
  let I := (Finset.Ico (m+1) (m+m+1)).filter Nat.Prime
  have sub : T ⊆ I := by
    intro p hp
    obtain ⟨prime,lo,hi⟩ := members p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega,by omega⟩,prime⟩
  have cap : ∏ p ∈ I, p ≤ (m+m).choose m := by
    have h := primorial_add_le (m := m) (n := m) le_rfl
    rw [primorial_add] at h
    exact Nat.le_of_mul_le_mul_left h (primorial_pos m)
  have h : (2:ℕ)^(50*T.card) ≤ 2^(m+m) := calc
    _ = ∏ _p ∈ T, (2:ℕ)^50 := by rw [Finset.prod_const, ← pow_mul]
    _ ≤ ∏ p ∈ T, p := Finset.prod_le_prod' (fun p hp ↦ lower.trans (members p hp).2.1.le)
    _ ≤ ∏ p ∈ I, p := Finset.prod_le_prod_of_subset_of_one_le' sub
      (fun p hp _ ↦ (Finset.mem_filter.mp hp).2.one_lt.le)
    _ ≤ (m+m).choose m := cap
    _ ≤ _ := Nat.choose_le_two_pow _ _
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

/-- A set of k primes above k with harmonic sum greater than 5/27 has k < 2^50. -/
theorem cardinal_lt {S : Finset ℕ} (primes : ∀ p ∈ S, p.Prime)
    (large : ∀ p ∈ S, S.card < p) (mass : 5/27 < ∑ p ∈ S, (p:ℝ)⁻¹) :
    S.card < 2^50 := by
  classical
  by_contra! hi
  let k := S.card
  have kl : 2^50 ≤ k := hi
  have kp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  let B (m : ℕ) := S.filter (fun p ↦ m < p ∧ p ≤ m+m)
  have count (m : ℕ) (hm : k ≤ m) : 50*((B m).card:ℝ) ≤ m+m := by
    exact_mod_cast band_count (T := B m) (kl.trans hm) (fun p hp ↦
      ⟨primes p (Finset.mem_filter.mp hp).1,(Finset.mem_filter.mp hp).2⟩)
  -- After the baseline 1/(16k), the four bands cost at most 15, 7, 3 and 1
  -- additional units of 1/(16k) per prime.
  let w (m p : ℕ) (v : ℝ) := if m < p ∧ p ≤ m+m then v else 0
  have nn (m p : ℕ) (v : ℝ) (hv : 0 ≤ v) : 0 ≤ w m p v := by dsimp [w]; split_ifs <;> positivity
  have cost (p : ℕ) (hp : p ∈ S) : (16*(k:ℝ))*(p:ℝ)⁻¹ ≤
      1 + w k p 15 + w (2*k) p 7 + w (4*k) p 3 + w (8*k) p 1 := by
    have hkp : k < p := large p hp
    have pos : (0:ℝ) < p := by exact_mod_cast (primes p hp).pos
    rw [← div_eq_mul_inv]
    by_cases h2 : p ≤ 2*k
    · have e : w k p 15 = 15 := if_pos ⟨hkp,by omega⟩
      have b : 16*(k:ℝ)/p ≤ 16 := (div_le_iff₀ pos).mpr (by linarith [show (k:ℝ) ≤ p by exact_mod_cast hkp.le])
      linarith [nn (2*k) p 7 (by norm_num),nn (4*k) p 3 (by norm_num),nn (8*k) p 1 (by norm_num)]
    by_cases h4 : p ≤ 4*k
    · have e : w (2*k) p 7 = 7 := if_pos ⟨by omega,by omega⟩
      have b : 16*(k:ℝ)/p ≤ 8 := (div_le_iff₀ pos).mpr (by linarith [show 2*(k:ℝ) ≤ p by exact_mod_cast (by omega : 2*k ≤ p)])
      linarith [nn k p 15 (by norm_num),nn (4*k) p 3 (by norm_num),nn (8*k) p 1 (by norm_num)]
    by_cases h8 : p ≤ 8*k
    · have e : w (4*k) p 3 = 3 := if_pos ⟨by omega,by omega⟩
      have b : 16*(k:ℝ)/p ≤ 4 := (div_le_iff₀ pos).mpr (by linarith [show 4*(k:ℝ) ≤ p by exact_mod_cast (by omega : 4*k ≤ p)])
      linarith [nn k p 15 (by norm_num),nn (2*k) p 7 (by norm_num),nn (8*k) p 1 (by norm_num)]
    by_cases h16 : p ≤ 16*k
    · have e : w (8*k) p 1 = 1 := if_pos ⟨by omega,by omega⟩
      have b : 16*(k:ℝ)/p ≤ 2 := (div_le_iff₀ pos).mpr (by linarith [show 8*(k:ℝ) ≤ p by exact_mod_cast (by omega : 8*k ≤ p)])
      linarith [nn k p 15 (by norm_num),nn (2*k) p 7 (by norm_num),nn (4*k) p 3 (by norm_num)]
    have b : 16*(k:ℝ)/p ≤ 1 := (div_le_iff₀ pos).mpr (by linarith [show 16*(k:ℝ) ≤ p by exact_mod_cast (by omega : 16*k ≤ p)])
    linarith [nn k p 15 (by norm_num),nn (2*k) p 7 (by norm_num),nn (4*k) p 3 (by norm_num),nn (8*k) p 1 (by norm_num)]
  have sumw (m : ℕ) (v : ℝ) : ∑ p ∈ S, w m p v = ((B m).card:ℝ)*v := by
    simp [w,B,← Finset.sum_filter,nsmul_eq_mul]
  have total := Finset.sum_le_sum cost
  rw [← Finset.mul_sum] at total
  simp only [Finset.sum_add_distrib,sumw,Finset.sum_const,nsmul_eq_mul,mul_one] at total
  -- The band counts give the upper bound 148/800 = 37/200 < 5/27.
  have b1 := count k le_rfl
  have b2 := count (2*k) (by omega)
  have b4 := count (4*k) (by omega)
  have b8 := count (8*k) (by omega)
  push_cast at b2 b4 b8
  change 16*(k:ℝ)*(∑ p ∈ S, (p:ℝ)⁻¹) ≤ (k:ℝ) + ((B k).card:ℝ)*15 +
    ((B (2*k)).card:ℝ)*7 + ((B (4*k)).card:ℝ)*3 + ((B (8*k)).card:ℝ) at total
  linarith [mul_lt_mul_of_pos_left mass (show 0 < 16*(k:ℝ) by positivity)]

/-- Discarding the primes above 54k costs at most 1/54 in reciprocal sum. -/
theorem core_mass {S : Finset ℕ} (hk : 0 < S.card)
    (mass : 5/27 < ∑ p ∈ S, (p:ℝ)⁻¹) :
    1/6 < ∑ p ∈ S.filter (fun p ↦ p ≤ 54*S.card), (p:ℝ)⁻¹ := by
  have kpos : (0:ℝ) < S.card := by exact_mod_cast hk
  let U := S.filter (fun p ↦ ¬p ≤ 54*S.card)
  have tail : ∑ p ∈ U, (p:ℝ)⁻¹ ≤ 1/54 := calc
    _ ≤ ∑ _p ∈ U, (54*(S.card:ℝ))⁻¹ := by
      apply Finset.sum_le_sum
      intro p hp
      have size : 54*S.card ≤ p := by have := (Finset.mem_filter.mp hp).2; omega
      exact inv_anti₀ (by positivity) (by exact_mod_cast size)
    _ ≤ (S.card:ℝ)*(54*(S.card:ℝ))⁻¹ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.card_filter_le ..)) (by positivity)
    _ = _ := by field_simp
  have split := Finset.sum_filter_add_sum_filter_not S (fun p ↦ p ≤ 54*S.card) (fun p ↦ (p:ℝ)⁻¹)
  dsimp [U] at tail
  linarith

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H3_R2_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H3_R2_H2_R1

/-- An exponent bound for each fixed set of repeated primes when all lie below the cutoff. -/
def H1 : Prop :=
  ∀ T : Finset ℕ, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p ∈ T ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) → 2 ≤ T.card → T.card < 2^50 →
    (∀ p ∈ T, T.card + 3 ≤ p ∧ p ≤ 54*T.card) →
    5/27 < ∑ p ∈ T, (p:ℝ)⁻¹ →
    11/8 < ∏ p ∈ T, (((p:ℚ)+1)/((p:ℚ)-2-(T.card:ℚ))) →
    ¬3 ∣ n → 10 ≤ padicValNat 2 n → 4 ∣ padicValNat 2 n →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1+p^n.factorization p).factorization 2 →
    ¬3 ∣ 2^padicValNat 2 n + 1 → ¬5 ∣ 2^padicValNat 2 n + 1 →
    (∀ q : ℕ, q.Prime → q ∣ 2^padicValNat 2 n + 1 → q%8 = 1) →
    padicValNat 2 n ≤ A

/-- For each fixed count and fixed set of primes below the cutoff, bound the exponent
when at least one repeated prime is larger. The fixed set carries more than 1/6. -/
def H2 : Prop :=
  ∀ (k : ℕ) (T : Finset ℕ), ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    S.card = k → 2 ≤ k → k < 2^50 → (∀ p ∈ S, k+3 ≤ p) →
    T = S.filter (fun p ↦ p ≤ 54*k) → (∃ p ∈ S, 54*k < p) →
    1/6 < ∑ p ∈ T, (p:ℝ)⁻¹ → k+3 < 6*T.card →
    11/8 < ∏ p ∈ S, (((p:ℚ)+1)/((p:ℚ)-2-(k:ℚ))) →
    ¬3 ∣ n → 10 ≤ padicValNat 2 n → 4 ∣ padicValNat 2 n →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1+p^n.factorization p).factorization 2 →
    ¬3 ∣ 2^padicValNat 2 n + 1 → ¬5 ∣ 2^padicValNat 2 n + 1 →
    (∀ q : ℕ, q.Prime → q ∣ 2^padicValNat 2 n + 1 → q%8 = 1) →
    padicValNat 2 n ≤ A

private theorem core_count {k : ℕ} {T : Finset ℕ} (large : ∀ p ∈ T, k+3 ≤ p)
    (mass : 1/6 < ∑ p ∈ T, (p:ℝ)⁻¹) : k+3 < 6*T.card := by
  have pos : 0 < (k:ℝ)+3 := by positivity
  have upper : ∑ p ∈ T, (p:ℝ)⁻¹ ≤ (T.card:ℝ)/((k:ℝ)+3) := calc
    _ ≤ ∑ _p ∈ T, ((k:ℝ)+3)⁻¹ :=
      Finset.sum_le_sum (fun p hp ↦ inv_anti₀ pos (by exact_mod_cast large p hp))
    _ = _ := by simp [div_eq_mul_inv]
  have lower := (lt_div_iff₀ pos).mp (mass.trans_le upper)
  exact_mod_cast (show (k:ℝ)+3 < 6*(T.card:ℝ) by linarith)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H3_R2.H2 := by
  classical
  intro h1 h2
  choose F hF using h1
  choose G hG using h2
  let pool := (Finset.range (54*(2^50)+1)).powerset
  let cap := fun k ↦ pool.sup (fun T ↦ max (F T) (G k T))
  refine ⟨max 9 ((Finset.range (2^50)).sup cap), ?_⟩
  intro n hn S spec many big pressure absent _ four budget no3 no5 roots
  by_cases small : padicValNat 2 n ≤ 9
  · exact small.trans (le_max_left _ _)
  have ten : 10 ≤ padicValNat 2 n := by omega
  have mass := Harmonic.missing_three hn absent ten spec
  have bound := cardinal_lt (fun p hp ↦ ((spec p).mp hp).1)
    (fun p hp ↦ by have := big p hp; omega) mass
  let T := S.filter (fun p ↦ p ≤ 54*S.card)
  have inPool : T ∈ pool := by
    apply Finset.mem_powerset.mpr
    intro p hp
    have := (Finset.mem_filter.mp hp).2
    exact Finset.mem_range.mpr (by omega)
  have uniform : max (F T) (G S.card T) ≤ max 9 ((Finset.range (2^50)).sup cap) := calc
    _ ≤ cap S.card := Finset.le_sup (f := fun V ↦ max (F V) (G S.card V)) inPool
    _ ≤ (Finset.range (2^50)).sup cap := Finset.le_sup (f := cap) (Finset.mem_range.mpr bound)
    _ ≤ _ := le_max_right _ _
  by_cases full : ∀ p ∈ S, p ≤ 54*S.card
  · have eq : T = S := Finset.filter_true_of_mem full
    rw [eq] at uniform
    exact (hF S n hn spec many bound (fun p hp ↦ ⟨big p hp,full p hp⟩) mass
      pressure absent ten four budget no3 no5 roots).trans ((le_max_left _ _).trans uniform)
  · have tail : ∃ p ∈ S, 54*S.card < p := by
      by_contra! none
      exact full none
    have cm := core_mass (by omega : 0 < S.card) mass
    have cc := core_count (T := T) (k := S.card)
      (fun p hp ↦ big p (Finset.mem_filter.mp hp).1) cm
    exact (hG S.card T n hn S spec rfl many bound big rfl tail cm cc pressure absent
      ten four budget no3 no5 roots).trans ((le_max_right _ _).trans uniform)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H3_R2_H2_R1
