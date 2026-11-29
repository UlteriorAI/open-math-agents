import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R2_H2_R1_H1_R1

/-!
A second repeated prime in the top cyclotomic factor of each internal supplier.

The four exponent classes come from @kmachi123day-ship-it (#74088). The
modular exponentiation certificates use @npnelson's lemma (#57126).
We also use @adammcarter's unitary product and residue-prime lemmas.
The pairing argument builds on @VestigeClub's squarefree binary cyclotomic
layers and @rodolfoquint's marked-level counts. Here it suffices to check
multiplicity one for the selected recipients of an odd-prime component.
Contribution by @UlteriorAI.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R2_H2_R1_H1_R1_H2_R1

open Polynomial Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (dvd_two_mul_of_src)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R2_H2_R1
  (modular_chain big_prime)

/-- The top cyclotomic factor divides the half-power plus one over the integers. -/
private theorem top_factor_dvd {r k : ℕ} (hr : 1 < r) (hk : 0 < k) :
    ((cyclotomic (2 * k) ℤ).eval (r : ℤ)).natAbs ∣ r ^ k + 1 := by
  have proper : k ∈ (2 * k).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨dvd_mul_left _ _, by omega⟩
  obtain ⟨P, hP⟩ := X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ proper
  have h := congrArg (Polynomial.eval (r : ℤ)) hP
  simp only [eval_sub, eval_pow, eval_X, eval_one, eval_mul] at h
  rw [show (r : ℤ) ^ (2 * k) = (r : ℤ) ^ k * (r : ℤ) ^ k by rw [two_mul, pow_add]] at h
  have gt := one_lt_pow₀ (show (1 : ℤ) < r by exact_mod_cast hr) hk.ne'
  have eq : (r : ℤ) ^ k + 1 = (cyclotomic (2 * k) ℤ).eval (r : ℤ) * P.eval (r : ℤ) := by
    apply mul_left_cancel₀ (show (r : ℤ) ^ k - 1 ≠ 0 by omega)
    linear_combination h
  have dvd := Int.natAbs_dvd_natAbs.mpr (Dvd.intro _ eq.symm)
  simpa only [← Nat.cast_one (R := ℤ), ← Nat.cast_pow, ← Nat.cast_add, Int.natAbs_natCast] using dvd

/-- For the even half-indices used here, evaluation gives one modulo six. -/
private theorem top_factor_mod_six {r k l : ℕ} (hr : 1 < r) (res : (r : ZMod 6) ^ 2 = 1)
    (even : 2 ∣ k) (pl : l.Prime) (l2 : l ≠ 2) (lk : l ∣ k) :
    ((cyclotomic (2 * k) ℤ).eval (r : ℤ)).natAbs % 6 = 1 := by
  have val : (cyclotomic k (ZMod 6)).eval 1 = 1 := by
    apply eval_one_cyclotomic_not_prime_pow
    intro p pp j eq
    have two := (Nat.prime_dvd_prime_iff_eq Nat.prime_two pp).mp
      (Nat.prime_two.dvd_of_dvd_pow (eq.symm ▸ even))
    have other := (Nat.prime_dvd_prime_iff_eq pl pp).mp (pl.dvd_of_dvd_pow (eq.symm ▸ lk))
    exact l2 (other.trans two.symm)
  have pos := cyclotomic_nonneg (2 * k) (show (1 : ℤ) ≤ r by exact_mod_cast hr.le)
  have mapped := cyclotomic.eval_apply (r : ℤ) (2 * k) (Int.castRingHom (ZMod 6))
  have cast_eq : ((((cyclotomic (2 * k) ℤ).eval (r : ℤ)).natAbs : ℕ) : ZMod 6) = 1 := by
    rw [← Int.cast_natCast (R := ZMod 6), Int.natCast_natAbs, abs_of_nonneg pos]
    calc
      _ = (cyclotomic (2 * k) (ZMod 6)).eval (r : ZMod 6) := by simpa using mapped.symm
      _ = 1 := by
        rw [mul_comm 2 k, ← cyclotomic_expand_eq_cyclotomic Nat.prime_two even, expand_eval, res, val]
  exact (ZMod.natCast_eq_natCast_iff _ 1 6).mp (by simpa using cast_eq)

private theorem root_iff_dvd_value {r m p : ℕ} :
    (cyclotomic m (ZMod p)).IsRoot (r : ZMod p) ↔ p ∣ ((cyclotomic m ℤ).eval (r : ℤ)).natAbs := by
  have mapped := cyclotomic.eval_apply (r : ℤ) m (Int.castRingHom (ZMod p))
  rw [IsRoot.def, ← Int.natCast_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have eq : (cyclotomic m (ZMod p)).eval (r : ZMod p) =
      (((cyclotomic m ℤ).eval (r : ℤ) : ℤ) : ZMod p) := by simpa using mapped
  rw [eq]

private theorem top_dvd_of_order {r k q : ℕ} (pq : q.Prime) (away : ¬q ∣ 2 * k)
    (ord : orderOf (r : ZMod q) = 2 * k) : q ∣ ((cyclotomic (2 * k) ℤ).eval (r : ℤ)).natAbs := by
  let : Fact q.Prime := ⟨pq⟩
  let : NeZero ((2 * k : ℕ) : ZMod q) := ⟨fun h => away ((ZMod.natCast_eq_zero_iff _ _).mp h)⟩
  have prim : IsPrimitiveRoot (r : ZMod q) (2 * k) := ord ▸ IsPrimitiveRoot.orderOf _
  exact root_iff_dvd_value.mp (isRoot_cyclotomic_iff.mpr prim)

/-- Remove a known divisor congruent to two modulo three from the top factor.
If each of its primes occurs just once, the cofactor contains a new prime
of the full order. -/
theorem prime_outside_divisor {r k B : ℕ} (hr : 1 < r) (hk : 0 < k)
    (res : ((cyclotomic (2 * k) ℤ).eval (r : ℤ)).natAbs % 6 = 1)
    (Bmod : B % 3 = 2) (known : B ∣ ((cyclotomic (2 * k) ℤ).eval (r : ℤ)).natAbs)
    (sq : ∀ p, p.Prime → p ∣ B → ¬p ^ 2 ∣ r ^ k + 1)
    (gcd : (r ^ k + 1).gcd (2 * k) = 2) :
    ∃ w, w.Prime ∧ w ≠ 2 ∧ ¬w ∣ B ∧ w % 3 = 2 ∧
      orderOf (r : ZMod w) = 2 * k ∧ 2 * k ∣ w - 1 ∧ w ∣ 1 + r ^ k := by
  let F := ((cyclotomic (2 * k) ℤ).eval (r : ℤ)).natAbs
  have block : F ∣ r ^ k + 1 := top_factor_dvd hr hk
  change F % 6 = 1 at res
  obtain ⟨C, hC⟩ : B ∣ F := known
  have modC : C % 3 = 2 := by
    have h : F % 3 = 1 := by omega
    rw [hC, Nat.mul_mod, Bmod] at h
    omega
  obtain ⟨w, pw, wc, wm⟩ := exists_prime_mod3 C modC
  have wF : w ∣ F := hC ▸ wc.mul_left B
  have w2 : w ≠ 2 := by rintro rfl; omega
  have outside : ¬w ∣ B := by
    intro h
    exact sq w pw h ((show w ^ 2 ∣ F by rw [hC, pow_two]; exact Nat.mul_dvd_mul h wc).trans block)
  have primeToIndex : ¬w ∣ 2 * k := by
    intro hd
    have h := Nat.dvd_gcd (wF.trans block) hd
    rw [gcd] at h
    exact w2 ((Nat.prime_dvd_prime_iff_eq pw Nat.prime_two).mp h)
  let : Fact w.Prime := ⟨pw⟩
  let : NeZero ((2 * k : ℕ) : ZMod w) := ⟨fun h => primeToIndex ((ZMod.natCast_eq_zero_iff _ _).mp h)⟩
  have primW := isRoot_cyclotomic_iff.mp (root_iff_dvd_value.mpr wF)
  have orderW := primW.eq_orderOf.symm
  refine ⟨w, pw, w2, outside, wm, orderW, ?_, by simpa only [Nat.add_comm 1] using wF.trans block⟩
  rw [← orderW]
  exact ZMod.orderOf_dvd_card_sub_one (primW.ne_zero (by omega))

private theorem paired_recipient {r k q : ℕ} (hr : 1 < r) (hk : 0 < k)
    (res : ((cyclotomic (2 * k) ℤ).eval (r : ℤ)).natAbs % 6 = 1)
    (pq : q.Prime) (qmod : q % 3 = 2) (away : ¬q ∣ 2 * k)
    (ord : orderOf (r : ZMod q) = 2 * k) (sq : ¬q ^ 2 ∣ r ^ k + 1)
    (gcd : (r ^ k + 1).gcd (2 * k) = 2) :
    ∃ w, w.Prime ∧ w ≠ 2 ∧ w ≠ q ∧ w % 3 = 2 ∧
      orderOf (r : ZMod w) = 2 * k ∧ 2 * k ∣ w - 1 ∧ w ∣ 1 + r ^ k := by
  obtain ⟨w, pw, w2, out, more⟩ := prime_outside_divisor hr hk res qmod
    (top_dvd_of_order pq away ord) (fun p hp hd => ((Nat.prime_dvd_prime_iff_eq hp pq).mp hd).symm ▸ sq) gcd
  exact ⟨w, pw, w2, fun eq => out (eq ▸ dvd_rfl), more⟩

private theorem square_miss {r k q v : ℕ} (eq : (r : ZMod (q ^ 2)) ^ k = (v : ℕ))
    (miss : (v : ZMod (q ^ 2)) + 1 ≠ 0) : ¬q ^ 2 ∣ r ^ k + 1 := by
  intro hd
  have h := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at h
  exact miss (eq ▸ h)

private theorem index_gcd {r k v : ℕ} (eq : (r : ZMod (2 * k)) ^ k = (v : ℕ))
    (g : (v + 1).gcd (2 * k) = 2) : (r ^ k + 1).gcd (2 * k) = 2 := by
  have h : r ^ k ≡ v [MOD 2 * k] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using eq)
  exact (h.add_right 1).gcd_eq.trans g

private theorem order_from_factors {r q m : ℕ} (hm : 0 < m) (factors : List ℕ)
    (prod : factors.prod = m) (primes : ∀ d ∈ factors, Nat.Prime d)
    (period : (r : ZMod q) ^ m = 1) (tests : ∀ d ∈ factors, (r : ZMod q) ^ (m / d) ≠ 1) :
    orderOf (r : ZMod q) = m := by
  apply orderOf_eq_of_pow_and_pow_div_prime hm period
  intro p hp hd
  obtain ⟨d, mem, hdvd⟩ := hp.prime.dvd_prod_iff.mp (prod.symm ▸ hd)
  exact tests p (((Nat.prime_dvd_prime_iff_eq hp (primes d mem)).mp hdvd).symm ▸ mem)

private theorem companion_mem {n r k w : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (simple : ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1)
    (rs : r ∈ S) (h : n.factorization r % (2 * k) = k)
    (pw : w.Prime) (w2 : w ≠ 2) (wm : w % 3 = 2) (wd : w ∣ 1 + r ^ k) : w ∈ S := by
  obtain ⟨pr, _, sq⟩ := (hS r).mp rs
  have rmem := Nat.mem_primeFactors.mpr ⟨pr, (dvd_pow_self r (by decide : 2 ≠ 0)).trans sq, hn.2.ne'⟩
  have hits : w ∣ n := ((Nat.coprime_primes pw Nat.prime_two).mpr w2).dvd_of_dvd_mul_left
    (dvd_two_mul_of_src hn rmem (wd.trans (one_add_pow_dvd_of_odd_mul h)))
  have pos := pw.factorization_pos_of_dvd hn.2.ne' hits
  have ne : n.factorization w ≠ 1 := fun one => by
    have hmod := simple w (Nat.mem_primeFactors.mpr ⟨pw, hits, hn.2.ne'⟩) w2 one
    omega
  exact (hS w).mpr ⟨pw, w2, (pw.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩

/-- Exclude the finitely many smaller terms in a prescribed progression. -/
private theorem progression_bound {w m q : ℕ} (cutoff : ℕ) (pos : 1 < w) (res : w % 3 = 2)
    (different : w ≠ q) (div : m ∣ w - 1)
    (skip : ∀ i : Fin cutoff, (m * i.val + 1) % 3 ≠ 2 ∨ m * i.val + 1 = q) :
    m * cutoff + 1 ≤ w := by
  obtain ⟨i, hi⟩ := div
  have eq : w = m * i + 1 := by omega
  by_cases small : i < cutoff
  · rcases skip ⟨i, small⟩ with no | at_q
    · exact (no (eq ▸ res)).elim
    · exact (different (eq.trans at_q)).elim
  · rw [eq]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left m (by omega)) 1

-- Finite order certificates.

private theorem order_17_at_113 : orderOf (17 : ZMod 113) = 112 := by
  have factors (d : ℕ) (hd : d ∈ ([2, 2, 2, 2, 7] : List ℕ)) :
      d = 2 ∨ d = 7 := by simpa [or_assoc] using hd
  refine order_from_factors (by decide) [2, 2, 2, 2, 7] (by decide) ?_ ?_ ?_
  · intro d hd
    rcases factors d hd with rfl | rfl <;> norm_num
  · exact modular_chain _ 17 _ 1 (by decide +kernel)
  · intro d hd
    rcases factors d hd with rfl | rfl
    · exact ne_of_eq_of_ne (modular_chain _ 17 _ 112 (by decide +kernel)) (by decide)
    · exact ne_of_eq_of_ne (modular_chain _ 17 _ 109 (by decide +kernel)) (by decide)

theorem companion_17_at_113 : ∃ w : ℕ, w.Prime ∧ 449 ≤ w ∧ w % 3 = 2 ∧ w ≠ 354689 ∧ w ≠ 1501720415371049 ∧
    orderOf (17 : ZMod w) = 112 ∧ 112 ∣ w - 1 ∧ w ∣ 1 + 17 ^ 56 := by
  obtain ⟨w, pw, w2, wq, wm, ord, div, hit⟩ := paired_recipient
    (r := 17) (k := 56) (q := 113) (by decide) (by decide)
    (top_factor_mod_six (by decide) (by decide) (by decide) (by decide : Nat.Prime 7) (by decide) (by decide))
    (by decide) (by decide) (by decide) order_17_at_113
    (square_miss (modular_chain _ 17 _ 9378 (by decide +kernel)) (by decide))
    (index_gcd (modular_chain _ 17 _ 65 (by decide +kernel)) (by decide))
  change 112 ∣ w - 1 at div
  have ne354689 : w ≠ 354689 := by
    rintro rfl
    exact (by decide : ¬112 ∣ 354689 - 1) div
  have ne1501720415371049 : w ≠ 1501720415371049 := by
    rintro rfl
    exact (by decide : ¬112 ∣ 1501720415371049 - 1) div
  exact ⟨w, pw, progression_bound 4 pw.one_lt wm wq div (by decide), wm,
    ne354689, ne1501720415371049, ord, div, hit⟩

private theorem order_17_at_1501720415371049 : orderOf (17 : ZMod 1501720415371049) = 1501720415371048 := by
  have factors (d : ℕ) (hd : d ∈ ([2, 2, 2, 47, 79, 587, 3209, 26839] : List ℕ)) :
      d = 2 ∨ d = 47 ∨ d = 79 ∨ d = 587 ∨ d = 3209 ∨ d = 26839 := by simpa [or_assoc] using hd
  refine order_from_factors (by decide) [2, 2, 2, 47, 79, 587, 3209, 26839] (by decide) ?_ ?_ ?_
  · intro d hd
    rcases factors d hd with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · exact modular_chain _ 17 _ 1 (by decide +kernel)
  · intro d hd
    rcases factors d hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ne_of_eq_of_ne (modular_chain _ 17 _ 1501720415371048 (by decide +kernel)) (by decide)
    · exact ne_of_eq_of_ne (modular_chain _ 17 _ 794438145915866 (by decide +kernel)) (by decide)
    · exact ne_of_eq_of_ne (modular_chain _ 17 _ 1214035664798501 (by decide +kernel)) (by decide)
    · exact ne_of_eq_of_ne (modular_chain _ 17 _ 1193184703966843 (by decide +kernel)) (by decide)
    · exact ne_of_eq_of_ne (modular_chain _ 17 _ 960462952321732 (by decide +kernel)) (by decide)
    · exact ne_of_eq_of_ne (modular_chain _ 17 _ 1218360162975403 (by decide +kernel)) (by decide)

theorem companion_17_at_1501720415371049 : ∃ w : ℕ, w.Prime ∧ 6006881661484193 ≤ w ∧ w % 3 = 2 ∧
    orderOf (17 : ZMod w) = 1501720415371048 ∧ 1501720415371048 ∣ w - 1 ∧ w ∣ 1 + 17 ^ 750860207685524 := by
  obtain ⟨w, pw, w2, wq, wm, ord, div, hit⟩ := paired_recipient
    (r := 17) (k := 750860207685524) (q := 1501720415371049) (by decide) (by decide)
    (top_factor_mod_six (by decide) (by decide) (by decide) (by norm_num : Nat.Prime 47) (by decide) (by decide))
    big_prime (by decide) (by decide) order_17_at_1501720415371049
    (square_miss (modular_chain _ 17 _ 1828877387488679136730400130148 (by decide +kernel)) (by decide))
    (index_gcd (modular_chain _ 17 _ 1215995320744889 (by decide +kernel)) (by decide))
  change 1501720415371048 ∣ w - 1 at div
  exact ⟨w, pw, progression_bound 4 pw.one_lt wm wq div (by decide), wm,
    ord, div, hit⟩

private theorem order_113_at_1501720415371049 : orderOf (113 : ZMod 1501720415371049) = 750860207685524 := by
  have factors (d : ℕ) (hd : d ∈ ([2, 2, 47, 79, 587, 3209, 26839] : List ℕ)) :
      d = 2 ∨ d = 47 ∨ d = 79 ∨ d = 587 ∨ d = 3209 ∨ d = 26839 := by simpa [or_assoc] using hd
  refine order_from_factors (by decide) [2, 2, 47, 79, 587, 3209, 26839] (by decide) ?_ ?_ ?_
  · intro d hd
    rcases factors d hd with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · exact modular_chain _ 113 _ 1 (by decide +kernel)
  · intro d hd
    rcases factors d hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ne_of_eq_of_ne (modular_chain _ 113 _ 1501720415371048 (by decide +kernel)) (by decide)
    · exact ne_of_eq_of_ne (modular_chain _ 113 _ 1306885770904263 (by decide +kernel)) (by decide)
    · exact ne_of_eq_of_ne (modular_chain _ 113 _ 947451911294350 (by decide +kernel)) (by decide)
    · exact ne_of_eq_of_ne (modular_chain _ 113 _ 1165608852606024 (by decide +kernel)) (by decide)
    · exact ne_of_eq_of_ne (modular_chain _ 113 _ 197427959185798 (by decide +kernel)) (by decide)
    · exact ne_of_eq_of_ne (modular_chain _ 113 _ 1111102669029617 (by decide +kernel)) (by decide)

theorem companion_113_at_1501720415371049 : ∃ w : ℕ, w.Prime ∧ 3754301038427621 ≤ w ∧ w % 3 = 2 ∧
    orderOf (113 : ZMod w) = 750860207685524 ∧ 750860207685524 ∣ w - 1 ∧ w ∣ 1 + 113 ^ 375430103842762 := by
  obtain ⟨w, pw, w2, wq, wm, ord, div, hit⟩ := paired_recipient
    (r := 113) (k := 375430103842762) (q := 1501720415371049) (by decide) (by decide)
    (top_factor_mod_six (by decide) (by decide) (by decide) (by norm_num : Nat.Prime 47) (by decide) (by decide))
    big_prime (by decide) (by decide) order_113_at_1501720415371049
    (square_miss (modular_chain _ 113 _ 15879219458337169780797736785 (by decide +kernel)) (by decide))
    (index_gcd (modular_chain _ 113 _ 264664738472697 (by decide +kernel)) (by decide))
  change 750860207685524 ∣ w - 1 at div
  exact ⟨w, pw, progression_bound 5 pw.one_lt wm wq div (by decide), wm,
    ord, div, hit⟩

/-- The layer at 113 supplied by the large prime already contains three
distinct primes congruent to two modulo three. Removing all three forces
a fourth prime of order 56. -/
theorem fourth_at_113 : ∃ w : ℕ, w.Prime ∧ 281 ≤ w ∧ w % 3 = 2 ∧
    w ≠ 8009 ∧ w ≠ 13721 ∧ w ≠ 354689 ∧ w ≠ 1501720415371049 ∧
    orderOf (1501720415371049 : ZMod w) = 56 ∧ 56 ∣ w - 1 ∧ w ∣ 1 + 1501720415371049 ^ 28 := by
  have order (q : ℕ) (hq : q = 113 ∨ q = 8009 ∨ q = 13721) :
      orderOf (1501720415371049 : ZMod q) = 56 := by
    apply order_from_factors (by decide) [2, 2, 2, 7] (by decide) (by decide +kernel)
    · rcases hq with rfl | rfl | rfl <;> decide +kernel
    · intro d hd
      have hd' : d = 2 ∨ d = 7 := by simpa [or_assoc] using hd
      rcases hd' with rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> decide +kernel
  let F := ((cyclotomic (2 * 28) ℤ).eval (1501720415371049 : ℤ)).natAbs
  have top (q : ℕ) (hq : q = 113 ∨ q = 8009 ∨ q = 13721) : q ∣ F := by
    apply top_dvd_of_order (k := 28) (r := 1501720415371049) _ _ (order q hq)
    · rcases hq with rfl | rfl | rfl <;> norm_num
    · rcases hq with rfl | rfl | rfl <;> decide
  have known : 113 * 8009 * 13721 ∣ F :=
    (by decide : Nat.Coprime (113 * 8009) 13721).mul_dvd_of_dvd_of_dvd
      ((by decide : Nat.Coprime 113 8009).mul_dvd_of_dvd_of_dvd
        (top 113 (Or.inl rfl)) (top 8009 (Or.inr (Or.inl rfl)))) (top 13721 (Or.inr (Or.inr rfl)))
  have square (p : ℕ) (pp : p.Prime) (hd : p ∣ 113 * 8009 * 13721) :
      ¬p ^ 2 ∣ 1501720415371049 ^ 28 + 1 := by
    rcases pp.dvd_mul.mp hd with hd | hd
    · rcases pp.dvd_mul.mp hd with hd | hd
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 113)).mp hd
        decide +kernel
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 8009)).mp hd
        decide +kernel
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 13721)).mp hd
      decide +kernel
  obtain ⟨w, pw, w2, out, wm, ord, div, hit⟩ := prime_outside_divisor
    (r := 1501720415371049) (k := 28) (B := 113 * 8009 * 13721) (by decide) (by decide)
    (top_factor_mod_six (by decide) (by decide) (by decide) (by decide : Nat.Prime 7) (by decide) (by decide))
    (by decide) known square (by decide +kernel)
  have w113 : w ≠ 113 := by
    rintro rfl
    exact out (by decide)
  have w8009 : w ≠ 8009 := by
    rintro rfl
    exact out (by decide)
  have w13721 : w ≠ 13721 := by
    rintro rfl
    exact out (by decide)
  change 56 ∣ w - 1 at div
  have ne354689 : w ≠ 354689 := by
    rintro rfl
    exact (by decide : ¬56 ∣ 354689 - 1) div
  have ne1501720415371049 : w ≠ 1501720415371049 := by
    rintro rfl
    exact (by decide : ¬56 ∣ 1501720415371049 - 1) div
  exact ⟨w, pw, progression_bound 5 pw.one_lt wm w113 div (by decide), wm,
    w8009, w13721, ne354689, ne1501720415371049, ord, div, hit⟩

/-- The factor 337 of the 17 component either repeats or supplies the whole square of 13. -/
theorem cofactor_337 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (h17 : 17 ∈ S) (exp : n.factorization 17 % 112 = 56) : 337 ∈ S ∨ 13 ∈ S := by
  have m17 := Nat.mem_primeFactors.mpr ⟨((hS 17).mp h17).1,
    (by decide : 17 ∣ 17 ^ 2).trans ((hS 17).mp h17).2.2, hn.2.ne'⟩
  have hit := (by decide +kernel : 337 ∣ 1 + 17 ^ 56).trans
    (one_add_pow_dvd_of_odd_mul (e0 := 56) exp)
  have dvd := (by decide : Nat.Coprime 337 2).dvd_of_dvd_mul_left (dvd_two_mul_of_src hn m17 hit)
  have prime : Nat.Prime 337 := by norm_num
  by_cases one : n.factorization 337 = 1
  · right
    apply (hS 13).mpr
    refine ⟨by decide, by decide, (by decide : Nat.Coprime (13 ^ 2) 2).dvd_of_dvd_mul_left
      (dvd_two_mul_of_src hn (Nat.mem_primeFactors.mpr ⟨prime, dvd, hn.2.ne'⟩) ?_)⟩
    rw [one]
    decide
  · left
    have pos := prime.factorization_pos_of_dvd hn.2.ne' dvd
    exact (hS 337).mpr ⟨prime, by decide, (prime.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩

/-- Bound the binary exponent when 17 supplies 113. -/
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S →
    17 ∣ padicValNat 2 n → 354689 ^ 2 ∣ n →
    padicValNat 17 (padicValNat 2 n) + 1 ≤ (S.filter (fun q => q % 3 = 2)).card →
    (∀ j : ℕ, j + 1 ≤ padicValNat 17 (padicValNat 2 n) →
      ∃ q ∈ S, q % 3 = 2 ∧ 17 ^ (j + 1) ∣ q - 1 ∧ ¬ q ∣ 16 ^ (17 ^ j) + 1) →
    n.factorization 354689 % 8 = 4 → 113 ∈ S →
    1501720415371049 ∈ S →
    n.factorization 17 % 112 = 56 → (18913 ∈ S ∨ 7 ∈ S) →
    (337 ∈ S ∨ 13 ∈ S) →
    (∃ w ∈ S, 449 ≤ w ∧ w % 3 = 2 ∧ w ≠ 354689 ∧ w ≠ 1501720415371049 ∧
      orderOf (17 : ZMod w) = 112 ∧ 112 ∣ w - 1 ∧ w ∣ 1 + 17 ^ 56) →
    padicValNat 2 n ≤ A

/-- Bound the binary exponent when 17 supplies 1501720415371049. -/
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S →
    17 ∣ padicValNat 2 n → 354689 ^ 2 ∣ n →
    padicValNat 17 (padicValNat 2 n) + 1 ≤ (S.filter (fun q => q % 3 = 2)).card →
    (∀ j : ℕ, j + 1 ≤ padicValNat 17 (padicValNat 2 n) →
      ∃ q ∈ S, q % 3 = 2 ∧ 17 ^ (j + 1) ∣ q - 1 ∧ ¬ q ∣ 16 ^ (17 ^ j) + 1) →
    n.factorization 354689 % 8 = 4 → 113 ∈ S →
    1501720415371049 ∈ S →
    n.factorization 17 % 1501720415371048 = 750860207685524 → (41761 ∈ S ∨ 19 ∈ S ∨ 5 ∈ S) →
    (∃ w ∈ S, 6006881661484193 ≤ w ∧ w % 3 = 2 ∧
      orderOf (17 : ZMod w) = 1501720415371048 ∧ 1501720415371048 ∣ w - 1 ∧ w ∣ 1 + 17 ^ 750860207685524) →
    padicValNat 2 n ≤ A

/-- Bound the binary exponent when 113 supplies 1501720415371049. -/
def H3 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S →
    17 ∣ padicValNat 2 n → 354689 ^ 2 ∣ n →
    padicValNat 17 (padicValNat 2 n) + 1 ≤ (S.filter (fun q => q % 3 = 2)).card →
    (∀ j : ℕ, j + 1 ≤ padicValNat 17 (padicValNat 2 n) →
      ∃ q ∈ S, q % 3 = 2 ∧ 17 ^ (j + 1) ∣ q - 1 ∧ ¬ q ∣ 16 ^ (17 ^ j) + 1) →
    n.factorization 354689 % 8 = 4 → 113 ∈ S →
    1501720415371049 ∈ S →
    n.factorization 113 % 750860207685524 = 375430103842762 → (5 ∈ S ∧ 1277 ∈ S) →
    (∃ w ∈ S, 3754301038427621 ≤ w ∧ w % 3 = 2 ∧
      orderOf (113 : ZMod w) = 750860207685524 ∧ 750860207685524 ∣ w - 1 ∧ w ∣ 1 + 113 ^ 375430103842762) →
    padicValNat 2 n ≤ A

/-- Bound the binary exponent when 1501720415371049 supplies 113. -/
def H4 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S →
    17 ∣ padicValNat 2 n → 354689 ^ 2 ∣ n →
    padicValNat 17 (padicValNat 2 n) + 1 ≤ (S.filter (fun q => q % 3 = 2)).card →
    (∀ j : ℕ, j + 1 ≤ padicValNat 17 (padicValNat 2 n) →
      ∃ q ∈ S, q % 3 = 2 ∧ 17 ^ (j + 1) ∣ q - 1 ∧ ¬ q ∣ 16 ^ (17 ^ j) + 1) →
    n.factorization 354689 % 8 = 4 → 113 ∈ S →
    1501720415371049 ∈ S →
    n.factorization 1501720415371049 % 56 = 28 → 41 ∈ S →
    8009 ∈ S → 13721 ∈ S →
    (∃ w ∈ S, 281 ≤ w ∧ w % 3 = 2 ∧ w ≠ 8009 ∧ w ≠ 13721 ∧ w ≠ 354689 ∧ w ≠ 1501720415371049 ∧
      orderOf (1501720415371049 : ZMod w) = 56 ∧ 56 ∣ w - 1 ∧ w ∣ 1 + 1501720415371049 ^ 28) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R2_H2_R1_H1_R1.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩ ⟨C, hC⟩ ⟨D, hD⟩
  refine ⟨max (max A B) (max C D), ?_⟩
  intro n hn S hS card fail no3 even minimum simple parity seed oddCard suppliers binary
    s17 divides17 sq count stage core s113 sLarge cases
  rcases cases with ⟨e, known⟩ | ⟨e, known⟩ | ⟨e, known⟩ | ⟨e, known⟩
  · obtain ⟨w, pw, lower, wm, neCore, neLarge, ord, div, hit⟩ := companion_17_at_113
    have ws := companion_mem (k := 56) hn hS simple s17 e pw (by clear * - lower; omega) wm hit
    exact (hA n hn S hS card fail no3 even minimum simple parity seed oddCard suppliers
      binary s17 divides17 sq count stage core s113 sLarge e known (cofactor_337 hn hS s17 e)
      ⟨w, ws, lower, wm, neCore, neLarge, ord, div, hit⟩).trans ((le_max_left A B).trans (le_max_left _ _))
  · obtain ⟨w, pw, lower, wm, ord, div, hit⟩ := companion_17_at_1501720415371049
    have ws := companion_mem (k := 750860207685524) hn hS simple s17 e pw (by clear * - lower; omega) wm hit
    exact (hB n hn S hS card fail no3 even minimum simple parity seed oddCard suppliers
      binary s17 divides17 sq count stage core s113 sLarge e known
      ⟨w, ws, lower, wm, ord, div, hit⟩).trans ((le_max_right A B).trans (le_max_left _ _))
  · obtain ⟨w, pw, lower, wm, ord, div, hit⟩ := companion_113_at_1501720415371049
    have ws := companion_mem (k := 375430103842762) hn hS simple s113 e pw (by clear * - lower; omega) wm hit
    exact (hC n hn S hS card fail no3 even minimum simple parity seed oddCard suppliers
      binary s17 divides17 sq count stage core s113 sLarge e known
      ⟨w, ws, lower, wm, ord, div, hit⟩).trans ((le_max_left C D).trans (le_max_right _ _))
  · obtain ⟨w, pw, lower, wm, ne8009, ne13721, neCore, neLarge, ord, div, hit⟩ := fourth_at_113
    have ws := companion_mem (k := 28) hn hS simple sLarge e pw (by clear * - lower; omega) wm hit
    have s8009 := companion_mem (w := 8009) (k := 28) hn hS simple sLarge e
      (by norm_num) (by decide) (by decide) (by decide +kernel)
    have s13721 := companion_mem (w := 13721) (k := 28) hn hS simple sLarge e
      (by norm_num) (by decide) (by decide) (by decide +kernel)
    exact (hD n hn S hS card fail no3 even minimum simple parity seed oddCard suppliers
      binary s17 divides17 sq count stage core s113 sLarge e known s8009 s13721
      ⟨w, ws, lower, wm, ne8009, ne13721, neCore, neLarge, ord, div, hit⟩).trans ((le_max_right C D).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R2_H2_R1_H1_R1_H2_R1
