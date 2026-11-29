import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R1

/-!
# Divisibility progressions for odd exponents

For an odd prime `p`, write `d` for the multiplicative order of `-2` modulo `p`.
On odd exponents `a`, the prime power `p ^ k` for `k > 0` divides
`gcd(a, 2 ^ a + 1)` precisely on the multiples of `p ^ k * d`.
This gives two necessary and jointly sufficient conditions on the attained exponents.
The first bounds the orders that occur. The second excludes a progression
for each fixed prime, with a cutoff that can depend on the prime.

Credit to @sitrucp for the full prime-power observation and lifting argument
in desk notes 256017 and 256762. Robert Israel gives the prime-order test
in “When p² divides 2ⁿ + 1” (OEIS A049096, 2015).
-/

-- Credit: @UlteriorAI

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-- Bound the orders whose first multiple by the modulus prime is attained. -/
def H1 : Prop :=
  ∃ D : ℕ, ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := n.factorization 2
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    5 ≤ a → Odd a → (¬ ∃ r e : ℕ, r.Prime ∧ r ≠ 3 ∧ a = r ^ e) →
    p * orderOf (-2 : ZMod p) ∣ a → orderOf (-2 : ZMod p) ≤ D

/-- For each fixed odd prime, some progression of exponents is excluded. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → ∃ k : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := n.factorization 2
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    5 ≤ a → Odd a → (¬ ∃ r e : ℕ, r.Prime ∧ r ≠ 3 ∧ a = r ^ e) →
    ¬ p ^ (k + 1) * orderOf (-2 : ZMod p) ∣ a

private theorem seed_iff_order {p a : ℕ} (ha : Odd a) :
    p ∣ 2 ^ a + 1 ↔ orderOf (-2 : ZMod p) ∣ a := by
  rw [orderOf_dvd_iff_pow_eq_one, ha.neg_pow, ← ZMod.natCast_eq_zero_iff]
  push_cast
  constructor <;> intro h <;> linear_combination -h

private theorem order_dvd_pred {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    orderOf (-2 : ZMod p) ∣ p - 1 := by
  let : Fact p.Prime := ⟨hp⟩
  apply ZMod.orderOf_dvd_card_sub_one
  apply neg_ne_zero.mpr
  intro h
  apply hp2
  exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h))

/-- An exact progression test for every positive prime power in the gcd.
The modulus only depends on the prime power. -/
theorem prime_power_iff {a p k : ℕ} (ha : Odd a) (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : 0 < k) :
    p ^ k ∣ Nat.gcd a (2 ^ a + 1) ↔ p ^ k * orderOf (-2 : ZMod p) ∣ a := by
  let d := orderOf (-2 : ZMod p)
  have hd : d ∣ p - 1 := order_dvd_pred hp hp2
  have hcop : p.Coprime d := hp.coprime_iff_not_dvd.mpr (by
    intro h
    exact (not_le_of_gt (Nat.sub_lt hp.pos (by decide : 0 < 1)))
      (Nat.le_of_dvd (show 0 < p - 1 by have := hp.two_le; omega) (h.trans hd)))
  constructor
  · intro h
    have hseed := (dvd_pow_self p hk.ne').trans (h.trans (Nat.gcd_dvd_right ..))
    exact (hcop.pow_left k).mul_dvd_of_dvd_of_dvd (h.trans (Nat.gcd_dvd_left ..))
      ((seed_iff_order ha).mp hseed)
  · rintro ⟨t, ht⟩
    have hprod : a = d * (p ^ k * t) := by rw [ht]; dsimp [d]; ac_rfl
    have hpk : p ^ k ∣ a := ⟨d * t, by rw [ht]; dsimp [d]; ac_rfl⟩
    have hdodd := ha.of_dvd_nat (show d ∣ a from ⟨_, hprod⟩)
    have hodd := ha.of_dvd_nat (show p ^ k * t ∣ a from ⟨d, by rw [hprod, Nat.mul_comm d]⟩)
    have hs : p ∣ 2 ^ d + 1 := (seed_iff_order hdodd).mpr (dvd_refl d)
    have hnot : ¬ p ∣ 2 ^ d := fun h => hp2
      ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
    let : Fact p.Prime := ⟨hp⟩
    have liftVal := padicValNat.pow_add_pow (y := 1) (hp.odd_of_ne_two hp2) hs hnot hodd
    simp only [one_pow, ← pow_mul, ← hprod] at liftVal
    have hm0 : p ^ k * t ≠ 0 := by
      rintro h
      rw [h] at hodd
      exact (by decide : ¬ Odd (0 : ℕ)) hodd
    have hval := (hp.pow_dvd_iff_le_factorization hm0).mp (dvd_mul_right (p ^ k) t)
    rw [Nat.factorization_def _ hp] at hval
    apply Nat.dvd_gcd hpk
    apply (hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mpr
    rw [Nat.factorization_def _ hp]
    change k ≤ padicValNat p (2 ^ a + 1)
    rw [liftVal]
    omega

/-- Both progression restrictions follow from any bound in the parent. -/
theorem necessary
    (target : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R1.H2) :
    H1 ∧ H2 := by
  obtain ⟨G, bound⟩ := target
  constructor
  · refine ⟨G, ?_⟩
    intro p hp hp2 n hn
    dsimp only
    intro hs h5 ho he h
    let a := n.factorization 2
    have hpg : p ∣ Nat.gcd a (2 ^ a + 1) := by
      simpa using (prime_power_iff ho hp hp2 (by decide : 0 < 1)).mpr (by simpa using h)
    have hpos := Nat.gcd_pos_of_pos_right a (Nat.succ_pos (2 ^ a))
    have hpG := (Nat.le_of_dvd hpos hpg).trans (bound n hn hs h5 ho he)
    have hord := Nat.le_of_dvd (show 0 < p - 1 by have := hp.two_le; omega)
      (order_dvd_pred hp hp2)
    exact hord.trans ((Nat.sub_le p 1).trans hpG)
  · intro p hp hp2
    refine ⟨G, ?_⟩
    intro n hn
    dsimp only
    intro hs h5 ho he h
    have hpg := (prime_power_iff ho hp hp2 (Nat.succ_pos G)).mpr h
    have hle := (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (Nat.succ_pos _)) hpg).trans
      (bound n hn hs h5 ho he)
    have grow : G + 1 < p ^ (G + 1) := Nat.lt_pow_self hp.one_lt
    exact (not_le_of_gt ((Nat.lt_succ_self G).trans grow)) hle

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  classical
  rintro ⟨D, orders⟩ exclusions
  let K (p : ℕ) := if h : p.Prime ∧ p ≠ 2 then (exclusions p h.1 h.2).choose else 0
  let S := Finset.Icc 2 (2 ^ D + 1)
  refine ⟨∏ p ∈ S, p ^ K p, ?_⟩
  intro n hn
  dsimp only
  intro hs h5 ho he
  let a := n.factorization 2
  have pos : 0 < ∏ p ∈ S, p ^ K p := Finset.prod_pos (fun p hp =>
    pow_pos (lt_of_lt_of_le (by decide : 0 < 2) (Finset.mem_Icc.mp hp).1) _)
  apply Nat.le_of_dvd pos
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp hg
  by_cases hk : k = 0
  · simp [hk]
  have hkpos := Nat.pos_of_ne_zero hk
  have hpdiv := (dvd_pow_self p hk).trans (hg.trans (Nat.gcd_dvd_left ..))
  have hp2 : p ≠ 2 := by rintro rfl; exact ho.not_two_dvd_nat hpdiv
  let d := orderOf (-2 : ZMod p)
  have hit : p ^ k * d ∣ a := (prime_power_iff ho hp hp2 hkpos).mp hg
  have first : p * d ∣ a := (Nat.mul_dvd_mul_right (dvd_pow_self p hk) d).trans hit
  have hdD := orders p hp hp2 n hn hs h5 ho he first
  have hdodd := ho.of_dvd_nat ((dvd_mul_left d p).trans first)
  have hpd : p ∣ 2 ^ d + 1 := (seed_iff_order hdodd).mpr (dvd_refl d)
  have hpS : p ∈ S := Finset.mem_Icc.mpr ⟨hp.two_le,
    (Nat.le_of_dvd (Nat.succ_pos _) hpd).trans
      (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide : 0 < 2) hdD) 1)⟩
  have hkK : k ≤ K p := by
    by_contra! h
    have hdiv := (Nat.mul_dvd_mul_right (Nat.pow_dvd_pow p h) d).trans hit
    have hchoice : K p = (exclusions p hp hp2).choose := dif_pos ⟨hp, hp2⟩
    rw [hchoice] at hdiv
    exact (exclusions p hp hp2).choose_spec n hn hs h5 ho he hdiv
  exact (Nat.pow_dvd_pow p hkK).trans (Finset.dvd_prod_of_mem (fun q => q ^ K q) hpS)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
