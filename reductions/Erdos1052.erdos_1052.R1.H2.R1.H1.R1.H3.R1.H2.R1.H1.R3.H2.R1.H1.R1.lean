import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H2_R1

/-!
For an odd index a, the factor 3 in each shorter seed carries no excess
when 3 divides n exactly once. Removing that factor gives a strict size
budget for all the remaining primes. We apply it twice, at a/p and at
a/p^j with j = ⌈k/2⌉, to force a single prime with large excess relative
to its multiplicity in the corresponding seed. In the second case the
order of -2 at that prime also contains p^(k-j+1).

The full-seed excess and the preceding product bound are from @sarrazola
(Left to Solve reduction #65732).
-/
-- Credit: @UlteriorAI
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H2_R1_H1_R1

open Finset
open scoped Classical

private theorem three_dvd_seed {u : ℕ} (odd : Odd u) : 3 ∣ 2^u + 1 := by
  simpa using odd.nat_add_dvd_pow_add_pow (2 : ℕ) 1

/-- The prime powers supported on T occupy at most half of 2^u, since
the missing primary component at 3 is at least 3. -/
private theorem seed_budget {u : ℕ} (odd : Odd u) (T : Finset ℕ)
    (sub : T ⊆ (2^u+1).primeFactors) (miss : 3 ∉ T) :
    (∏ b ∈ T, b^(2^u+1).factorization b) ≤ 2^(u-1) := by
  let N := 2^u+1
  let W := ∏ b ∈ T, b^N.factorization b
  have nz : N ≠ 0 := Nat.succ_ne_zero _
  have div := three_dvd_seed odd
  have ins : insert 3 T ⊆ N.primeFactors :=
    insert_subset_iff.mpr ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_three,div,nz⟩,sub⟩
  have part := prod_dvd_prod_of_subset _ _ (fun b => b^N.factorization b) ins
  rw [← Nat.prod_primeFactors_pow_factorization nz, prod_insert miss] at part
  have one : 1 ≤ N.factorization 3 := Nat.prime_three.factorization_pos_of_dvd nz div
  have three : 3 ≤ 3^N.factorization 3 := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 3) one
  have bound := (Nat.mul_le_mul_right W three).trans (Nat.le_of_dvd (Nat.succ_pos _) part)
  change 3*W ≤ 2^u+1 at bound
  change W ≤ 2^(u-1)
  have two := congrArg (fun v => (2:ℕ)^v) (Nat.sub_add_cancel (show 1 ≤ u from odd.pos))
  simp only [pow_succ] at two
  omega

private theorem capped_product {u m : ℕ} (odd : Odd u) (T : Finset ℕ)
    (e : ℕ → ℕ) (sub : T ⊆ (2^u+1).primeFactors) (miss : 3 ∉ T)
    (cap : ∀ b ∈ T, e b * 8 ≤ (2^u+1).factorization b * m) :
    (∏ b ∈ T, b^(e b))^8 ≤ 2^((u-1)*m) := by
  calc
    _ = ∏ b ∈ T, (b^(e b))^8 := (prod_pow ..).symm
    _ ≤ ∏ b ∈ T, (b^(2^u+1).factorization b)^m := by
      apply prod_le_prod'
      intro b hb
      rw [←pow_mul, ←pow_mul]
      exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (sub hb)).pos (cap b hb)
    _ = (∏ b ∈ T, b^(2^u+1).factorization b)^m := prod_pow ..
    _ ≤ (2^(u-1))^m := Nat.pow_le_pow_left (seed_budget odd T sub miss) _
    _ = _ := (pow_mul ..).symm

/-- If the order divides a but fails to divide a/p^j, its complementary
factor in a has p-adic valuation less than j. -/
private theorem order_at_level {a b p k j : ℕ} (odd : Odd a) (hp : p.Prime)
    (hpk : p^k ∣ a) (hj : j ≤ k) (hb : b.Prime) (hb2 : b ≠ 2)
    (full : b ∣ 2^a+1) (off : ¬ b ∣ 2^(a/p^j)+1) :
    p^(k-j+1) ∣ orderOf (-2 : ZMod b) ∧ p^(k-j+1) ∣ b-1 := by
  let inst : Fact b.Prime := ⟨hb⟩
  let d := orderOf (-2 : ZMod b)
  have pd : p^j ∣ a := (pow_dvd_pow p hj).trans hpk
  have shortOdd := Odd.of_dvd_nat odd (Nat.div_dvd_of_dvd pd)
  have criterion (v : ℕ) (ov : Odd v) : b ∣ 2^v+1 ↔ (-2 : ZMod b)^v = 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ov.neg_pow]
    constructor <;> intro h <;> linear_combination -h
  have da : d ∣ a := orderOf_dvd_of_pow_eq_one ((criterion a odd).mp full)
  obtain ⟨c,hc⟩ := da
  have prodNZ : d*c ≠ 0 := hc ▸ odd.pos.ne'
  obtain ⟨dn,cn⟩ := mul_ne_zero_iff.mp prodNZ
  have low : c.factorization p < j := by
    by_contra! large
    obtain ⟨v,hv⟩ := (hp.pow_dvd_iff_le_factorization cn).mpr large
    apply off
    apply (criterion _ shortOdd).mpr
    apply orderOf_dvd_iff_pow_eq_one.mp
    change d ∣ a / p^j
    rw [hc,hv,show d*(p^j*v) = d*v*p^j by ring, Nat.mul_div_cancel _ (pow_pos hp.pos _)]
    exact dvd_mul_right _ _
  have total := (hp.pow_dvd_iff_le_factorization odd.pos.ne').mp hpk
  rw [hc,Nat.factorization_mul dn cn,Finsupp.add_apply] at total
  have high : p^(k-j+1) ∣ d := (hp.pow_dvd_iff_le_factorization dn).mpr (by omega)
  have unit : (-2 : ZMod b) ≠ 0 := by
    intro h
    have z : ((2 : ℕ) : ZMod b) = 0 := by push_cast; linear_combination -h
    exact hb2 ((Nat.prime_dvd_prime_iff_eq hb Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff _ _).mp z))
  exact ⟨high,high.trans (ZMod.orderOf_dvd_card_sub_one unit)⟩

/-- A large product of excess prime powers has a single witness at one
of the two indicated orders. The estimates retain the multiplicity in
the shorter seed, including at primes where the seed is not squarefree. -/
theorem inherited_witness {a p k : ℕ} (odd : Odd a) (hp : p.Prime) (p7 : 7 ≤ p)
    (hpk : p^k ∣ a) (big : 256 < p^k) (T : Finset ℕ) (e : ℕ → ℕ)
    (roots : ∀ b ∈ T, b.Prime ∧ b ≠ 2 ∧ b ∣ 2^a+1 ∧ b ∣ 2^(a/p)+1)
    (atThree : e 3 = 0) (mass : 2^(a/4) ≤ ∏ b ∈ T, b^(e b)) :
    let j := (k+1)/2
    let u := a / p^j
    (∃ b ∈ T, b ∣ 2^u+1 ∧ (2^u+1).factorization b * p^j < e b * 8) ∨
    (∃ b ∈ T, ¬ b ∣ 2^u+1 ∧ p^(k-j+1) ∣ orderOf (-2 : ZMod b) ∧
      p^(k-j+1) ∣ b-1 ∧ (2^(a/p)+1).factorization b * p < e b * 8) := by
  let j := (k+1)/2
  let D := p^j
  let u := a/D
  let v := a/p
  let C := (T.erase 3).filter (fun b => b ∣ 2^u+1)
  let L := (T.erase 3).filter (fun b => ¬ b ∣ 2^u+1)
  have kp : 0 < k := by by_contra! h; simp [show k=0 by omega] at big
  have jk : j ≤ k := by dsimp [j]; omega
  have pd : D ∣ a := (pow_dvd_pow p jk).trans hpk
  have pa : p ∣ a := (dvd_pow_self p kp.ne').trans hpk
  have ou : Odd u := Odd.of_dvd_nat odd (Nat.div_dvd_of_dvd pd)
  have ov : Odd v := Odd.of_dvd_nat odd (Nat.div_dvd_of_dvd pa)
  have infoC {b} (h : b ∈ C) : b ∈ T ∧ b ≠ 3 ∧ b ∣ 2^u+1 := by
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    exact ⟨(mem_erase.mp h₁).2,(mem_erase.mp h₁).1,h₂⟩
  have infoL {b} (h : b ∈ L) : b ∈ T ∧ b ≠ 3 ∧ ¬ b ∣ 2^u+1 := by
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    exact ⟨(mem_erase.mp h₁).2,(mem_erase.mp h₁).1,h₂⟩
  dsimp only
  by_contra! both
  obtain ⟨early,late⟩ := both
  have first := capped_product (m := D) ou C e
    (fun b hb => Nat.mem_primeFactors.mpr ⟨(roots _ (infoC hb).1).1,(infoC hb).2.2,Nat.succ_ne_zero _⟩)
    (fun h => (infoC h).2.1 rfl) (fun b hb => early b (infoC hb).1 (infoC hb).2.2)
  have second := capped_product (m := p) ov L e
    (fun b hb => Nat.mem_primeFactors.mpr ⟨(roots _ (infoL hb).1).1,
      (roots _ (infoL hb).1).2.2.2,Nat.succ_ne_zero _⟩)
    (fun h => (infoL h).2.1 rfl) (by
      intro b hb
      obtain ⟨bt,_,off⟩ := infoL hb
      obtain ⟨pb,b2,full,_⟩ := roots b bt
      obtain ⟨ord,div⟩ := order_at_level odd hp hpk jk pb b2 full off
      exact late b bt off ord div)
  have erase : (∏ b ∈ T.erase 3, b^(e b)) = ∏ b ∈ T, b^(e b) := by
    apply prod_subset (erase_subset ..)
    intro b hb miss
    have eq : b=3 := by_contra fun h => miss (mem_erase.mpr ⟨h,hb⟩)
    simp [eq,atThree]
  have split : (∏ b ∈ C, b^(e b)) * (∏ b ∈ L, b^(e b)) = ∏ b ∈ T, b^(e b) :=
    (prod_filter_mul_prod_filter_not ..).trans erase
  have bound : ((2:ℕ)^(a/4))^8 ≤ 2^((u-1)*D) * 2^((v-1)*p) := (Nat.pow_le_pow_left mass 8).trans (by
    rw [←split,mul_pow]
    exact Nat.mul_le_mul first second)
  rw [←pow_mul,←pow_add] at bound
  have ex := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp bound
  have eu : (u-1)*D + D = a := by
    rw [←Nat.succ_mul,show (u-1).succ = u from Nat.sub_add_cancel ou.pos]
    exact Nat.div_mul_cancel pd
  have ev : (v-1)*p + p = a := by
    rw [←Nat.succ_mul,show (v-1).succ = v from Nat.sub_add_cancel ov.pos]
    exact Nat.div_mul_cancel pa
  have posD : 0 < D := pow_pos hp.pos _
  omega

/-- Bound the prime power when one prime in the shorter seed carries
excess multiplicity more than p^j/8 times its multiplicity there. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z) ∧
      (∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ)))) ≤ 2101/2097) →
    n.factorization 3=1 → padicValNat 2 n % 2=1 →
    ∀ p k : ℕ, p.Prime → p%3=1 → p^k ∣ padicValNat 2 n → 256 < p^k →
    ∀ q ∈ n.primeFactors, ¬q ∣ 2^padicValNat 2 n+1 → q%24=7 →
    Odd (n.factorization q) → 2^((p^k).sqrt/2+1) ∣ q+1 →
    (∃ b ∈ n.primeFactors, b≠2 ∧ b≠q ∧ q ∣ 1+b^n.factorization b) →
    let a := padicValNat 2 n
    let j := (k+1)/2
    let u := a / p^j
    let T := ((n.primeFactors.erase 2).filter (fun b => b ∣ 2^a+1)).filter (fun b => b ∣ 2^(a/p)+1)
    let e := fun b => n.factorization b - (2^a+1).factorization b
    2^(a/4) ≤ (∏ b ∈ T, b^(e b)) →
    (∃ b ∈ T, b ∣ 2^u+1 ∧ (2^u+1).factorization b * p^j < e b * 8) → p^k ≤ B

/-- If all shorter-seed multiplicities obey the cap, an inherited prime
outside that seed has both high p-power order and excess multiplicity
more than p/8 times its multiplicity in the seed at a/p. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z) ∧
      (∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ)))) ≤ 2101/2097) →
    n.factorization 3=1 → padicValNat 2 n % 2=1 →
    ∀ p k : ℕ, p.Prime → p%3=1 → p^k ∣ padicValNat 2 n → 256 < p^k →
    ∀ q ∈ n.primeFactors, ¬q ∣ 2^padicValNat 2 n+1 → q%24=7 →
    Odd (n.factorization q) → 2^((p^k).sqrt/2+1) ∣ q+1 →
    (∃ b ∈ n.primeFactors, b≠2 ∧ b≠q ∧ q ∣ 1+b^n.factorization b) →
    let a := padicValNat 2 n
    let j := (k+1)/2
    let u := a / p^j
    let T := ((n.primeFactors.erase 2).filter (fun b => b ∣ 2^a+1)).filter (fun b => b ∣ 2^(a/p)+1)
    let e := fun b => n.factorization b - (2^a+1).factorization b
    2^(a/4) ≤ (∏ b ∈ T, b^(e b)) →
    (∀ b ∈ T, b ∣ 2^u+1 → e b * 8 ≤ (2^u+1).factorization b * p^j) →
    (∃ b ∈ T, ¬ b ∣ 2^u+1 ∧ p^(k-j+1) ∣ orderOf (-2 : ZMod b) ∧
      p^(k-j+1) ∣ b-1 ∧ (2^(a/p)+1).factorization b * p < e b * 8) → p^k ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H2_R1.H1 := by
  rintro ⟨B,hB⟩ ⟨C,hC⟩
  refine ⟨max B C, ?_⟩
  intro n hn S hs card bad three am p k hp res div big q qn off qr qo exp src
  let a := padicValNat 2 n
  let j := (k+1)/2
  let u := a/p^j
  let T := ((n.primeFactors.erase 2).filter (fun b => b ∣ 2^a+1)).filter (fun b => b ∣ 2^(a/p)+1)
  let e := fun b => n.factorization b - (2^a+1).factorization b
  change 2^(a/4) ≤ (∏ b ∈ T, b^(e b)) → p^k ≤ max B C
  intro mass
  have odd : Odd a := Nat.odd_iff.mpr am
  have atThree : e 3 = 0 := by
    change n.factorization 3 - (2^a+1).factorization 3 = 0
    rw [three]
    exact Nat.sub_eq_zero_of_le
      (Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero _) (three_dvd_seed odd))
  have roots (b : ℕ) (hb : b ∈ T) : b.Prime ∧ b ≠ 2 ∧ b ∣ 2^a+1 ∧ b ∣ 2^(a/p)+1 := by
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hb
    obtain ⟨h₃,h₄⟩ := mem_filter.mp h₁
    obtain ⟨b2,bn⟩ := mem_erase.mp h₃
    exact ⟨Nat.prime_of_mem_primeFactors bn,b2,h₄,h₂⟩
  have p7 : 7 ≤ p := by
    have lo := hp.two_le
    by_contra! small
    interval_cases p <;> contradiction
  have witness := inherited_witness odd hp p7 div big T e roots atThree mass
  by_cases early : ∃ b ∈ T, b ∣ 2^u+1 ∧ (2^u+1).factorization b * p^j < e b * 8
  · exact (hB n hn S hs card bad three am p k hp res div big q qn off qr qo exp src mass early).trans
      (Nat.le_max_left ..)
  · have cap (b : ℕ) (hb : b ∈ T) (hit : b ∣ 2^u+1) :
        e b * 8 ≤ (2^u+1).factorization b * p^j :=
      le_of_not_gt (fun h => early ⟨b,hb,hit,h⟩)
    exact (hC n hn S hs card bad three am p k hp res div big q qn off qr qo exp src mass cap
      (witness.resolve_left early)).trans (Nat.le_max_right ..)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H2_R1_H1_R1
