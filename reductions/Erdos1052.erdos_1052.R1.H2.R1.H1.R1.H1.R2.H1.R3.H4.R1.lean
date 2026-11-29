import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H1_R3

/-!
# Prime-power divisors of the exponent of 3

For each prime p ≥ 5 dividing e, a prime q of (3^e+1)/(3^(e/p)+1)
detects the full p-part of e in the multiplicative order of 3. We can choose
q so that the excess of v_p(q-1) over v_p(e) is strictly less than
v_p(3^(p-1)-1). The excess vanishes at a non-Wieferich index. When e
is even we find an odd seed prime with v₂(q-1) = v₂(ord_q(3)) = v₂(e)+1.
The parent sieve forces 576 to divide e whenever 9 divides e.

Credit: @UlteriorAI. The unitary product and odd-power quotient congruence
are from @adammcarter. The related base-16 layer argument is due to
@rodolfoquint (PrimeLayerDepthCases). Here the base is 3 and the cofactor
e/p is unrestricted. We use Mathlib’s lifting-the-exponent theorems.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H1_R3_H4_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (exists_quot_mod prod_eq_two_mul)

private theorem prime_factor_not_one {L d : ℕ} (pos : 0 < L) (h : ¬ d ∣ L - 1) :
    ∃ q : ℕ, q.Prime ∧ q ∣ L ∧ ¬ d ∣ q - 1 := by
  classical
  by_contra! all
  have prod : 1 ≡ (∏ q ∈ L.primeFactors, q ^ L.factorization q) [MOD d] := by
    apply Finset.prod_induction _ (fun x : ℕ => 1 ≡ x [MOD d])
    · intro a b ha hb
      simpa only [one_mul] using ha.mul hb
    · rfl
    · intro q hq
      have prime := Nat.prime_of_mem_primeFactors hq
      have cong := (Nat.modEq_iff_dvd' prime.one_le).mpr
        (all q prime (Nat.dvd_of_mem_primeFactors hq))
      simpa only [one_pow] using cong.pow (L.factorization q)
  rw [← Nat.prod_primeFactors_pow_factorization pos.ne'] at prod
  exact h ((Nat.modEq_iff_dvd' pos).mp prod)

/-- A divisor newly acquired when multiplying u by p contains the full
p-power of the enlarged integer. -/
private theorem new_divisor_valuation {p u t : ℕ} (hp : p.Prime) (hu : 0 < u)
    (whole : t ∣ p * u) (previous : ¬ t ∣ u) :
    t.factorization p = (p * u).factorization p := by
  obtain ⟨c, eq⟩ := whole
  have cop : ¬ p ∣ c := by
    rintro ⟨b, rfl⟩
    apply previous
    refine ⟨b, Nat.eq_of_mul_eq_mul_left hp.pos ?_⟩
    calc
      p * u = t * (p * b) := eq
      _ = p * (t * b) := by ring
  have nz : t * c ≠ 0 := eq ▸ (mul_ne_zero hp.ne_zero hu.ne')
  rw [eq, Nat.factorization_mul (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz),
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd cop, add_zero]

/-- A prime dividing the seed at pm and absent from the seed at m
retains the full p-part of pm in its multiplicative order. -/
private theorem order_layer {m p q : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hm : 0 < m) (hq : q.Prime) (seed : q ∣ 3 ^ (p * m) + 1)
    (fresh : ¬ q ∣ 3 ^ m + 1) :
    (orderOf (3 : ZMod q)).factorization p = (p * m).factorization p := by
  let : Fact q.Prime := ⟨hq⟩
  let o := orderOf (3 : ZMod q)
  have neg : (3 : ZMod q) ^ (p * m) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    simpa using (ZMod.natCast_eq_zero_iff _ _).mpr seed
  have whole : o ∣ 2 * (p * m) := by
    apply orderOf_dvd_of_pow_eq_one
    rw [two_mul, pow_add, neg]
    simp
  have previous : ¬ o ∣ 2 * m := by
    intro hd
    have unit := orderOf_dvd_iff_pow_eq_one.mp hd
    obtain ⟨j, hj⟩ := hp.odd_of_ne_two (by omega)
    have ex : p * m = (2 * m) * j + m := by rw [hj]; ring
    change (3 : ZMod q) ^ (2 * m) = 1 at unit
    rw [ex, pow_add, pow_mul, unit, one_pow, one_mul] at neg
    apply fresh
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [neg]
    simp
  have eq := new_divisor_valuation hp (show 0 < 2 * m by positivity)
    (show o ∣ p * (2 * m) by convert whole using 1; ring) previous
  rw [show p * (2 * m) = 2 * (p * m) by ring,
    Nat.factorization_mul (by decide) (mul_ne_zero hp.ne_zero hm.ne'),
    Finsupp.add_apply, Nat.factorization_eq_zero_of_lt (show 2 < p by omega), zero_add] at eq
  exact eq

/-- The p-part of e is witnessed at a prime with at most the indicated
Fermat valuation excess, for every cofactor m = e/p. -/
theorem exists_order_witness {p m : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hm : 0 < m)
    (simple : ¬ p ^ 2 ∣ 3 ^ (p * m) + 1) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ 3 ^ (p * m) + 1 ∧ ¬ q ∣ 3 ^ m + 1 ∧
      (orderOf (3 : ZMod q)).factorization p = (p * m).factorization p ∧
      (q - 1).factorization p < (p * m).factorization p + (3 ^ (p - 1) - 1).factorization p := by
  let : Fact p.Prime := ⟨hp⟩
  let x := 3 ^ m
  let f := 3 ^ (p - 1)
  have odd := hp.odd_of_ne_two (by omega)
  obtain ⟨L, product, residue⟩ := exists_quot_mod (z := x) odd
  have pos : 0 < L := by
    by_contra! h
    have : L = 0 := by omega
    simp [this] at product
  have seedEq : 3 ^ (p * m) + 1 = (x + 1) * L := by
    simpa only [x, ← pow_mul, Nat.mul_comm m p, Nat.add_comm 1] using product
  have hx : ¬ p ∣ 3 := fun d => by have := Nat.le_of_dvd (by decide : 0 < 3) d; omega
  have cf : Nat.Coprime 3 p := (hp.coprime_iff_not_dvd.mpr hx).symm
  have fg : 1 < f := Nat.one_lt_pow (by omega) (by decide : 1 < (3 : ℕ))
  have fp : p ∣ f - 1 := Nat.dvd_of_mod_eq_zero (Nat.pow_card_sub_one_sub_one_mod_card hp cf)
  have lift : (f ^ m - 1).factorization p = (f - 1).factorization p + m.factorization p := by
    simp only [Nat.factorization_def _ hp]
    simpa only [one_pow] using
      (padicValNat.pow_sub_pow odd fg fp (fun d => hx (hp.dvd_of_dvd_pow d)) hm.ne')
  have powers : x ^ p = x * f ^ m := by
    dsimp [x, f]
    rw [← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    have e : p = (p - 1) + 1 := by omega
    calc
      m * p = m * ((p - 1) + 1) := congrArg (m*·) e
      _ = m + (p - 1) * m := by ring
  have difference : (x + 1) * (L - 1) = x * (f ^ m - 1) := by
    rw [Nat.mul_sub, Nat.mul_one, ← product, powers, Nat.mul_sub, Nat.mul_one]
    omega
  let D := p ^ ((f - 1).factorization p + m.factorization p + 1)
  have missing : ¬ D ∣ L - 1 := by
    intro hd
    have hd' : D ∣ (x + 1) * (L - 1) := dvd_mul_of_dvd_right hd _
    rw [difference] at hd'
    have cx : D.Coprime x := (hp.coprime_iff_not_dvd.mpr hx).pow _ _
    have high := cx.dvd_of_dvd_mul_left hd'
    have fnz : f ^ m - 1 ≠ 0 := Nat.sub_ne_zero_of_lt (Nat.one_lt_pow hm.ne' fg)
    apply Nat.pow_succ_factorization_not_dvd fnz hp
    simpa only [D, lift] using high
  obtain ⟨q, qprime, qL, qdepth⟩ := prime_factor_not_one pos missing
  have seed : q ∣ 3 ^ (p * m) + 1 := seedEq ▸ dvd_mul_of_dvd_right qL _
  have fresh : ¬ q ∣ x + 1 := by
    intro qx
    have qp := (Nat.ModEq.dvd_iff (show L ≡ p [MOD x + 1] from residue) qx).mp qL
    have eq := (Nat.prime_dvd_prime_iff_eq qprime hp).mp qp
    subst q
    apply simple
    rw [seedEq, sq]
    exact mul_dvd_mul qx qL
  have q2 : q ≠ 2 := by
    rintro rfl
    exact fresh (even_iff_two_dvd.mp ((show Odd (3 : ℕ) by decide).pow.add_one))
  have hi : (q - 1).factorization p < (f - 1).factorization p + m.factorization p + 1 := by
    by_contra! h
    exact qdepth ((hp.pow_dvd_iff_le_factorization (by have := qprime.two_le; omega)).mpr h)
  refine ⟨q, qprime, q2, seed, fresh, order_layer hp hp5 hm qprime seed fresh, ?_⟩
  rw [Nat.factorization_mul hp.ne_zero hm.ne', Finsupp.add_apply, hp.factorization_self]
  change (q - 1).factorization p < 1 + m.factorization p + (f - 1).factorization p
  omega

/-- At the index 2 there is an odd seed prime with the exact dyadic order
and no excess dyadic divisibility in q-1. -/
theorem even_order_witness {e : ℕ} (pos : 0 < e) (even : Even e) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ 3 ^ e + 1 ∧
      (orderOf (3 : ZMod q)).factorization 2 = e.factorization 2 + 1 ∧
      (q - 1).factorization 2 = e.factorization 2 + 1 := by
  have two : 2 ∣ 3 ^ e + 1 := even_iff_two_dvd.mp ((show Odd (3 : ℕ) by decide).pow.add_one)
  obtain ⟨L, hL⟩ := two
  have gt : 1 < (3:ℕ) ^ e := Nat.one_lt_pow pos.ne' (by decide)
  have Lgt : 1 < L := by omega
  have diff : 3 ^ e - 1 = 2 * (L - 1) := by omega
  have lte := padicValNat.pow_two_sub_one (by decide : 1 < 3) (by decide) pos.ne' even
  have v4 : padicValNat 2 4 = 2 := by
    rw [← Nat.factorization_def _ Nat.prime_two]
    exact Nat.factorization_pow_self (n := 2) Nat.prime_two
  have v2 : padicValNat 2 2 = 1 := by
    rw [← Nat.factorization_def _ Nat.prime_two, Nat.prime_two.factorization_self]
  change padicValNat 2 (3 ^ e - 1) + 1 = padicValNat 2 4 + padicValNat 2 2 + padicValNat 2 e at lte
  rw [v4, v2, ← Nat.factorization_def _ Nat.prime_two, ← Nat.factorization_def _ Nat.prime_two,
    diff, Nat.factorization_mul (by decide) (by omega), Finsupp.add_apply,
    Nat.prime_two.factorization_self] at lte
  have valuation : (L - 1).factorization 2 = e.factorization 2 + 1 := by omega
  have missing := Nat.pow_succ_factorization_not_dvd (show L - 1 ≠ 0 by omega) Nat.prime_two
  rw [valuation] at missing
  obtain ⟨q, prime, divides, depth⟩ := prime_factor_not_one (by omega : 0 < L) missing
  have q2 : q ≠ 2 := by
    rintro rfl
    have plus : 2 ∣ L - 1 := Nat.dvd_of_factorization_pos (by omega : (L - 1).factorization 2 ≠ 0)
    omega
  have seed : q ∣ 3 ^ e + 1 := hL ▸ dvd_mul_of_dvd_right divides _
  let : Fact q.Prime := ⟨prime⟩
  let o := orderOf (3 : ZMod q)
  have neg : (3 : ZMod q) ^ e = -1 := by
    apply eq_neg_of_add_eq_zero_left
    simpa using (ZMod.natCast_eq_zero_iff _ _).mpr seed
  have nz : (3 : ZMod q) ≠ 0 := by
    intro zero
    rw [zero, zero_pow pos.ne'] at neg
    simp at neg
  have card := ZMod.orderOf_dvd_card_sub_one nz
  have whole : o ∣ 2 * e := by
    apply orderOf_dvd_of_pow_eq_one
    rw [two_mul, pow_add, neg]
    simp
  have old : ¬ o ∣ e := by
    intro hd
    have one : (3 : ZMod q) ^ e = 1 := orderOf_dvd_iff_pow_eq_one.mp hd
    have zero : (2 : ZMod q) = 0 := by linear_combination neg - one
    have d : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using zero)
    exact q2 ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp d)
  have ord := new_divisor_valuation Nat.prime_two pos whole old
  rw [Nat.factorization_mul (by decide) pos.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_self, add_comm] at ord
  have qpos : q - 1 ≠ 0 := by have := prime.two_le; omega
  have le := ((Nat.factorization_prime_le_iff_dvd
    (show o ≠ 0 by intro z; change o ∣ q - 1 at card; simp [z, qpos] at card) qpos).mpr card) 2 Nat.prime_two
  have upper : (q - 1).factorization 2 < e.factorization 2 + 1 + 1 := by
    by_contra! high
    exact depth ((Nat.prime_two.pow_dvd_iff_le_factorization qpos).mpr high)
  exact ⟨q, prime, q2, seed, ord, by omega⟩

/-- An odd-multiple exclusion doubles any divisor already known. -/
private theorem double_divisor {e d : ℕ} (hd : d ∣ e) (excluded : e % (2 * d) ≠ d) :
    2 * d ∣ e := by
  obtain ⟨k, rfl⟩ := hd
  rw [Nat.mul_comm 2 d, Nat.mul_mod_mul_left] at excluded
  have even : 2 ∣ k := by
    by_contra odd
    have rem : k % 2 = 1 := by omega
    simp [rem] at excluded
  obtain ⟨j, rfl⟩ := even
  exact ⟨j, by ring⟩

theorem nine_forces_576 {e : ℕ} (nine : 9 ∣ e)
    (h6 : e % 12 ≠ 6) (h8 : e % 16 ≠ 8) (h9 : e % 18 ≠ 9)
    (h12 : e % 24 ≠ 12) (h16 : e % 32 ≠ 16) (h32 : e % 64 ≠ 32) : 576 ∣ e := by
  have d18 : 18 ∣ e := double_divisor nine h9
  have d12 : 12 ∣ e := double_divisor ((by decide : 6 ∣ 18).trans d18) h6
  have d24 : 24 ∣ e := double_divisor d12 h12
  have d16 : 16 ∣ e := double_divisor ((by decide : 8 ∣ 24).trans d24) h8
  have d32 : 32 ∣ e := double_divisor d16 h16
  have d64 : 64 ∣ e := double_divisor d32 h32
  exact (by decide : Nat.Coprime 9 64).mul_dvd_of_dvd_of_dvd nine d64

/-- For each fixed 2-part, bound the 3-part of the exponent on multiples of 576. -/
def H1 : Prop :=
  ∀ b : ℕ, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    let e := n.factorization 3
    41 ≤ e → 576 ∣ e → 2 ^ e.factorization 2 = b → 3 ^ e.factorization 3 ≤ A

/-- Bound the primary parts of orders at simple primes with bounded excess
relative to the Fermat valuation of the index prime. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = 3) →
    let e := n.factorization 3
    41 ≤ e → ∀ q ∈ n.primeFactors, n.factorization q = 1 → q ∣ 3 ^ e + 1 →
    ∀ p : ℕ, p.Prime → p ≠ 3 →
    let o := orderOf (3 : ZMod q)
    p ∣ o → (q - 1).factorization p < o.factorization p + (3 ^ (p - 1) - 1).factorization p →
    p ^ o.factorization p ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H1_R3.H4 := by
  classical
  rintro localBound ⟨B, orders⟩
  choose A small using localBound
  let M := (Finset.range (B + 1)).sup A
  let C := max (max 3 M) B
  refine ⟨C.factorial, ?_⟩
  intro n hn sole _ sieve large _ _ _
  let e := n.factorization 3
  have en : e ≠ 0 := by dsimp [e]; omega
  have n0 := hn.2.ne'
  have three : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three, (by decide : 3 ∣ 3 ^ 2).trans ((sole 3).mpr rfl).2.2, n0⟩
  have seed : 3 ^ e + 1 ∣ 2 * n := by
    rw [← prod_eq_two_mul hn]
    simpa only [e, add_comm (3 ^ n.factorization 3) 1] using
      (Finset.dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) three)
  have simple_prime {q : ℕ} (hq : q.Prime) (q2 : q ≠ 2) (qs : q ∣ 3 ^ e + 1) :
      q ∈ n.primeFactors ∧ n.factorization q = 1 := by
    have qn : q ∣ n := ((Nat.coprime_primes hq Nat.prime_two).mpr q2).dvd_of_dvd_mul_left
      (qs.trans seed)
    have q3 : q ≠ 3 := by
      rintro rfl
      have d : 3 ∣ 3 ^ e := dvd_pow_self 3 en
      exact (by decide : ¬ 3 ∣ 1) ((Nat.dvd_add_iff_right d).mpr qs)
    refine ⟨Nat.mem_primeFactors.mpr ⟨hq, qn, n0⟩, ?_⟩
    have pos := hq.factorization_pos_of_dvd n0 qn
    have no : ¬ 2 ≤ n.factorization q := fun h => q3 ((sole q).mp
      ⟨hq, q2, (hq.pow_dvd_iff_le_factorization n0).mpr h⟩)
    omega
  have two_bound (divides : 2 ∣ e) : 2 ^ e.factorization 2 ≤ B := by
    obtain ⟨q, prime, q2, qs, ov, qv⟩ :=
      even_order_witness (Nat.pos_of_ne_zero en) (even_iff_two_dvd.mpr divides)
    obtain ⟨mem, simple⟩ := simple_prime prime q2 qs
    have op : 2 ∣ orderOf (3 : ZMod q) := Nat.dvd_of_factorization_pos (by rw [ov]; omega)
    have fv : ((3:ℕ) ^ (2 - 1) - 1).factorization 2 = 1 := Nat.prime_two.factorization_self
    have bound := orders n hn sole large q mem simple qs 2 Nat.prime_two (by decide) op
      (by rw [ov, qv, fv]; omega)
    rw [ov] at bound
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ _)).trans bound
  have prime_power_bound (p : ℕ) (hp : p.Prime) (divides : p ∣ e) :
      p ^ e.factorization p ≤ C := by
    by_cases p3 : p = 3
    · subst p
      by_cases nine : 9 ∣ e
      · have h576 := nine_forces_576 nine (sieve 6 (by decide)) (sieve 8 (by decide))
          (sieve 9 (by decide)) (sieve 12 (by decide)) (sieve 16 (by decide)) (sieve 32 (by decide))
        have bin := two_bound ((by decide : 2 ∣ 576).trans h576)
        have member : 2 ^ e.factorization 2 ∈ Finset.range (B + 1) :=
          Finset.mem_range.mpr (by omega)
        have selected : A (2 ^ e.factorization 2) ≤ M := Finset.le_sup member
        exact (small _ n hn sole large h576 rfl).trans
          (selected.trans ((le_max_right 3 M).trans (le_max_left _ _)))
      · have low : e.factorization 3 ≤ 1 := by
          by_contra! high
          exact nine ((Nat.prime_three.pow_dvd_iff_le_factorization en).mpr
            (show 2 ≤ e.factorization 3 by omega))
        have bound : 3 ^ e.factorization 3 ≤ 3 := by
          simpa using (Nat.pow_le_pow_right (by decide : 0 < 3) low)
        exact bound.trans ((le_max_left 3 M).trans (le_max_left _ _))
    by_cases p2 : p = 2
    · subst p
      exact (two_bound divides).trans (le_max_right _ _)
    have hp5 : 5 ≤ p := by
      have := hp.two_le
      have p4 : p ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hp
      omega
    obtain ⟨m, hm⟩ := divides
    have mp : 0 < m := Nat.pos_of_ne_zero fun h => en (hm.trans (by simp [h]))
    have cp : p.Coprime 2 := (Nat.coprime_primes hp Nat.prime_two).mpr (by omega)
    have square : ¬ p ^ 2 ∣ 3 ^ (p * m) + 1 := by
      intro h
      rw [← hm] at h
      have pn : p ^ 2 ∣ n := (cp.pow_left 2).dvd_of_dvd_mul_left (h.trans seed)
      have eq := (sole p).mp ⟨hp, by omega, pn⟩
      omega
    obtain ⟨q, hq, q2, qs, _, qo, excess⟩ := exists_order_witness hp hp5 mp square
    rw [← hm] at qs qo excess
    obtain ⟨qmem, simple⟩ := simple_prime hq q2 qs
    have op : p ∣ orderOf (3 : ZMod q) := by
      apply Nat.dvd_of_factorization_pos
      rw [qo]
      exact (hp.factorization_pos_of_dvd en ⟨m, hm⟩).ne'
    have bound := orders n hn sole large q qmem simple qs p hp p3 op (qo ▸ excess)
    rw [qo] at bound
    exact bound.trans (le_max_right _ _)
  apply Nat.le_of_dvd (Nat.factorial_pos _)
  apply (Nat.factorization_prime_le_iff_dvd en (Nat.factorial_ne_zero _)).mp
  intro p hp
  by_cases hd : p ∣ e
  · apply (hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).mp
    exact Nat.dvd_factorial (pow_pos hp.pos _) (prime_power_bound p hp hd)
  · simp [Nat.factorization_eq_zero_of_not_dvd hd]

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H1_R3_H4_R1
