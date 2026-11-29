import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3_H2_R2

/-!
# Counting the last non-Mersenne primes in successor trees

Expand each odd prime p into the odd prime factors of p+1 with multiplicity.
Mark p when it has at least one child and every child is Mersenne. Let W(n)
count all marks below the prime factors of n, including marks at the roots.
The odd balance gives the exact identity

  W(2^a+1) + W(odd part of σ*(c)) = W(c) + number of marked primes in S.

Every non-Mersenne odd prime has a mark somewhere in its expansion. Thus 3 is
the only possible binary seed prime of weight zero. Repeated factors of the
seed cost at most W(c), since the simple support is squarefree. Removing one
allowance from the weight of each distinct seed prime gives two bounds whose
conjunction is equivalent to the original estimate. One bounds the weight of
an individual tree. The other bounds the number of trees with more than one mark.

The additive successor weights adapt @Pixelstorm44's terminal-weight recursion
(upstream commit 0ce76ed93f) and @hkvst's prime occurrence accounting. We use
@Progren's odd balance, the Mersenne seed exclusion credited to @witeg4 (desk
note #128653), and @KoaOkano's distinct-prime valuation formula (commit 7e02190264).
The class being counted is from @itsrainingmani's parent reduction, PR #73510.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3_H2_R2_H1_R1

open Finset
open scoped Classical
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1 (odd_balance_eq mersenne_not_dvd_seed)

private theorem shift_pos (p : ℕ) : 0 < ordCompl[2] (1+p) :=
  Nat.ordCompl_pos 2 (by omega : 1+p ≠ 0)

private theorem shift_lt {p : ℕ} (hp : p.Prime) (h : 2 < p) : ordCompl[2] (1+p) < p := by
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
  have hd : 2 ∣ 1+p := ⟨k+1, by omega⟩
  rw [← Nat.ordCompl_div_of_dvd Nat.prime_two hd]
  exact (Nat.ordCompl_le _ _).trans_lt (by omega)

/-- Construct the additive weight for any prescribed mark on odd primes. -/
theorem exists_weight (mark : ℕ → ℕ) : ∃ W : ℕ → ℕ, W 2 = 0 ∧
    (∀ x y, x ≠ 0 → y ≠ 0 → W (x*y) = W x + W y) ∧
    (∀ p : ℕ, p.Prime → 2 < p → W p = mark p + W (ordCompl[2] (1+p))) := by
  let d (p : ℕ) := ordCompl[2] (1+p)
  let step (p : ℕ) (prior : ∀ q : ℕ, q < p → ℕ) : ℕ :=
    if h : d p < p ∧ 2 < p then mark p +
      ∑ q ∈ (d p).primeFactors.attach, (d p).factorization q.val *
        prior q.val ((Nat.le_of_mem_primeFactors q.property).trans_lt h.1)
    else 0
  let w (p : ℕ) : ℕ := Nat.strongRecOn p step
  let W (n : ℕ) := n.factorization.sum (fun p e => e * w p)
  have unroll (p : ℕ) : w p = step p (fun q _ => w q) := Nat.strongRecOn_eq step p
  have prime {p : ℕ} (hp : p.Prime) : W p = w p := by
    simp [W, hp.factorization, Finsupp.sum_single_index]
  refine ⟨W, ?_, ?_, ?_⟩
  · rw [prime Nat.prime_two, unroll]
    simp [step]
  · intro x y hx hy
    simp only [W, Nat.factorization_mul hx hy]
    exact Finsupp.sum_add_index' (fun _ => Nat.zero_mul _) (fun _ _ _ => Nat.add_mul ..)
  · intro p hp hl
    rw [prime hp, unroll]
    have h : d p < p ∧ 2 < p := ⟨shift_lt hp hl, hl⟩
    simp only [step, dif_pos h]
    exact congrArg (mark p + ·) (sum_attach (d p).primeFactors
      (fun q => (d p).factorization q * w q))

section Accounting

variable {W : ℕ → ℕ} (additive : ∀ x y, x ≠ 0 → y ≠ 0 → W (x*y) = W x + W y)
include additive

private theorem weight_one : W 1 = 0 := by
  have eq := additive 1 1 (by decide) (by decide)
  simp only [mul_one] at eq
  omega

private theorem weight_prod (S : Finset ℕ) (f : ℕ → ℕ) (nz : ∀ p ∈ S, f p ≠ 0) :
    W (∏ p ∈ S, f p) = ∑ p ∈ S, W (f p) := by
  induction S using Finset.induction_on with
  | empty => simp [weight_one additive]
  | @insert p S hp ih =>
    have tail := fun q (hq : q ∈ S) => nz q (mem_insert_of_mem hq)
    rw [prod_insert hp, sum_insert hp, additive _ _ (nz p (mem_insert_self ..))
      (prod_ne_zero_iff.mpr tail), ih tail]

private theorem weight_le_of_dvd {x y : ℕ} (hy : y ≠ 0) (h : x ∣ y) : W x ≤ W y := by
  obtain ⟨d, rfl⟩ := h
  rw [additive _ _ (mul_ne_zero_iff.mp hy).1 (mul_ne_zero_iff.mp hy).2]
  exact Nat.le_add_right _ _

/-- Repeating primes in a divisor of a core times a squarefree product costs at most W(c). -/
theorem squarefree_weight {m c : ℕ} {S : Finset ℕ} (hm : m ≠ 0) (hc : c ≠ 0)
    (ps : ∀ r ∈ S, r.Prime) (div : m ∣ c * ∏ r ∈ S, r) :
    (∑ q ∈ m.primeFactors, W q) ≤ W m ∧ W m ≤ W c + ∑ q ∈ m.primeFactors, W q := by
  let Q := m.primeFactors
  have qprime : ∀ q ∈ Q, q.Prime := fun _ => Nat.prime_of_mem_primeFactors
  have ns : (∏ r ∈ S, r) ≠ 0 := prod_ne_zero_iff.mpr fun r hr => (ps r hr).ne_zero
  have nq : (∏ q ∈ Q, q) ≠ 0 := prod_ne_zero_iff.mpr fun q hq => (qprime q hq).ne_zero
  have rad : m ∣ c * ∏ q ∈ Q, q := by
    apply (Nat.factorization_le_iff_dvd hm (mul_ne_zero hc nq)).mp
    intro q
    rw [Nat.factorization_mul hc nq, Finsupp.add_apply,
      OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3.support_val qprime]
    by_cases hq : q ∈ Q
    · rw [if_pos hq]
      have h := (Nat.factorization_le_iff_dvd hm (mul_ne_zero hc ns)).mpr div q
      rw [Nat.factorization_mul hc ns, Finsupp.add_apply,
        OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3.support_val ps] at h
      split_ifs at h <;> omega
    · have zero : m.factorization q = 0 := Finsupp.notMem_support_iff.mp hq
      rw [zero]
      exact Nat.zero_le _
  have eqn := weight_prod additive Q (fun q => q) (fun q hq => (qprime q hq).ne_zero)
  have lo := weight_le_of_dvd additive hm m.prod_primeFactors_dvd
  have hi := weight_le_of_dvd additive (mul_ne_zero hc nq) rad
  change W (∏ q ∈ Q, q) ≤ W m at lo
  rw [eqn] at lo
  rw [additive _ _ hc nq, eqn] at hi
  exact ⟨lo, hi⟩

/-- Odd product balance counts each mark in the simple support exactly once. -/
theorem mark_balance (P : ℕ → Prop) [DecidablePred P]
    (step : ∀ p : ℕ, p.Prime → 2 < p → W p = (if P p then 1 else 0) + W (ordCompl[2] (1+p)))
    {a k c : ℕ} {S : Finset ℕ} (hk : k ≠ 0) (hc : c ≠ 0)
    (primes : ∀ p ∈ S, p.Prime ∧ 2 < p)
    (bal : (2^a+1)*k*(∏ p ∈ S, ordCompl[2] (1+p)) = c*(∏ p ∈ S, p)) :
    W (2^a+1) + W k = W c + (S.filter P).card := by
  let d (p : ℕ) := ordCompl[2] (1+p)
  have ns : (2:ℕ)^a+1 ≠ 0 := Nat.succ_ne_zero _
  have nd : ∀ p ∈ S, d p ≠ 0 := fun p _ => (shift_pos p).ne'
  have np : ∀ p ∈ S, p ≠ 0 := fun p h => (primes p h).1.ne_zero
  change (2^a+1)*k*(∏ p ∈ S, d p) = c*(∏ p ∈ S, p) at bal
  have eqn := congrArg W bal
  rw [additive _ _ (mul_ne_zero ns hk) (prod_ne_zero_iff.mpr nd), additive _ _ ns hk,
    additive _ _ hc (prod_ne_zero_iff.mpr np), weight_prod additive S d nd,
    weight_prod additive S (fun p => p) np] at eqn
  have expansion : (∑ p ∈ S, W p) = (S.filter P).card + ∑ p ∈ S, W (d p) := by
    rw [card_filter, ← sum_add_distrib]
    exact sum_congr rfl (fun p h => step p (primes p h).1 (primes p h).2)
  rw [expansion] at eqn
  omega

/-- Every non-Mersenne odd prime has a marked descendant, possibly itself. -/
theorem positive_of_nonmersenne
    (step : ∀ p : ℕ, p.Prime → 2 < p →
      let d := fun q : ℕ => ordCompl[2] (1+q)
      W p = (if (d p).primeFactors.Nonempty ∧ ∀ q ∈ (d p).primeFactors, d q = 1 then 1 else 0) + W (d p))
    {p : ℕ} (hp : p.Prime) (hl : 2 < p) (live : ordCompl[2] (1+p) ≠ 1) : 0 < W p := by
  let d (r : ℕ) := ordCompl[2] (1+r)
  induction p using Nat.strong_induction_on with
  | h p ih =>
    have eq := step p hp hl
    change W p = (if (d p).primeFactors.Nonempty ∧ ∀ q ∈ (d p).primeFactors, d q = 1
      then 1 else 0) + W (d p) at eq
    obtain ⟨s,hs,hd⟩ := Nat.exists_prime_and_dvd live
    have non : (d p).primeFactors.Nonempty :=
      ⟨s, Nat.mem_primeFactors.mpr ⟨hs, hd, (shift_pos p).ne'⟩⟩
    by_cases all : ∀ q ∈ (d p).primeFactors, d q = 1
    · rw [if_pos ⟨non,all⟩] at eq
      omega
    · push Not at all
      obtain ⟨q,hq,child⟩ := all
      have hqp := Nat.prime_of_mem_primeFactors hq
      have q2 : q ≠ 2 := by
        rintro rfl
        exact Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1+p ≠ 0)
          (Nat.dvd_of_mem_primeFactors hq)
      have hpos := ih q ((Nat.le_of_mem_primeFactors hq).trans_lt (shift_lt hp hl))
        hqp (by have := hqp.two_le; omega) child
      have le := weight_le_of_dvd additive (show d p ≠ 0 from (shift_pos p).ne')
        (Nat.dvd_of_mem_primeFactors hq)
      omega

end Accounting

/-- Compare the excess in the simple support with the excess from the distinct seed primes. -/
theorem compare_excess {c a : ℕ} {S : Finset ℕ} (hc : Odd c) (ha : 0 < a)
    (hp : ∀ p ∈ S, p.Prime ∧ 2 < p)
    (balance : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
      (∏ p ∈ S, (1+p)) = (2*(2^a*c))*(∏ p ∈ S, p)) :
  let d := fun p : ℕ => ordCompl[2] (1+p)
  let P := fun p : ℕ => (d p).primeFactors.Nonempty ∧ ∀ q ∈ (d p).primeFactors, d q = 1
  ∀ W : ℕ → ℕ, (∀ x y, x ≠ 0 → y ≠ 0 → W (x*y) = W x + W y) →
    (∀ p : ℕ, p.Prime → 2 < p → W p = (if P p then 1 else 0) + W (d p)) →
    let k := ordCompl[2] (∏ r ∈ c.primeFactors, (1+r^c.factorization r))
    let Q := (2^a+1).primeFactors
    let E := ∑ q ∈ Q, (W q - 1)
    (S.filter P).card ≤ Q.card + E + W k ∧ Q.card + E ≤ (S.filter P).card + W c + 1 := by
  intro d P W additive step k Q E
  have oddbal := odd_balance_eq ha hc (fun p h => ⟨(hp p h).1, (hp p h).2.ne'⟩) balance
  change (2^a+1)*k*(∏ p ∈ S, d p) = c*(∏ p ∈ S, p) at oddbal
  have nk : k ≠ 0 := (Nat.ordCompl_pos 2 (prod_ne_zero_iff.mpr (fun q _ => by omega))).ne'
  have eqn := mark_balance additive P step nk hc.pos.ne' hp oddbal
  have div : 2^a+1 ∣ c * ∏ r ∈ S, r := by
    rw [← oddbal]
    exact (dvd_mul_right _ _).trans (dvd_mul_right _ _)
  obtain ⟨lo, hi⟩ := squarefree_weight (m := 2^a+1) additive (Nat.succ_ne_zero _) hc.pos.ne'
    (fun r h => (hp r h).1) div
  have three : W 3 = 0 := by
    have d3 : d 3 = 1 := Nat.ordCompl_self_pow (k := 2) Nat.prime_two
    have n3 : ¬ P 3 := by simp [P, d3]
    simpa [n3, d3, weight_one additive] using step 3 Nat.prime_three (by decide)
  have pos {q : ℕ} (hq : q ∈ Q) (h3 : q ≠ 3) : 0 < W q := by
    have pr := Nat.prime_of_mem_primeFactors hq
    have dvd := Nat.dvd_of_mem_primeFactors hq
    have ne : q ≠ 2 := by
      rintro rfl
      have := dvd_pow_self 2 ha.ne'
      omega
    have large : 3 < q := by have := pr.two_le; omega
    apply positive_of_nonmersenne additive step pr (by omega)
    intro one
    have eq := Nat.ordProj_mul_ordCompl_eq_self (1+q) 2
    rw [one, mul_one] at eq
    exact mersenne_not_dvd_seed pr large (by simpa [Nat.add_comm] using eq.symm) dvd
  have each (q : ℕ) (hq : q ∈ Q) :
      W q + (if q = 3 then 1 else 0) = 1 + (W q - 1) := by
    by_cases e : q = 3
    · simp [e, three]
    · have := pos hq e
      simp only [if_neg e, add_zero]
      omega
  have sum_eq : (∑ q ∈ Q, W q) + (if 3 ∈ Q then 1 else 0) = Q.card + E := by
    simpa [sum_add_distrib, E] using sum_congr (s₁ := Q) rfl each
  change (∑ q ∈ Q, W q) ≤ W (2^a+1) at lo
  change W (2^a+1) ≤ W c + ∑ q ∈ Q, W q at hi
  split_ifs at sum_eq <;> constructor <;> omega

/-- Bound the excess in one prime tree, uniformly over admissible exponents. -/
def H1 : Prop :=
  let d := fun p : ℕ => ordCompl[2] (1+p)
  let P := fun p : ℕ => (d p).primeFactors.Nonempty ∧ ∀ q ∈ (d p).primeFactors, d q = 1
  ∀ W : ℕ → ℕ, W 2 = 0 →
    (∀ x y, x ≠ 0 → y ≠ 0 → W (x*y) = W x + W y) →
    (∀ p : ℕ, p.Prime → 2 < p → W p = (if P p then 1 else 0) + W (d p)) →
    ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
      ∃ B : ℕ, ∀ a : ℕ, (∃ S : Finset ℕ,
        let b := 2^a*c
        let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
        5 ≤ a ∧ 4 ≤ S.card ∧ S ⊆ Icc 3 u ∧ (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) ∧
        u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p)) →
        ∀ q ∈ (2^a+1).primeFactors, W q - 1 ≤ B

/-- Bound the number of distinct seed primes whose trees contain at least two marks. -/
def H2 : Prop :=
  let d := fun p : ℕ => ordCompl[2] (1+p)
  let P := fun p : ℕ => (d p).primeFactors.Nonempty ∧ ∀ q ∈ (d p).primeFactors, d q = 1
  ∀ W : ℕ → ℕ, W 2 = 0 →
    (∀ x y, x ≠ 0 → y ≠ 0 → W (x*y) = W x + W y) →
    (∀ p : ℕ, p.Prime → 2 < p → W p = (if P p then 1 else 0) + W (d p)) →
    ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
      ∃ B : ℕ, ∀ a : ℕ, (∃ S : Finset ℕ,
        let b := 2^a*c
        let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
        5 ≤ a ∧ 4 ≤ S.card ∧ S ⊆ Icc 3 u ∧ (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) ∧
        u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p)) →
        ((2^a+1).primeFactors.filter (fun q => 1 < W q)).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3_H2_R2.H1 := by
  intro h₁ h₂ c hc powerful
  let d := fun p : ℕ => ordCompl[2] (1+p)
  let P := fun p : ℕ => (d p).primeFactors.Nonempty ∧ ∀ q ∈ (d p).primeFactors, d q = 1
  obtain ⟨W,two,additive,step⟩ := exists_weight (fun p => if P p then 1 else 0)
  obtain ⟨B,bound⟩ := h₁ W two additive step c hc powerful
  obtain ⟨N,count⟩ := h₂ W two additive step c hc powerful
  let k := ordCompl[2] (∏ r ∈ c.primeFactors, (1+r^c.factorization r))
  refine ⟨B*N + W k, ?_⟩
  intro a S
  dsimp only
  intro ha size box primes balance
  have hp : ∀ p ∈ S, p.Prime ∧ 2 < p := fun p h => ⟨(primes p h).1, (mem_Icc.mp (box h)).1⟩
  have upper := (compare_excess hc (by omega : 0 < a) hp balance W additive step).1
  let Q := (2^a+1).primeFactors
  let R := Q.filter (fun q => 1 < W q)
  have singleBound := bound a ⟨S,ha,size,box,primes,balance⟩
  have bounded : R.card ≤ N := count a ⟨S,ha,size,box,primes,balance⟩
  have erase_zero : ∑ q ∈ Q, (W q - 1) = ∑ q ∈ R, (W q - 1) := by
    apply (sum_subset (filter_subset _ _) ?_).symm
    intro q hq hn
    by_contra! nonzero
    exact hn (mem_filter.mpr ⟨hq, by omega⟩)
  have total : ∑ q ∈ Q, (W q - 1) ≤ B*N := calc
    _ = ∑ q ∈ R, (W q - 1) := erase_zero
    _ ≤ ∑ _q ∈ R, B := sum_le_sum (fun q h => singleBound q (mem_filter.mp h).1)
    _ = B * R.card := by simp [Nat.mul_comm]
    _ ≤ B*N := Nat.mul_le_mul_left B bounded
  change (S.filter P).card ≤ Q.card + (B*N + W k)
  change (S.filter P).card ≤ Q.card + (∑ q ∈ Q, (W q - 1)) + W k at upper
  omega

/-- Both estimates are necessary, with the same explicit bound for the maximum and the count. -/
theorem converse (original : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3_H2_R2.H1) :
    H1 ∧ H2 := by
  let d := fun p : ℕ => ordCompl[2] (1+p)
  let P := fun p : ℕ => (d p).primeFactors.Nonempty ∧ ∀ q ∈ (d p).primeFactors, d q = 1
  have both (W : ℕ → ℕ) (additive : ∀ x y, x ≠ 0 → y ≠ 0 → W (x*y) = W x + W y)
      (step : ∀ p : ℕ, p.Prime → 2 < p → W p = (if P p then 1 else 0) + W (d p))
      (c : ℕ) (hc : Odd c) (powerful : ∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) :
      ∃ K : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
        let b := 2^a*c
        let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
        5 ≤ a → 4 ≤ S.card → S ⊆ Icc 3 u → (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
        u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
        (∑ q ∈ (2^a+1).primeFactors, (W q - 1)) ≤ K := by
    obtain ⟨K,bound⟩ := original c hc powerful
    refine ⟨K + W c + 1, ?_⟩
    intro a S b u ha size box primes balance
    have hp : ∀ p ∈ S, p.Prime ∧ 2 < p := fun p h => ⟨(primes p h).1, (mem_Icc.mp (box h)).1⟩
    have lower := (compare_excess hc (by omega : 0 < a) hp balance W additive step).2
    have upper := bound a S ha size box primes balance
    change (S.filter P).card ≤ (2^a+1).primeFactors.card + K at upper
    change (2^a+1).primeFactors.card + (∑ q ∈ (2^a+1).primeFactors, (W q - 1)) ≤
      (S.filter P).card + W c + 1 at lower
    omega
  constructor
  · intro W _ additive step c hc powerful
    obtain ⟨K,cap⟩ := both W additive step c hc powerful
    refine ⟨K, ?_⟩
    rintro a ⟨S,ha,size,box,primes,balance⟩ q hq
    exact (single_le_sum (f := fun q => W q - 1) (fun _ _ => Nat.zero_le _) hq).trans
      (cap a S ha size box primes balance)
  · intro W _ additive step c hc powerful
    obtain ⟨K,cap⟩ := both W additive step c hc powerful
    refine ⟨K, ?_⟩
    rintro a ⟨S,ha,size,box,primes,balance⟩
    rw [card_filter]
    exact (sum_le_sum (f := fun q => if 1 < W q then 1 else 0)
      (g := fun q => W q - 1) (by intro q _; split_ifs <;> omega)).trans
        (cap a S ha size box primes balance)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3_H2_R2_H1_R1
