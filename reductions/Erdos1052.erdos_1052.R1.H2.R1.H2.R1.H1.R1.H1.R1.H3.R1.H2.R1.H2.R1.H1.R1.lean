import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.Multiplicity

-- Credit: @UlteriorAI

/-!
For the four remaining triples of odd repeated primes, isolate the sources of
137089 and 67280421310721 in the unitary divisor-sum product. Eight explicit
multiplicative orders exclude contributions from the third repeated prime.
The geometric quotient for the binary source uses the lifting-the-exponent
argument from the merged reduction H1.R2 on the sibling 274177 branch.
The remaining bounds concern a common simple prime with odd valuations
or two disjoint sets of primes with odd valuations.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
  (prime_67280421310721 repeated_of_seed_mod_three component_factor)

private theorem negOne_iff {x e r : ℕ} :
    r ∣ x^e+1 ↔ (x : ZMod r)^e = -1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  exact eq_neg_iff_add_eq_zero.symm

private theorem transfer {p r w e d t : ℕ} (ht : Odd t)
    (ord : orderOf ((p : ZMod r)^t) = 2*d)
    (hw : (p : ZMod w)^d = -1) (distinct : (-1 : ZMod r) ≠ 1) :
    r ∣ p^e+1 → w ∣ p^e+1 := by
  intro hr
  let y := (p : ZMod r)^t
  have hy : y^e = -1 := by
    dsimp [y]
    rw [pow_right_comm, negOne_iff.mp hr, ht.neg_one_pow]
  have two : y^(2*e) = 1 := by rw [Nat.mul_comm, pow_mul, hy]; norm_num
  have de : d ∣ e := by
    have h := orderOf_dvd_of_pow_eq_one two
    change orderOf ((p : ZMod r)^t) ∣ 2*e at h
    rw [ord] at h
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) h
  obtain ⟨k,rfl⟩ := de
  have odd : Odd k := by
    apply Nat.not_even_iff_odd.mp
    rintro ⟨j,hj⟩
    have he : d*k = (2*d)*j := by rw [hj]; ring
    have one : y^(2*d) = 1 := ord ▸ pow_orderOf_eq_one _
    rw [he, pow_mul, one, one_pow] at hy
    exact distinct hy.symm
  apply negOne_iff.mpr
  rw [pow_mul,hw,odd.neg_one_pow]

private theorem transfer_3331_137089 {e : ℕ} : 137089 ∣ 3331^e+1 → 4481 ∣ 3331^e+1 := by
  apply transfer (t := 153) (d := 448) (by decide) ?_ (by reduce_mod_char) (by decide)
  simp only [Nat.cast_ofNat]
  rw [show (3331 : ZMod 137089)^153 = 23291 by reduce_mod_char]
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char)
  intro s pr hd
  change s ∣ ([2^7,7^1] : List ℕ).prod at hd
  obtain ⟨z,hz,dv⟩ := (Prime.dvd_prod_iff pr.prime).mp hd
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl
  · have eq := (Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 2)).mp (pr.dvd_of_dvd_pow dv)
    subst s
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 7)).mp (pr.dvd_of_dvd_pow dv)
    subst s
    reduce_mod_char
    decide

private theorem transfer_3331_67280421310721 {e : ℕ} : 67280421310721 ∣ 3331^e+1 → 257 ∣ 3331^e+1 := by
  apply transfer (t := 52562829149) (d := 128) (by decide) ?_ (by reduce_mod_char) (by decide)
  simp only [Nat.cast_ofNat]
  rw [show (3331 : ZMod 67280421310721)^52562829149 = 137438953504 by reduce_mod_char]
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char)
  intro s pr hd
  change s ∣ ([2^8] : List ℕ).prod at hd
  obtain ⟨z,hz,dv⟩ := (Prime.dvd_prod_iff pr.prime).mp hd
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl
  · have eq := (Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 2)).mp (pr.dvd_of_dvd_pow dv)
    subst s
    reduce_mod_char
    decide

private theorem transfer_3391_137089 {e : ℕ} : 137089 ∣ 3391^e+1 → 5441 ∣ 3391^e+1 := by
  apply transfer (t := 9) (d := 544) (by decide) ?_ (by reduce_mod_char) (by decide)
  simp only [Nat.cast_ofNat]
  rw [show (3391 : ZMod 137089)^9 = 112932 by reduce_mod_char]
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char)
  intro s pr hd
  change s ∣ ([2^6,17^1] : List ℕ).prod at hd
  obtain ⟨z,hz,dv⟩ := (Prime.dvd_prod_iff pr.prime).mp hd
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl
  · have eq := (Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 2)).mp (pr.dvd_of_dvd_pow dv)
    subst s
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 17)).mp (pr.dvd_of_dvd_pow dv)
    subst s
    reduce_mod_char
    decide

private theorem transfer_3391_67280421310721 {e : ℕ} : 67280421310721 ∣ 3391^e+1 → 240641 ∣ 3391^e+1 := by
  apply transfer (t := 1118358067) (d := 30080) (by decide) ?_ (by reduce_mod_char) (by decide)
  simp only [Nat.cast_ofNat]
  rw [show (3391 : ZMod 67280421310721)^1118358067 = 41501024235364 by reduce_mod_char]
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char)
  intro s pr hd
  change s ∣ ([2^8,5^1,47^1] : List ℕ).prod at hd
  obtain ⟨z,hz,dv⟩ := (Prime.dvd_prod_iff pr.prime).mp hd
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl
  · have eq := (Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 2)).mp (pr.dvd_of_dvd_pow dv)
    subst s
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 5)).mp (pr.dvd_of_dvd_pow dv)
    subst s
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 47)).mp (pr.dvd_of_dvd_pow dv)
    subst s
    reduce_mod_char
    decide

private theorem transfer_3709_137089 {e : ℕ} : 137089 ∣ 3709^e+1 → 193 ∣ 3709^e+1 := by
  apply transfer (t := 357) (d := 16) (by decide) ?_ (by reduce_mod_char) (by decide)
  simp only [Nat.cast_ofNat]
  rw [show (3709 : ZMod 137089)^357 = 77438 by reduce_mod_char]
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char)
  intro s pr hd
  change s ∣ ([2^5] : List ℕ).prod at hd
  obtain ⟨z,hz,dv⟩ := (Prime.dvd_prod_iff pr.prime).mp hd
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl
  · have eq := (Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 2)).mp (pr.dvd_of_dvd_pow dv)
    subst s
    reduce_mod_char
    decide

private theorem transfer_3709_67280421310721 {e : ℕ} : 67280421310721 ∣ 3709^e+1 → 257 ∣ 3709^e+1 := by
  apply transfer (t := 262814145745) (d := 32) (by decide) ?_ (by reduce_mod_char) (by decide)
  simp only [Nat.cast_ofNat]
  rw [show (3709 : ZMod 67280421310721)^262814145745 = 66229164727741 by reduce_mod_char]
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char)
  intro s pr hd
  change s ∣ ([2^6] : List ℕ).prod at hd
  obtain ⟨z,hz,dv⟩ := (Prime.dvd_prod_iff pr.prime).mp hd
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl
  · have eq := (Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 2)).mp (pr.dvd_of_dvd_pow dv)
    subst s
    reduce_mod_char
    decide

private theorem transfer_3769_137089 {e : ℕ} : 137089 ∣ 3769^e+1 → 641 ∣ 3769^e+1 := by
  apply transfer (t := 1071) (d := 32) (by decide) ?_ (by reduce_mod_char) (by decide)
  simp only [Nat.cast_ofNat]
  rw [show (3769 : ZMod 137089)^1071 = 112861 by reduce_mod_char]
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char)
  intro s pr hd
  change s ∣ ([2^6] : List ℕ).prod at hd
  obtain ⟨z,hz,dv⟩ := (Prime.dvd_prod_iff pr.prime).mp hd
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl
  · have eq := (Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 2)).mp (pr.dvd_of_dvd_pow dv)
    subst s
    reduce_mod_char
    decide

private theorem transfer_3769_67280421310721 {e : ℕ} : 67280421310721 ∣ 3769^e+1 → 14081 ∣ 3769^e+1 := by
  apply transfer (t := 262814145745) (d := 64) (by decide) ?_ (by reduce_mod_char) (by decide)
  simp only [Nat.cast_ofNat]
  rw [show (3769 : ZMod 67280421310721)^262814145745 = 67280421310689 by reduce_mod_char]
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char)
  intro s pr hd
  change s ∣ ([2^7] : List ℕ).prod at hd
  obtain ⟨z,hz,dv⟩ := (Prime.dvd_prod_iff pr.prime).mp hd
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl
  · have eq := (Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 2)).mp (pr.dvd_of_dvd_pow dv)
    subst s
    reduce_mod_char
    decide

private abbrev B : ℕ := 137089
private abbrev Q : ℕ := 67280421310721
private abbrev A : ℕ := 274177
private abbrev candidates : Finset ℕ := {3331,3391,3709,3769}
private abbrev allowed : Finset ℕ := {2,3,5,7,19,31,223,991,1783}

private theorem pen {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ candidates)
    (hs : ∀ x, x ∈ ({p,B,Q} : Finset ℕ) ↔ x.Prime ∧ x ≠ 2 ∧ x^2 ∣ n)
    (small : ∀ x : ℕ, x.Prime → x ∣ n → x < 1899 → x ∈ allowed)
    (h5 : 5 ∣ n) :
    ¬ B ∣ p^n.factorization p+1 ∧ ¬ Q ∣ p^n.factorization p+1 := by
  have noSquare {r : ℕ} (pr : r.Prime) (ne : r ≠ 2) (outside : r ∉ ({p,B,Q} : Finset ℕ)) :
      ¬ r^2 ∣ n := fun dv ↦ outside ((hs r).mpr ⟨pr,ne,dv⟩)
  have single {r : ℕ} (pr : r.Prime) (ne : r ≠ 2) (out : r ∉ ({p,B,Q} : Finset ℕ)) (dv : r ∣ n) :
      n.factorization r = 1 := by
    have upper := noSquare pr ne out
    rw [pr.pow_dvd_iff_le_factorization hn.2.ne'] at upper
    have lower := pr.factorization_pos_of_dvd hn.2.ne' dv
    omega
  have pp := ((hs p).mp (by simp)).1
  have pd := (dvd_pow_self p (by decide : 2 ≠ 0)).trans ((hs p).mp (by simp)).2.2
  have low {r : ℕ} (pr : r.Prime) (lt : r < 1899) (outside : r ∉ allowed) :
      ¬r ∣ p^n.factorization p+1 :=
    fun d ↦ outside (small r pr (component_factor hn pp pd pr (by
      intro h
      have := (Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp h
      subst r
      exact outside (by decide)) d) lt)
  have ps : p=3331 ∨ p=3391 ∨ p=3709 ∨ p=3769 := by
    simpa only [candidates,Finset.mem_insert,Finset.mem_singleton] using hp
  have smallOut {r : ℕ} (h : r < 3000) : r ∉ ({p,B,Q} : Finset ℕ) := by
    simp only [Finset.mem_insert,Finset.mem_singleton,B,Q]
    omega
  have once5 := single (by decide : Nat.Prime 5) (by decide) (smallOut (by decide)) h5
  have out3 := noSquare (by decide : Nat.Prime 3) (by decide) (smallOut (by decide))
  have residue {r : ℕ} (pr : r.Prime) (large : 5 < r) (mod3 : r % 3 = 2) (outside : r ∉ ({p,B,Q} : Finset ℕ)) :
      ¬ r ∣ p^n.factorization p+1 := by
    intro dr
    have rn := component_factor hn pp pd pr (by
      intro h
      have := Nat.le_of_dvd (by decide : 0 < 2) h
      omega) dr
    have er := single pr (by omega) outside rn
    have sub : ({5,r} : Finset ℕ) ⊆ n.primeFactors :=
      Finset.insert_subset (Nat.mem_primeFactors.mpr ⟨by decide,h5,hn.2.ne'⟩)
        (Finset.singleton_subset_iff.mpr (Nat.mem_primeFactors.mpr ⟨pr,rn,hn.2.ne'⟩))
    have dv := Finset.prod_dvd_prod_of_subset _ _ (fun z ↦ 1+z^n.factorization z) sub
    rw [Finset.prod_pair (by omega : 5 ≠ r),prod_eq_two_mul hn,once5,er,pow_one,pow_one] at dv
    have nine : 3^2 ∣ 2*n := (mul_dvd_mul (by decide : 3 ∣ 1+5) (show 3 ∣ 1+r by omega)).trans dv
    exact out3 ((by decide : (3^2).Coprime 2).dvd_of_dvd_mul_left nine)
  rcases ps with rfl | rfl | rfl | rfl
  · exact ⟨fun h ↦ residue (by norm_num) (by decide) (by decide) (by decide) (transfer_3331_137089 h),
      fun h ↦ low (by norm_num) (by decide) (by decide) (transfer_3331_67280421310721 h)⟩
  · exact ⟨fun h ↦ residue (by norm_num) (by decide) (by decide) (by decide) (transfer_3391_137089 h),
      fun h ↦ residue (by norm_num) (by decide) (by decide) (by decide) (transfer_3391_67280421310721 h)⟩
  · exact ⟨fun h ↦ low (by norm_num) (by decide) (by decide) (transfer_3709_137089 h),
      fun h ↦ low (by norm_num) (by decide) (by decide) (transfer_3709_67280421310721 h)⟩
  · exact ⟨fun h ↦ low (by norm_num) (by decide) (by decide) (transfer_3769_137089 h),
      fun h ↦ residue (by norm_num) (by decide) (by decide) (by decide) (transfer_3769_67280421310721 h)⟩

private theorem odd_sum_divisor {x k : ℕ} (hk : Odd k) : x+1 ∣ x^k+1 := by
  simpa using hk.nat_add_dvd_pow_add_pow x 1

/-- The valuation of the geometric quotient for an odd exponent is the valuation
of that exponent. This is the LTE argument used in the sibling reduction H1.R2. -/
private theorem quotient_val {x k r c : ℕ} (pr : r.Prime) (ro : Odd r) (ko : Odd k)
    (dv : r ∣ x+1) (eqn : (x+1)*c=x^k+1) : padicValNat r c = padicValNat r k := by
  let _ : Fact r.Prime := ⟨pr⟩
  have nd : ¬ r ∣ x := fun h ↦ pr.not_dvd_one ((Nat.dvd_add_right h).mp dv)
  have c0 : c ≠ 0 := by rintro rfl; simp at eqn
  have he := padicValNat.pow_add_pow (p:=r) (x:=x) (y:=1) ro dv nd ko
  rw [one_pow,←eqn,padicValNat.mul (by omega) c0] at he
  omega

/-- The quotient of the next Q-power seed by the previous seed supplies a new
prime congruent to two modulo three. -/
private theorem new_seed_prime {x q : ℕ} (prq : q.Prime) (qo : Odd q)
    (qm : q % 3 = 2) (xm : x % 3 = 1) (qx : q ∣ x+1) :
    ∃ r : ℕ, r.Prime ∧ r % 3 = 2 ∧ r ∣ x^q+1 ∧ r ≠ q := by
  let _ : Fact q.Prime := ⟨prq⟩
  obtain ⟨c,hc⟩ := odd_sum_divisor (x:=x) qo
  have c0 : c ≠ 0 := by rintro rfl; simp at hc
  have vc := quotient_val prq qo qo qx hc.symm
  rw [padicValNat.self prq.one_lt] at vc
  obtain ⟨d,hd⟩ := dvd_of_one_le_padicValNat (show 1 ≤ padicValNat q c by omega)
  have d0 : d ≠ 0 := by rintro rfl; simp_all
  have nd : ¬ q ∣ d := by
    intro h
    have hpos := one_le_padicValNat_of_dvd d0 h
    rw [hd,padicValNat.mul prq.ne_zero d0,padicValNat.self prq.one_lt] at vc
    omega
  have xp : x^q % 3 = 1 := by simp [Nat.pow_mod x q 3,xm]
  have rem := congrArg (fun t : ℕ ↦ t%3) hc
  change (x^q+1)%3 = ((x+1)*c)%3 at rem
  rw [hd,Nat.mul_mod (x+1),Nat.add_mod x,Nat.mul_mod q,qm,xm,
    Nat.add_mod (x^q),xp] at rem
  have dm : d%3=2 := by
    by_contra bad
    have : d%3=0 ∨ d%3=1 := by omega
    rcases this with h|h <;> norm_num [h] at rem
  obtain ⟨r,pr,rd,rm⟩ := exists_prime_mod3 d dm
  refine ⟨r,pr,rm,?_,fun h ↦ nd (h ▸ rd)⟩
  exact hc ▸ (hd ▸ rd.trans (dvd_mul_left _ _)).trans (dvd_mul_left _ _)

private theorem not_seed_multiple {a q : ℕ} (ha : a%128=64) (qp : q.Prime)
    (qo : Odd q) (qm : q%3=2) (qx : q ∣ 2^64+1)
    (only : ∀ r : ℕ, r.Prime → r%3=2 → r ∣ 2^a+1 → r=q) : ¬ q ∣ a/64 := by
  rintro ⟨u,hu⟩
  have ao : Odd (a/64) := ⟨a/128,by omega⟩
  have uo := Odd.of_dvd_nat ao (hu ▸ dvd_mul_left u q)
  have ae : a = 64*(q*u) := by rw [←hu]; omega
  obtain ⟨r,pr,rm,rd,ne⟩ := new_seed_prime qp qo qm (by decide : (2^64 : ℕ)%3=1) qx
  have lift : (2^64)^q+1 ∣ 2^a+1 := by rw [ae,pow_mul,pow_mul]; exact odd_sum_divisor uo
  exact ne (only r pr rm (rd.trans lift))

private theorem seed_once {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hp : p ∈ candidates)
    (hs : ∀ r, r ∈ ({p,B,Q} : Finset ℕ) ↔ r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n)
    (ha : padicValNat 2 n%128=64) (h5 : 5 ∣ n) :
    (2 ^ padicValNat 2 n+1).factorization Q = 1 := by
  let a := padicValNat 2 n
  have pm : p=3331 ∨ p=3391 ∨ p=3709 ∨ p=3769 := by
    simpa only [candidates,Finset.mem_insert,Finset.mem_singleton] using hp
  have ao : Odd (a/64) := ⟨a/128,by dsimp [a]; omega⟩
  have nd : ¬Q ∣ a/64 := by
    apply not_seed_multiple ha prime_67280421310721 (by decide) (by decide) (by decide)
    intro r pr rm rd
    have hz : ∀ z ∈ ({p,B,Q} : Finset ℕ), 128 ≤ z := by
      intro z zs
      simp only [Finset.mem_insert,Finset.mem_singleton] at zs
      rcases zs with rfl|rfl|rfl <;> first | decide | omega
    have mem := repeated_of_seed_mod_three hn hs hz ha h5 pr rd rm
    simp only [Finset.mem_insert,Finset.mem_singleton] at mem
    rcases mem with rfl|rfl|rfl
    · rcases pm with rfl|rfl|rfl|rfl <;> norm_num at rm
    · exact ((by decide : B%3≠2) rm).elim
    · rfl
  let _ : Fact Q.Prime := ⟨prime_67280421310721⟩
  have hv := padicValNat.pow_add_pow (p:=Q) (x:=2^64) (y:=1) (by decide) (by decide) (by decide) ao
  have base : padicValNat Q (2^64+1) = 1 := by
    rw [show (2:ℕ)^64+1 = Q*A by decide,padicValNat.mul (by decide) (by decide),
      padicValNat.self (by decide),padicValNat.eq_zero_of_not_dvd (by decide : ¬ Q ∣ A)]
  rw [one_pow,←pow_mul,show 64*(a/64)=a by dsimp [a]; omega,base,padicValNat.eq_zero_of_not_dvd nd] at hv
  rw [Nat.factorization_def _ prime_67280421310721]
  exact hv

private theorem absent_at_multiple {x e d t r : ℕ} (hd : d ∣ e) (ht : Odd t)
    (one : (x : ZMod r)^(d*t) = 1) (distinct : (-1 : ZMod r) ≠ 1) :
    ¬ r ∣ x^e+1 := by
  intro dv
  obtain ⟨k,rfl⟩ := hd
  have h := congrArg (fun z : ZMod r ↦ z^t) (negOne_iff.mp dv)
  change ((x : ZMod r)^(d*k))^t=(-1)^t at h
  rw [← pow_mul,show d*k*t=(d*t)*k by ring,pow_mul,one,one_pow,ht.neg_one_pow] at h
  exact distinct h.symm

/-- Simple odd prime divisors, with 274177 removed because its unique component
contributes one copy of 137089. -/
private def sources (n p : ℕ) : Finset ℕ := n.primeFactors \ {2,p,B,Q,A}

private theorem exact_sum {n t : ℕ} {F : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (odd : ¬t ∣ 2) (sub : F ⊆ n.primeFactors)
    (one : ∀ r ∈ n.primeFactors \ F, n.factorization r = 1)
    (fromF : ∑ r ∈ F, (1+r^(n.factorization r)).factorization t = 1) :
    (∑ r ∈ n.primeFactors \ F, (r+1).factorization t) + 1 = n.factorization t := by
  have full := congrArg (fun k : ℕ ↦ k.factorization t) (prod_eq_two_mul hn)
  change (∏ r ∈ n.primeFactors, (1+r^n.factorization r)).factorization t = (2*n).factorization t at full
  rw [Nat.factorization_prod (fun _ _ ↦ by positivity),Nat.factorization_mul (by decide) hn.2.ne',
    Finsupp.finsetSum_apply,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd odd,zero_add] at full
  have cut := Finset.sum_sdiff (f:=fun r : ℕ ↦ (1+r^n.factorization r).factorization t) sub
  rw [fromF,full] at cut
  convert cut using 2
  apply Finset.sum_congr rfl
  intro r mem
  rw [one r mem,pow_one,add_comm]

private theorem self_component {r e : ℕ} (pr : r.Prime) (he : 0 < e) : ¬ r ∣ 1+r^e := by
  intro dv
  have x := dvd_pow_self r he.ne'
  exact pr.not_dvd_one ((Nat.dvd_add_left x).mp dv)

private theorem binary_not_B {a : ℕ} (ha : a%128=64) : ¬ B ∣ 2^a+1 :=
  absent_at_multiple (d:=64) (t:=1071) (by omega) (by decide) (by reduce_mod_char) (by decide)

private theorem Q_not_B {e : ℕ} (hd : 256 ∣ e) : ¬ B ∣ Q^e+1 :=
  absent_at_multiple (d:=256) (t:=1071) hd (by decide) (by reduce_mod_char) (by decide)

private theorem B_not_Q {e : ℕ} (hd : 8192 ∣ e) : ¬ Q ∣ B^e+1 :=
  absent_at_multiple (d:=8192) (t:=262814145745) hd (by decide) (by reduce_mod_char) (by decide)

private theorem primeB : B.Prime := by norm_num [B]

private theorem once_at_twice {m r : ℕ} (eqn : m=2*r) (pr : r.Prime) (odd : ¬r ∣ 2) :
    m.factorization r=1 := by
  rw [eqn,Nat.factorization_mul (by decide) pr.ne_zero,Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd odd,Nat.Prime.factorization_self pr,zero_add]

private theorem A_one {e : ℕ} (he : e=1) : (1+A^e).factorization B=1 :=
  once_at_twice (by rw [he,pow_one]; decide) primeB (by decide)

private theorem A_zero {e : ℕ} (he : e=1) : (1+A^e).factorization Q=0 := by
  rw [he,pow_one]
  exact Nat.factorization_eq_zero_of_not_dvd (by decide)

set_option maxRecDepth 8192 in
/-- All contributions at the two fixed repeated primes, apart from one at
each, come from the same explicit set of simple components. -/
theorem source_valuations {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ candidates)
    (hs : ∀ r, r ∈ ({p,B,Q} : Finset ℕ) ↔ r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n)
    (small : ∀ r : ℕ, r.Prime → r ∣ n → r < 1899 → r ∈ allowed)
    (ha : padicValNat 2 n%128=64) (h5 : 5 ∣ n)
    (eqA : n.factorization A=1) (eqB : 8192 ∣ n.factorization B)
    (eqQ : 256 ∣ n.factorization Q) :
    ((∑ r ∈ sources n p, (r+1).factorization B)+1 = n.factorization B) ∧
    ((∑ r ∈ sources n p, (r+1).factorization Q)+1 = n.factorization Q) := by
  have ps : p=3331 ∨ p=3391 ∨ p=3709 ∨ p=3769 := by
    simpa only [candidates,Finset.mem_insert,Finset.mem_singleton] using hp
  have rep (r) (mem : r ∈ ({p,B,Q} : Finset ℕ)) : r ∈ n.primeFactors := by
    obtain ⟨pr,_,d⟩ := (hs r).mp mem
    exact Nat.mem_primeFactors.mpr ⟨pr,(dvd_pow_self r (by decide : 2≠0)).trans d,hn.2.ne'⟩
  have mrA : A ∈ n.primeFactors := by
    rw [←Nat.support_factorization,Finsupp.mem_support_iff,eqA]
    decide
  have mr2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
    dvd_of_one_le_padicValNat (show 1 ≤ padicValNat 2 n by omega),hn.2.ne'⟩
  have sub : ({2,p,B,Q,A} : Finset ℕ) ⊆ n.primeFactors := by
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨mr2,rep p (by simp),rep B (by simp),rep Q (by simp),mrA⟩
  have one (r : ℕ) (mem : r ∈ sources n p) : n.factorization r=1 := by
    obtain ⟨rn,out⟩ := Finset.mem_sdiff.mp mem
    have prime := Nat.prime_of_mem_primeFactors rn
    have pos := prime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors rn)
    by_contra! bad
    have ne : r ≠ 2 := fun e ↦ out (e ▸ Finset.mem_insert_self ..)
    have rs := (hs r).mpr ⟨prime,ne,(prime.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at rs out
    rcases rs with h|h|h
    · exact out (Or.inr (Or.inl h))
    · exact out (Or.inr (Or.inr (Or.inl h)))
    · exact out (Or.inr (Or.inr (Or.inr (Or.inl h))))
  obtain ⟨pB,pQ⟩ := pen hn hp hs small h5
  have b2 := binary_not_B ha
  have bQ := Q_not_B eqQ
  have qB := B_not_Q eqB
  have epos (r : ℕ) (rs : r ∈ ({p,B,Q} : Finset ℕ)) : 0 < n.factorization r :=
    ((hs r).mp rs).1.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors (rep r rs))
  have bb := Nat.factorization_eq_zero_of_not_dvd (self_component primeB (epos B (by simp)))
  have qq := Nat.factorization_eq_zero_of_not_dvd (self_component prime_67280421310721 (epos Q (by simp)))
  have bA := A_one eqA
  have qA := A_zero eqA
  have q2 := seed_once hn hp hs ha h5
  have distinct2 : (2 : ℕ) ∉ ({p,B,Q,A} : Finset ℕ) := by rcases ps with rfl|rfl|rfl|rfl <;> decide
  have distinctP : p ∉ ({B,Q,A} : Finset ℕ) := by rcases ps with rfl|rfl|rfl|rfl <;> decide
  constructor
  · apply exact_sum hn (by decide) sub one
    rw [Finset.sum_insert distinct2,Finset.sum_insert distinctP,Finset.sum_insert (by decide : B ∉ ({Q,A} : Finset ℕ)),Finset.sum_pair (by decide : Q ≠ A)]
    rw [Nat.factorization_def n Nat.prime_two,bb,bA,add_comm 1 (2^_),add_comm 1 (p^_),add_comm 1 (Q^_),
      Nat.factorization_eq_zero_of_not_dvd b2,Nat.factorization_eq_zero_of_not_dvd pB,Nat.factorization_eq_zero_of_not_dvd bQ]
    decide
  · apply exact_sum hn (by decide) sub one
    rw [Finset.sum_insert distinct2,Finset.sum_insert distinctP,Finset.sum_insert (by decide : B ∉ ({Q,A} : Finset ℕ)),Finset.sum_pair (by decide : Q ≠ A)]
    rw [Nat.factorization_def n Nat.prime_two,qq,qA,add_comm 1 (2^_),q2,add_comm 1 (p^_),add_comm 1 (B^_),
      Nat.factorization_eq_zero_of_not_dvd pQ,Nat.factorization_eq_zero_of_not_dvd qB]
    decide

private theorem powers_from_sums (P : Finset ℕ) {b q i j : ℕ} (bp : b.Prime) (qp : q.Prime)
    (cop : b.Coprime q) (bi : i ≤ ∑ r ∈ P, (r+1).factorization b)
    (qj : j ≤ ∑ r ∈ P, (r+1).factorization q) : b^i * q^j ∣ ∏ r ∈ P, (r+1) := by
  have nz : (∏ r ∈ P, (r+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun r _ ↦ by omega
  have val (z : ℕ) : (∏ r ∈ P, (r+1)).factorization z = ∑ r ∈ P, (r+1).factorization z := by
    rw [Nat.factorization_prod (fun r _ ↦ by omega),Finsupp.finsetSum_apply]
  have db : b^i ∣ ∏ r ∈ P, (r+1) := (bp.pow_dvd_iff_le_factorization nz).mpr ((val b) ▸ bi)
  have dq : q^j ∣ ∏ r ∈ P, (r+1) := (qp.pow_dvd_iff_le_factorization nz).mpr ((val q) ▸ qj)
  exact ((cop.pow_left i).pow_right j).mul_dvd_of_dvd_of_dvd db dq

theorem contribution_powers {n p i j : ℕ} (hi : i ≤ 8191) (hj : j ≤ 255) (bpos : 8192 ≤ n.factorization B)
    (qpos : 256 ≤ n.factorization Q)
    (lb : (∑ r ∈ sources n p, (r+1).factorization B)+1 = n.factorization B)
    (lq : (∑ r ∈ sources n p, (r+1).factorization Q)+1 = n.factorization Q) :
    B^i * Q^j ∣ ∏ r ∈ sources n p, (r+1) := by
  exact powers_from_sums (sources n p) (b:=B) (q:=Q) (i:=i) (j:=j)
    primeB prime_67280421310721 (by decide) (by omega) (by omega)

private theorem odd_term {P : Finset ℕ} {f : ℕ → ℕ} (h : Odd (∑ q ∈ P, f q)) :
    ∃ q ∈ P, Odd (f q) := by
  by_contra none
  have allEven : ∀ q ∈ P, Even (f q) :=
    fun q hq ↦ Nat.not_odd_iff_even.mp fun odd ↦ none ⟨q,hq,odd⟩
  exact (Nat.not_even_iff_odd.mpr h) (Finset.even_sum f allEven)

private theorem odd_from_balance {s e : ℕ} (balance : s+1=e) (even : 2 ∣ e) : Odd s := by
  rw [Nat.odd_iff]
  omega

/-- A single simple prime supplies both repeated primes to odd order. -/
def H1 : Prop :=
  ∀ p ∈ ({3331,3391,3709,3769} : Finset ℕ), ∃ L : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let S : Finset ℕ := {p,137089,67280421310721}
    let P := n.primeFactors \ {2,p,137089,67280421310721,274177}
    let f := fun r t : ℕ ↦ (r+1).factorization t
    Erdos1052.IsUnitaryPerfect n →
    (∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-S.card)) ≤ 2101/2097 →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card+3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ)+1)/((z : ℚ)-2-N.card)) ≤ 2101/2097 →
      (∃ z ∈ N, z ∣ 2^a+1 ∧ z%3=2) ∧ ∀ z ∈ N, z%3=2 → Even (n.factorization z)) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 → q ∈ ({2,3,5,7,19,31,223,991,1783} : Finset ℕ)) →
    (3 ∣ n ∧ 5 ∣ n ∧ 7 ∣ n ∧ 19 ∣ n ∧ 31 ∣ n ∧ 223 ∣ n ∧ 991 ∣ n ∧ 1783 ∣ n) →
    2501/2500 < ∏ z ∈ S, (1+5/(z : ℚ)) →
    a%128=64 → (a.Coprime 39 ∧ ¬713 ∣ a) →
    p ∈ S → (∀ z ∈ S, z ≠ 137089 → p ≤ z) →
    (67280421310721^8 ∣ n ∧ 8 ∣ n.factorization 67280421310721) →
    (137089^8 ∣ n ∧ 8 ∣ n.factorization 137089 ∧ Odd (n.factorization 274177)) →
    (∀ r : ℕ, r.Prime → r ∣ a/64 → 41 ≤ r) →
    (256 ∣ n.factorization 67280421310721 ∧ n.factorization 274177=1 ∧ 8192 ∣ n.factorization 137089) →
    2624 ≤ a → (7927 ∣ n ∧ ¬7927^2 ∣ n) → (8191 ∣ n ∧ ¬8191^2 ∣ n) →
    (16381 ∣ n ∧ ¬16381^2 ∣ n) → ((2*p-1).Prime ∧ (2*p-1) ∣ n ∧ ¬(2*p-1)^2 ∣ n) →
    ((∑ r ∈ P, f r 137089)+1 = n.factorization 137089 ∧
     (∑ r ∈ P, f r 67280421310721)+1 = n.factorization 67280421310721) →
    (∀ i j : ℕ, i ≤ 8191 → j ≤ 255 → 137089^i * 67280421310721^j ∣ ∏ r ∈ P, (r+1)) →
    (∃ r ∈ P, Odd (f r 137089) ∧ Odd (f r 67280421310721)) → a ≤ L

/-- The primes supplying odd valuations at the two fixed repeated primes form disjoint sets. -/
def H2 : Prop :=
  ∀ p ∈ ({3331,3391,3709,3769} : Finset ℕ), ∃ L : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let S : Finset ℕ := {p,137089,67280421310721}
    let P := n.primeFactors \ {2,p,137089,67280421310721,274177}
    let f := fun r t : ℕ ↦ (r+1).factorization t
    Erdos1052.IsUnitaryPerfect n →
    (∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-S.card)) ≤ 2101/2097 →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card+3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ)+1)/((z : ℚ)-2-N.card)) ≤ 2101/2097 →
      (∃ z ∈ N, z ∣ 2^a+1 ∧ z%3=2) ∧ ∀ z ∈ N, z%3=2 → Even (n.factorization z)) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 → q ∈ ({2,3,5,7,19,31,223,991,1783} : Finset ℕ)) →
    (3 ∣ n ∧ 5 ∣ n ∧ 7 ∣ n ∧ 19 ∣ n ∧ 31 ∣ n ∧ 223 ∣ n ∧ 991 ∣ n ∧ 1783 ∣ n) →
    2501/2500 < ∏ z ∈ S, (1+5/(z : ℚ)) →
    a%128=64 → (a.Coprime 39 ∧ ¬713 ∣ a) →
    p ∈ S → (∀ z ∈ S, z ≠ 137089 → p ≤ z) →
    (67280421310721^8 ∣ n ∧ 8 ∣ n.factorization 67280421310721) →
    (137089^8 ∣ n ∧ 8 ∣ n.factorization 137089 ∧ Odd (n.factorization 274177)) →
    (∀ r : ℕ, r.Prime → r ∣ a/64 → 41 ≤ r) →
    (256 ∣ n.factorization 67280421310721 ∧ n.factorization 274177=1 ∧ 8192 ∣ n.factorization 137089) →
    2624 ≤ a → (7927 ∣ n ∧ ¬7927^2 ∣ n) → (8191 ∣ n ∧ ¬8191^2 ∣ n) →
    (16381 ∣ n ∧ ¬16381^2 ∣ n) → ((2*p-1).Prime ∧ (2*p-1) ∣ n ∧ ¬(2*p-1)^2 ∣ n) →
    ((∑ r ∈ P, f r 137089)+1 = n.factorization 137089 ∧
     (∑ r ∈ P, f r 67280421310721)+1 = n.factorization 67280421310721) →
    (∀ i j : ℕ, i ≤ 8191 → j ≤ 255 → 137089^i * 67280421310721^j ∣ ∏ r ∈ P, (r+1)) →
    (∀ r ∈ P, Even (f r 137089) ∨ Even (f r 67280421310721)) →
    (∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧ Odd (f x 137089) ∧ Even (f x 67280421310721) ∧
      Even (f y 137089) ∧ Odd (f y 67280421310721)) → a ≤ L

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
  classical
  intro common separate p hp
  obtain ⟨L,hl⟩ := common p hp
  obtain ⟨M,hm⟩ := separate p hp
  refine ⟨max L M,?_⟩
  intro n hn S hs hz upper res small known thick a cop shape pS least q8 b8 rough exps large s7927 s8191 s16381 partner
  subst S
  obtain ⟨eQ,eA,eB⟩ := exps
  have small' (q : ℕ) (pr : q.Prime) (d : q ∣ n) (lt : q < 1899) : q ∈ allowed := by
    simpa only [allowed,Finset.mem_insert,Finset.mem_singleton] using small q pr d lt
  obtain ⟨lb,lq⟩ := source_valuations hn hp hs small' a known.2.1 eA eB eQ
  have floor {r k : ℕ} (mem : r ∈ ({p,B,Q} : Finset ℕ)) (dv : k ∣ n.factorization r) :
      k ≤ n.factorization r := by
    obtain ⟨pr,_,sq⟩ := (hs r).mp mem
    exact Nat.le_of_dvd (pr.factorization_pos_of_dvd hn.2.ne' ((dvd_pow_self r (by decide : 2≠0)).trans sq)) dv
  have powers (i j : ℕ) (hi : i ≤ 8191) (hj : j ≤ 255) :=
    contribution_powers hi hj (floor (by simp) eB) (floor (by simp) eQ) lb lq
  let P := sources n p
  let f := fun r t : ℕ ↦ (r+1).factorization t
  by_cases both : ∃ r ∈ P, Odd (f r B) ∧ Odd (f r Q)
  · exact (hl n hn hs hz upper res small' known thick a cop pS least q8 b8 rough ⟨eQ,eA,eB⟩ large s7927 s8191 s16381 partner ⟨lb,lq⟩ powers both).trans
      (le_max_left _ _)
  · have ev (r : ℕ) (hr : r ∈ P) : Even (f r B) ∨ Even (f r Q) := by
      by_cases b : Even (f r B)
      · exact Or.inl b
      · exact Or.inr (Nat.not_odd_iff_even.mp fun q ↦ both ⟨r,hr,Nat.not_even_iff_odd.mp b,q⟩)
    have ob : Odd (∑ r ∈ P, f r B) := odd_from_balance lb ((by decide : 2 ∣ 8192).trans eB)
    have oq : Odd (∑ r ∈ P, f r Q) := odd_from_balance lq ((by decide : 2 ∣ 256).trans eQ)
    obtain ⟨x,hx,xb⟩ := odd_term ob
    obtain ⟨y,hy,yq⟩ := odd_term oq
    have eqv := (ev x hx).resolve_left (Nat.not_even_iff_odd.mpr xb)
    have ebv := (ev y hy).resolve_right (Nat.not_even_iff_odd.mpr yq)
    have ne : x ≠ y := fun eq ↦ Nat.not_even_iff_odd.mpr yq (eq ▸ eqv)
    exact (hm n hn hs hz upper res small' known thick a cop pS least q8 b8 rough ⟨eQ,eA,eB⟩ large s7927 s8191 s16381 partner
      ⟨lb,lq⟩ powers ev ⟨x,hx,y,hy,ne,xb,eqv,ebv,yq⟩).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
