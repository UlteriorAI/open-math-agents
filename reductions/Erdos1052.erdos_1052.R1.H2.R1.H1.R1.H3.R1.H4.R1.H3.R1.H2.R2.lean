import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1
import Mathlib

/-!
For a unitary perfect number coprime to three whose binary exponent is at least ten,
the reciprocals of its repeated odd primes still sum to more than 1/128 after any two
of them are removed. The proof extends the smooth-shift certificates in futurum-dev's
PR #49803 to an arbitrary set of additional prime factors. The finite certificates
absorb both the Euler product and the unitary abundancy of those additional factors.

If 65537 is repeated, at least four odd primes repeat. With exactly four, each of
the other three is at most 127. The two hypotheses below retain this finite
support case and the concentrated supports with at least five repeated primes.

The Graham chain estimate and the unitary balance come from adammcarter's work.
The retained-shift certificates build on pwamsley2015's notes and futurum-dev's proof.
-/
-- uses note #221580
-- uses note #221583
-- uses note #222088
-- uses note #222829

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2

namespace RepeatedPrimeMass
open Finset

theorem expand {S : Finset ℕ} {n : ℕ} (hn : n≠0) (hs : n.primeFactors ⊆ S) :
    n = ∏ p∈S,p^n.factorization p := by
  calc
    n = ∏ p∈n.primeFactors, p^n.factorization p := Nat.prod_primeFactors_pow_factorization hn
    _ = _ := by
      apply Finset.prod_subset hs
      intro p _ hp
      have he : n.factorization p = 0 := by
        by_contra h
        exact hp ((Nat.support_factorization n) ▸ (Finsupp.mem_support_iff.mpr h))
      simp [he]

theorem mass {S X : Finset ℕ} (hb : ∀ p ∈ S, 2 ≤ p)
    (hs : ∀ n∈X, n≠0 ∧ n.primeFactors ⊆ S) :
    ∑ n∈X, (1/(n:ℚ)) ≤ ∏ p∈S, ((p:ℚ)/((p:ℚ)-1)) := by
  let invNat (x : ℕ) : ℚ := 1/(x:ℚ)
  let geom (p : ℕ) : ℚ := (p:ℚ)/((p:ℚ)-1)
  classical
  let m := X.sup (fun n => S.sup (fun p => n.factorization p))
  let f := fun (n : ℕ) (p : S) => n.factorization p.val
  let w := fun (g : S → ℕ) => ∏ p : S,(1/(p.val:ℚ))^(g p)
  have val (n : ℕ) (hn : n∈X) : w (f n) = invNat n := by
    rw [show w (f n) = ∏ p∈S,(1/(p:ℚ))^n.factorization p from
      Finset.prod_coe_sort S (fun p => (1/(p:ℚ))^n.factorization p)]
    simp_rw [one_div,inv_pow,Finset.prod_inv_distrib]
    have ex := congrArg (fun k : ℕ => (k:ℚ)) (expand (hs n hn).1 (hs n hn).2)
    push_cast at ex
    simp [invNat,←ex]
  have inj : Set.InjOn f X := by
    intro x hx y hy heq
    have eqs (p : ℕ) (hp : p∈S) : x.factorization p=y.factorization p := congrFun heq ⟨p,hp⟩
    rw [expand (hs _ hx).1 (hs _ hx).2,expand (hs _ hy).1 (hs _ hy).2]
    exact prod_congr rfl (fun p hp => by rw [eqs p hp])
  let box := Fintype.piFinset (fun _ : S => range (m+1))
  have sub : X.image f ⊆ box := by
    intro g hg
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hg
    apply Fintype.mem_piFinset.mpr
    intro p
    have h := (Finset.le_sup (f:=fun z => n.factorization z) p.property).trans
      (Finset.le_sup (f:=fun z => S.sup (fun r => z.factorization r)) hn)
    exact mem_range.mpr (Nat.lt_succ_of_le h)
  have geo (p k : ℕ) (hp : 2≤p) : ∑ i∈range k, (1/(p:ℚ))^i ≤ geom p := by
    have hpos : (0:ℚ)<p := by exact_mod_cast (by omega : 0<p)
    have big : (1:ℚ)<p := by exact_mod_cast (by omega : 1<p)
    have eq := geom_sum_mul (1/(p:ℚ)) k
    have pos : 0 ≤ (1/(p:ℚ))^k := by positivity
    dsimp only [geom]
    apply (le_div_iff₀ (by linarith)).mpr
    let z := ∑ i∈range k, (1/(p:ℚ))^i
    change z * ((p:ℚ)-1) ≤ p
    change z * (1/(p:ℚ)-1) = _ at eq
    have aux : z * ((p:ℚ)-1) = (p:ℚ) - p*(1/(p:ℚ))^k := by
      calc _ = -((p:ℚ) * (z*(1/(p:ℚ)-1))) := by field_simp; ring
           _ = _ := by rw [eq]; ring
    nlinarith [mul_nonneg hpos.le pos]
  calc
    ∑ n∈X, invNat n = ∑ g∈X.image f,w g := by rw [sum_image inj]; exact sum_congr rfl (fun n hn => (val n hn).symm)
    _ ≤ ∑ g∈box,w g := sum_le_sum_of_subset_of_nonneg sub (fun g _ _ => prod_nonneg (fun _ _ => by positivity))
    _ = ∏ p : S, ∑ i∈range (m+1),(1/(p.val:ℚ))^i := (Finset.prod_univ_sum _ _).symm
    _ ≤ ∏ p : S, geom p.val := prod_le_prod (fun _ _ => sum_nonneg (fun _ _ => by positivity)) (fun p _ => geo _ _ (hb _ p.property))
    _ = _ := Finset.prod_coe_sort S geom

theorem even_mass {S : Finset ℕ} (hS : ∀ p ∈ S, 5 ≤ p) (X : Finset ℕ)
    (hx : ∀ t∈X, 0<t ∧ 2∣t ∧ (t/2).primeFactors ⊆ insert 2 S) :
    ∑ t∈X, (1/(t:ℚ)) ≤ S.prod (fun r : ℕ => (r:ℚ)/((r:ℚ)-1)) := by
  let invNat (x : ℕ) : ℚ := 1/(x:ℚ)
  let geom (p : ℕ) : ℚ := (p:ℚ)/((p:ℚ)-1)
  classical
  let Y := X.image (fun t => t/2)
  have scale (t : ℕ) (h : t∈X) : 2*(t/2)=t := Nat.mul_div_cancel' (hx t h).2.1
  have inj : Set.InjOn (fun t : ℕ => t/2) X := by
    intro s hs t ht eq
    change s/2=t/2 at eq
    have := scale s hs; have := scale t ht; omega
  have tot := mass (S:=insert 2 S) (X:=Y) (fun p hp => by
    rcases mem_insert.mp hp with rfl | h
    · decide
    · have := hS p h; omega) (fun t ht => by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
    exact ⟨by have := scale z hz; have := (hx z hz).1; omega,(hx z hz).2.2⟩)
  have eq : (∑ t∈Y, invNat t) = 2*∑ t∈X, invNat t := by
    dsimp only [Y]
    rw [sum_image inj,mul_sum]
    apply sum_congr rfl
    intro t ht
    have et := congrArg (fun k : ℕ => (k:ℚ)) (scale t ht)
    push_cast at et
    dsimp only [invNat]
    rw [←et]
    ring
  rw [eq] at tot
  have n2 : 2 ∉ S := fun h => by have := hS 2 h; omega
  rw [prod_insert n2] at tot
  change 2*(∑ t∈X,invNat t) ≤ geom 2*S.prod geom at tot
  rw [show geom 2 = 2 from by norm_num [geom]] at tot
  linarith only [tot]

theorem retained (T : Finset ℕ) (hT : ∀ t∈T, 2<t) :
    1 - 2 * ∑ t∈T, (1/(t:ℚ)) ≤ ∏ t∈T, (1-2*(1/(t:ℚ))) := by
  let invNat (x : ℕ) : ℚ := 1/(x:ℚ)
  induction T using Finset.induction_on with
  | empty => simp
  | insert t T ht ih =>
    have gt := hT t (mem_insert_self t T)
    have hq : (2:ℚ)<t := by exact_mod_cast gt
    have pos : 0 ≤ 1-2*invNat t := by
      dsimp only [invNat]; rw [mul_one_div]; exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr hq.le)
    have ih' := ih fun z hz => hT z (mem_insert_of_mem hz)
    have mul := mul_le_mul_of_nonneg_left ih' pos
    have s : 0 ≤ ∑ z∈T, invNat z := sum_nonneg fun z _ => by dsimp only [invNat]; positivity
    have v : 0 ≤ invNat t := by dsimp only [invNat]; positivity
    rw [sum_insert ht,prod_insert ht]
    nlinarith [mul_nonneg v s]

theorem certificate {S : Finset ℕ} (hS : ∀ p ∈ S, 5 ≤ p) (K G X : Finset ℕ) (C M : ℚ)
    (hc : 0 ≤ C) (hm : S.prod (fun r : ℕ => (r:ℚ)/((r:ℚ)-1)) ≤ M)
    (hs : ∀ t∈X∪K, 0<t ∧ 2∣t ∧ (t/2).primeFactors ⊆ insert 2 S)
    (hx : ∀ t∈X, 2<t) (hg : ∀ t∈G, 2<t) (hnear : X∩K ⊆ G)
    (numeric : C * G.prod (fun t : ℕ => (t:ℚ)/((t:ℚ)-2)) < 2*(1-2*(M- ∑ t∈K,(1/(t:ℚ))))) :
    C*X.prod (fun t : ℕ => (t:ℚ)/((t:ℚ)-2)) < 2 := by
  let invNat (x : ℕ) : ℚ := 1/(x:ℚ)
  let lossInv (x : ℕ) : ℚ := (x:ℚ)/((x:ℚ)-2)
  classical
  let T := X \ K
  have dis : Disjoint T K := disjoint_sdiff_self_left
  have unionEq : T ∪ K = X∪K := by ext t; simp [T]
  have mass := (even_mass hS (X∪K) hs).trans hm
  rw [←unionEq,sum_union dis] at mass
  have pos (t : ℕ) (h : 2<t) : 1 ≤ lossInv t := by
    have qt : (2:ℚ)<t := by exact_mod_cast h
    dsimp only [lossInv]; apply (le_div_iff₀ (by linarith)).mpr; linarith
  have gpos : 0 ≤ G.prod lossInv := prod_nonneg fun t ht => (zero_le_one.trans (pos t (hg t ht)))
  have tpos (t : ℕ) (h : t∈T) : 2<t := hx t (mem_sdiff.mp h).1
  have ret := retained T tpos
  let r := ∏ t∈T, (1-2*invNat t)
  have rpos : 0 < r := by
    change _ < ∏ t∈T,(1-2*invNat t)
    exact prod_pos fun t ht => by
      have qt : (2:ℚ)<t := by exact_mod_cast tpos t ht
      dsimp only [invNat]; rw [mul_one_div]; exact sub_pos.mpr ((div_lt_one (by linarith)).mpr qt)
  have identity : T.prod lossInv * r = 1 := by
    unfold r
    rw [←prod_mul_distrib]
    apply prod_eq_one
    intro t ht
    have qt : (2:ℚ)<t := by exact_mod_cast tpos t ht
    dsimp only [lossInv, invNat]
    field_simp [show (t:ℚ)-2≠0 by linarith,show (t:ℚ)≠0 by linarith]
  have nears := prod_le_prod_of_subset_of_one_le (f:=lossInv) hnear
    (fun t ht => zero_le_one.trans (pos t (hg t (hnear ht)))) (fun t ht _ => pos t (hg t ht))
  have upper : C*X.prod lossInv*r ≤ C*G.prod lossInv := by
    rw [←prod_inter_mul_prod_sdiff X K lossInv]
    change C * ((X∩K).prod lossInv * T.prod lossInv) * r ≤ _
    calc C * ((X∩K).prod lossInv * T.prod lossInv) * r =
          C * (X∩K).prod lossInv * (T.prod lossInv * r) := by ring
      _ ≤ _ := by rw [identity,mul_one]; exact mul_le_mul_of_nonneg_left nears hc
  by_contra! bad
  have lower := mul_le_mul_of_nonneg_right bad rpos.le
  change 1-2*(∑ t∈T,invNat t) ≤ r at ret
  linarith

theorem row {S : Finset ℕ} {u v U V b c : ℕ}
    (hS : ∀ p ∈ S, 5 ≤ p) (um : u ∈ S) (vm : v ∈ S)
    (massBound : S.prod (fun r : ℕ => (r:ℚ)/((r:ℚ)-1)) ≤ ((u:ℚ)/((u:ℚ)-1)) * ((v:ℚ)/((v:ℚ)-1)) * (128/127)) (uPrime : u.Prime) (vPrime : v.Prime)
    (hu : 5 ≤ U) (hv : 5 ≤ V) (ul : U ≤ u) (vl : V ≤ v) (uv : u < v)
    (bu : b=1 ∨ b=u) (cv : c=1 ∨ c=v)
    (K X : Finset ℕ)
    (checkK : ∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t/2) ∣ 2^12*b^6*c^6)
    (hx : ∀ t ∈ X, 2 < t ∧ 2 ∣ t ∧ (t/2).primeFactors ⊆ insert 2 S ∧
      (t-1).Prime ∧ (t-1)%3=1 ∧ t-1≠u ∧ t-1≠v)
    (val : ((1025/1024 : ℚ) * (1+1/(U:ℚ)^2) * (1+1/(V:ℚ)^2)) * (128/127) * (K.filter (fun t => (t-1).Prime ∧ (t-1)%3=1 ∧ t-1≠b ∧ t-1≠c)).prod (fun t : ℕ => (t:ℚ)/((t:ℚ)-2)) < 
      2*(1-2*(((U:ℚ)/((U:ℚ)-1))*((V:ℚ)/((V:ℚ)-1))*(128/127) - ∑ t ∈ K,(1/(t:ℚ))))) : ((1025/1024 : ℚ) * (1+1/(u:ℚ)^2) * (1+1/(v:ℚ)^2)) * (128/127) * X.prod (fun t : ℕ => (t:ℚ)/((t:ℚ)-2)) < 2 := by
  let lossInv (x : ℕ) : ℚ := (x:ℚ)/((x:ℚ)-2)
  let geom (p : ℕ) : ℚ := (p:ℚ)/((p:ℚ)-1)
  let near (b c : ℕ) (K : Finset ℕ) := K.filter (fun t =>
    (t-1).Prime ∧ (t-1)%3=1 ∧ t-1≠b ∧ t-1≠c)
  let coreFactor (u : ℕ) : ℚ := 1+1/(u:ℚ)^2
  let coeff (u v : ℕ) : ℚ := (1025/1024)*coreFactor u*coreFactor v
  classical
  have monotoneG {m n : ℕ} (hm : 5 ≤ m) (hmn : m ≤ n) : geom n ≤ geom m := by
    have mpos : (1:ℚ) < m := by exact_mod_cast (by omega : 1 < m)
    have npos : (1:ℚ) < n := by exact_mod_cast (by omega : 1 < n)
    have le : (m:ℚ) ≤ n := by exact_mod_cast hmn
    dsimp only [geom]
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have gpos {m : ℕ} (hm : 5 ≤ m) : 0 ≤ geom m := by
    dsimp only [geom]
    have le : (1:ℚ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    exact div_nonneg (by positivity) (by linarith)
  have fpos (m : ℕ) : 0 ≤ coreFactor m := by first | positivity | dsimp only [coreFactor]; positivity
  have monotoneF {m n : ℕ} (hm : 5 ≤ m) (hmn : m ≤ n) : coreFactor n ≤ coreFactor m := by
    have mp : (0:ℚ) < m := by exact_mod_cast (by omega : 0 < m)
    have le : (m:ℚ) ≤ n := by exact_mod_cast hmn
    have h := one_div_le_one_div_of_le (sq_pos_of_pos mp) (pow_le_pow_left₀ mp.le le 2)
    dsimp only [coreFactor]; linarith
  have cc : coeff u v ≤ coeff U V := by
    dsimp only [coeff]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (monotoneF hu ul) (by norm_num))
      (monotoneF hv vl) (fpos v) (mul_nonneg (by norm_num) (fpos U))
  have geoBound := massBound.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (monotoneG hu ul) (monotoneG hv vl) (gpos (by omega)) (gpos hu)) (by norm_num))
  have bound := certificate hS K (near b c K) X (coeff U V * (128/127)) (geom U*geom V*(128/127))
    (by dsimp only [coeff]; exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (fpos U)) (fpos V)) (by norm_num)) geoBound (fun t ht => by
      rcases mem_union.mp ht with h | h
      · obtain ⟨gt,even,sub,_⟩ := hx t h
        exact ⟨by omega, even,sub⟩
      · obtain ⟨gt,even,d⟩ := checkK t h
        refine ⟨gt,even,?_⟩
        intro r hr
        have pr := Nat.prime_of_mem_primeFactors hr
        have rd := (Nat.dvd_of_mem_primeFactors hr).trans d
        rcases pr.dvd_mul.mp rd with h | h
        · rcases pr.dvd_mul.mp h with h | h
          · have := (Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow h)
            simp [this]
          · have hh := pr.dvd_of_dvd_pow h
            rcases bu with e | e
            · exact False.elim (pr.not_dvd_one (e ▸ hh))
            · have := (Nat.prime_dvd_prime_iff_eq pr uPrime).mp (e ▸ hh)
              simp [this, um]
        · have hh := pr.dvd_of_dvd_pow h
          rcases cv with e | e
          · exact False.elim (pr.not_dvd_one (e ▸ hh))
          · have := (Nat.prime_dvd_prime_iff_eq pr vPrime).mp (e ▸ hh)
            simp [this, vm])
    (fun t ht => (hx t ht).1)
    (fun t ht => by have := (mem_filter.mp ht).2.1.two_le; omega)
    (fun t ht => by
      obtain ⟨mem,km⟩ := mem_inter.mp ht
      obtain ⟨gt,_,_,pr,md,nu,nv⟩ := hx t mem
      exact mem_filter.mpr ⟨km,pr,md,by rcases bu with e|e <;> omega,by rcases cv with e|e <;> omega⟩)
    val
  have xp : 0 ≤ X.prod lossInv := prod_nonneg fun t ht => by
    have gt : (2:ℚ) < t := by exact_mod_cast (hx t ht).1
    exact div_nonneg (by positivity) (by linarith)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cc (by norm_num : (0:ℚ) ≤ 128/127)) xp).trans_lt bound
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem shifts_0 :
    let K : Finset ℕ := {2,4,8,16,32,64,128,256,512}
    (∀ t∈K, 0<t ∧ 2∣t ∧ (t/2)∣2^12*1^6*1^6) ∧
      ((1025/1024 : ℚ) * (1+1/(17:ℚ)^2) * (1+1/(19:ℚ)^2)) * (128/127) * (K.filter (fun t => (t-1).Prime ∧ (t-1)%3=1 ∧ t-1≠1 ∧ t-1≠1)).prod (fun t : ℕ => (t:ℚ)/((t:ℚ)-2)) <
    2*(1-2*(((17:ℚ)/((17:ℚ)-1))*((19:ℚ)/((19:ℚ)-1))*(128/127) - ∑ t∈K,(1/(t:ℚ)))) := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem shifts_1 :
    let K : Finset ℕ := {2,4,8,16,26,32,52,64,104,128,208,256,338,416,512}
    (∀ t∈K, 0<t ∧ 2∣t ∧ (t/2)∣2^12*13^6*1^6) ∧
      ((1025/1024 : ℚ) * (1+1/(13:ℚ)^2) * (1+1/(17:ℚ)^2)) * (128/127) * (K.filter (fun t => (t-1).Prime ∧ (t-1)%3=1 ∧ t-1≠13 ∧ t-1≠1)).prod (fun t : ℕ => (t:ℚ)/((t:ℚ)-2)) <
    2*(1-2*(((13:ℚ)/((13:ℚ)-1))*((17:ℚ)/((17:ℚ)-1))*(128/127) - ∑ t∈K,(1/(t:ℚ)))) := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem shifts_2 :
    let K : Finset ℕ := {2,4,8,16,22,32,44,64,88,128,176,242,256,352,484,512}
    (∀ t∈K, 0<t ∧ 2∣t ∧ (t/2)∣2^12*11^6*1^6) ∧
      ((1025/1024 : ℚ) * (1+1/(11:ℚ)^2) * (1+1/(13:ℚ)^2)) * (128/127) * (K.filter (fun t => (t-1).Prime ∧ (t-1)%3=1 ∧ t-1≠11 ∧ t-1≠1)).prod (fun t : ℕ => (t:ℚ)/((t:ℚ)-2)) <
    2*(1-2*(((11:ℚ)/((11:ℚ)-1))*((13:ℚ)/((13:ℚ)-1))*(128/127) - ∑ t∈K,(1/(t:ℚ)))) := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem shifts_3 :
    let K : Finset ℕ := {2,4,8,14,16,28,32,56,64,98,112,128,196,224,256,392,448,512}
    (∀ t∈K, 0<t ∧ 2∣t ∧ (t/2)∣2^12*7^6*1^6) ∧
      ((1025/1024 : ℚ) * (1+1/(7:ℚ)^2) * (1+1/(11:ℚ)^2)) * (128/127) * (K.filter (fun t => (t-1).Prime ∧ (t-1)%3=1 ∧ t-1≠7 ∧ t-1≠1)).prod (fun t : ℕ => (t:ℚ)/((t:ℚ)-2)) <
    2*(1-2*(((7:ℚ)/((7:ℚ)-1))*((11:ℚ)/((11:ℚ)-1))*(128/127) - ∑ t∈K,(1/(t:ℚ)))) := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem shifts_4 :
    let K : Finset ℕ := {2,4,8,10,16,20,32,40,50,64,80,100,128,160,200,250,256,320,400,500,512,640,800,1000,1024,1250,1280}
    (∀ t∈K, 0<t ∧ 2∣t ∧ (t/2)∣2^12*5^6*1^6) ∧
      ((1025/1024 : ℚ) * (1+1/(5:ℚ)^2) * (1+1/(29:ℚ)^2)) * (128/127) * (K.filter (fun t => (t-1).Prime ∧ (t-1)%3=1 ∧ t-1≠5 ∧ t-1≠1)).prod (fun t : ℕ => (t:ℚ)/((t:ℚ)-2)) <
    2*(1-2*(((5:ℚ)/((5:ℚ)-1))*((29:ℚ)/((29:ℚ)-1))*(128/127) - ∑ t∈K,(1/(t:ℚ)))) := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem shifts_5 :
    let K : Finset ℕ := {2,4,8,10,14,16,20,28,32,40,50,56,64,70,80,98,100,112,128,140,160,196,200,224,250,256,280,320,350,392,400,448,490,500,512,560}
    (∀ t∈K, 0<t ∧ 2∣t ∧ (t/2)∣2^12*5^6*7^6) ∧
      ((1025/1024 : ℚ) * (1+1/(5:ℚ)^2) * (1+1/(7:ℚ)^2)) * (128/127) * (K.filter (fun t => (t-1).Prime ∧ (t-1)%3=1 ∧ t-1≠5 ∧ t-1≠7)).prod (fun t : ℕ => (t:ℚ)/((t:ℚ)-2)) <
    2*(1-2*(((5:ℚ)/((5:ℚ)-1))*((7:ℚ)/((7:ℚ)-1))*(128/127) - ∑ t∈K,(1/(t:ℚ)))) := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem shifts_6 :
    let K : Finset ℕ := {2,4,8,10,16,20,22,32,40,44,50,64,80,88,100,110,128,160,176,200,220,242,250,256,320,352,400,440,484,500,512,550,640,704,800,880,968,1000,1024,1100,1210,1250,1280,1408,1600,1760,1936,2000,2048,2200,2420,2500}
    (∀ t∈K, 0<t ∧ 2∣t ∧ (t/2)∣2^12*5^6*11^6) ∧
      ((1025/1024 : ℚ) * (1+1/(5:ℚ)^2) * (1+1/(11:ℚ)^2)) * (128/127) * (K.filter (fun t => (t-1).Prime ∧ (t-1)%3=1 ∧ t-1≠5 ∧ t-1≠11)).prod (fun t : ℕ => (t:ℚ)/((t:ℚ)-2)) <
    2*(1-2*(((5:ℚ)/((5:ℚ)-1))*((11:ℚ)/((11:ℚ)-1))*(128/127) - ∑ t∈K,(1/(t:ℚ)))) := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem shifts_7 :
    let K : Finset ℕ := {2,4,8,10,16,20,26,32,40,50,52,64,80,100,104,128,130,160,200,208,250,256,260,320,338,400,416,500,512,520}
    (∀ t∈K, 0<t ∧ 2∣t ∧ (t/2)∣2^12*5^6*13^6) ∧
      ((1025/1024 : ℚ) * (1+1/(5:ℚ)^2) * (1+1/(13:ℚ)^2)) * (128/127) * (K.filter (fun t => (t-1).Prime ∧ (t-1)%3=1 ∧ t-1≠5 ∧ t-1≠13)).prod (fun t : ℕ => (t:ℚ)/((t:ℚ)-2)) <
    2*(1-2*(((5:ℚ)/((5:ℚ)-1))*((13:ℚ)/((13:ℚ)-1))*(128/127) - ∑ t∈K,(1/(t:ℚ)))) := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem shifts_8 :
    let K : Finset ℕ := {2,4,8,10,16,20,32,34,40,50,64,68,80,100,128,136,160,170,200,250,256,272,320,340,400,500,512,544,578}
    (∀ t∈K, 0<t ∧ 2∣t ∧ (t/2)∣2^12*5^6*17^6) ∧
      ((1025/1024 : ℚ) * (1+1/(5:ℚ)^2) * (1+1/(17:ℚ)^2)) * (128/127) * (K.filter (fun t => (t-1).Prime ∧ (t-1)%3=1 ∧ t-1≠5 ∧ t-1≠17)).prod (fun t : ℕ => (t:ℚ)/((t:ℚ)-2)) <
    2*(1-2*(((5:ℚ)/((5:ℚ)-1))*((17:ℚ)/((17:ℚ)-1))*(128/127) - ∑ t∈K,(1/(t:ℚ)))) := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem shifts_9 :
    let K : Finset ℕ := {2,4,8,10,16,20,32,38,40,50,64,76,80,100,128,152,160,190,200,250,256,304,320,380,400,500,512}
    (∀ t∈K, 0<t ∧ 2∣t ∧ (t/2)∣2^12*5^6*19^6) ∧
      ((1025/1024 : ℚ) * (1+1/(5:ℚ)^2) * (1+1/(19:ℚ)^2)) * (128/127) * (K.filter (fun t => (t-1).Prime ∧ (t-1)%3=1 ∧ t-1≠5 ∧ t-1≠19)).prod (fun t : ℕ => (t:ℚ)/((t:ℚ)-2)) <
    2*(1-2*(((5:ℚ)/((5:ℚ)-1))*((19:ℚ)/((19:ℚ)-1))*(128/127) - ∑ t∈K,(1/(t:ℚ)))) := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem shifts_10 :
    let K : Finset ℕ := {2,4,8,10,16,20,32,40,46,50,64,80,92,100,128,160,184,200,230,250,256,320,368,400,460,500,512}
    (∀ t∈K, 0<t ∧ 2∣t ∧ (t/2)∣2^12*5^6*23^6) ∧
      ((1025/1024 : ℚ) * (1+1/(5:ℚ)^2) * (1+1/(23:ℚ)^2)) * (128/127) * (K.filter (fun t => (t-1).Prime ∧ (t-1)%3=1 ∧ t-1≠5 ∧ t-1≠23)).prod (fun t : ℕ => (t:ℚ)/((t:ℚ)-2)) <
    2*(1-2*(((5:ℚ)/((5:ℚ)-1))*((23:ℚ)/((23:ℚ)-1))*(128/127) - ∑ t∈K,(1/(t:ℚ)))) := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem all_pairs {S : Finset ℕ} {u v : ℕ}
    (hS : ∀ p ∈ S, 5 ≤ p) (um : u ∈ S) (vm : v ∈ S)
    (massBound : S.prod (fun r : ℕ => (r:ℚ)/((r:ℚ)-1)) ≤ ((u:ℚ)/((u:ℚ)-1)) * ((v:ℚ)/((v:ℚ)-1)) * (128/127)) (up : u.Prime) (vp : v.Prime) (hu : 5≤u) (uv : u<v)
    (X : Finset ℕ) (hx : ∀ t∈X, 2<t ∧ 2∣t ∧ (t/2).primeFactors ⊆ insert 2 S ∧
      (t-1).Prime ∧ (t-1)%3=1 ∧ t-1≠u ∧ t-1≠v) : ((1025/1024 : ℚ) * (1+1/(u:ℚ)^2) * (1+1/(v:ℚ)^2)) * (128/127) * X.prod (fun t : ℕ => (t:ℚ)/((t:ℚ)-2)) < 2 := by
  have ucase : 17≤u ∨ u=5 ∨ u=7 ∨ u=11 ∨ u=13 := by
    by_cases big : 17≤u
    · exact Or.inl big
    apply Or.inr
    have check : ∀ x : Fin 17, 5≤x.val → x.val.Prime → x.val=5 ∨ x.val=7 ∨ x.val=11 ∨ x.val=13 := by decide +kernel
    exact check ⟨u,by omega⟩ hu up
  have vcase : 29≤v ∨ v=7 ∨ v=11 ∨ v=13 ∨ v=17 ∨ v=19 ∨ v=23 := by
    by_cases big : 29≤v
    · exact Or.inl big
    apply Or.inr
    have check : ∀ x : Fin 29, 6≤x.val → x.val.Prime → x.val=7 ∨ x.val=11 ∨ x.val=13 ∨ x.val=17 ∨ x.val=19 ∨ x.val=23 := by decide +kernel
    exact check ⟨v,by omega⟩ (show 6≤v by omega) vp
  by_cases h0 : 17 ≤ u
  · exact row (U:=17) (V:=19) (b:=1) (c:=1) hS um vm massBound up vp (by decide) (by decide) (by omega) (by omega) uv (by omega) (by omega) _ X shifts_0.1 hx shifts_0.2
  by_cases h1 : u = 13
  · exact row (U:=13) (V:=17) (b:=13) (c:=1) hS um vm massBound up vp (by decide) (by decide) (by omega) (by omega) uv (by omega) (by omega) _ X shifts_1.1 hx shifts_1.2
  by_cases h2 : u = 11
  · exact row (U:=11) (V:=13) (b:=11) (c:=1) hS um vm massBound up vp (by decide) (by decide) (by omega) (by omega) uv (by omega) (by omega) _ X shifts_2.1 hx shifts_2.2
  by_cases h3 : u = 7
  · exact row (U:=7) (V:=11) (b:=7) (c:=1) hS um vm massBound up vp (by decide) (by decide) (by omega) (by omega) uv (by omega) (by omega) _ X shifts_3.1 hx shifts_3.2
  by_cases h4 : u = 5 ∧ 29 ≤ v
  · exact row (U:=5) (V:=29) (b:=5) (c:=1) hS um vm massBound up vp (by decide) (by decide) (by omega) (by omega) uv (by omega) (by omega) _ X shifts_4.1 hx shifts_4.2
  by_cases h5 : u=5 ∧ v=7
  · exact row (U:=5) (V:=7) (b:=5) (c:=7) hS um vm massBound up vp (by decide) (by decide) (by omega) (by omega) uv (by omega) (by omega) _ X shifts_5.1 hx shifts_5.2
  by_cases h6 : u=5 ∧ v=11
  · exact row (U:=5) (V:=11) (b:=5) (c:=11) hS um vm massBound up vp (by decide) (by decide) (by omega) (by omega) uv (by omega) (by omega) _ X shifts_6.1 hx shifts_6.2
  by_cases h7 : u=5 ∧ v=13
  · exact row (U:=5) (V:=13) (b:=5) (c:=13) hS um vm massBound up vp (by decide) (by decide) (by omega) (by omega) uv (by omega) (by omega) _ X shifts_7.1 hx shifts_7.2
  by_cases h8 : u=5 ∧ v=17
  · exact row (U:=5) (V:=17) (b:=5) (c:=17) hS um vm massBound up vp (by decide) (by decide) (by omega) (by omega) uv (by omega) (by omega) _ X shifts_8.1 hx shifts_8.2
  by_cases h9 : u=5 ∧ v=19
  · exact row (U:=5) (V:=19) (b:=5) (c:=19) hS um vm massBound up vp (by decide) (by decide) (by omega) (by omega) uv (by omega) (by omega) _ X shifts_9.1 hx shifts_9.2
  by_cases h10 : u=5 ∧ v=23
  · exact row (U:=5) (V:=23) (b:=5) (c:=23) hS um vm massBound up vp (by decide) (by decide) (by omega) (by omega) uv (by omega) (by omega) _ X shifts_10.1 hx shifts_10.2
  omega

/-- A small reciprocal sum bounds both Euler products needed by the leaf estimate. -/
theorem tail_products (T : Finset ℕ) (floor : ∀ z ∈ T, 5 ≤ z)
    (small : ∑ z ∈ T, (1/(z:ℚ)) ≤ 1/128) :
    T.prod (fun r : ℕ => (r:ℚ)/((r:ℚ)-1)) ≤ 128/127 ∧ T.prod (fun r : ℕ => 1+1/(r:ℚ)^2) ≤ 128/127 := by
  let invNat (x : ℕ) : ℚ := 1/(x:ℚ)
  let geom (p : ℕ) : ℚ := (p:ℚ)/((p:ℚ)-1)
  let coreFactor (u : ℕ) : ℚ := 1+1/(u:ℚ)^2
  classical
  have retention (A : Finset ℕ) (sub : A ⊆ T) :
      1 - ∑ z ∈ A, invNat z ≤ ∏ z ∈ A, (1-invNat z) := by
    induction A using Finset.induction_on with
    | empty => simp
    | insert z A hz ih =>
      have low : 5 ≤ z := floor z (sub (mem_insert_self z A))
      have q : (1:ℚ) < z := by exact_mod_cast (by omega : 1 < z)
      have pos : 0 ≤ 1-invNat z := by
        dsimp only [invNat]
        exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr q.le)
      have h := mul_le_mul_of_nonneg_left (ih ((subset_insert z A).trans sub)) pos
      have s : 0 ≤ ∑ x ∈ A, invNat x := sum_nonneg fun _ _ => by dsimp only [invNat]; positivity
      have zz : 0 ≤ invNat z := by dsimp only [invNat]; positivity
      rw [sum_insert hz,prod_insert hz]
      nlinarith [mul_nonneg zz s]
  have identity : T.prod geom * (∏ z ∈ T,(1-invNat z)) = 1 := by
    rw [← prod_mul_distrib]
    apply prod_eq_one
    intro z hz
    have q : (1:ℚ) < z := by exact_mod_cast (by have := floor z hz; omega : 1 < z)
    try dsimp only [geom, invNat]
    field_simp [show (z:ℚ)-1 ≠ 0 by linarith, show (z:ℚ) ≠ 0 by linarith]
  have pos : 0 ≤ T.prod geom := prod_nonneg fun z hz => by
    have q : (1:ℚ) ≤ z := by exact_mod_cast (by have := floor z hz; omega : 1 ≤ z)
    try dsimp only [geom]
    exact div_nonneg (by positivity) (by linarith)
  have lo : (127/128 : ℚ) ≤ ∏ z ∈ T, (1-invNat z) :=
    (by linarith : (127/128 : ℚ) ≤ 1 - ∑ z ∈ T, invNat z).trans (retention T (Subset.refl _))
  have bound : T.prod geom ≤ 128/127 := by
    have h := mul_le_mul_of_nonneg_left lo pos
    rw [identity] at h
    linarith
  refine ⟨bound,(prod_le_prod (fun _ _ => by first | positivity | dsimp only [coreFactor]; positivity) ?_).trans bound⟩
  intro z hz
  have q : (2:ℚ) ≤ z := by exact_mod_cast (by have := floor z hz; omega : 2 ≤ z)
  try dsimp only [coreFactor, geom]
  apply (le_div_iff₀ (by linarith)).2
  field_simp
  nlinarith [sq_nonneg ((z:ℚ)-1)]

theorem pair_pressure {n u v : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬3 ∣ n) (uv : u < v)
    (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z≠2 ∧ z^2 ∣ n)
    (um : u ∈ S) (vm : v ∈ S) (large : 10 ≤ padicValNat 2 n) :
    1/128 < ∑ z ∈ S \ {u,v}, (1/(z:ℚ)) := by
  let lossInv (x : ℕ) : ℚ := (x:ℚ)/((x:ℚ)-2)
  let geom (p : ℕ) : ℚ := (p:ℚ)/((p:ℚ)-1)
  let coreFactor (u : ℕ) : ℚ := 1+1/(u:ℚ)^2
  let coeff (u v : ℕ) : ℚ := (1025/1024)*coreFactor u*coreFactor v
  classical
  let T := n.primeFactors.erase 2
  let P := T.filter (fun p => p∉S)
  let a := n.factorization 2
  have source (p : ℕ) (hp : p ∈ S) : p.Prime ∧ p≠2 ∧ p^2 ∣ n := (hS p).mp hp
  have zpf (p : ℕ) (hp : p ∈ S) : p ∈ T := by
    obtain ⟨pr,h2,sq⟩ := source p hp
    exact mem_erase.mpr ⟨h2,Nat.mem_primeFactors.mpr ⟨pr,(dvd_pow_self p (by decide : 2≠0)).trans sq,hn.2.ne'⟩⟩
  have up := (source u um).1
  have vp := (source v vm).1
  have floor (z : ℕ) (hz : z ∈ S) : 5 ≤ z := by
    have z3 : z ≠ 3 := fun e => h3 (e ▸ Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (zpf z hz)))
    have pr := (source z hz).1
    have := (source z hz).2.1
    have := pr.two_le
    have := pr.eq_two_or_odd
    omega
  have hu := floor u um
  have inc : ({u,v} : Finset ℕ) ⊆ S := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have decomposition (f : ℕ → ℚ) : S.prod f = f u * f v * (S \ {u,v}).prod f := by
    rw [← prod_pair uv.ne]
    rw [mul_comm, prod_sdiff inc]
  by_contra! small
  obtain ⟨geomTail,coreTail⟩ := tail_products (S \ {u,v}) (fun _ hz => floor _ (mem_sdiff.mp hz).1) small
  have geomBound : S.prod geom ≤ geom u * geom v * (128/127) := by
    rw [decomposition]
    apply mul_le_mul_of_nonneg_left geomTail
    have nonneg (z : ℕ) (hz : z ∈ S) : 0 ≤ geom z := by
      have q : (1:ℚ) ≤ z := by exact_mod_cast (by have := floor z hz; omega : 1 ≤ z)
      dsimp only [geom]
      exact div_nonneg (by positivity) (by linarith)
    exact mul_nonneg (nonneg u um) (nonneg v vm)
  have hs (r : ℕ) (hr : r ∈ n.primeFactors) (h2 : r≠2) (nr : r∉S) : n.factorization r=1 := by
    have pr := Nat.prime_of_mem_primeFactors hr
    have pos := pr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    by_contra other
    exact nr ((hS r).mpr ⟨pr,h2,(pr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)
  have actual : T.filter (fun r => r ∈ S)=S := by ext r; simp only [mem_filter]; exact ⟨And.right,fun h => ⟨zpf r h,h⟩⟩
  rw [← OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact2_eq] at large
  change 10 ≤ a at large
  have h2 : 2 ∣ n := Nat.dvd_of_factorization_pos (show a ≠ 0 by omega)
  have E := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.kernel_balance hn h2 hs
  change (2^a+1)*(∏ z ∈ T.filter (fun r => r ∈ S),(1+z^n.factorization z))*(∏ p ∈ P,(p+1))=
    2^(a+1)*(∏ z ∈ T.filter (fun r => r ∈ S),z^n.factorization z)*(∏ p ∈ P,p) at E
  rw [actual] at E
  have hK (c : ℕ) (hc : c.Prime) (hd : c ∣ ∏ p ∈ S,p^n.factorization p) : c ∈ S := by
    obtain ⟨r,hr,d⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp hd
    exact ((Nat.prime_dvd_prime_iff_eq hc (source r hr).1).mp (hc.dvd_of_dvd_pow d)) ▸ hr
  have pp (p : ℕ) (hp : p ∈ P) : p.Prime ∧ p≠2 := by
    have h := (mem_filter.mp hp).1
    exact ⟨Nat.prime_of_mem_primeFactors (mem_of_mem_erase h),ne_of_mem_erase h⟩
  have Kpos := Finset.prod_pos (s:=S) (f:=fun p => p^n.factorization p) fun p hp => pow_pos (source p hp).1.pos _
  let beta := fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)
  have hpβ (p : ℕ) (hp : p ∈ P) : 1+1/(p:ℚ) ≤ beta p ∧ beta p ≤ ((p:ℚ)+1)/((p:ℚ)-1) :=
    ⟨OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_le_B (pp p hp).1.two_le,le_rfl⟩
  obtain ⟨L,sub,term,bound⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.master_gen
    pp hK Kpos E beta hpβ (fun _ _ _ _ _ _ contra => False.elim (contra rfl))
  let X := L.image (fun p => p+1)
  have xin (t : ℕ) (ht : t ∈ X) : 2 < t ∧ 2 ∣ t ∧ (t/2).primeFactors ⊆ insert 2 S ∧
      (t-1).Prime ∧ (t-1)%3=1 ∧ t-1≠u ∧ t-1≠v := by
    obtain ⟨p,pl,rfl⟩ := mem_image.mp ht
    simp only [Nat.add_sub_cancel]
    have pm := sub pl
    have pr := pp p pm
    have odd := Nat.odd_iff.mp (pr.1.odd_of_ne_two pr.2)
    have pf := mem_of_mem_erase (mem_filter.mp pm).1
    have no := (mem_filter.mp pm).2
    have ep := hs p pf pr.2 no
    have dv := Finset.dvd_prod_of_mem (fun z => 1+z^n.factorization z) pf
    rw [OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul hn,ep,pow_one,add_comm 1 p] at dv
    have prime3 : ¬3 ∣ p := fun d => h3 (d.trans (Nat.dvd_of_mem_primeFactors pf))
    have shift3 : ¬3 ∣ p+1 := fun d => h3 ((Nat.prime_three.dvd_mul.mp (d.trans dv)).resolve_left (by decide))
    have low := pr.1.two_le
    have ev : 2 ∣ p+1 := by omega
    refine ⟨by omega,ev,?_,pr.1,by omega,fun eq => no (eq ▸ um),fun eq => no (eq ▸ vm)⟩
    intro r hr
    by_cases e : r=2
    · simp [e]
    · exact mem_insert_of_mem (term p pl r (Nat.prime_of_mem_primeFactors hr) e
        ((Nat.dvd_of_mem_primeFactors hr).trans (Nat.div_dvd_of_dvd ev)))
  have num := all_pairs floor um vm geomBound up vp hu uv X xin
  have same : X.prod lossInv = L.prod beta := by
    dsimp only [X]
    rw [prod_image (fun p _ q _ eq => by change p+1=q+1 at eq; omega)]
    apply prod_congr rfl
    intro p _
    dsimp [lossInv,beta]; push_cast; ring_nf
  rw [same] at num
  have power (z : ℕ) (hz : z ∈ S) : (1+(z:ℚ)^n.factorization z)/(z:ℚ)^n.factorization z ≤ coreFactor z := by
    obtain ⟨pr,_,sq⟩ := source z hz
    have e := (pr.pow_dvd_iff_le_factorization hn.2.ne').mp sq
    have one : (1:ℚ) ≤ z := by exact_mod_cast pr.one_lt.le
    have zp : (0:ℚ) < z := by linarith
    have h := one_div_le_one_div_of_le (sq_pos_of_pos zp) (pow_le_pow_right₀ one e)
    rw [add_div,div_self (pow_pos zp _).ne']
    dsimp only [coreFactor]
    linarith
  have ratio : ((∏ p ∈ S,(1+p^n.factorization p) : ℕ):ℚ)/((∏ p ∈ S,p^n.factorization p : ℕ):ℚ) ≤ 
      coreFactor u * coreFactor v * (128/127) := by
    push_cast
    rw [←Finset.prod_div_distrib]
    calc _ ≤ ∏ p ∈ S,coreFactor p := prod_le_prod (fun p _ => by positivity) power
         _ = _ := decomposition coreFactor
         _ ≤ _ := mul_le_mul_of_nonneg_left coreTail (by first | positivity | dsimp only [coreFactor]; positivity)
  have b2 : 1+1/(2:ℚ)^a ≤ 1025/1024 := by
    have e : (2:ℚ)^10 ≤ (2:ℚ)^a := pow_le_pow_right₀ (by norm_num) (by omega)
    have h := one_div_le_one_div_of_le (by norm_num : (0:ℚ) < 2^10) e
    norm_num at h ⊢
    linarith
  have nonneg : 0 ≤ L.prod beta := prod_nonneg fun p hp => by
    have lo : (2:ℚ) ≤ p := by exact_mod_cast (pp p (sub hp)).1.two_le
    exact div_nonneg (by linarith) (by linarith)
  have bd := mul_le_mul_of_nonneg_right (mul_le_mul b2 ratio (by positivity) (by norm_num)) nonneg
  try dsimp only [coeff] at num
  have scaled : (1025/1024 : ℚ) * (coreFactor u * coreFactor v * (128/127)) =
      1025/1024 * coreFactor u * coreFactor v * (128/127) := by ring
  rw [scaled] at bd
  linarith [bound,bd]

end RepeatedPrimeMass

open Finset

/-- Removing any pair of repeated odd primes leaves a uniform positive reciprocal sum. -/
theorem mass_after_two {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : ¬3∣n) (large : 10 ≤ padicValNat 2 n)
    (hS : ∀ z, z∈S ↔ z.Prime ∧ z≠2 ∧ z^2∣n)
    (U : Finset ℕ) (sub : U ⊆ S) (card : U.card = 2) :
    (1/128 : ℚ) < ∑ z ∈ S \ U, 1/(z:ℚ) := by
  obtain ⟨u,v,ne,rfl⟩ := card_eq_two.mp card
  have um := sub (mem_insert_self u {v})
  have vm : v ∈ S := sub (by simp)
  rcases lt_or_gt_of_ne ne with h | h
  · exact RepeatedPrimeMass.pair_pressure hn h3 h hS um vm large
  · simpa only [Finset.pair_comm v u] using
      RepeatedPrimeMass.pair_pressure hn h3 h hS vm um large

/-- A repeated Fermat prime of this size leaves three further repeated primes.
If there are exactly three others, each is less than 128. -/
theorem small_support {S : Finset ℕ} (two : 2 ≤ S.card) (fermat : 65537 ∈ S)
    (pr : ∀ z ∈ S, z.Prime)
    (mass : ∀ U ⊆ S, U.card = 2 → (1/128:ℚ) < ∑ z ∈ S \ U, 1/(z:ℚ)) :
    4 ≤ S.card ∧ (S.card ≤ 4 → ∀ p ∈ S, p ≠ 65537 → p ≤ 127) := by
  classical
  have extend {D : Finset ℕ} (ds : D ⊆ S) (dc : D.card ≤ 2) :
      (1/128:ℚ) < ∑ z ∈ S \ D, 1/(z:ℚ) := by
    obtain ⟨U,du,us,uc⟩ := exists_subsuperset_card_eq ds dc two
    exact (mass U us uc).trans_le (sum_le_sum_of_subset_of_nonneg (sdiff_subset_sdiff_right S du)
      (fun _ _ _ => by positivity))
  have cardErase : (S.erase 65537).card = S.card - 1 := card_erase_of_mem fermat
  have four : 4 ≤ S.card := by
    by_contra! few
    have h := extend (erase_subset 65537 S) (by omega)
    have eqn : S \ S.erase 65537 = {65537} := by
      ext z
      simp only [mem_sdiff,mem_erase,mem_singleton]
      by_cases e : z=65537
      · subst z; simp [fermat]
      · simp [e]
    rw [eqn, sum_singleton] at h
    norm_num at h
  refine ⟨four,?_⟩
  intro hc p pp nonF
  have pm : p ∈ S.erase 65537 := mem_erase.mpr ⟨nonF,pp⟩
  let D := (S.erase 65537).erase p
  have cd : D.card ≤ 2 := by
    rw [show D.card = (S.erase 65537).card - 1 from card_erase_of_mem pm]
    omega
  have ds : D ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
  have lower := extend ds cd
  have eqn : S \ D = {p,65537} := by
    ext z
    simp only [D,mem_sdiff,mem_erase,mem_insert,mem_singleton]
    by_cases e : z = p
    · subst z; simp [pp]
    · by_cases h : z = 65537
      · subst z; simp [fermat]
      · simp [e,h]
  rw [eqn, sum_pair nonF] at lower
  by_contra! big
  have p129 : 129 ≤ p := by
    have ne : p ≠ 128 := fun e => (by decide : ¬ Nat.Prime 128) (e ▸ pr _ pp)
    omega
  have upper := one_div_le_one_div_of_le (by norm_num : (0:ℚ) < 129)
    (by exact_mod_cast p129 : (129:ℚ) ≤ p)
  linarith

/-- The finite-support case with exactly three primes besides 65537, all at most 127. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → 144 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 32 = 16 → 65537 ∈ S →
    (65537 ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      (∃ q ∈ n.primeFactors, q ∉ S ∧ n.factorization q = 1 ∧ q % 393222 = 262147 ∧ 262147 ≤ q ∧ 65537 ∣ 1 + q) ∨
      (∃ q ∈ S, q ≠ 65537 ∧ 65537 ∣ 1 + q ^ n.factorization q)) →
    S.card = 4 → (∀ p ∈ S, p ≠ 65537 → p ≤ 127) → padicValNat 2 n ≤ A

/-- Larger supports retain positive reciprocal mass after every deletion of two primes. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → 144 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 32 = 16 → 65537 ∈ S →
    (65537 ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      (∃ q ∈ n.primeFactors, q ∉ S ∧ n.factorization q = 1 ∧ q % 393222 = 262147 ∧ 262147 ≤ q ∧ 65537 ∣ 1 + q) ∨
      (∃ q ∈ S, q ≠ 65537 ∧ 65537 ∣ 1 + q ^ n.factorization q)) →
    5 ≤ S.card →
    (∀ U ⊆ S, U.card = 2 → (1/128:ℚ) < ∑ z ∈ S \ U, 1/(z:ℚ)) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.H2 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B,?_⟩
  intro n hn S hS hc bad h3 large simple even z parity src residue fermat supply
  have mass := mass_after_two hn h3 (by omega) hS
  obtain ⟨four,finite⟩ := small_support hc fermat (fun p hp => ((hS p).mp hp).1) mass
  by_cases size : S.card = 4
  · exact (hA n hn S hS hc bad h3 large simple even z parity src residue fermat supply size
      (finite size.le)).trans (le_max_left _ _)
  · exact (hB n hn S hS hc bad h3 large simple even z parity src residue fermat supply
      (by omega) mass).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2
