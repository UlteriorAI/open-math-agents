import OMAStatements.S_mo_132653

-- Problem: The balls and bins model: bounding the marginal contributions in the m>>n regime
-- Upstream: formal-conjectures statements/mo-132653.lean:0 (declaration OMA.S_mo_132653.main)
-- Credit: @UlteriorAI (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
The pivotal interval is the fixed-subset event in Lemma 3.1 of Oren, Filmus,
Zick and Bachrach (https://arxiv.org/abs/1408.0442). For the occupancy product
bound, see Dubhashi and Ranjan, *Balls and Bins: A Study in Negative Dependence*
(https://doi.org/10.7146/brics.v3i25.20006). The proof below uses induction
over the number of balls for the specific product inequality needed here.
-/

namespace OMA.Mo132653Proof

open OMA.S_mo_132653
open Finset PivotalSets PivotalResult Filter
open scoped Topology
noncomputable section

private def remaining {n : ℕ} (a b : Fin n) : Finset (Fin n) :=
  (univ.erase a).erase b

private theorem total_card {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    (remaining a b).card = n - 2 := by
  unfold remaining
  rw [card_erase_of_mem (by simp [hab.symm]), card_erase_of_mem (mem_univ _)]
  simp
  omega

private theorem mem_eligible' {n k : ℕ} {a b : Fin n} {s : Finset (Fin n)} :
    s ∈ eligible a b k ↔ s ⊆ remaining a b ∧ s.card = k :=
  mem_powersetCard

private theorem quota_iff {n k t : ℕ} {a b : Fin n} {s : Finset (Fin n)}
    (w : Fin n → ℕ) (hs : s ∈ eligible a b k) :
    pivotal w s b t ∧ ¬pivotal w s a t ↔ load w s + w a < t ∧ t ≤ load w s + w b := by
  have ha : a ∉ s := fun h => by simpa [remaining] using (mem_eligible'.mp hs).1 h
  have hb : b ∉ s := fun h => by simpa [remaining] using (mem_eligible'.mp hs).1 h
  unfold pivotal
  have ha' : load w (insert a s) = w a + load w s := sum_insert ha
  have hb' : load w (insert b s) = w b + load w s := sum_insert hb
  rw [ha', hb']
  omega

private theorem quota_filter {n : ℕ} (w : Fin n → ℕ) (a b : Fin n) (k t : ℕ) :
    count w a b k t =
      ((eligible a b k).filter (fun s => load w s + w a < t ∧ t ≤ load w s + w b)).card := by
  unfold count
  congr 1
  ext s
  simp only [mem_filter]
  exact and_congr_right (quota_iff w)

private theorem sum_count {n : ℕ} (w : Fin n → ℕ) {a b : Fin n} (hab : a ≠ b) (k : ℕ) :
    ∑ t ∈ Ioc 0 (load w univ), count w a b k t = (n-2).choose k * (w b - w a) := by
  simp only [quota_filter, card_filter]
  rw [sum_comm]
  have term (s : Finset (Fin n)) (hs : s ∈ eligible a b k) :
      ∑ t ∈ Ioc 0 (load w univ), (if load w s + w a < t ∧ t ≤ load w s + w b then 1 else 0)
        = w b - w a := by
    have hb : b ∉ s := fun h => by simpa [remaining] using (mem_eligible'.mp hs).1 h
    have hub := sum_le_sum_of_subset (f := w) (subset_univ (insert b s))
    change load w (insert b s) ≤ load w univ at hub
    rw [show load w (insert b s) = w b + load w s from sum_insert hb] at hub
    rw [← card_filter]
    have ident : (Ioc 0 (load w univ)).filter
        (fun t => load w s + w a < t ∧ t ≤ load w s + w b) =
        Ioc (load w s + w a) (load w s + w b) := by
      ext t
      simp only [mem_filter, mem_Ioc]
      omega
    rw [ident, Nat.card_Ioc]
    omega
  rw [sum_congr rfl term, sum_const, nsmul_eq_mul]
  change ((remaining a b).powersetCard k).card * _ = _
  rw [card_powersetCard, total_card hab]

private theorem count_outside {n : ℕ} (w : Fin n → ℕ) (a b : Fin n) (k t : ℕ)
    (ha : ∀ i, w a ≤ w i) (hb : ∀ i, w i ≤ w b)
    (ht : t ≤ (k+1)*w a ∨ (k+1)*w b < t) : count w a b k t = 0 := by
  rw [quota_filter, card_eq_zero]
  apply filter_eq_empty_iff.mpr
  intro s hs h
  have card := (mem_eligible'.mp hs).2
  have lo : k * w a ≤ load w s := by
    simpa [card, nsmul_eq_mul, load] using
      (sum_le_sum (s := s) fun i _ => ha i)
  have hi : load w s ≤ k * w b := by
    simpa [card, nsmul_eq_mul, load] using
      (sum_le_sum (s := s) fun i _ => hb i)
  rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.one_mul] at ht
  omega

private theorem count_complement {n : ℕ} (w : Fin n → ℕ) {a b : Fin n}
    (hab : a ≠ b) {k t : ℕ} (hk : k ≤ n-2) (ht : t ≤ load w univ+1) :
    count w a b k t = count w a b (n-2-k) (load w univ+1-t) := by
  let A := remaining a b
  have hA : A.card = n - 2 := total_card hab
  have total : load w A + w a + w b = load w univ := by
    have split (s : Finset (Fin n)) (i : Fin n) (hi : i ∈ s) :
        load w (s.erase i) + w i = load w s := sum_erase_add _ _ hi
    dsimp [A, remaining]
    have h₁ := split (univ.erase a) b (by simp [hab.symm])
    have h₂ := split univ a (mem_univ a)
    omega
  have mem_flip (s : Finset (Fin n)) (hs : s ⊆ A) (j u : ℕ)
      (hj : j ≤ n - 2) (hu : u ≤ load w univ + 1) :
      (s.card = j ∧ (load w s + w a < u ∧ u ≤ load w s + w b)) →
      A \ s ∈ (eligible a b (n-2-j)).filter
        (fun s => load w s + w a < load w univ+1-u ∧ load w univ+1-u ≤ load w s + w b) := by
    rintro ⟨hc, hl, hh⟩
    have split : load w (A \ s) + load w s = load w A := sum_sdiff hs
    refine mem_filter.mpr ⟨mem_eligible'.mpr ⟨sdiff_subset, ?_⟩, ?_⟩
    · rw [card_sdiff_of_subset hs, hA, hc]
    · omega
  have flip_flip (s : Finset (Fin n)) (hs : s ⊆ A) : A \ (A \ s) = s := by
    exact Finset.sdiff_sdiff_eq_self hs
  rw [quota_filter, quota_filter]
  refine card_bij' (fun s _ => A \ s) (fun s _ => A \ s) ?_ ?_ ?_ ?_
  · intro s hs
    obtain ⟨hm, hq⟩ := mem_filter.mp hs
    exact mem_flip s (mem_eligible'.mp hm).1 k t hk ht ⟨(mem_eligible'.mp hm).2, hq⟩
  · intro s hs
    obtain ⟨hm, hq⟩ := mem_filter.mp hs
    have h := mem_flip s (mem_eligible'.mp hm).1 (n-2-k) (load w univ+1-t)
      (by omega) (by omega) ⟨(mem_eligible'.mp hm).2, hq⟩
    rwa [show n-2-(n-2-k) = k by omega, show load w univ+1-(load w univ+1-t) = t by omega] at h
  · exact fun s hs => flip_flip s (mem_eligible'.mp (mem_filter.mp hs).1).1
  · exact fun s hs => flip_flip s (mem_eligible'.mp (mem_filter.mp hs).1).1

open BinLoadMoments (Alloc mean)

private def center (m n k : ℕ) : ℝ := (k : ℝ) * ((m : ℝ) / n)

private def avg {m n : ℕ} (P : Alloc m n → Prop) : ℝ :=
  open Classical in mean (fun ω => if P ω then 1 else 0)

/-- Uniform allocation has the usual binomial variance bound for the load of
each fixed collection of bins. -/
private def SubsetVariance : Prop :=
  ∀ {m n : ℕ}, 0 < n → ∀ s : Finset (Fin n),
    mean (fun ω : Alloc m n =>
      ((load (weights ω) s : ℝ) - center m n s.card)^2) ≤ center m n s.card

/-- Same-direction product bounds for the two extrema events. -/
private def ExtremaProductBound : Prop :=
  ∀ {m n : ℕ}, 0 < n → ∀ low high : ℕ,
    avg (fun ω : Alloc m n => ∀ i, weights ω i < high) ≤
      (BinExtremes.one n (BinExtremes.below high) m 0)^n ∧
    avg (fun ω : Alloc m n => ∀ i, low < weights ω i) ≤
      (BinExtremes.one n (BinExtremes.above low) m 0)^n

private def lowCut (m n : ℕ) : ℕ :=
  ⌊(m : ℝ) / n - 2 * PivotalLimits.radius ((m : ℝ) / n) n⌋₊

private def highCut (m n : ℕ) : ℕ :=
  ⌈(m : ℝ) / n + 2 * PivotalLimits.radius ((m : ℝ) / n) n⌉₊

/-- A uniform lower bound on each of the two single-bin tail probabilities
at distance twice the central quota radius. -/
private def SingleBinTails : Prop :=
  ∀ {m n : ℕ}, 2 ≤ n → 256 ≤ Real.log (n : ℝ) → Real.log (n : ℝ) ≤ (m : ℝ) / n →
    let δ := (n : ℝ)^(-(1/8 : ℝ)) / 4
    δ ≤ 1 - BinExtremes.one n (BinExtremes.below (highCut m n)) m 0 ∧
    δ ≤ 1 - BinExtremes.one n (BinExtremes.above (lowCut m n)) m 0

private theorem mean_mono {m n : ℕ} {f g : Alloc m n → ℝ} (h : ∀ ω, f ω ≤ g ω) :
    mean f ≤ mean g :=
  div_le_div_of_nonneg_right (sum_le_sum fun ω _ => h ω) (by positivity)

private theorem mean_add' {m n : ℕ} (f g : Alloc m n → ℝ) :
    mean (fun ω => f ω + g ω) = mean f + mean g := by
  simp [mean, sum_add_distrib, add_div]

private theorem mean_sum' {m n : ℕ} {α : Type*} (s : Finset α) (f : α → Alloc m n → ℝ) :
    mean (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, mean (f i) := by
  unfold mean
  rw [sum_comm, sum_div]

private theorem mean_div' {m n : ℕ} (f : Alloc m n → ℝ) (c : ℝ) :
    mean (fun ω => f ω / c) = mean f / c := by
  unfold mean
  rw [← Finset.sum_div, div_right_comm]

private def hits {m : ℕ} (ω : Fin m → Bool) : ℕ :=
  (univ.filter fun i => ω i = true).card

private theorem hits_le {m : ℕ} (ω : Fin m → Bool) : hits ω ≤ m := by
  exact (card_filter_le _ _).trans_eq (by simp)

private theorem hits_cons {m : ℕ} (b : Bool) (ω : Fin m → Bool) :
    hits (Fin.cons b ω) = (if b then 1 else 0) + hits ω := by
  simp only [hits, card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

private def mass (p : ℝ) (m x : ℕ) : ℝ := p^x * (1-p)^(m-x)

private def trial (p : ℝ) (m : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ ω : Fin m → Bool, mass p m (hits ω) * f (hits ω)

private theorem trial_zero (p : ℝ) (f : ℕ → ℝ) : trial p 0 f = f 0 := by
  simp [trial, mass, hits]

private theorem trial_succ (p : ℝ) (m : ℕ) (f : ℕ → ℝ) :
    trial p (m+1) f = p * trial p m (fun x => f (1+x)) + (1-p) * trial p m f := by
  classical
  unfold trial
  rw [← (Fin.consEquiv (fun _ : Fin (m+1) => Bool)).sum_comp
    (fun ω => mass p (m+1) (hits ω) * f (hits ω)), Fintype.sum_prod_type]
  change (∑ b : Bool, ∑ ω : Fin m → Bool,
      mass p (m+1) (hits (Fin.cons b ω)) * f (hits (Fin.cons b ω))) = _
  rw [Fintype.sum_bool, mul_sum, mul_sum]
  simp only [hits_cons, Bool.false_eq_true, if_false, if_true, zero_add]
  congr 1 <;> apply sum_congr rfl <;> intro ω _
  · unfold mass
    rw [show m+1-(1+hits ω) = m-hits ω by omega, pow_add, pow_one]
    ring
  · unfold mass
    rw [show m+1-hits ω = m-hits ω+1 by have := hits_le ω; omega, pow_succ]
    ring

private theorem trial_const (p : ℝ) (m : ℕ) (c : ℝ) : trial p m (fun _ => c) = c := by
  induction m with
  | zero => exact trial_zero _ _
  | succ m ih =>
    rw [trial_succ, ih]
    ring

private theorem trial_add (p : ℝ) (m : ℕ) (f g : ℕ → ℝ) :
    trial p m (fun x => f x + g x) = trial p m f + trial p m g := by
  simp [trial, mul_add, sum_add_distrib]

private theorem trial_mul (p : ℝ) (m : ℕ) (f : ℕ → ℝ) (c : ℝ) :
    trial p m (fun x => f x * c) = trial p m f * c := by
  simp only [trial, sum_mul, mul_assoc]

private theorem trial_variance (p : ℝ) (m : ℕ) :
    trial p m (fun x => (x : ℝ)-m*p) = 0 ∧
    trial p m (fun x => ((x : ℝ)-m*p)^2) = m*p*(1-p) := by
  induction m with
  | zero => simp [trial_zero]
  | succ m ih =>
    let X : ℕ → ℝ := fun x => (x : ℝ) - m*p
    have shift (c : ℝ) : trial p m (fun x => X x + c) = c := by
      rw [trial_add, trial_const, ih.1, zero_add]
    have sqshift (c : ℝ) : trial p m (fun x => (X x + c)^2) = m*p*(1-p) + c^2 := by
      rw [show (fun x => (X x + c)^2) = (fun x => (X x)^2 + X x*(2*c) + c^2) by
        funext x; ring]
      rw [trial_add, trial_add, trial_const, trial_mul, ih.1, ih.2]
      ring
    have e1 : (fun x : ℕ => ((1+x : ℕ) : ℝ) - (m+1 : ℕ)*p) = fun x => X x + (1-p) := by
      funext x
      push_cast
      dsimp [X]
      ring
    have e0 : (fun x : ℕ => (x : ℝ) - (m+1 : ℕ)*p) = fun x => X x + (-p) := by
      funext x
      push_cast
      dsimp [X]
      ring
    constructor
    · rw [trial_succ, e1, e0, shift, shift]
      ring
    · rw [trial_succ, show (fun x : ℕ => (((1+x : ℕ) : ℝ) - (m+1 : ℕ)*p)^2) =
          (fun x => (X x + (1-p))^2) from congrArg (fun g : ℕ → ℝ => fun x => (g x)^2) e1,
        show (fun x : ℕ => ((x : ℝ) - (m+1 : ℕ)*p)^2) =
          (fun x => (X x + (-p))^2) from congrArg (fun g : ℕ → ℝ => fun x => (g x)^2) e0,
        sqshift, sqshift]
      push_cast
      ring

private theorem one_eq_trial {n : ℕ} (hn : 0 < n) (f : ℕ → ℝ) (m s : ℕ) :
    BinExtremes.one n f m s = trial (1/(n : ℝ)) m (fun x => f (s+x)) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  induction m generalizing s with
  | zero => simp [BinExtremes.one, trial_zero]
  | succ m ih =>
    rw [BinExtremes.one, trial_succ, ih, ih]
    simp_rw [Nat.add_assoc]
    field_simp

private theorem mass_nonneg {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (m x : ℕ) :
    0 ≤ mass p m x := by unfold mass; positivity

private theorem trial_mono {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (m : ℕ)
    {f g : ℕ → ℝ} (h : ∀ x, x ≤ m → f x ≤ g x) :
    trial p m f ≤ trial p m g :=
  sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h (hits ω) (hits_le ω)) (mass_nonneg hp hp' _ _)

private theorem trial_sub (p : ℝ) (m : ℕ) (f g : ℕ → ℝ) :
    trial p m (fun x => f x - g x) = trial p m f - trial p m g := by
  simp [trial, mul_sub, sum_sub_distrib]

private theorem likelihood {p q : ℝ} (hp : 0 < p) (hp' : p < 1) (hq : 0 < q) (hq' : q < 1)
    {m x : ℕ} (hx : x ≤ m) {L : ℝ}
    (h : (q-p)*((x : ℝ)-m*p) ≤ L * (p*(1-p))) :
    Real.exp (-L) * mass q m x ≤ mass p m x := by
  have P : 0 < mass p m x := by unfold mass; positivity
  have Q : 0 < mass q m x := by unfold mass; positivity
  have l₁ := Real.log_le_sub_one_of_pos (div_pos hq hp)
  have l₂ := Real.log_le_sub_one_of_pos (div_pos (sub_pos.mpr hq') (sub_pos.mpr hp'))
  have dp : 0 < p*(1-p) := by positivity
  have bound : Real.log (mass q m x / mass p m x) ≤ L := by
    rw [Real.log_div Q.ne' P.ne']
    unfold mass
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    simp only [Real.log_pow, Nat.cast_sub hx]
    rw [← (div_le_iff₀ dp)] at h
    calc
      _ = (x : ℝ)*Real.log (q/p) + ((m : ℝ)-x)*Real.log ((1-q)/(1-p)) := by
        rw [Real.log_div hq.ne' hp.ne',
          Real.log_div (sub_pos.mpr hq').ne' (sub_pos.mpr hp').ne']
        ring
      _ ≤ (x : ℝ)*(q/p-1) + ((m : ℝ)-x)*((1-q)/(1-p)-1) := by
        apply add_le_add (mul_le_mul_of_nonneg_left l₁ (by positivity))
        exact mul_le_mul_of_nonneg_left l₂ (sub_nonneg.mpr (by exact_mod_cast hx))
      _ = (q-p)*((x : ℝ)-m*p)/(p*(1-p)) := by
        field_simp [hp.ne', (sub_pos.mpr hp').ne']
        ring
      _ ≤ _ := h
  have ex := Real.exp_le_exp.mpr bound
  rw [Real.exp_log (div_pos Q P)] at ex
  rw [Real.exp_neg]
  have h' := (div_le_iff₀ P).mp ex
  rwa [inv_mul_eq_div, div_le_iff₀ (Real.exp_pos L), mul_comm] 

/-- Tilt the mean by d. A window of radius 2r about the tilted mean retains
at least half the tilted mass and loses at most the factor exp(-L/8). -/
private theorem tilted_window {m : ℕ} {p L r d : ℝ}
    (hp : 0 < p) (hp' : p ≤ 1/4) (hL : 256 ≤ L) (hμ : L ≤ m*p)
    (hr : 0 < r) (hrs : r^2 = m*p*L/256) (hd : |d| = 4*r) :
    Real.exp (-L/8) / 2 ≤
      trial p m (fun x => if |(x : ℝ)-(m*p+d)| ≤ 2*r then 1 else 0) := by
  let μ := (m : ℝ)*p
  let q := (μ+d)/m
  have hμ₀ : 0 < μ := by dsimp [μ]; linarith
  have hm : 0 < (m : ℝ) := by
    by_contra! hn
    have hm0 : (m : ℝ) = 0 := le_antisymm hn (by positivity)
    simp [μ, hm0] at hμ₀
  have hqμ : (m : ℝ)*q = μ+d := by dsimp [q]; field_simp
  change r^2 = μ*L/256 at hrs
  have hsmall : r ≤ μ/16 := by
    apply (sq_le_sq₀ hr.le (by positivity)).mp
    rw [hrs]
    have H := mul_le_mul_of_nonneg_left (show L ≤ μ from hμ) hμ₀.le
    nlinarith
  have hD : -(4*r) ≤ d ∧ d ≤ 4*r := abs_le.mp hd.le
  have hshift : 3/4*μ ≤ μ+d ∧ μ+d ≤ 5/4*μ := by
    constructor <;> linarith [hD.1, hD.2]
  have hq : 0 < q := by
    have h : 0 < μ+d := by linarith [hshift.1]
    exact div_pos h hm
  have hq' : q < 1 := by
    have h : μ ≤ (m : ℝ)/4 := by dsimp [μ]; nlinarith [mul_le_mul_of_nonneg_left hp' hm.le]
    apply (div_lt_iff₀ hm).mpr
    linarith [hshift.2]
  let good (x : ℕ) : Prop := |(x : ℝ)-(μ+d)| ≤ 2*r
  let I (x : ℕ) : ℝ := if good x then 1 else 0
  have markov : trial q m (fun x => 1-I x) ≤ (m*q*(1-q))/(2*r)^2 := by
    have step : trial q m (fun x => 1-I x) ≤
        trial q m (fun x => ((x : ℝ)-m*q)^2 / (2*r)^2) := by
      apply trial_mono hq.le hq'.le
      intro x _
      by_cases hx : good x
      · simpa [I, hx] using div_nonneg (sq_nonneg ((x : ℝ)-m*q)) (sq_nonneg (2*r))
      · simp only [I, if_neg hx, sub_zero]
        have hx' : 2*r ≤ |(x : ℝ)-m*q| := by
          rw [hqμ]
          exact (lt_of_not_ge hx).le
        apply (one_le_div (by positivity)).mpr
        simpa only [sq_abs] using (sq_le_sq₀ (by positivity) (abs_nonneg _)).mpr hx'
    simpa only [trial_mul, div_eq_mul_inv, (trial_variance q m).2] using step
  have near : 1/2 ≤ trial q m I := by
    rw [trial_sub, trial_const] at markov
    have var : (m : ℝ)*q*(1-q) ≤ 5/4*μ := by
      rw [hqμ]
      exact (mul_le_of_le_one_right (by linarith [hshift.1]) (by linarith)).trans hshift.2
    have hrs' : μ ≤ r^2 := by
      rw [hrs]
      nlinarith [mul_le_mul_of_nonneg_left hL hμ₀.le]
    have hratio : (m : ℝ)*q*(1-q)/(2*r)^2 ≤ 1/2 := by
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith
    linarith
  have changeMeasure : Real.exp (-L/8) * trial q m I ≤ trial p m I := by
    unfold trial
    rw [mul_sum]
    apply sum_le_sum
    intro ω _
    let x := hits ω
    change Real.exp (-L/8) * (mass q m x * I x) ≤ mass p m x * I x
    by_cases hx : good x
    · simp only [I, if_pos hx, mul_one]
      have hdev : |(x : ℝ)-μ| ≤ 6*r := calc
        _ = |((x : ℝ)-(μ+d))+d| := by congr 1; ring
        _ ≤ |(x : ℝ)-(μ+d)| + |d| := abs_add_le _ _
        _ ≤ _ := by linarith [show |(x : ℝ)-(μ+d)| ≤ 2*r from hx]
      rw [neg_div]
      apply likelihood hp (by linarith) hq hq' (hits_le ω)
      apply (mul_le_mul_iff_of_pos_right hm).mp
      calc
        _ = d*((x : ℝ)-μ) := by
          rw [show (q-p)*(x-(m : ℝ)*p)*m = ((m : ℝ)*q - μ)*(x-μ) by dsimp [μ]; ring, hqμ]
          ring
        _ ≤ |d*((x : ℝ)-μ)| := le_abs_self _
        _ ≤ 24*r^2 := by
          rw [abs_mul, hd]
          nlinarith [mul_le_mul_of_nonneg_left hdev (show 0 ≤ 4*r by positivity)]
        _ ≤ (L/8)*(p*(1-p))*m := by
          rw [show (L/8)*(p*(1-p))*m = (L/8*μ)*(1-p) by dsimp [μ]; ring]
          have H := mul_le_mul_of_nonneg_left (show 3/4 ≤ 1-p by linarith)
            (show 0 ≤ L/8*μ by positivity)
          nlinarith
    · simp [I, hx]
  exact (by simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left near (Real.exp_pos _).le
      : Real.exp (-L/8) / 2 ≤ Real.exp (-L/8) * trial q m I).trans changeMeasure

private theorem tails_bound : SingleBinTails := by
  classical
  intro m n hn hl hm
  let p : ℝ := 1/(n : ℝ)
  let μ := (m : ℝ)/n
  let L := Real.log (n : ℝ)
  let r := PivotalLimits.radius μ n
  have nm : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hp : 0 < p := by dsimp [p]; positivity
  have hp' : p ≤ 1/4 := by
    have nlarge : (4 : ℝ) ≤ n := by
      have bound := Real.log_le_sub_one_of_pos nm
      linarith
    exact one_div_le_one_div_of_le (by norm_num) nlarge
  have hlog : 0 < L := by dsimp [L]; linarith
  have hμ : 0 < μ := by dsimp [μ]; linarith
  have hr : 0 < r := div_pos (Real.sqrt_pos.mpr (mul_pos hμ hlog)) (by norm_num)
  have hmp : (m : ℝ)*p = μ := by dsimp [p, μ]; ring
  have hrs : r^2 = m*p*L/256 := by
    rw [hmp]
    dsimp [r, PivotalLimits.radius]
    rw [div_pow, Real.sq_sqrt (mul_nonneg hμ.le hlog.le)]
    norm_num
  have hup := tilted_window hp hp' hl (show L ≤ m*p by rw [hmp]; exact hm) hr hrs
      (abs_of_nonneg (show 0 ≤ 4*r by positivity))
  have hdown := tilted_window hp hp' hl (show L ≤ m*p by rw [hmp]; exact hm) hr hrs
      (show |-(4*r)| = 4*r by rw [abs_neg, abs_of_nonneg (by positivity)])
  rw [hmp] at hup hdown
  have expo : Real.exp (-L/8) = (n : ℝ)^(-(1/8 : ℝ)) := by
    rw [Real.rpow_def_of_pos nm]
    dsimp [L]
    congr 1
    ring
  have hstart : (n : ℝ)^(-(1/8 : ℝ))/4 ≤ Real.exp (-L/8)/2 := by
    rw [expo]
    have h := Real.rpow_nonneg (show 0 ≤ (n : ℝ) by positivity) (-(1/8 : ℝ))
    linarith
  refine ⟨hstart.trans (hup.trans ?_), hstart.trans (hdown.trans ?_)⟩
  · rw [one_eq_trial (show 0 < n by omega)]
    simp only [zero_add]
    conv_rhs => lhs; rw [← trial_const p m 1]
    rw [← trial_sub]
    apply trial_mono hp.le (by linarith)
    intro x _
    split
    · rename_i hx
      have hceil : highCut m n ≤ x := Nat.ceil_le.mpr (by linarith [(abs_le.mp hx).1])
      simp [BinExtremes.below, not_lt.mpr hceil]
    · have : BinExtremes.below (highCut m n) x ≤ 1 := by
        unfold BinExtremes.below; split <;> norm_num
      linarith
  · rw [one_eq_trial (show 0 < n by omega)]
    simp only [zero_add]
    conv_rhs => lhs; rw [← trial_const p m 1]
    rw [← trial_sub]
    apply trial_mono hp.le (by linarith)
    intro x _
    split
    · rename_i hx
      have hfloor : x ≤ lowCut m n := Nat.le_floor (by linarith [(abs_le.mp hx).2])
      simp [BinExtremes.above, not_lt.mpr hfloor]
    · have : BinExtremes.above (lowCut m n) x ≤ 1 := by
        unfold BinExtremes.above; split <;> norm_num
      linarith

private theorem mean_cons {m n : ℕ} (f : Alloc (m+1) n → ℝ) :
    mean f = (∑ i : Fin n, mean (fun ω : Alloc m n => f (Fin.cons i ω))) / n := by
  classical
  unfold mean
  rw [← (Fin.consEquiv (fun _ : Fin (m+1) => Fin n)).sum_comp f, Fintype.sum_prod_type]
  simp only [pow_succ, ← Finset.sum_div, div_div]
  rfl

private theorem mean_const {m n : ℕ} (hn : 0 < n) (c : ℝ) :
    mean (fun _ : Alloc m n => c) = c := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [mean, nsmul_eq_mul, hn']

private theorem load_cons {m n : ℕ} (i : Fin n) (ω : Alloc m n) (s : Finset (Fin n)) :
    BinLoadMoments.load (Fin.cons i ω) s =
      (if i ∈ s then 1 else 0) + BinLoadMoments.load ω s := by
  simp only [BinLoadMoments.load, card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

private theorem load_weights {m n : ℕ} (ω : Alloc m n) (s : Finset (Fin n)) :
    load (weights ω) s = BinLoadMoments.load ω s := by
  simp only [load, weights, BinLoadMoments.load, card_filter, mem_singleton]
  rw [sum_comm]
  simp [eq_comm]

private theorem mean_load_succ {m n : ℕ} (hn : 0 < n) (s : Finset (Fin n)) (f : ℕ → ℝ) :
    mean (fun ω : Alloc (m+1) n => f (BinLoadMoments.load ω s)) =
      ((s.card : ℝ)/n) * mean (fun ω : Alloc m n => f (1 + BinLoadMoments.load ω s)) +
      (1 - (s.card : ℝ)/n) * mean (fun ω : Alloc m n => f (BinLoadMoments.load ω s)) := by
  classical
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  let A := mean (fun ω : Alloc m n => f (1 + BinLoadMoments.load ω s))
  let B := mean (fun ω : Alloc m n => f (BinLoadMoments.load ω s))
  rw [mean_cons]
  simp only [load_cons]
  have eqn (i : Fin n) : mean (fun ω : Alloc m n =>
      f ((if i ∈ s then 1 else 0) + BinLoadMoments.load ω s)) = if i ∈ s then A else B := by
    by_cases hi : i ∈ s <;> simp [hi, A, B]
  simp only [eqn]
  change (∑ i : Fin n, if i ∈ s then A else B) / n =
    (s.card : ℝ)/n * A + (1 - (s.card : ℝ)/n) * B
  have hc : s.card ≤ n := by simpa using card_le_card (subset_univ s)
  rw [sum_ite]
  simp only [filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul,
    ← sdiff_eq_filter, card_sdiff_of_subset (subset_univ s), card_univ, Fintype.card_fin,
    Nat.cast_sub hc]
  field_simp

private theorem mean_congr {m n : ℕ} {f g : Alloc m n → ℝ} (h : ∀ ω, f ω = g ω) :
    mean f = mean g := congrArg mean (funext h)

private theorem mean_load_trial {n : ℕ} (hn : 0 < n) (s : Finset (Fin n)) (m : ℕ)
    (f : ℕ → ℝ) :
    mean (fun ω : Alloc m n => f (BinLoadMoments.load ω s)) =
      trial ((s.card : ℝ)/n) m f := by
  induction m generalizing f with
  | zero =>
    have empty (ω : Alloc 0 n) : BinLoadMoments.load ω s = 0 := by simp [BinLoadMoments.load]
    simp [empty, mean_const hn, trial_zero]
  | succ m ih => rw [mean_load_succ hn s f, trial_succ, ih (fun x => f (1+x)), ih f]

private theorem moment_bound : SubsetVariance := by
  intro m n hn s
  have eqn : (m : ℝ) * ((s.card : ℝ)/n) = center m n s.card := by unfold center; ring
  simp only [load_weights, ← eqn]
  rw [mean_load_trial hn s m (fun x => ((x : ℝ) - (m : ℝ)*((s.card : ℝ)/n))^2),
    (trial_variance ((s.card : ℝ)/n) m).2, eqn]
  have hp : 0 ≤ (s.card : ℝ)/n := by positivity
  have hc : 0 ≤ center m n s.card := by unfold center; positivity
  exact mul_le_of_le_one_right hc (by linarith)

private theorem one_nonneg {n : ℕ} (hn : 0 < n) (f : ℕ → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∀ m s, 0 ≤ BinExtremes.one n f m s := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  intro m
  induction m with
  | zero => exact hf
  | succ m ih =>
    intro s
    rw [BinExtremes.one]
    exact div_nonneg (add_nonneg (ih _) (mul_nonneg (sub_nonneg.mpr hn') (ih _))) (by positivity)

private theorem one_monotone {n : ℕ} (hn : 0 < n) (f : ℕ → ℝ) {m : ℕ} {s t : ℕ}
    (h : ∀ z, f (s + z) ≤ f (t + z)) : BinExtremes.one n f m s ≤ BinExtremes.one n f m t := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  induction m generalizing s t with
  | zero => simpa [BinExtremes.one] using h 0
  | succ m ih =>
    rw [BinExtremes.one, BinExtremes.one]
    apply div_le_div_of_nonneg_right _ (by positivity)
    refine add_le_add (ih (fun z => ?_)) (mul_le_mul_of_nonneg_left (ih h) (sub_nonneg.mpr hn'))
    simpa only [Nat.add_assoc, Nat.add_comm 1 z] using h (z+1)

private theorem mix_prod {α : Type*} [DecidableEq α] (s : Finset α)
    (x d : α → ℝ) (p : ℝ) (hx : ∀ i, 0 ≤ x i)
    (hy : ∀ i, 0 ≤ x i + p*d i)
    (hd : (∀ i, 0 ≤ d i) ∨ (∀ i, d i ≤ 0)) :
    (∏ j ∈ s, x j) + p * (∑ i ∈ s, d i * ∏ j ∈ s.erase i, x j) ≤
      ∏ j ∈ s, (x j + p*d j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsplit :
        (∑ i ∈ insert a s, d i * ∏ j ∈ (insert a s).erase i, x j) =
        d a * (∏ j ∈ s, x j) + x a * (∑ i ∈ s, d i * ∏ j ∈ s.erase i, x j) := by
      rw [sum_insert ha, erase_insert ha, mul_sum]
      congr 1
      apply sum_congr rfl
      intro i hi
      have hia : i ≠ a := by rintro rfl; exact ha hi
      rw [erase_insert_of_ne hia.symm, prod_insert (fun h => ha (mem_of_mem_erase h))]
      ring
    rw [prod_insert ha, prod_insert ha, hsplit]
    let S := ∑ i ∈ s, d i * ∏ j ∈ s.erase i, x j
    let P := ∏ j ∈ s, x j
    change x a * P + p * (d a * P + x a * S) ≤
      (x a + p*d a) * (∏ j ∈ s, (x j + p*d j))
    have cross : 0 ≤ d a * S := by
      rcases hd with h | h
      · exact mul_nonneg (h a) (sum_nonneg fun i _ => mul_nonneg (h i) (prod_nonneg fun j _ => hx j))
      · exact mul_nonneg_of_nonpos_of_nonpos (h a)
          (sum_nonpos fun i _ => mul_nonpos_of_nonpos_of_nonneg (h i) (prod_nonneg fun j _ => hx j))
    have hmul := mul_le_mul_of_nonneg_left ih (hy a)
    change (x a + p*d a) * (P + p*S) ≤ _ at hmul
    refine le_trans ?_ hmul
    have cross' := mul_nonneg (sq_nonneg p) cross
    nlinarith only [cross']

private theorem mean_product {n : ℕ} (hn : 0 < n) (f : ℕ → ℝ) (hf : ∀ z, 0 ≤ f z)
    (hm : Monotone f ∨ Antitone f) (m : ℕ) (s : Fin n → ℕ) :
    mean (fun ω : Alloc m n => ∏ j : Fin n, f (s j + weights ω j)) ≤
      ∏ j : Fin n, BinExtremes.one n f m (s j) := by
  classical
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
  induction m generalizing s with
  | zero =>
    have h (ω : Alloc 0 n) (j : Fin n) : weights ω j = 0 := by
      simp [weights, BinLoadMoments.load]
    simp [h, mean_const hn, BinExtremes.one]
  | succ m ih =>
    let x (j : Fin n) := BinExtremes.one n f m (s j)
    let y (j : Fin n) := BinExtremes.one n f m (s j + 1)
    let d (j : Fin n) := y j - x j
    let p : ℝ := 1/n
    have xp (j : Fin n) : 0 ≤ x j := one_nonneg hn f hf _ _
    have eqn (j : Fin n) : BinExtremes.one n f (m+1) (s j) = x j + p*d j := by
      rw [BinExtremes.one]
      dsimp [x, p, d, y]
      field_simp
      ring
    have hp (j : Fin n) : 0 ≤ x j + p*d j := by
      rw [← eqn]; exact one_nonneg hn f hf _ _
    have hs : (∀ j, 0 ≤ d j) ∨ (∀ j, d j ≤ 0) := by
      rcases hm with hm | hm
      · left
        intro j
        exact sub_nonneg.mpr (one_monotone hn f (fun z => hm (by omega)))
      · right
        intro j
        exact sub_nonpos.mpr (one_monotone hn f (fun z => hm (by omega)))
    have upd (i j : Fin n) (ω : Alloc m n) :
        s j + weights (Fin.cons i ω) j = (s j + if j = i then 1 else 0) + weights ω j := by
      simp only [weights, load_cons, mem_singleton, eq_comm (a := i)]
      omega
    have prod_upd (i : Fin n) :
        (∏ j : Fin n, BinExtremes.one n f m (s j + if j = i then 1 else 0)) =
          (∏ j : Fin n, x j) + d i * ∏ j ∈ univ.erase i, x j := by
      rw [← prod_erase_mul _ _ (mem_univ i), ← prod_erase_mul univ x (mem_univ i)]
      simp only [ite_true]
      have ef : (∏ j ∈ univ.erase i, BinExtremes.one n f m (s j + if j = i then 1 else 0)) =
          ∏ j ∈ univ.erase i, x j := by
        apply prod_congr rfl
        intro j hj
        simp [ne_of_mem_erase hj, x]
      rw [ef]
      change (_ : ℝ) * y i = _ + (y i - x i) * _
      ring
    rw [mean_cons]
    calc
      _ ≤ (∑ i : Fin n, ∏ j : Fin n, BinExtremes.one n f m (s j + if j = i then 1 else 0)) / n := by
        apply div_le_div_of_nonneg_right _ hn0.le
        apply sum_le_sum
        intro i _
        simp only [upd]
        exact ih _
      _ = (∏ j : Fin n, x j) + p * ∑ i : Fin n, d i * ∏ j ∈ univ.erase i, x j := by
        simp only [prod_upd, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        dsimp [p]
        field_simp
      _ ≤ _ := by simpa only [eqn] using mix_prod univ x d p xp hp hs

private theorem extremes_bound : ExtremaProductBound := by
  classical
  intro m n hn low high
  have indicator (Q : ℕ → Prop) [DecidablePred Q] (ω : Alloc m n) :
      (@ite ℝ (∀ j, Q (weights ω j)) (Classical.propDecidable _) 1 0) =
        ∏ j : Fin n, if Q (weights ω j) then 1 else 0 := by
    by_cases h : ∀ j, Q (weights ω j)
    · simp [h]
    · obtain ⟨j, hj⟩ := not_forall.mp h
      rw [if_neg h, ← prod_erase_mul _ _ (mem_univ j), if_neg hj, mul_zero]
  have step (Q : ℕ → Prop) [DecidablePred Q]
      (hQ : Monotone (fun x => if Q x then (1 : ℝ) else 0) ∨
        Antitone (fun x => if Q x then (1 : ℝ) else 0)) :
      avg (fun ω : Alloc m n => ∀ j, Q (weights ω j)) ≤
        (BinExtremes.one n (fun x => if Q x then 1 else 0) m 0)^n := by
    have nonneg (x : ℕ) : (0 : ℝ) ≤ if Q x then 1 else 0 := by split <;> norm_num
    unfold avg
    calc
      _ = mean (fun ω => ∏ j : Fin n, if Q (weights ω j) then 1 else 0) :=
        mean_congr (indicator Q)
      _ ≤ _ := by simpa using mean_product hn _ nonneg hQ m (fun _ => 0)
  constructor
  · apply step (fun x => x < high)
    right
    intro x y h
    by_cases hx : x < high
    · simp [hx]
      split <;> norm_num
    · have hy : ¬ y < high := by omega
      simp [hx, hy]
  · apply step (fun x => low < x)
    left
    intro x y h
    by_cases hy : low < y
    · simp [hy]
      split <;> norm_num
    · have hx : ¬ low < x := by omega
      simp [hx, hy]

private def squareSum {m n : ℕ} (k : ℕ) (ω : Alloc m n) : ℝ :=
  ∑ s ∈ (univ : Finset (Fin n)).powersetCard k,
    ((load (weights ω) s : ℝ) - center m n k)^2

private theorem squareSum_mean (moment : SubsetVariance) {m n k : ℕ} (hn : 0 < n) :
    mean (squareSum (m := m) (n := n) k) ≤ (n.choose k : ℝ) * center m n k := by
  unfold squareSum
  rw [mean_sum']
  calc
    _ ≤ ∑ s ∈ (univ : Finset (Fin n)).powersetCard k, center m n k := by
      apply sum_le_sum
      intro s hs
      have hc := (mem_powersetCard.mp hs).2
      simpa only [hc] using moment (m := m) hn s
    _ = _ := by simp [card_powersetCard, nsmul_eq_mul]

private theorem window_of_squareSum {m n k low high : ℕ} {h η : ℝ}
    (hh : 0 < h) (ω : Alloc m n)
    (hlo : ∃ i, weights ω i ≤ low) (hhi : ∃ i, high ≤ weights ω i)
    (hsq : squareSum k ω < η * (n.choose k : ℝ) * h^2) :
    windowGood k low high h η ω := by
  classical
  intro a b hab ha hb t htl htu
  let P := fun s : Finset (Fin n) =>
    load (weights ω) s + weights ω a < t ∧ t ≤ load (weights ω) s + weights ω b
  let missed := (eligible a b k).filter fun s => ¬P s
  have ca : ((eligible a b k).card : ℝ) = ((n-2).choose k : ℝ) := by
    exact_mod_cast (show (eligible a b k).card = (n-2).choose k by
      change ((remaining a b).powersetCard k).card = _
      rw [card_powersetCard, total_card hab])
  have split : (missed.card : ℝ) + count (weights ω) a b k t = (eligible a b k).card := by
    have h := card_filter_add_card_filter_not (s := eligible a b k) (p := P)
    rw [quota_filter]
    exact_mod_cast (show missed.card + ((eligible a b k).filter P).card =
      (eligible a b k).card by simpa only [missed, add_comm] using h)
  have hm (s : Finset (Fin n)) (hs : s ∈ missed) :
      h^2 ≤ ((load (weights ω) s : ℝ) - center m n k)^2 := by
    have hma : (weights ω a : ℝ) ≤ low := by
      obtain ⟨i, hi⟩ := hlo
      exact_mod_cast (ha i).trans hi
    have hmb : (high : ℝ) ≤ weights ω b := by
      obtain ⟨i, hi⟩ := hhi
      exact_mod_cast hi.trans (hb i)
    have hmiss := (mem_filter.mp hs).2
    change ¬ P s at hmiss
    have diff : h ≤ |(load (weights ω) s : ℝ) - center m n k| := by
      by_contra! hdev
      obtain ⟨h₁, h₂⟩ := abs_lt.mp hdev
      apply hmiss
      unfold P
      exact ⟨by exact_mod_cast (show (load (weights ω) s : ℝ) + weights ω a < t by
                 unfold center at h₂
                 linarith),
             by exact_mod_cast (show (t : ℝ) ≤ load (weights ω) s + weights ω b by
                 unfold center at h₁
                 linarith)⟩
    simpa only [sq_abs] using (sq_le_sq₀ hh.le (abs_nonneg _)).mpr diff
  have incl : missed ⊆ (univ : Finset (Fin n)).powersetCard k := by
    intro s hs
    exact mem_powersetCard.mpr ⟨subset_univ _, (mem_eligible'.mp (mem_filter.mp hs).1).2⟩
  have mass : (missed.card : ℝ) * h^2 ≤ squareSum k ω := calc
    _ = ∑ s ∈ missed, h^2 := by simp [nsmul_eq_mul]
    _ ≤ ∑ s ∈ missed, ((load (weights ω) s : ℝ) - center m n k)^2 :=
      sum_le_sum hm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg incl (fun _ _ _ => sq_nonneg _)
  have finish := lt_of_le_of_lt mass hsq
  rw [← lt_div_iff₀ (sq_pos_of_pos hh), mul_div_cancel_right₀ _ (pow_ne_zero _ hh.ne')] at finish
  rw [ca] at split
  linarith

private theorem window_bound (moment : SubsetVariance) (extremes : ExtremaProductBound) {m n k : ℕ} (hn : 0 < n)
    (hk : k ≤ n) (low high : ℕ) {h η : ℝ} (hh : 0 < h) (he : 0 < η) :
    failureProbability (m:=m) (n:=n) k low high h η ≤
      (BinExtremes.one n (BinExtremes.below high) m 0)^n +
      (BinExtremes.one n (BinExtremes.above low) m 0)^n + ((k:ℝ)*((m:ℝ)/n)/h^2)/η := by
  classical
  let C : ℝ := n.choose k
  let denom := η * C * h^2
  have hC : 0 < C := by
    dsimp [C]
    exact_mod_cast Nat.choose_pos hk
  have hdenom : 0 < denom := by dsimp [denom]; positivity
  let noHigh : Alloc m n → ℝ := fun ω => @ite ℝ (∀ i, weights ω i < high) (Classical.propDecidable _) 1 0
  let noLow : Alloc m n → ℝ := fun ω => @ite ℝ (∀ i, low < weights ω i) (Classical.propDecidable _) 1 0
  let ratio : Alloc m n → ℝ := fun ω => squareSum k ω / denom
  have hnon (ω : Alloc m n) : 0 ≤ ratio ω := by
    apply div_nonneg _ hdenom.le
    exact sum_nonneg fun _ _ => sq_nonneg _
  have pointwise (ω : Alloc m n) :
      (if windowGood k low high h η ω then (0 : ℝ) else 1) ≤
        noHigh ω + noLow ω + ratio ω := by
    by_cases hg : windowGood k low high h η ω
    · simpa only [if_pos hg] using add_nonneg
        (add_nonneg (by dsimp [noHigh]; split <;> norm_num) (by dsimp [noLow]; split <;> norm_num))
        (hnon ω)
    by_cases hhi : ∀ i, weights ω i < high
    · simp only [if_neg hg, noHigh, if_pos hhi]
      have : 0 ≤ noLow ω := by dsimp [noLow]; split <;> norm_num
      linarith [hnon ω]
    by_cases hlo : ∀ i, low < weights ω i
    · simp only [if_neg hg, noHigh, noLow, if_neg hhi, if_pos hlo, zero_add]
      linarith [hnon ω]
    have lo : ∃ i, weights ω i ≤ low := by simpa only [not_forall, not_lt] using hlo
    have hi : ∃ i, high ≤ weights ω i := by simpa only [not_forall, not_lt] using hhi
    have hex : denom ≤ squareSum k ω :=
      le_of_not_gt fun hs => hg (window_of_squareSum hh ω lo hi hs)
    simpa only [if_neg hg, noHigh, noLow, if_neg hhi, if_neg hlo, add_zero, zero_add] using
      (one_le_div hdenom).mpr hex
  have ratio_bound : mean ratio ≤ center m n k / h^2 / η := by
    dsimp [ratio]
    rw [mean_div']
    refine (div_le_div_of_nonneg_right (squareSum_mean moment hn) hdenom.le).trans_eq ?_
    change C * center m n k / (η * C * h^2) = _
    field_simp
  have hev := extremes (m := m) hn low high
  calc
    _ ≤ mean (fun ω => (noHigh ω + noLow ω) + ratio ω) := mean_mono pointwise
    _ = mean noHigh + mean noLow + mean ratio := by rw [mean_add', mean_add']
    _ ≤ _ := add_le_add (add_le_add hev.1 hev.2) ratio_bound

private theorem choose_le_four {n k : ℕ} (hn : 2 ≤ n) (hk : 2*(k+1) ≤ n) :
    n.choose k ≤ 4 * (n-2).choose k := by
  have step (j : ℕ) (hj : 2*k ≤ j+1) : (j+1).choose k ≤ 2 * j.choose k := by
    have he := Nat.choose_mul_succ_eq j k
    have hle := Nat.mul_le_mul_left ((j+1).choose k) (show j+1 ≤ 2*(j+1-k) by omega)
    apply Nat.le_of_mul_le_mul_right (c := j+1) _ (by omega)
    calc
      (j+1).choose k * (j+1) ≤ (j+1).choose k * (2*(j+1-k)) := hle
      _ = (2*j.choose k) * (j+1) := by rw [mul_left_comm _ 2, ← he]; ring
  have h₁ := step (n-1) (by omega)
  have h₂ := step (n-2) (by omega)
  rw [show n-1+1 = n by omega] at h₁
  rw [show n-2+1 = n-1 by omega] at h₂
  omega

private theorem cut_nonneg {m n : ℕ} (hl : 256 ≤ Real.log (n : ℝ))
    (hm : Real.log (n : ℝ) ≤ (m : ℝ) / n) :
    0 ≤ (m : ℝ)/n - 2 * PivotalLimits.radius ((m : ℝ)/n) n := by
  have hμ : 0 < (m : ℝ)/n := by linarith
  have hs := Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left hm hμ.le)
  rw [Real.sqrt_mul_self hμ.le] at hs
  unfold PivotalLimits.radius
  linarith

private theorem tail_power {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : 0 ≤ x)
    (ht : (n : ℝ)^(-(1/8 : ℝ)) / 4 ≤ 1 - x) :
    x^n ≤ Real.exp (-((n : ℝ)^(7/8 : ℝ))/4) := by
  let δ := (n : ℝ)^(-(1/8 : ℝ)) / 4
  have hb : x ≤ Real.exp (-δ) :=
    (show x ≤ 1 - δ by dsimp [δ]; linarith).trans (Real.one_sub_le_exp_neg δ)
  calc
    x^n ≤ (Real.exp (-δ))^n := pow_le_pow_left₀ hx hb _
    _ = _ := by
      rw [← Real.exp_nat_mul]
      congr 1
      have pos : 0 < (n : ℝ) := by exact_mod_cast hn
      have eqn : (n : ℝ) * (n : ℝ)^(-(1/8 : ℝ)) = (n : ℝ)^(7/8 : ℝ) := by
        conv_lhs => lhs; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add pos]
        norm_num
      dsimp [δ]
      rw [show (n : ℝ) * (-((n : ℝ) ^ (-(1/8 : ℝ)) / 4)) =
        -((n : ℝ) * (n : ℝ) ^ (-(1/8 : ℝ))) / 4 by ring, eqn]

private theorem central_bound (moment : SubsetVariance) (extremes : ExtremaProductBound) (tails : SingleBinTails)
    {m n k : ℕ} (hn : 2 ≤ n) (hk : 2*(k+1) ≤ n)
    (hl : 256 ≤ Real.log (n : ℝ)) (hm : Real.log (n : ℝ) ≤ (m : ℝ)/n)
    {ε : ℝ} (he : 0 < ε) :
    centralFailure m n k ε ≤ PivotalLimits.error n ((m:ℝ)/n) k (ε/4) := by
  classical
  let μ := (m : ℝ)/n
  let r := PivotalLimits.radius μ n
  have hr : 0 < r := by
    have hμ : 0 < μ := by dsimp [μ]; linarith
    have hlog : 0 < Real.log (n : ℝ) := by linarith
    exact div_pos (Real.sqrt_pos.2 (mul_pos hμ hlog)) (by norm_num)
  have hlo : (lowCut m n : ℝ) ≤ μ - 2*r :=
    Nat.floor_le (cut_nonneg hl hm)
  have hhi : μ + 2*r ≤ (highCut m n : ℝ) := Nat.le_ceil _
  have hchoose : (n.choose k : ℝ) ≤ 4 * ((n-2).choose k : ℝ) := by
    exact_mod_cast choose_le_four hn hk
  have good (ω : Alloc m n) (hg : windowGood k (lowCut m n) (highCut m n) r (ε/4) ω) :
      centralGood k ε ω := by
    intro a b hab ha hb t ht
    have h := abs_le.mp ht
    have lo : (k : ℝ)*μ + (lowCut m n : ℝ) + r ≤ t := by linarith [h.1]
    have hi : (t : ℝ) ≤ (k : ℝ)*μ + (highCut m n : ℝ) - r := by linarith [h.2]
    have bound := hg a b hab ha hb t lo hi
    have budget := mul_le_mul_of_nonneg_left hchoose (show 0 ≤ ε/4 by positivity)
    nlinarith
  have compare : centralFailure m n k ε ≤ failureProbability (m := m) (n := n)
      k (lowCut m n) (highCut m n) r (ε/4) := by
    apply mean_mono
    intro ω
    by_cases hg : windowGood k (lowCut m n) (highCut m n) r (ε/4) ω
    · simp [hg, good ω hg]
    · simp only [if_neg hg]
      split <;> norm_num
  have hw := window_bound moment extremes (m := m) (show 0 < n by omega)
    (show k ≤ n by omega) (lowCut m n) (highCut m n) hr (show 0 < ε/4 by positivity)
  obtain ⟨hh, hb⟩ := tails (m := m) hn hl hm
  have pn : 0 < n := by omega
  have eh := tail_power pn (one_nonneg pn _ (by intro x; unfold BinExtremes.below; split <;> norm_num) m 0) hh
  have eb := tail_power pn (one_nonneg pn _ (by intro x; unfold BinExtremes.above; split <;> norm_num) m 0) hb
  refine compare.trans (hw.trans ?_)
  unfold PivotalLimits.error
  change _ ≤ 2 * Real.exp (-((n : ℝ)^(7/8 : ℝ))/4) + ((k : ℝ)*μ/r^2)/(ε/4)
  linarith

private theorem central_limit (moment : SubsetVariance) (extremes : ExtremaProductBound) (tails : SingleBinTails)
    (m k : ℕ → ℕ) (hm : ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) ≤ (m n : ℝ)/n)
    (hk : Tendsto (fun n => (k n : ℝ)/Real.log (n : ℝ)) atTop (𝓝 0))
    (ε : ℝ) (he : 0 < ε) :
    Tendsto (fun n => centralFailure (m n) n (k n) ε) atTop (𝓝 0) := by
  have castLim := tendsto_natCast_atTop_atTop (R := ℝ)
  have logLim := Real.tendsto_log_atTop.comp castLim
  have logSmall := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp castLim
  have eventualHyp : ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧ 2*(k n+1) ≤ n ∧
      256 ≤ Real.log (n : ℝ) ∧ Real.log (n : ℝ) ≤ (m n : ℝ)/n := by
    filter_upwards [eventually_ge_atTop (4 : ℕ), logLim.eventually_ge_atTop 256, hm,
      hk.eventually_lt_const zero_lt_one, logSmall.eventually_lt_const (show (0 : ℝ) < 1/4 by norm_num)]
      with n hn hl hμ hks hls
    have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
    change 256 ≤ Real.log (n : ℝ) at hl
    have hlog : 0 < Real.log (n : ℝ) := by linarith
    have h₁ := (div_lt_iff₀ hlog).mp hks
    have h₂ : Real.log (n : ℝ) < 1/4 * (n : ℝ) := (div_lt_iff₀ (by positivity)).mp hls
    have hkn : 2 * ((k n : ℝ) + 1) ≤ (n : ℝ) := by linarith
    exact ⟨by omega, by exact_mod_cast hkn, hl, hμ⟩
  have powered := (tendsto_rpow_atTop (show (0 : ℝ) < 7/8 by norm_num)).comp castLim
  have expLim : Tendsto (fun n : ℕ => Real.exp (-((n : ℝ)^(7/8 : ℝ))/4)) atTop (𝓝 0) := by
    apply Real.tendsto_exp_atBot.comp
    convert powered.const_mul_atTop_of_neg (show (-1/4 : ℝ) < 0 by norm_num) using 1
    ext n
    dsimp only [Function.comp_apply]
    ring
  have errLim : Tendsto (fun n : ℕ => 2 * Real.exp (-((n : ℝ)^(7/8 : ℝ))/4) +
      256 * ((k n : ℝ)/Real.log (n : ℝ)) / (ε/4)) atTop (𝓝 0) := by
    simpa using (expLim.const_mul 2).add ((hk.const_mul 256).div_const (ε/4))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds errLim ?_ ?_
  · exact Eventually.of_forall fun n => div_nonneg (sum_nonneg fun ω _ => by split <;> norm_num)
      (by positivity)
  · filter_upwards [eventualHyp] with n ⟨hn, hkn, hl, hμ⟩
    have h := central_bound moment extremes tails hn hkn hl hμ he
    refine h.trans_eq ?_
    unfold PivotalLimits.error PivotalLimits.radius
    have logPos : 0 < Real.log (n : ℝ) := by linarith
    have muPos : 0 < (m n : ℝ)/n := logPos.trans_le hμ
    rw [div_pow, Real.sq_sqrt (mul_nonneg muPos.le logPos.le)]
    have mne : (m n : ℝ) ≠ 0 := by
      intro hzero
      simp [hzero] at muPos
    field_simp [mne]
    ring

end
end OMA.Mo132653Proof

open OMA.Mo132653Proof in
theorem OMA.solution : type_of% @OMA.S_mo_132653.main := by
  exact ⟨sum_count, count_outside, count_complement, window_bound moment_bound extremes_bound,
    central_bound moment_bound extremes_bound tails_bound,
    central_limit moment_bound extremes_bound tails_bound⟩
