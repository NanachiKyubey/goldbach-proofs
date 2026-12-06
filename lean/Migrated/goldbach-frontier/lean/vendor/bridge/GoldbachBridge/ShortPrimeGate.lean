import GoldbachBridge.ShortCofactorFold

namespace GoldbachBridge.RoughReflection

open Finset
open scoped Classical

/-- Steps at or beyond the support cutoff contribute nothing at a nonnegative base point. -/
theorem iterDiff_filter_below (steps : List ℝ) (hn : ∀ a ∈ steps, 0 ≤ a)
    (cut : ℝ) (f : ℝ → ℝ) (hf : ∀ t, cut ≤ t → f t = 0)
    {x : ℝ} (hx : 0 ≤ x) :
    iterDiff steps f x = iterDiff (steps.filter (· < cut)) f x := by
  induction steps generalizing f with
  | nil => rfl
  | cons a steps ih =>
    have ha := hn a List.mem_cons_self
    have hs (b : ℝ) (hb : b ∈ steps) := hn b (List.mem_cons_of_mem _ hb)
    by_cases hsmall : a < cut
    · simp only [List.filter_cons, hsmall, decide_true, if_true, iterDiff]
      apply ih hs
      intro t ht
      simp [stepDiff, hf t ht, hf (t+a) (by linarith)]
    · simp only [List.filter_cons, hsmall, decide_false, Bool.false_eq_true, if_false, iterDiff]
      refine (iterDiff_congr_on_span steps hs _ f x ?_).trans (ih hs f hf)
      intro t ht
      change f t - f (t+a) = f t
      rw [hf (t+a) (by linarith [ht.1]), sub_zero]

private theorem three_square_fold_nonneg {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (cut : ℝ) :
    0 ≤ iterDiff [a,b,c] (fun x => (max (cut-x) 0)^2) 0 := by
  simp only [iterDiff, stepDiff, zero_add, sub_zero]
  rcases le_total a b with hab | hba
  · have h := third_short_square_nonnegative ha hab hc cut
    ring_nf at h ⊢
    exact h
  · have h := third_short_square_nonnegative hb hba hc cut
    ring_nf at h ⊢
    exact h

/-- With at most three steps below the cutoff the shortened quadratic fold is nonnegative.
Padding with steps at the cutoff reduces the shorter lists to the third-difference theorem. -/
theorem short_square_nonneg_of_at_most_three (steps : List ℝ) (hn : ∀ a ∈ steps, 0 ≤ a)
    (cut : ℝ) (hcount : (steps.filter (· < cut)).length ≤ 3) :
    0 ≤ iterDiff steps (fun x => (max (cut-x) 0)^2) 0 := by
  let small := steps.filter (· < cut)
  let pad := max cut 0
  let filled := small ++ List.replicate (3-small.length) pad
  have hpad : ¬ pad < cut := not_lt.mpr (le_max_left _ _)
  have hnonneg : ∀ a ∈ filled, 0 ≤ a := by
    intro a h
    rcases List.mem_append.mp h with h | h
    · exact hn a (List.mem_filter.mp h).1
    · exact (List.eq_of_mem_replicate h) ▸ (le_max_right cut 0)
  have hkeep : filled.filter (· < cut) = small := by
    simp [filled, small, hpad, List.filter_filter]
  have hlen : filled.length = 3 := by
    change small.length ≤ 3 at hcount
    simp only [filled, List.length_append, List.length_replicate]
    omega
  have hsupport (t : ℝ) (ht : cut ≤ t) : (max (cut-t) 0)^2 = 0 := by
    simp [max_eq_right (sub_nonpos.mpr ht)]
  rw [iterDiff_filter_below steps hn cut _ hsupport le_rfl]
  change 0 ≤ iterDiff small _ 0
  rw [← hkeep, ← iterDiff_filter_below filled hnonneg cut _ hsupport le_rfl]
  obtain ⟨a,b,c,habc⟩ := List.length_eq_three.mp hlen
  rw [habc] at hnonneg ⊢
  exact three_square_fold_nonneg (hnonneg a (by simp)) (hnonneg b (by simp))
    (hnonneg c (by simp)) cut

private noncomputable def backward (a : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ := f t - f (t-a)

private theorem hasDerivAt_backward {f g : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (g t) t)
    (a t : ℝ) : HasDerivAt (backward a f) (backward a g t) t :=
  (hf t).sub ((hf (t-a)).comp_sub_const t a)

private theorem quadratic_hinge_hasDerivAt (t : ℝ) :
    HasDerivAt (fun x : ℝ => (max x 0)^2) (2 * max t 0) t := by
  have hpoly (x : ℝ) : HasDerivAt (fun y : ℝ => y^2) (2*x) x := by
    simpa using hasDerivAt_pow 2 x
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [max_eq_right ht.le, mul_zero]
    apply (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds ht] with x hx using by
      simp [max_eq_right (show x < 0 from hx).le]
  · simp only [max_self, mul_zero]
    have hleft : HasDerivWithinAt (fun x : ℝ => (max x 0)^2) 0 (Set.Iic 0) 0 := by
      apply (hasDerivWithinAt_const _ _ (0 : ℝ)).congr
      · intro x hx
        simp [max_eq_right (show x ≤ 0 from hx)]
      · simp
    have hright : HasDerivWithinAt (fun x : ℝ => (max x 0)^2) 0 (Set.Ici 0) 0 := by
      apply (show HasDerivAt (fun x : ℝ => x^2) 0 0 by simpa using hpoly 0).hasDerivWithinAt.congr
      · intro x hx
        rw [max_eq_left (show 0 ≤ x from hx)]
      · simp
    simpa only [Set.Iic_union_Ici, hasDerivWithinAt_univ] using hleft.union hright
  · rw [max_eq_left ht.le]
    apply (hpoly t).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with x hx using by rw [max_eq_left (show 0 < x from hx).le]

private theorem three_section_as_backward (a b c : ℝ) :
    threeSection a b c = backward c (backward b (backward a (fun x => (max x 0)^2))) := by
  funext t
  change (max t 0)^2 - (max (t-a) 0)^2 - (max (t-b) 0)^2 - (max (t-c) 0)^2 +
    (max (t-a-b) 0)^2 + (max (t-a-c) 0)^2 + (max (t-b-c) 0)^2 - (max (t-a-b-c) 0)^2 = _
  simp only [backward]
  ring_nf

/-- The actual three-step section rises to the midpoint. Its mirror identity gives
the decreasing half. The derivative is an alternating sum of eight linear hinges. -/
theorem three_section_monotone_left {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    MonotoneOn (threeSection a b c) (Set.Iic ((a+b+c)/2)) := by
  let g := backward c (backward b (backward a (fun t => 2*max t 0)))
  have hder (t : ℝ) : HasDerivAt (threeSection a b c) (g t) t := by
    rw [three_section_as_backward]
    exact hasDerivAt_backward (hasDerivAt_backward (hasDerivAt_backward quadratic_hinge_hasDerivAt a) b) c t
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Iic _)
    (fun x _ => (hder x).continuousAt.continuousWithinAt) (fun x _ => (hder x).hasDerivWithinAt)
  intro t ht
  have hmid : t ≤ (a+b+c)/2 := Set.mem_Iic.mp (interior_subset ht)
  simp only [g, backward, max_def]
  grind

/-- A strictly negative four-step quadratic fold places the sum of its steps
strictly between the cutoff and twice the cutoff. -/
theorem four_square_negative_span (steps : List ℝ) (hn : ∀ a ∈ steps, 0 ≤ a)
    (hlen : steps.length = 4) (cut : ℝ)
    (hneg : iterDiff steps (fun x => (max (cut-x) 0)^2) 0 < 0) :
    cut < steps.sum ∧ steps.sum < 2*cut := by
  obtain ⟨a,b,c,d,rfl⟩ := List.length_eq_four.mp hlen
  have ha := hn a (by simp)
  have hb := hn b (by simp)
  have hc := hn c (by simp)
  have hd := hn d (by simp)
  constructor
  · by_contra! hlarge
    have he := iterDiff_congr_on_span [a,b,c,d] hn (fun x => (max (cut-x) 0)^2)
      (fun x => (cut-x)^2) 0 (fun t ht => by
        rw [max_eq_left (sub_nonneg.mpr (by simpa using ht.2.trans (by simpa using hlarge)))])
    rw [he] at hneg
    simp only [iterDiff, stepDiff] at hneg
    ring_nf at hneg
    exact lt_irrefl _ hneg
  · by_contra! hleft
    have hmid : 2*cut ≤ a+b+c+d := by simpa [add_assoc] using hleft
    have mono := three_section_monotone_left ha hb hc
    have hcomp : threeSection a b c (cut-d) ≤ threeSection a b c cut := by
      by_cases hcut : cut ≤ (a+b+c)/2
      · exact mono (show cut-d ≤ (a+b+c)/2 by linarith) hcut (by linarith)
      · rw [← three_section_mirror a b c cut]
        exact mono (show cut-d ≤ (a+b+c)/2 by linarith)
          (show a+b+c-cut ≤ (a+b+c)/2 by linarith) (by linarith)
    have he : iterDiff [a,b,c,d] (fun x => (max (cut-x) 0)^2) 0 =
        threeSection a b c cut - threeSection a b c (cut-d) := by
      simp only [iterDiff, stepDiff, zero_add, sub_zero, three_section_as_backward, backward]
      ring_nf
    linarith [he]

private theorem scale_quadratic_root_weight (m : ℕ) {L : ℝ} (hL : 0 < L) :
    divisorFunctional m (fun x => rootWeight 2 (x/L)) =
      (2/L)^2 * divisorFunctional m (fun x => (max (L/2-x) 0)^2) := by
  have weight (x : ℝ) : rootWeight 2 (x/L) = (2/L)^2 * (max (L/2-x) 0)^2 := by
    have he : 2/L * max (L/2-x) 0 = max (1-2*(x/L)) 0 := by
      rw [mul_max_of_nonneg _ _ (by positivity), mul_zero]
      congr 1
      field_simp
    rw [rootWeight, ← he, mul_pow]
  unfold divisorFunctional
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun d _ => by simp only [weight]; ring

private theorem shortened_square_negative {m q : ℕ} (hsq : Squarefree m)
    (hq : q ∈ m.primeFactors) (hrank : 4 ≤ m.primeFactors.card)
    (hpos : 0 < divisorFunctional m (fun x => rootWeight 2 (x / Real.log m))) :
    iterDiff ((m.primeFactors.erase q).toList.map fun p : ℕ => Real.log (p : ℝ))
      (fun x => (max (Real.log m/2 - Real.log q - x) 0)^2) 0 < 0 := by
  let s := m.primeFactors.erase q
  let ps := s.toList
  have hprime := Nat.prime_of_mem_primeFactors hq
  have hm : 1 < m := hprime.one_lt.trans_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hsq.ne_zero)
    (Nat.dvd_of_mem_primeFactors hq))
  have hlog : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast hm)
  have hprod : q * ps.prod = m := by
    rw [show ps.prod = ∏ p ∈ s, p from s.prod_toList]
    exact (Finset.mul_prod_erase m.primeFactors (fun p => p) hq).trans
      (Nat.prod_primeFactors_of_squarefree hsq)
  have hps : Squarefree ps.prod := hsq.squarefree_of_dvd (hprod ▸ dvd_mul_left _ _)
  have hcop : q.Coprime ps.prod := Nat.coprime_of_squarefree_mul (hprod ▸ hsq)
  have hp (p : ℕ) (h : p ∈ ps) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_toList.mp h))
  have hlen : 2 < ps.length := by
    simp only [ps, s, Finset.length_toList, Finset.card_erase_of_mem hq]
    omega
  have hcenter : 2*(Real.log m/2) = Real.log q + Real.log ps.prod := by
    rw [← Real.log_mul (Nat.cast_ne_zero.mpr hprime.ne_zero) (Nat.cast_ne_zero.mpr hps.ne_zero),
      ← Nat.cast_mul, hprod]
    ring
  have hfold := short_cofactor_fold ps hprime hp s.nodup_toList hps hcop (j := 2)
    (by decide) hlen (Real.log m/2) hcenter
  rw [hprod] at hfold
  have hraw := (mul_pos_iff_of_pos_left (show 0 < (2/Real.log (m : ℝ))^2 by positivity)).mp
    ((scale_quadratic_root_weight m hlog) ▸ hpos)
  have hμ : |muReal ps.prod| ≤ 1 := by
    unfold muReal
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := ps.prod)
  have hneg : -(1 + (-1:ℝ)^2 * muReal ps.prod) ≤ 0 := by
    linarith [(abs_le.mp hμ).1]
  have hsplit := divisorFunctional_prime_list ps (n := 1) one_ne_zero hp s.nodup_toList
    (fun p _ => Nat.coprime_one_right p) (fun x => (max (Real.log m/2-Real.log q-x) 0)^2)
  rw [Nat.mul_one] at hsplit
  have hone (f : ℝ → ℝ) : divisorFunctional 1 f = f 0 := by simp [divisorFunctional, muReal]
  rw [hone] at hsplit
  rw [hfold, hsplit] at hraw
  rw [show (ps : List ℝ) = ps.map (fun p : ℕ => (p : ℝ)) from bind_pure_comp _ _,
    List.map_map] at hraw
  by_contra! hn
  exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hneg hn)) hraw

/-- The cofactor primes that survive the short square-root cutoff after marking `q`. -/
noncomputable def shortCofactorPrimes (m q : ℕ) : Finset ℕ :=
  (m.primeFactors.erase q).filter (fun p : ℕ => Real.log p < Real.log m/2 - Real.log q)

private theorem retained_logs_perm (m q : ℕ) :
    (((m.primeFactors.erase q).toList.map (fun p : ℕ => Real.log (p : ℝ))).filter
      (· < Real.log m/2 - Real.log q)).Perm
        ((shortCofactorPrimes m q).toList.map (fun p : ℕ => Real.log (p : ℝ))) := by
  rw [List.filter_map]
  apply List.Perm.map
  apply List.perm_of_nodup_nodup_toFinset_eq ((m.primeFactors.erase q).nodup_toList.filter _)
    (Finset.nodup_toList _)
  ext p
  simp [Function.comp_def, shortCofactorPrimes]

private theorem cofactor_logs_nonneg (m q : ℕ) :
    ∀ a ∈ (m.primeFactors.erase q).toList.map (fun p : ℕ => Real.log (p : ℝ)), 0 ≤ a := by
  intro a ha
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
  have hprime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_toList.mp hp))
  exact Real.log_nonneg (by exact_mod_cast hprime.one_le)

/-- Every positive high-rank quadratic root fold needs four *other distinct prime factors*
strictly below the marked short cutoff. The marked prime can be any divisor in the support. -/
theorem four_small_primes_of_positive_quadratic_fold {m q : ℕ} (hsq : Squarefree m)
    (hq : q ∈ m.primeFactors) (hrank : 4 ≤ m.primeFactors.card)
    (hpos : 0 < divisorFunctional m (fun x => rootWeight 2 (x / Real.log m))) :
    4 ≤ ((m.primeFactors.erase q).filter
      (fun p : ℕ => Real.log (p : ℝ) < Real.log m/2 - Real.log q)).card := by
  change 4 ≤ (shortCofactorPrimes m q).card
  by_contra! hcount
  have hlen := (retained_logs_perm m q).length_eq
  simp only [List.length_map, Finset.length_toList] at hlen
  exact (not_lt_of_ge (short_square_nonneg_of_at_most_three _ (cofactor_logs_nonneg m q)
      (Real.log m/2 - Real.log q) (by omega)))
    (shortened_square_negative hsq hq hrank hpos)

/-- With exactly four retained cofactor primes, positivity places their integer product
strictly between `√m / q` and `m / q²`. -/
theorem four_small_prime_product_bounds {m q : ℕ} (hsq : Squarefree m)
    (hq : q ∈ m.primeFactors) (hrank : 4 ≤ m.primeFactors.card)
    (hpos : 0 < divisorFunctional m (fun x => rootWeight 2 (x / Real.log m)))
    (hfour : (shortCofactorPrimes m q).card = 4) :
    let v := ∏ p ∈ shortCofactorPrimes m q, p
    Real.sqrt m / q < (v : ℝ) ∧ (v : ℝ) < m / (q : ℝ)^2 := by
  intro v
  let steps := (m.primeFactors.erase q).toList.map (fun p : ℕ => Real.log (p : ℝ))
  let cut := Real.log m/2 - Real.log q
  let retained := steps.filter (· < cut)
  have hneg := shortened_square_negative hsq hq hrank hpos
  change iterDiff steps (fun x => (max (cut-x) 0)^2) 0 < 0 at hneg
  rw [iterDiff_filter_below steps (cofactor_logs_nonneg m q) cut _
    (fun t ht => by simp [max_eq_right (sub_nonpos.mpr ht)]) le_rfl] at hneg
  have hlen : retained.length = 4 := by
    simpa only [List.length_map, Finset.length_toList, hfour] using (retained_logs_perm m q).length_eq
  have hspan := four_square_negative_span retained
    (fun a ha => cofactor_logs_nonneg m q a (List.mem_filter.mp ha).1) hlen cut hneg
  have hp (p : ℕ) (h : p ∈ shortCofactorPrimes m q) : 0 < (p : ℝ) := by
    have hprime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp h).1)
    exact_mod_cast hprime.pos
  have hv : 0 < (v : ℝ) := by
    dsimp only [v]
    rw [Nat.cast_prod]
    exact Finset.prod_pos hp
  have hsum : retained.sum = Real.log (v : ℝ) := by
    rw [show retained.sum = ∑ p ∈ shortCofactorPrimes m q, Real.log (p : ℝ) from
      (retained_logs_perm m q).sum_eq.trans ((shortCofactorPrimes m q).sum_map_toList _)]
    dsimp only [v]
    rw [Nat.cast_prod, Real.log_prod (fun p h => (hp p h).ne')]
  rw [hsum] at hspan
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hsq.ne_zero
  have hqpos : 0 < (q : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).pos
  constructor
  · apply (Real.log_lt_log_iff (div_pos (Real.sqrt_pos.mpr hmpos) hqpos) hv).mp
    simpa only [Real.log_div (Real.sqrt_pos.mpr hmpos).ne' hqpos.ne',
      Real.log_sqrt hmpos.le] using hspan.1
  · apply (Real.log_lt_log_iff hv (div_pos hmpos (pow_pos hqpos 2))).mp
    rw [Real.log_div hmpos.ne' (pow_ne_zero 2 hqpos.ne'), Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    dsimp only [cut] at hspan
    linarith [hspan.2]

/-- At rank five the four cofactor primes would exhaust the cofactor. Their product
then exceeds the upper endpoint forced by a positive fold. -/
theorem rank_five_quadratic_fold_nonpositive {m : ℕ} (hsq : Squarefree m)
    (hrank : m.primeFactors.card = 5) :
    divisorFunctional m (fun x => rootWeight 2 (x / Real.log m)) ≤ 0 := by
  by_contra! hpos
  obtain ⟨q,hq⟩ := Finset.card_pos.mp (show 0 < m.primeFactors.card by omega)
  let s := m.primeFactors.erase q
  have hs : s.card = 4 := by simp [s, Finset.card_erase_of_mem hq, hrank]
  have hge : 4 ≤ (shortCofactorPrimes m q).card :=
    four_small_primes_of_positive_quadratic_fold hsq hq (by omega) hpos
  have hsame : shortCofactorPrimes m q = s :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (hs ▸ hge)
  have hb := (four_small_prime_product_bounds hsq hq (by omega) hpos (hsame ▸ hs)).2
  rw [hsame] at hb
  let v := ∏ p ∈ s, p
  change (v : ℝ) < m / (q : ℝ)^2 at hb
  have hprod : q*v = m := (Finset.mul_prod_erase m.primeFactors (fun p => p) hq).trans
    (Nat.prod_primeFactors_of_squarefree hsq)
  have hqpos : (1 : ℝ) < q := by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).one_lt
  have he : (q : ℝ)*v = m := by exact_mod_cast hprod
  have hle : (q : ℝ)*v ≤ (v : ℝ)*q^2 := by
    nlinarith [mul_nonneg (show 0 ≤ (v : ℝ) by positivity)
      (mul_nonneg (show 0 ≤ (q : ℝ) by positivity) (sub_nonneg.mpr hqpos.le))]
  exact (not_lt_of_ge (he ▸ hle)) ((lt_div_iff₀ (by positivity)).mp hb)

end GoldbachBridge.RoughReflection
