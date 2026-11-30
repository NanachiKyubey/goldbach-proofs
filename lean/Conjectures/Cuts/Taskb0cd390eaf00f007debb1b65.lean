import Mathlib

open Finset

namespace SquarefreeMangoldtLift

private noncomputable def Ex (x : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

private theorem Ex_add (x y : ℝ) : Ex (x + y) = Ex x * Ex y := by
  unfold Ex
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem norm_Ex (x : ℝ) : ‖Ex x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

private noncomputable def phase {q : ℕ} [NeZero q] (a : ZMod q) (n : ℕ) : ℂ :=
  ZMod.stdAddChar (a * (n : ZMod q))

noncomputable def rationalPrimeSum (m : ℕ) (r : ℚ) : ℂ :=
  ∑ j ∈ range m, ((ArithmeticFunction.vonMangoldt j : ℝ) : ℂ) *
    Complex.exp (((2 * Real.pi * (j : ℝ) * (r : ℝ) : ℝ) : ℂ) * Complex.I)

noncomputable def width (N q : ℕ) : ℝ :=
  (N : ℝ) / Real.sqrt q + Real.sqrt ((N : ℝ) * q)

private theorem sum_den_coprime (r s : ℚ) (h : r.den.Coprime s.den) :
    (r + s).den = r.den * s.den := by
  apply Nat.dvd_antisymm (Rat.add_den_dvd r s)
  apply h.mul_dvd_of_dvd_of_dvd
  · apply h.dvd_of_dvd_mul_right
    simpa only [add_sub_cancel_right] using Rat.sub_den_dvd (r + s) s
  · apply h.symm.dvd_of_dvd_mul_right
    simpa only [add_sub_cancel_left] using Rat.sub_den_dvd (r + s) r

def translatePrime {p : ℕ} (r : ℚ) (a : ZMod p) : ℚ := r + (a.val : ℚ) / p

private theorem translate_den {p : ℕ} [NeZero p] (hp : p.Prime) (r : ℚ) (hq : ¬ p ∣ r.den)
    (a : ZMod p) (ha : a ≠ 0) : (translatePrime r a).den = r.den * p := by
  have hc : a.val.Coprime p := (hp.coprime_iff_not_dvd.mpr (fun h =>
    (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero ((ZMod.val_ne_zero a).mpr ha)) a.val_lt) h)).symm
  have hd : ((a.val : ℚ) / p).den = p := by
    have hz := Rat.den_div_eq_of_coprime (a := (a.val : ℤ)) (b := (p : ℤ))
      (by exact_mod_cast hp.pos) (by simpa only [Int.natAbs_natCast] using hc)
    simp only [Int.cast_natCast] at hz
    exact Int.ofNat_inj.mp hz
  unfold translatePrime
  have hh : r.den.Coprime ((a.val : ℚ) / p).den := by
    rw [hd]
    exact (hp.coprime_iff_not_dvd.mpr hq).symm
  rw [sum_den_coprime _ _ hh, hd]

private theorem prime_multiple_mass {m N p : ℕ} (hp : p.Prime) (hN : 2 ≤ N) (hm : m ≤ N) :
    ∑ n ∈ (range m).filter (fun n => p ∣ n), ArithmeticFunction.vonMangoldt n ≤ Real.log N := by
  let K := Nat.log p N
  let s := (range m).filter fun n => p ∣ n
  have hs : (s.filter IsPrimePow) ⊆ (p ^ K).divisors := by
    intro n hn
    obtain ⟨hmem, hpow⟩ := mem_filter.mp hn
    obtain ⟨hsize, hd⟩ := mem_filter.mp hmem
    obtain ⟨t, k, ht, _, rfl⟩ := (isPrimePow_nat_iff n).mp hpow
    have he := Nat.prime_eq_prime_of_dvd_pow hp ht hd
    subst t
    have hle : k ≤ K := Nat.le_log_of_pow_le hp.one_lt ((mem_range.mp hsize).le.trans hm)
    exact Nat.mem_divisors.mpr ⟨pow_dvd_pow p hle, pow_ne_zero _ hp.ne_zero⟩
  calc
    _ = ∑ n ∈ s.filter IsPrimePow, ArithmeticFunction.vonMangoldt n := by
      change (∑ n ∈ s, ArithmeticFunction.vonMangoldt n) = _
      conv_rhs => rw [sum_filter]
      exact sum_congr rfl (fun n _ => by split_ifs with h; rfl; exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h)
    _ ≤ ∑ n ∈ (p ^ K).divisors, ArithmeticFunction.vonMangoldt n :=
      sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ = Real.log ((p ^ K : ℕ) : ℝ) := ArithmeticFunction.vonMangoldt_sum
    _ ≤ _ := Real.log_le_log (by exact_mod_cast pow_pos hp.pos K) (by exact_mod_cast Nat.pow_log_le_self p (by omega : N ≠ 0))

private theorem translate_identity {p : ℕ} [NeZero p] (r : ℚ) (m : ℕ) :
    ∑ a : ZMod p, rationalPrimeSum m (translatePrime r a) =
      (p : ℂ) * ∑ n ∈ (range m).filter (fun n => p ∣ n),
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * Ex ((n : ℝ) * r) := by
  let w (n : ℕ) := ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * Ex ((n : ℝ) * r)
  have ht (a : ZMod p) : rationalPrimeSum m (translatePrime r a) =
      ∑ n ∈ range m, w n * phase a n := by
    apply sum_congr rfl
    intro n _
    have he : 2 * Real.pi * (n : ℝ) * (translatePrime r a : ℝ) =
        2 * Real.pi * ((n : ℝ) * (translatePrime r a : ℝ)) := by ring
    rw [he]
    change _ * Ex (↑n * (translatePrime r a : ℝ)) = _
    rw [show (translatePrime r a : ℝ) = (r : ℝ) + (a.val : ℝ) / p by simp only [translatePrime, Rat.cast_add, Rat.cast_div, Rat.cast_natCast]]
    rw [mul_add, Ex_add, ← mul_assoc]
    congr 1
    unfold phase
    rw [show a * (n : ZMod p) = ((a.val * n : ℕ) : ZMod p) by simp,
      ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
    unfold Ex
    congr 1
    push_cast
    ring
  have orth (n : ℕ) : (∑ a : ZMod p, phase a n) = if p ∣ n then (p : ℂ) else 0 := by
    unfold phase
    rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p), ZMod.card]
    by_cases hd : p ∣ n <;> simp [ZMod.natCast_eq_zero_iff, hd]
  simp_rw [ht]
  rw [sum_comm, sum_filter, mul_sum]
  apply sum_congr rfl
  intro n _
  rw [← mul_sum, orth]
  split_ifs <;> simp [w, mul_comm]

theorem prime_translate_bound {N m p : ℕ} [NeZero p] (hp : p.Prime) (hn : 2 ≤ N) (hm : m ≤ N) (r : ℚ) :
    ‖rationalPrimeSum m r‖ ≤ (p : ℝ) * Real.log N +
      ∑ a ∈ (univ : Finset (ZMod p)).erase 0, ‖rationalPrimeSum m (translatePrime r a)‖ := by
  let S (a : ZMod p) := rationalPrimeSum m (translatePrime r a)
  have hc : ‖∑ a, S a‖ ≤ (p : ℝ) * Real.log N := by
    rw [show (∑ a, S a) = _ from translate_identity r m, norm_mul]
    simp only [Complex.norm_natCast]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg p)
    apply (norm_sum_le _ _).trans
    simpa [norm_mul, norm_Ex, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      using prime_multiple_mass hp hn hm
  have h0 : S 0 = rationalPrimeSum m r := by simp [S, translatePrime]
  have hs := sum_erase_add (univ : Finset (ZMod p)) S (mem_univ 0)
  have hrewrite : S 0 = (∑ a, S a) - ∑ a ∈ (univ : Finset (ZMod p)).erase 0, S a := by rw [← hs]; abel
  rw [← h0, hrewrite]
  exact (norm_sub_le ..).trans (add_le_add hc (norm_sum_le ..))

private theorem prime_width (N q p : ℕ) (hp : 1 ≤ p) :
    width N (q * p) ≤ (p : ℝ) * width N q := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hq : (q : ℝ) ≤ ((q * p : ℕ) : ℝ) := by
    push_cast
    exact le_mul_of_one_le_right (by positivity) hp'
  have hdiv : (N : ℝ) / Real.sqrt ((q * p : ℕ) : ℝ) ≤ (p : ℝ) * ((N : ℝ) / Real.sqrt q) := by
    rcases eq_or_ne q 0 with rfl | hq0
    · simp
    apply le_trans (div_le_div_of_nonneg_left (by positivity)
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq0))) (Real.sqrt_le_sqrt hq))
    exact le_mul_of_one_le_left (by positivity) hp'
  have hroot : Real.sqrt ((N : ℝ) * ((q * p : ℕ) : ℝ)) ≤ (p : ℝ) * Real.sqrt ((N : ℝ) * q) := by
    push_cast
    rw [← mul_assoc, Real.sqrt_mul (by positivity), mul_comm (p : ℝ)]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_self_iff.mpr (Or.inr hp')) (by positivity)
  unfold width
  rw [mul_add]
  exact add_le_add hdiv hroot

private theorem log_le_width {N q : ℕ} (hn : 2 ≤ N) (hq : 1 ≤ q) :
    Real.log N ≤ 2 * width N q := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hN)
  rw [Real.log_sqrt hN.le] at h1
  have h2 := Real.sqrt_le_sqrt (le_mul_of_one_le_right hN.le hq')
  have h3 : Real.sqrt ((N : ℝ) * q) ≤ width N q := le_add_of_nonneg_left (by positivity)
  linarith

/-- Testing only denominators divisible by every prime in s costs at most the
cube of their product, uniformly in the numerator and truncation. -/
private theorem finite_prime_lift_within {N m : ℕ} (hn : 2 ≤ N) (hm : m ≤ N) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime) (keep : ℕ → Prop)
    (closed : ∀ p ∈ s, ∀ q, keep q → ¬ p ∣ q → keep (q * p)) (A : ℝ) (hA : 1 ≤ A)
    (test : ∀ r : ℚ, keep r.den → (∀ p ∈ s, p ∣ r.den) → ‖rationalPrimeSum m r‖ ≤ A * width N r.den) :
    ∀ r : ℚ, keep r.den → ‖rationalPrimeSum m r‖ ≤ ((∏ p ∈ s, p : ℕ) : ℝ) ^ 3 * A * width N r.den := by
  classical
  induction s using Finset.induction_on generalizing A with
  | empty => simpa using test
  | @insert p s hnot ih =>
    have hp : p.Prime := hs p (mem_insert_self ..)
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hpA : 1 ≤ (p : ℝ) ^ 3 * A := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hp1) hA
    have hsubs : ∀ t ∈ s, t.Prime := fun t ht => hs t (mem_insert_of_mem ht)
    have hcl : ∀ t ∈ s, ∀ q, keep q → ¬ t ∣ q → keep (q * t) :=
      fun t ht => closed t (mem_insert_of_mem ht)
    suffices step : ∀ r : ℚ, keep r.den → (∀ t ∈ s, t ∣ r.den) →
        ‖rationalPrimeSum m r‖ ≤ ((p : ℝ) ^ 3 * A) * width N r.den by
      intro r hr
      apply (ih hsubs hcl _ hpA step r hr).trans_eq
      rw [prod_insert hnot, Nat.cast_mul]
      ring
    intro r hkeep hr
    have hw : 0 ≤ width N r.den := by dsimp [width]; positivity
    have hA0 : 0 ≤ A := by linarith
    have hav : 0 ≤ A * width N r.den := mul_nonneg hA0 hw
    by_cases hq : p ∣ r.den
    · have ht := test r hkeep (by simpa only [forall_mem_insert] using And.intro hq hr)
      apply ht.trans
      gcongr
      exact le_mul_of_one_le_left hA0 (one_le_pow₀ hp1)
    let _ : NeZero p := ⟨hp.ne_zero⟩
    let T := (univ : Finset (ZMod p)).erase 0
    let U := A * ((p : ℝ) * width N r.den)
    have each (a : ZMod p) (ha : a ∈ T) : ‖rationalPrimeSum m (translatePrime r a)‖ ≤ U := by
      have hd := translate_den hp r hq a (ne_of_mem_erase ha)
      have hall : ∀ t ∈ insert p s, t ∣ (translatePrime r a).den := by
        rw [hd, forall_mem_insert]
        exact ⟨dvd_mul_left .., fun t ht => dvd_mul_of_dvd_left (hr t ht) p⟩
      have hk : keep (translatePrime r a).den := hd ▸ closed p (mem_insert_self ..) r.den hkeep hq
      apply (test _ hk hall).trans
      rw [hd]
      exact mul_le_mul_of_nonneg_left (prime_width N r.den p hp.one_le) hA0
    have hcard : (T.card : ℝ) ≤ p := by
      exact_mod_cast (card_le_card (erase_subset 0 univ)).trans_eq (by simp [ZMod.card p])
    have hu : 0 ≤ U := by dsimp [U]; positivity
    have hsum : (∑ a ∈ T, ‖rationalPrimeSum m (translatePrime r a)‖) ≤ (p : ℝ) * U :=
      (sum_le_sum each).trans (by simpa using mul_le_mul_of_nonneg_right hcard hu)
    have hlog := log_le_width hn r.pos
    have hlog' : Real.log N ≤ 2 * (A * width N r.den) :=
      hlog.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hw hA) (by norm_num))
    have hcoeff : 2 * (p : ℝ) + p ^ (2 : ℕ) ≤ (p : ℝ) ^ 3 := by
      nlinarith [mul_nonneg (show 0 ≤ (p : ℝ) - 2 by linarith) (sq_nonneg (p : ℝ)),
        mul_nonneg (show 0 ≤ (p : ℝ) - 2 by linarith) (show 0 ≤ (p : ℝ) by positivity)]
    apply (prime_translate_bound hp hn hm r).trans
    apply (add_le_add (mul_le_mul_of_nonneg_left hlog' (Nat.cast_nonneg p)) hsum).trans
    dsimp [U]
    nlinarith only [mul_le_mul_of_nonneg_right hcoeff hav]

/-- A single denominator suffices: the least common multiple of the original
denominator and a squarefree multiplier. The test covers all its numerators. -/
theorem lift_from_one_denominator {N m D : ℕ} (hn : 2 ≤ N) (hm : m ≤ N) (hD : Squarefree D)
    (r : ℚ) (A : ℝ) (hA : 1 ≤ A)
    (test : ∀ x : ℚ, x.den = r.den.lcm D → ‖rationalPrimeSum m x‖ ≤ A * width N x.den) :
    ‖rationalPrimeSum m r‖ ≤ (D : ℝ) ^ 3 * A * width N r.den := by
  let L := r.den.lcm D
  let keep (q : ℕ) := r.den ∣ q ∧ q ∣ L
  have closed (p : ℕ) (hp : p ∈ D.primeFactors) (q : ℕ) (hq : keep q) (hmiss : ¬ p ∣ q) :
      keep (q * p) := by
    have hc := ((Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mpr hmiss).symm
    exact ⟨dvd_mul_of_dvd_left hq.1 p, hc.mul_dvd_of_dvd_of_dvd hq.2
      ((Nat.dvd_of_mem_primeFactors hp).trans (Nat.dvd_lcm_right ..))⟩
  have ht (x : ℚ) (hx : keep x.den) (h : ∀ p ∈ D.primeFactors, p ∣ x.den) :
      ‖rationalPrimeSum m x‖ ≤ A * width N x.den := by
    have sub : D.primeFactors ⊆ x.den.primeFactors := fun p hp =>
      Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, h p hp, x.pos.ne'⟩
    have hd : D ∣ x.den := by
      have hprod := (prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) sub).trans (Nat.prod_primeFactors_dvd x.den)
      rwa [Nat.prod_primeFactors_of_squarefree hD] at hprod
    exact test x (Nat.dvd_antisymm hx.2 (Nat.lcm_dvd hx.1 hd))
  have hh := finite_prime_lift_within hn hm D.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp)
    keep closed A hA ht r ⟨dvd_refl _, Nat.dvd_lcm_left ..⟩
  simpa only [Nat.prod_primeFactors_of_squarefree hD] using hh

end SquarefreeMangoldtLift

theorem Conjectures.Cuts.Taskb0cd390eaf00f007debb1b65 : (have x1 : ℕ → ℚ → ℂ := fun (x1 : ℕ) (x2 : ℚ) => ∑ x3 ∈ Finset.range x1, ↑(ArithmeticFunction.vonMangoldt x3) * Complex.exp (↑((2 : ℝ) * Real.pi * ↑x3 * ↑x2) * Complex.I); have x2 : ℕ → ℕ → ℝ := fun (x2 x3 : ℕ) => ↑x2 / √↑x3 + √(↑x2 * ↑x3); ∀ (x3 x4 : ℕ), (2 : ℕ) ≤ x3 → x4 ≤ x3 → ∀ (x7 : ℕ), Squarefree x7 → ∀ (x9 : ℚ) (x10 : ℝ), (1 : ℝ) ≤ x10 → (∀ (x12 : ℚ), x12.den = x9.den.lcm x7 → ‖x1 x4 x12‖ ≤ x10 * x2 x3 x12.den) → ‖x1 x4 x9‖ ≤ ↑x7 ^ (3 : ℕ) * x10 * x2 x3 x9.den) := by
  dsimp only
  intro N m hn hm D hD r A hA ht
  exact SquarefreeMangoldtLift.lift_from_one_denominator hn hm hD r A hA ht
