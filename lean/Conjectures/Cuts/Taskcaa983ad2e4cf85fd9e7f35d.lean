import Mathlib
import Conjectures.Cuts.Refute381823bab84c203ff962aeb2

namespace BuchstabCount30

open Finset

noncomputable def z (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
def r (n : ℕ) : ℕ := n.sqrt
noncomputable def P (n : ℕ) : Finset ℕ := (Ioc (z n) (r n)).filter Nat.Prime
noncomputable def R (n y : ℕ) : ℕ := ((Icc 1 y).filter (fun u => z n < u.minFac)).card

private def tail (a b : ℕ) : Finset ℕ := b.primesLE \ a.primesLE

private theorem mem_tail {a b p : ℕ} :
    p ∈ tail a b ↔ p.Prime ∧ a < p ∧ p ≤ b := by
  simp only [tail, mem_sdiff, Nat.mem_primesLE]
  grind

private theorem card_tail (a b : ℕ) : (tail a b).card = b.primeCounting - a.primeCounting := by
  by_cases h : a ≤ b
  · rw [tail, card_sdiff_of_subset (Nat.primesLE_mono h), Nat.primesLE_card_eq_primeCounting,
      Nat.primesLE_card_eq_primeCounting]
  · have hba : b ≤ a := by omega
    rw [tail, sdiff_eq_empty_iff_subset.mpr (Nat.primesLE_mono hba), card_empty,
      Nat.sub_eq_zero_of_le (Nat.monotone_primeCounting hba)]

private theorem cube_lt {n p : ℕ} (h : z n < p) : n < p ^ 3 := by
  have hroot : (n : ℝ) ^ (1 / 3 : ℝ) < (p : ℝ) :=
    (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast h)
  have hc := pow_lt_pow_left₀ hroot (by positivity) (by decide : (3 : ℕ) ≠ 0)
  have he := Real.rpow_inv_natCast_pow (by positivity : (0 : ℝ) ≤ n) (by decide : (3 : ℕ) ≠ 0)
  norm_num only [Nat.cast_ofNat] at he
  rw [he] at hc
  exact_mod_cast hc

private theorem min_product {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≤ q) :
    (p*q).minFac = p := by
  have hne : p*q ≠ 1 := by nlinarith [hp.two_le, hq.two_le, Nat.mul_le_mul_right q hp.two_le]
  have hm := Nat.minFac_prime hne
  apply le_antisymm (Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p q))
  rcases hm.dvd_mul.mp (Nat.minFac_dvd (p*q)) with h | h
  · rcases hp.eq_one_or_self_of_dvd _ h with h | h
    · exact False.elim (hm.ne_one h)
    · omega
  · rcases hq.eq_one_or_self_of_dvd _ h with h | h
    · exact False.elim (hm.ne_one h)
    · omega

private theorem quotient_prime {n u : ℕ} (hu : 0 < u) (hun : u ≤ n) (hu1 : u ≠ 1)
    (hz : z n < u.minFac) (hnp : ¬ u.Prime) : (u / u.minFac).Prime := by
  let p := u.minFac
  let q := u / p
  have hp : p.Prime := Nat.minFac_prime hu1
  have hpq : p ≤ q := Nat.minFac_le_div hu hnp
  have hmul : p * q = u := Nat.mul_div_cancel' (Nat.minFac_dvd u)
  have hq : 2 ≤ q := hp.two_le.trans hpq
  by_contra hcomp
  change ¬q.Prime at hcomp
  have hsmall := Nat.minFac_sq_le_self (by omega : 0 < q) hcomp
  have hqd : q.minFac ∣ u := by
    rw [← hmul]
    exact (Nat.minFac_dvd q).trans (dvd_mul_left q p)
  have hmin : p ≤ q.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : q ≠ 1)).two_le hqd
  have hsq : p^2 ≤ q := (Nat.pow_le_pow_left hmin 2).trans hsmall
  have hc : p^3 ≤ u := calc
    p^3 = p * p^2 := by ring
    _ ≤ p*q := Nat.mul_le_mul_left p hsq
    _ = u := hmul
  exact (cube_lt hz).not_ge (hc.trans hun)

theorem count_eq (n y : ℕ) (hn : 8 ≤ n) (_hzy : z n ≤ y) (hyn : y ≤ n) :
    R n y = y.primeCounting - (z n).primeCounting +
      ∑ p ∈ P n, ((y / p).primeCounting - (p - 1).primeCounting) := by
  let A := (Icc 1 y).filter (fun u => z n < u.minFac)
  have hz1 : 1 ≤ z n := (Nat.one_le_floor_iff _).mpr (Real.one_le_rpow
    (by exact_mod_cast (by omega : 1 ≤ n)) (by positivity))
  have hA : A.filter Nat.Prime = tail (z n) y := by
    ext u
    simp only [A, mem_filter, mem_Icc, mem_tail]
    constructor
    · rintro ⟨⟨hu, hz⟩, hp⟩
      exact ⟨hp, hp.minFac_eq ▸ hz, hu.2⟩
    · rintro ⟨hp, hz, hu⟩
      exact ⟨⟨⟨hp.one_le, hu⟩, hp.minFac_eq.symm ▸ hz⟩, hp⟩
  let C := A.filter (fun u => ¬ u.Prime)
  let T := (P n).sigma (fun p => tail (p-1) (y/p))
  have hbij : C.card = T.card := by
    apply card_nbij' (fun u => ⟨u.minFac, u / u.minFac⟩) (fun t => t.1 * t.2)
    · intro u h
      have hnp := (mem_filter.mp h).2
      obtain ⟨huI, hz⟩ := mem_filter.mp ((mem_filter.mp h).1)
      have hu := mem_Icc.mp huI
      have hu1 : u ≠ 1 := by intro he; subst u; simp at hz; omega
      have hp := Nat.minFac_prime hu1
      have hq := quotient_prime (by omega : 0 < u) (hu.2.trans hyn) hu1 hz hnp
      have horder := Nat.minFac_le_div (by omega : 0 < u) hnp
      apply mem_sigma.mpr
      refine ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hz, Nat.le_sqrt'.mpr ((Nat.minFac_sq_le_self (by omega) hnp).trans (hu.2.trans hyn))⟩, hp⟩, ?_⟩
      exact mem_tail.mpr ⟨hq, by change u.minFac - 1 < u / u.minFac; have := hp.two_le; omega,
        Nat.div_le_div_right hu.2⟩
    · rintro ⟨p, q⟩ h
      obtain ⟨hp, hq⟩ := mem_sigma.mp h
      obtain ⟨hpI, hp⟩ := mem_filter.mp hp
      obtain ⟨hz, _⟩ := mem_Ioc.mp hpI
      obtain ⟨hq, hpq, hyq⟩ := mem_tail.mp hq
      change p - 1 < q at hpq
      have hord : p ≤ q := by omega
      have hprod : p*q ≤ y := by
        simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le hp.pos).mp hyq
      apply mem_filter.mpr
      refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hp.pos hq.pos, hprod⟩, ?_⟩, ?_⟩
      · simpa only [min_product hp hq hord] using hz
      · simp [Nat.prime_mul_iff, hp.ne_one, hq.ne_one]
    · intro u _
      exact Nat.mul_div_cancel' (Nat.minFac_dvd u)
    · rintro ⟨p, q⟩ h
      obtain ⟨hp, hq⟩ := mem_sigma.mp h
      have hpp := (mem_filter.mp hp).2
      obtain ⟨hqp, hpq, _⟩ := mem_tail.mp hq
      change p - 1 < q at hpq
      have ho : p ≤ q := by omega
      simp [min_product hpp hqp ho, Nat.mul_div_cancel_left q hpp.pos]
  have hpart := card_filter_add_card_filter_not (s := A) Nat.Prime
  change (A.filter Nat.Prime).card + C.card = R n y at hpart
  rw [hA, card_tail, hbij] at hpart
  simpa only [T, card_sigma, card_tail] using hpart.symm

theorem count_bounds (n y : ℕ) (hn : 8 ≤ n) (hzy : z n ≤ y) (hyn : y ≤ n) :
    R n y ≤ y.primeCounting + ∑ p ∈ P n, (y / p).primeCounting ∧
    y.primeCounting + (∑ p ∈ P n, (y / p).primeCounting) ≤
      R n y + (z n).primeCounting + (r n).primeCounting ^ 2 := by
  rw [count_eq n y hn hzy hyn]
  constructor
  · exact Nat.add_le_add (Nat.sub_le _ _) (sum_le_sum (fun _ _ => Nat.sub_le _ _))
  · have hcard : (P n).card ≤ (r n).primeCounting := by
      rw [← Nat.primesLE_card_eq_primeCounting]
      apply card_le_card
      intro p hp
      obtain ⟨hpi, hpp⟩ := mem_filter.mp hp
      exact Nat.mem_primesLE.mpr ⟨(mem_Ioc.mp hpi).2, hpp⟩
    have h₂ : (P n).card * (r n).primeCounting ≤ (r n).primeCounting^2 := by
      simpa only [pow_two] using Nat.mul_le_mul_right (r n).primeCounting hcard
    have he : (∑ p ∈ P n, (y / p).primeCounting) ≤
        (∑ p ∈ P n, ((y/p).primeCounting - (p-1).primeCounting)) + (r n).primeCounting^2 := by
      calc
        _ ≤ ∑ p ∈ P n, (((y/p).primeCounting - (p-1).primeCounting) + (r n).primeCounting) := by
          apply sum_le_sum
          intro p hp
          have hpr := (mem_Ioc.mp (mem_filter.mp hp).1).2
          have hpi := Nat.monotone_primeCounting (by omega : p-1 ≤ r n)
          omega
        _ ≤ _ := by
          rw [sum_add_distrib, sum_const, Nat.nsmul_eq_mul]
          exact Nat.add_le_add_left h₂ _
    omega

end BuchstabCount30

open Filter Finset MeasureTheory
open scoped Topology Interval

namespace BuchstabWeight30

private noncomputable def w (L t : ℝ) : ℝ := (L - Real.log t)⁻¹
private noncomputable def d (L t : ℝ) : ℝ := t⁻¹ / (L - Real.log t)^2
private noncomputable def prim (L c t : ℝ) : ℝ :=
  w L t * (Real.log t + c) + Real.log (L - Real.log t)

private theorem calc_w {L t : ℝ} (ht : 0 < t) (hL : Real.log t < L) :
    HasDerivAt (w L) (d L t) t := by
  have h := (((Real.hasDerivAt_log ht.ne').const_sub L).inv (sub_pos.mpr hL).ne')
  convert h using 1 <;> first | rfl | (dsimp [w, d]; ring)

private theorem calc_prim {L c t : ℝ} (ht : 0 < t) (hL : Real.log t < L) :
    HasDerivAt (prim L c) (d L t * (Real.log t + c)) t := by
  have hlog := Real.hasDerivAt_log ht.ne'
  have h := ((calc_w ht hL).mul (hlog.add_const c)).add
    ((hlog.const_sub L).log (sub_pos.mpr hL).ne')
  convert h using 1 <;> first | rfl | (dsimp [prim, w, d]; simp only [div_eq_mul_inv, neg_mul]; ring)

private theorem abel_bound (c : ℕ → ℝ) (L a b C : ℝ) (ha : 1 ≤ a) (hab : a ≤ b)
    (hb : Real.log b < L)
    (hC : ∀ t ∈ Set.Icc a b, |(∑ k ∈ Icc 0 ⌊t⌋₊, c k) - Real.log t| ≤ C) :
    |(∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, w L k * c k) -
        (Real.log (L - Real.log a) - Real.log (L - Real.log b))| ≤ 2 * C * w L b := by
  have ht (t : ℝ) (h : t ∈ Set.Icc a b) : 0 < t := lt_of_lt_of_le zero_lt_one (ha.trans h.1)
  have hL (t : ℝ) (h : t ∈ Set.Icc a b) : Real.log t < L :=
    (Real.log_le_log (ht t h) h.2).trans_lt hb
  have hd : ContinuousOn (d L) (Set.Icc a b) := by
    change ContinuousOn (fun t : ℝ => t⁻¹ / (L - Real.log t)^2) _
    apply ContinuousOn.div
    · exact continuousOn_id.inv₀ (fun t h => (ht t h).ne')
    · exact (continuousOn_const.sub (Real.continuousOn_log.mono (fun t h => (ht t h).ne'))).pow 2
    · exact fun t h => pow_ne_zero 2 (sub_pos.mpr (hL t h)).ne'
  have heqd : Set.EqOn (deriv (w L)) (d L) (Set.Icc a b) := fun t h => (calc_w (ht t h) (hL t h)).deriv
  have hderI : IntegrableOn (deriv (w L)) (Set.Icc a b) volume := (hd.congr heqd).integrableOn_Icc
  have hAb := sum_mul_eq_sub_sub_integral_mul c (f := w L) (zero_le_one.trans ha) hab
    (fun t h => (calc_w (ht t h) (hL t h)).differentiableAt) hderI
  rw [← intervalIntegral.integral_of_le hab] at hAb
  let A := fun t : ℝ => ∑ k ∈ Icc 0 ⌊t⌋₊, c k
  let J := ∫ t in a..b, deriv (w L) t * A t
  have hiJ : IntervalIntegrable (fun t => deriv (w L) t * A t) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (integrableOn_mul_sum_Icc c (zero_le_one.trans ha) hderI)
  have hj (v : ℝ) : IntervalIntegrable (fun t => d L t * (Real.log t + v)) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr ((hd.mul
      ((Real.continuousOn_log.mono fun t h => (ht t h).ne').add continuousOn_const)).integrableOn_Icc)
  have eval (v : ℝ) : (∫ t in a..b, d L t * (Real.log t + v)) = prim L v b - prim L v a := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (hj v)
    intro t h
    rw [Set.uIcc_of_le hab] at h
    exact calc_prim (ht t h) (hL t h)
  have il : prim L (-C) b - prim L (-C) a ≤ J := by
    rw [← eval]
    apply intervalIntegral.integral_mono_on hab (hj _) hiJ
    intro t h
    rw [heqd h]
    apply mul_le_mul_of_nonneg_left _ (div_nonneg (inv_nonneg.mpr (ht t h).le) (sq_nonneg _))
    have H := (abs_le.mp (hC t h)).1
    dsimp [A]; linarith
  have iu : J ≤ prim L C b - prim L C a := by
    rw [← eval]
    apply intervalIntegral.integral_mono_on hab hiJ (hj _)
    intro t h
    rw [heqd h]
    apply mul_le_mul_of_nonneg_left _ (div_nonneg (inv_nonneg.mpr (ht t h).le) (sq_nonneg _))
    have H := (abs_le.mp (hC t h)).2
    dsimp [A]; linarith
  have endpts (t : ℝ) (h : t ∈ Set.Icc a b) :
      w L t * (Real.log t - C) ≤ w L t * A t ∧ w L t * A t ≤ w L t * (Real.log t + C) := by
    have H := abs_le.mp (hC t h)
    have hw : 0 ≤ w L t := inv_nonneg.mpr (sub_pos.mpr (hL t h)).le
    constructor <;> apply mul_le_mul_of_nonneg_left _ hw <;> dsimp [A] <;> linarith
  obtain ⟨ha₁,ha₂⟩ := endpts a ⟨le_rfl,hab⟩
  obtain ⟨hb₁,hb₂⟩ := endpts b ⟨hab,le_rfl⟩
  change _ = w L b * A b - w L a * A a - J at hAb
  rw [hAb, abs_le]
  dsimp only [prim] at iu il
  constructor <;> linarith only [ha₁,ha₂,hb₁,hb₂,iu,il]

private noncomputable def cfun (k : ℕ) : ℝ :=
  if k.Prime then Real.log k / k else 0

private theorem csum (t : ℝ) :
    (∑ k ∈ Icc 0 ⌊t⌋₊, cfun k) = Real.log t + Mertens.E₁p t := by
  rw [← Mertens.sum_log_prime_div_eq, sum_filter]
  rw [← add_sum_Ioc_eq_sum_Icc (f := cfun) (Nat.zero_le _)]
  simp [cfun]

private noncomputable def lo (n : ℕ) : ℝ := (n : ℝ) ^ (1/3 : ℝ)
private noncomputable def hi (n : ℕ) : ℝ := (n : ℝ) ^ (1/2 : ℝ)
noncomputable def P (n : ℕ) : Finset ℕ := (Ioc ⌊lo n⌋₊ (Nat.sqrt n)).filter Nat.Prime

private theorem band (n : ℕ) : P n = (Ioc ⌊lo n⌋₊ ⌊hi n⌋₊).filter Nat.Prime := by
  rw [hi, ← Real.sqrt_eq_rpow, Real.nat_floor_real_sqrt_eq_nat_sqrt]
  rfl

private theorem ends {n : ℕ} (hn : 1 < n) :
    1 ≤ lo n ∧ lo n ≤ hi n ∧ Real.log (lo n) = Real.log n / 3 ∧
      Real.log (hi n) = Real.log n / 2 := by
  have h : (1:ℝ) < n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := zero_lt_one.trans h
  refine ⟨Real.one_le_rpow h.le (by norm_num), Real.rpow_le_rpow_of_exponent_le h.le (by norm_num), ?_, ?_⟩
  · rw [lo,Real.log_rpow hp]; ring
  · rw [hi,Real.log_rpow hp]; ring

private theorem reciprocal {n : ℕ} (hn : 1 < n) :
    (∑ p ∈ P n, (1:ℝ)/p) = Real.log (3/2:ℝ) + Mertens.E₂p (hi n) - Mertens.E₂p (lo n) := by
  obtain ⟨ha,hab,ea,eb⟩ := ends hn
  have hN : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast hn)
  have cut : ((Ioc 0 ⌊hi n⌋₊).filter Nat.Prime) =
      ((Ioc 0 ⌊lo n⌋₊).filter Nat.Prime) ∪ ((Ioc ⌊lo n⌋₊ ⌊hi n⌋₊).filter Nat.Prime) := by
    rw [← filter_union, Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) (Nat.floor_le_floor hab)]
  have disj : Disjoint ((Ioc 0 ⌊lo n⌋₊).filter Nat.Prime) ((Ioc ⌊lo n⌋₊ ⌊hi n⌋₊).filter Nat.Prime) := by
    rw [Finset.disjoint_left]; intro p h₁ h₂
    exact (not_lt_of_ge (mem_Ioc.mp (mem_filter.mp h₁).1).2) (mem_Ioc.mp (mem_filter.mp h₂).1).1
  have e := Mertens.sum_prime_div_eq (hi n)
  rw [cut,sum_union disj, ← band n, Mertens.sum_prime_div_eq (lo n),ea,eb] at e
  have l : Real.log (Real.log n / 2) - Real.log (Real.log n / 3) = Real.log (3/2:ℝ) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    congr 1
    field_simp
  linarith

private theorem cband {n : ℕ} (hn : 1 < n) (C : ℝ) (hC : ∀ t ≥ 1, |Mertens.E₁p t| ≤ C) :
    |(∑ p ∈ P n, w (Real.log n) p * (Real.log p / p)) - Real.log (4/3:ℝ)| ≤
      4 * C / Real.log n := by
  obtain ⟨ha,hab,ea,eb⟩ := ends hn
  have hN : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast hn)
  have h := abel_bound cfun (Real.log n) (lo n) (hi n) C ha hab (by linarith) (by
    intro t ht; rw [csum, add_sub_cancel_left]; exact hC t (ha.trans ht.1))
  have eq : (∑ k ∈ Ioc ⌊lo n⌋₊ ⌊hi n⌋₊, w (Real.log n) k * cfun k) =
      ∑ k ∈ P n, w (Real.log n) k * (Real.log k / k) := by
    rw [band, sum_filter]
    apply sum_congr rfl
    intro k hk
    by_cases hp : k.Prime <;> simp [cfun,hp]
  rw [eq,ea,eb] at h
  have a : Real.log (Real.log n - Real.log n / 3) - Real.log (Real.log n - Real.log n / 2) =
      Real.log (4/3:ℝ) := by
    rw [← Real.log_div (by linarith) (by linarith)]
    congr 1
    apply (div_eq_iff (by linarith : Real.log n - Real.log n / 2 ≠ 0)).mpr
    ring
  rw [a] at h
  have we : w (Real.log n) (hi n) = 2 / Real.log n := by
    rw [w,eb]; field_simp; ring
  rw [we] at h
  convert h using 1; ring

theorem weight_limit : Tendsto
    (fun n : ℕ => ∑ p ∈ P n, Real.log n / ((p:ℝ)*Real.log ((n:ℝ)/p)))
    atTop (𝓝 (Real.log 2)) := by
  obtain ⟨C,hC₀,hC⟩ := Mertens.E₁p.bounded
  have elo : Tendsto lo atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp tendsto_natCast_atTop_atTop
  have ehi : Tendsto hi atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp tendsto_natCast_atTop_atTop
  have err := (Asymptotics.isLittleO_one_iff ℝ).mp Mertens.E₂p.bound'
  have hrec : Tendsto (fun n : ℕ => ∑ p ∈ P n, (1:ℝ)/p) atTop (𝓝 (Real.log (3/2:ℝ))) := by
    have h := ((tendsto_const_nhds (x:=Real.log (3/2:ℝ))).add (err.comp ehi)).sub (err.comp elo)
    simp only [add_zero,sub_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 1] with n hn
    exact (reciprocal hn).symm
  have mag : Tendsto (fun n : ℕ => 4 * C / Real.log n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hc : Tendsto (fun n : ℕ => ∑ p ∈ P n, w (Real.log n) p * (Real.log p / p)) atTop
      (𝓝 (Real.log (4/3:ℝ))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.mp (mag.eventually_lt_const hε)
    refine ⟨max 2 N, fun n hn => ?_⟩
    rw [Real.dist_eq]
    exact (cband (by omega : 1<n) C hC).trans_lt (hN n (by omega))
  have h := hrec.add hc
  have hh : Real.log (3/2:ℝ) + Real.log (4/3:ℝ) = Real.log 2 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  rw [hh] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 1] with n hn
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  obtain ⟨hk,hp'⟩ := mem_filter.mp ((band n) ▸ hp)
  have pp : (0:ℝ)<p := by exact_mod_cast hp'.pos
  have np : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  have pn := (Nat.le_floor_iff (by have := ends hn; linarith : 0 ≤ hi n)).mp (mem_Ioc.mp hk).2
  have H := Real.log_le_log pp pn
  have hnlog : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast hn)
  rw [(ends hn).2.2.2] at H
  have nz : Real.log n - Real.log p ≠ 0 := by linarith
  rw [w,Real.log_div np.ne' pp.ne']
  field_simp
  ring
end BuchstabWeight30

open Filter Asymptotics Topology Finset

namespace BuchstabPNT30

noncomputable def P (n : ℕ) : Finset ℕ :=
  (Ioc ⌊(n:ℝ)^(1/3:ℝ)⌋₊ n.sqrt).filter Nat.Prime

noncomputable def weight (n p : ℕ) : ℝ :=
  Real.log n / ((p:ℝ)*Real.log ((n:ℝ)/p))

-- 固定正伸缩之后，将素数计数恢复到原变量的对数尺度。
theorem scaled_pnt (c : ℝ) (hc : 0<c) :
    Tendsto (fun t : ℝ => (⌊c*t⌋₊.primeCounting:ℝ)*Real.log t/t) atTop (𝓝 c) := by
  have h := Nat.isEquivalent_primeCounting
  rw [isEquivalent_iff_tendsto_one (by
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    exact div_ne_zero (by linarith) (Real.log_pos hx).ne')] at h
  have h1 := h.comp (tendsto_id.const_mul_atTop hc)
  have h0 : Tendsto (fun t : ℝ => Real.log c / Real.log t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have h2 : Tendsto (fun t : ℝ => (1+Real.log c / Real.log t)⁻¹) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x:= (1:ℝ))).add h0).inv₀ (by norm_num)
  have h3 := (h1.mul h2).mul_const c
  simp only [one_mul] at h3
  apply h3.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (tendsto_id.const_mul_atTop hc).eventually_gt_atTop 1] with t ht hct
  change (⌊c*t⌋₊.primeCounting:ℝ) / (c*t/Real.log (c*t)) * (1+Real.log c/Real.log t)⁻¹ * c = _
  have ht' := Real.log_pos ht
  have hct' : 0 < Real.log c + Real.log t := by
    rw [←Real.log_mul hc.ne' (by linarith : t≠0)]
    exact Real.log_pos hct
  rw [Real.log_mul hc.ne' (by linarith : t≠0)]
  rw [show 1+Real.log c/Real.log t = (Real.log c+Real.log t)/Real.log t by field_simp; ring]
  field_simp [hct'.ne',ht'.ne',hc.ne',show t≠0 by linarith]

theorem single_pnt (c : ℝ) (hc : 0<c) :
    Tendsto (fun n : ℕ => (⌊c*(n:ℝ)⌋₊.primeCounting:ℝ)*Real.log n/n) atTop (𝓝 c) :=
  (scaled_pnt c hc).comp tendsto_natCast_atTop_atTop

private theorem sqrt_le_ratio (n p : ℕ) (hp : p ∈ P n) :
    Real.sqrt (n:ℝ) ≤ (n:ℝ)/p := by
  obtain ⟨hab,hprime⟩ := Finset.mem_filter.mp hp
  have hps := (Finset.mem_Ioc.mp hab).2
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hprime.pos
  apply (le_div_iff₀ hp').mpr
  calc
    Real.sqrt (n:ℝ) * (p:ℝ) ≤ Real.sqrt (n:ℝ) * Real.sqrt (n:ℝ) := by
      gcongr
      apply (Real.le_sqrt (by positivity) (by positivity)).mpr
      rw [sq]
      exact_mod_cast (Nat.le_sqrt.mp hps : p*p ≤ n)
    _ = _ := Real.mul_self_sqrt (by positivity)

theorem sum_pnt (c : ℝ) (hc : 0<c)
    (hw : Tendsto (fun n => ∑ p ∈ P n, weight n p) atTop (𝓝 (Real.log 2))) :
    Tendsto (fun n : ℕ =>
      (∑ p ∈ P n, ((⌊c*(n:ℝ)⌋₊ / p).primeCounting:ℝ))*Real.log n/n)
      atTop (𝓝 (c * Real.log 2)) := by
  let F := fun t : ℝ => (⌊c*t⌋₊.primeCounting:ℝ)*Real.log t/t
  let diff := fun n : ℕ => ∑ p ∈ P n, (F ((n:ℝ)/p)-c)*weight n p
  have hd : Tendsto diff atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hK : 0 < Real.log 2 + 1 := by positivity
    have hd0 : 0 < ε/(2*(Real.log 2 + 1)) := by positivity
    obtain ⟨T,hT⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 (scaled_pnt c hc) _ hd0)
    have hs := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
    filter_upwards [hs.eventually_ge_atTop T,hs.eventually_gt_atTop 1,
      hw.eventually_lt_const (show Real.log 2 < Real.log 2 + 1 by linarith)] with n hn hn1 hW
    have ratio (p : ℕ) (hp : p ∈ P n) := sqrt_le_ratio n p hp
    have point (p : ℕ) (hp : p ∈ P n) :
        |F ((n:ℝ)/p)-c| ≤ ε/(2*(Real.log 2+1)) := by
      simpa only [Real.dist_eq, F] using (hT _ (hn.trans (ratio p hp))).le
    rw [Real.dist_eq,sub_zero]
    calc
      |diff n| ≤ ∑ p ∈ P n, |(F ((n:ℝ)/p)-c)*weight n p| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ P n, (ε/(2*(Real.log 2+1))) * weight n p := by
        apply Finset.sum_le_sum
        intro p hp
        have hw0 : 0 ≤ weight n p := by
          dsimp [weight]
          exact div_nonneg (Real.log_natCast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Real.log_pos (hn1.trans_le (ratio p hp))).le)
        rw [abs_mul,abs_of_nonneg hw0]
        exact mul_le_mul_of_nonneg_right (point p hp) hw0
      _ = ε/(2*(Real.log 2+1)) * (∑ p ∈ P n, weight n p) := (Finset.mul_sum ..).symm
      _ ≤ ε/(2*(Real.log 2+1)) * (Real.log 2+1) := mul_le_mul_of_nonneg_left hW.le hd0.le
      _ < ε := by field_simp; linarith
  have hcomb := hd.add (hw.const_mul c)
  rw [zero_add] at hcomb
  apply hcomb.congr'
  filter_upwards [(Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_gt_atTop 1,
    eventually_gt_atTop (0:ℕ)] with n hn hn0
  rw [Finset.mul_sum,Finset.sum_mul,Finset.sum_div]
  unfold diff
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  have hpr := (Finset.mem_filter.mp hp).2
  have hpp : 0 < (p:ℝ) := Nat.cast_pos.mpr hpr.pos
  have hnp := Real.log_pos (hn.trans_le (sqrt_le_ratio n p hp))
  have hnr : 0 < (n:ℝ) := Nat.cast_pos.mpr hn0
  simp only [F,weight,show c*((n:ℝ)/p) = (c*n)/p by ring,Nat.floor_div_natCast]
  field_simp
  ring

theorem sqrt_square_small :
    Tendsto (fun n : ℕ => (n.sqrt.primeCounting:ℝ)^2 * Real.log n/n) atTop (𝓝 0) := by
  have h := (scaled_pnt 1 (by norm_num)).comp
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have hl : Tendsto (fun n : ℕ => (4:ℝ) / Real.log n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have ht := (h.pow 2).mul hl
  rw [mul_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
  have hn' : (1:ℝ)<n := by exact_mod_cast hn
  have hz : (0:ℝ)<n := by linarith
  have ls := Real.log_pos hn'
  have hs := Real.sq_sqrt hz.le
  simp only [Function.comp_apply,one_mul,Real.nat_floor_real_sqrt_eq_nat_sqrt,Real.log_sqrt hz.le]
  field_simp
  ring_nf
  simp only [hs]

theorem count_error :
    Tendsto (fun n : ℕ =>
      ((n.sqrt.primeCounting:ℝ)^2 + (⌊(n:ℝ)^(1/3:ℝ)⌋₊.primeCounting:ℝ)) * Real.log n/n)
      atTop (𝓝 0) := by
  apply squeeze_zero' _ _ (by simpa using sqrt_square_small.const_mul 2)
  · exact Filter.Eventually.of_forall (fun n => div_nonneg (mul_nonneg (by positivity) (Real.log_natCast_nonneg _)) (Nat.cast_nonneg n))
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hz : ⌊(n:ℝ)^(1/3:ℝ)⌋₊ ≤ n.sqrt := by
      rw [←Real.nat_floor_real_sqrt_eq_nat_sqrt,Real.sqrt_eq_rpow]
      exact Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn' (by norm_num))
    have hq : ⌊(n:ℝ)^(1/3:ℝ)⌋₊.primeCounting ≤ n.sqrt.primeCounting^2 :=
      (Nat.monotone_primeCounting hz).trans (Nat.le_self_pow (by decide) _)
    have hr : (⌊(n:ℝ)^(1/3:ℝ)⌋₊.primeCounting:ℝ) ≤ (n.sqrt.primeCounting:ℝ)^2 := by exact_mod_cast hq
    calc
      _ ≤ ((n.sqrt.primeCounting:ℝ)^2 + (n.sqrt.primeCounting:ℝ)^2)*Real.log n/n :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (add_le_add_right hr _) (Real.log_natCast_nonneg _)) (Nat.cast_nonneg _)
      _ = 2*((n.sqrt.primeCounting:ℝ)^2 * Real.log n/n) := by ring

-- 整数计数的两侧估计经对数归一化后具有同一极限。
theorem counting_limit (R : ℕ → ℕ → ℕ)
    (hbound : ∀ n y : ℕ, 8 ≤ n → ⌊(n:ℝ)^(1/3:ℝ)⌋₊ ≤ y → y ≤ n →
      R n y ≤ y.primeCounting + ∑ p ∈ P n, (y/p).primeCounting ∧
      y.primeCounting + (∑ p ∈ P n, (y/p).primeCounting) ≤
        R n y + ⌊(n:ℝ)^(1/3:ℝ)⌋₊.primeCounting + n.sqrt.primeCounting^2)
    (hw : Tendsto (fun n => ∑ p ∈ P n, weight n p) atTop (𝓝 (Real.log 2))) :
    ∀ c : ℝ, 0<c → c≤1 → Tendsto
      (fun n : ℕ => (R n ⌊c*(n:ℝ)⌋₊:ℝ)*(Real.log n/n))
      atTop (𝓝 (c*(1+Real.log 2))) := by
  intro c hc hc1
  let y := fun n : ℕ => ⌊c*(n:ℝ)⌋₊
  let A := fun n : ℕ => ((y n).primeCounting:ℝ) + ∑ p ∈ P n, (((y n)/p).primeCounting:ℝ)
  let E := fun n : ℕ => (n.sqrt.primeCounting:ℝ)^2 + (⌊(n:ℝ)^(1/3:ℝ)⌋₊.primeCounting:ℝ)
  let w := fun n : ℕ => Real.log n/n
  have hA : Tendsto (fun n => A n*w n) atTop (𝓝 (c*(1+Real.log 2))) := by
    convert (single_pnt c hc).add (sum_pnt c hc hw) using 1
    · ext n; dsimp [A,w,y]; ring
    · ring_nf
  have hE : Tendsto (fun n => E n*w n) atTop (𝓝 0) := by
    simpa only [E,w,mul_div_assoc] using count_error
  have hg : ∀ᶠ n : ℕ in atTop,
      (R n (y n):ℝ) ≤ A n ∧ A n ≤ (R n (y n):ℝ)+E n := by
    have hs := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
    filter_upwards [eventually_ge_atTop (8:ℕ),hs.eventually_ge_atTop (1/c)] with n hn ht
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1≤n by omega)
    have hn0 : (0:ℝ) ≤ n := by positivity
    have hsc : 1 ≤ Real.sqrt (n:ℝ)*c := (div_le_iff₀ hc).mp ht
    have hzy : ⌊(n:ℝ)^(1/3:ℝ)⌋₊ ≤ y n := by
      apply Nat.floor_mono
      calc
        (n:ℝ)^(1/3:ℝ) ≤ Real.sqrt n := by rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
        _ = 1*Real.sqrt n := (one_mul _).symm
        _ ≤ (Real.sqrt n*c)*Real.sqrt n := mul_le_mul_of_nonneg_right hsc (Real.sqrt_nonneg _)
        _ = c*n := by rw [mul_right_comm,Real.mul_self_sqrt hn0,mul_comm]
    have hyn : y n ≤ n := Nat.floor_le_of_le (by simpa using mul_le_mul_of_nonneg_right hc1 hn0)
    obtain ⟨h1,h2⟩ := hbound n (y n) hn hzy hyn
    dsimp only [A,E]
    constructor
    · exact_mod_cast h1
    · rw [add_comm ((n.sqrt.primeCounting:ℝ)^2) _, ← add_assoc]
      exact_mod_cast h2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hA.sub hE) hA
  · filter_upwards [hg] with n hn
    change A n*w n-E n*w n ≤ (R n (y n):ℝ)*w n
    rw [←sub_mul]
    exact mul_le_mul_of_nonneg_right (by linarith only [hn.2]) (div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))
  · filter_upwards [hg] with n hn
    exact mul_le_mul_of_nonneg_right hn.1 (div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))

end BuchstabPNT30

open Filter Finset Asymptotics
open scoped Topology

namespace BuchstabCentral30

noncomputable def cutRoot (n : ℕ) : ℕ := ⌊(n:ℝ)^(1/3:ℝ)⌋₊
def interval (n : ℕ) := Finset.Icc ((n+2)/3) (2*n/3)
noncomputable def upto (n y : ℕ) := ((Finset.Icc 1 y).filter (fun u => cutRoot n < u.minFac)).card
noncomputable def central (n : ℕ) := ((interval n).filter (fun u => cutRoot n < u.minFac)).card
noncomputable def density (n : ℕ) : ℝ :=
  ∏ p ∈ (Finset.Icc 2 (cutRoot n)).filter Nat.Prime, (1-1/(p:ℝ))
noncomputable def unitScale (n : ℕ) : ℝ := Real.log n/n

private theorem edge (n : ℕ) (hn : 3 ≤ n) :
    upto n (2*n/3) ≤ central n + upto n (n/3) ∧
      central n + upto n (n/3) ≤ upto n (2*n/3) + 1 := by
  classical
  let A := (Finset.Icc 1 (n/3)).filter (fun u => cutRoot n < u.minFac)
  let B := (interval n).filter (fun u => cutRoot n < u.minFac)
  let H := (Finset.Icc 1 (2*n/3)).filter (fun u => cutRoot n < u.minFac)
  have hu : A ∪ B = H := by
    ext u
    simp only [A,B,H,interval,Finset.mem_union,Finset.mem_filter,Finset.mem_Icc]
    omega
  have hi : A ∩ B ⊆ {n/3} := by
    intro u hu
    simp only [A,B,interval,Finset.mem_inter,Finset.mem_filter,Finset.mem_Icc] at hu
    simpa using (show u=n/3 by omega)
  have hc := Finset.card_union_add_card_inter A B
  have hsmall := Finset.card_le_card hi
  simp only [Finset.card_singleton] at hsmall
  rw [hu] at hc
  change H.card ≤ B.card+A.card ∧ B.card+A.card ≤ H.card+1
  omega

private theorem scale_limit : Tendsto unitScale atTop (𝓝 0) := by
  exact Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop

private theorem third_floor (n : ℕ) :
    ⌊(1/3:ℝ)*n⌋₊ = n/3 ∧ ⌊(2/3:ℝ)*n⌋₊ = 2*n/3 := by
  constructor
  · rw [show (1/3:ℝ)*n=(n:ℝ)/(3:ℕ) by push_cast; ring, Nat.floor_div_natCast, Nat.floor_natCast]
  · rw [show (2/3:ℝ)*n=((2*n:ℕ):ℝ)/(3:ℕ) by push_cast; ring, Nat.floor_div_natCast, Nat.floor_natCast]

theorem mass_limit
    (h : ∀ c : ℝ, 0<c → c≤1 → Tendsto
      (fun n : ℕ => (upto n ⌊c*(n:ℝ)⌋₊ : ℝ) * unitScale n)
      atTop (𝓝 (c*(1+Real.log 2)))) :
    Tendsto (fun n : ℕ => (central n:ℝ)*unitScale n) atTop (𝓝 ((1+Real.log 2)/3)) := by
  have l := h (1/3) (by norm_num) (by norm_num)
  have u := h (2/3) (by norm_num) (by norm_num)
  simp_rw [(third_floor _).1] at l
  simp_rw [(third_floor _).2] at u
  have hmain := u.sub l
  rw [show (2/3:ℝ)*(1+Real.log 2)-1/3*(1+Real.log 2)=(1+Real.log 2)/3 by ring] at hmain
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hmain (by simpa using hmain.add scale_limit)
  · filter_upwards [eventually_ge_atTop (3:ℕ)] with n hn
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1≤n by omega)
    have hs : 0 ≤ unitScale n := div_nonneg (Real.log_nonneg hn1) (Nat.cast_nonneg _)
    have hnat := (edge n hn).1
    have hr : (upto n (2*n/3):ℝ) ≤ central n + upto n (n/3) := by exact_mod_cast hnat
    change _-_ ≤ _
    rw [← sub_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) hs
  · filter_upwards [eventually_ge_atTop (3:ℕ)] with n hn
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1≤n by omega)
    have hs : 0 ≤ unitScale n := div_nonneg (Real.log_nonneg hn1) (Nat.cast_nonneg _)
    have hnat := (edge n hn).2
    have hr : (central n:ℝ)+upto n (n/3) ≤ upto n (2*n/3)+1 := by exact_mod_cast hnat
    have hh := mul_le_mul_of_nonneg_right (by linarith : (central n:ℝ) ≤ upto n (2*n/3)-upto n (n/3)+1) hs
    simpa only [add_mul,sub_mul,one_mul] using hh

private theorem size_limit :
    Tendsto (fun n : ℕ => ((interval n).card:ℝ)/n) atTop (𝓝 (1/3:ℝ)) := by
  have hsmall : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hlim : Tendsto (fun _ : ℕ => (1/3:ℝ)) atTop (𝓝 (1/3:ℝ)) := tendsto_const_nhds
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hlim.sub hsmall)
    (by simpa using hlim.add hsmall)
  all_goals
    filter_upwards [eventually_ge_atTop (3:ℕ)] with n hn
    have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have hcount : n ≤ 3*(interval n).card+3 ∧ 3*(interval n).card ≤ n+3 := by
      simp only [interval,Nat.card_Icc]
      omega
    obtain ⟨hl,hr⟩ := hcount
    have hl' : (n:ℝ) ≤ 3*((interval n).card:ℝ)+3 := by exact_mod_cast hl
    have hr' : 3*((interval n).card:ℝ) ≤ n+3 := by exact_mod_cast hr
    field_simp
    linarith

private theorem sieve_limit :
    Tendsto (fun n : ℕ => density n * Real.log n) atTop
      (𝓝 (3*Real.exp (-Real.eulerMascheroniConstant))) := by
  let x := fun n : ℕ => (n:ℝ)^(1/3:ℝ)
  have hx : Tendsto x atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp tendsto_natCast_atTop_atTop
  have he : Tendsto (fun n => Mertens.E₃ (x n)) atTop (𝓝 0) :=
    ((isLittleO_one_iff ℝ).mp Mertens.E₃.bound').comp hx
  have h := he.rexp.const_mul (3*Real.exp (-Real.eulerMascheroniConstant))
  simp only [Real.exp_zero,mul_one] at h
  apply h.congr'
  filter_upwards [hx.eventually_gt_atTop 1,eventually_ge_atTop (2:ℕ)] with n hn hn2
  have hp : ((Finset.Icc 2 (cutRoot n)).filter Nat.Prime) =
      (Finset.Ioc 0 ⌊x n⌋₊).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter,Finset.mem_Icc,Finset.mem_Ioc,cutRoot,x]
    exact ⟨fun h => ⟨⟨by have := h.2.two_le; omega,h.1.2⟩,h.2⟩,
      fun h => ⟨⟨h.2.two_le,h.1.2⟩,h.2⟩⟩
  rw [density,hp,Mertens.prod_one_minus_div_prime_eq hn]
  have hl : Real.log (x n) = (1/3:ℝ)*Real.log n := Real.log_rpow (by positivity) _
  rw [hl]
  have hnlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1<n by omega))
  field_simp

theorem finish
    (h : ∀ c : ℝ, 0<c → c≤1 → Tendsto
      (fun n : ℕ => (upto n ⌊c*(n:ℝ)⌋₊ : ℝ) * unitScale n)
      atTop (𝓝 (c*(1+Real.log 2)))) :
    Tendsto (fun n : ℕ => (central n:ℝ)/((interval n).card * density n))
      atTop (𝓝 (Real.exp Real.eulerMascheroniConstant * (1+Real.log 2)/3)) := by
  have hd := size_limit.mul sieve_limit
  have div := (mass_limit h).div hd (by positivity)
  convert div.congr' ?_ using 1
  · rw [Real.exp_neg]
    field_simp
  · filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    have ha : (n:ℝ)≠0 := by positivity
    have hl := (Real.log_pos (by exact_mod_cast (show 1<n by omega) : (1:ℝ)<n)).ne'
    simp only [Pi.div_apply,unitScale]
    field_simp [ha,hl]

end BuchstabCentral30

theorem Conjectures.Cuts.Taskcaa983ad2e4cf85fd9e7f35d : have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → Finset ℕ := fun (x2 : ℕ) => Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x2); have x3 : ℕ → ℕ := fun (x3 : ℕ) => ⌊(↑x3 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x4 : ℕ → ℝ := fun (x4 : ℕ) => (↑{x5 ∈ x1 x4 | x3 x4 < x5.minFac}.card : ℝ) / ((↑(x1 x4).card : ℝ) * ∏ x5 ∈ x2 (x3 x4), ((1 : ℝ) - (1 : ℝ) / (↑x5 : ℝ))); Filter.Tendsto x4 Filter.atTop (nhds (Real.exp Real.eulerMascheroniConstant * ((1 : ℝ) + Real.log (2 : ℝ)) / (3 : ℝ))) := by
  apply BuchstabCentral30.finish
  exact BuchstabPNT30.counting_limit BuchstabCount30.R BuchstabCount30.count_bounds
    BuchstabWeight30.weight_limit
