import Mathlib
import Conjectures.Goldbach.FareyCubeSqrtDensityRatio
import Conjectures.Cuts.Refute381823bab84c203ff962aeb2
import Conjectures.Cuts.Refute29952a4156349f5cd5eb5835

/-!
Refutation of L-goldbach-cut-d91129d8803a8c4027dc28f4.
Adapts the dyadic prime-band and Farey strip pairing method from
Conjectures.Cuts.Refute29952a4156349f5cd5eb5835, using Mertens asymptotics from
Conjectures.Goldbach.FareyCubeSqrtDensityRatio and Conjectures.Cuts.Refute381823bab84c203ff962aeb2
(Apache-2.0). The true average coefficient for pairs with one least prime factor above n^(2/5)
and both below the subexponential square-root cutoff is (e^(2*gamma)/4) * log(2) * log(3/2)
approx 0.222886 > 189/1000 = 0.189.
-/

namespace Refuteecae07782613a7260fbbcaa1Aux

open ErdosStraus.PrimeEstimates.Mertens
open FareySharpPairing
open Filter Topology Finset

noncomputable section

private def uStart (j : ℕ) : ℕ := 2000001 + 123749 * j
private def vStart (j : ℕ) : ℕ := 2400001 + 73749 * j

private lemma log_ratio_lower {a step : ℕ} (ha : 0 < a) :
    (step : ℝ) / ((a : ℝ) + step) ≤ Real.log (((a : ℝ) + step) / a) := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hbR : (0 : ℝ) < (a : ℝ) + step := by positivity
  have hl := Real.log_le_sub_one_of_pos (div_pos haR hbR)
  rw [Real.log_div haR.ne' hbR.ne'] at hl
  rw [Real.log_div hbR.ne' haR.ne']
  have heq : (step : ℝ) / ((a : ℝ) + step) = 1 - (a : ℝ) / ((a : ℝ) + step) := by
    field_simp
    ring
  linarith

private lemma u_band_constant :
    (657 / 1000 : ℝ) < ∑ j ∈ range 8,
      (6000000 / (6000000 - (uStart j : ℝ))) *
        Real.log (((uStart j : ℝ) + 123749) / uStart j) := by
  have hrat : (657 / 1000 : ℝ) < ∑ j ∈ range 8,
      (6000000 / (6000000 - (uStart j : ℝ))) *
        (123749 / ((uStart j : ℝ) + 123749)) := by
    norm_num [Finset.sum_range_succ, uStart]
  refine hrat.trans_le (Finset.sum_le_sum fun j hj => ?_)
  have hj8 := Finset.mem_range.mp hj
  have h1 : 0 < uStart j := by unfold uStart; omega
  have h2 : uStart j < 6000000 := by unfold uStart; omega
  have hden : (0 : ℝ) < 6000000 - (uStart j : ℝ) :=
    sub_pos.mpr (by exact_mod_cast h2)
  exact mul_le_mul_of_nonneg_left (log_ratio_lower h1) (by positivity)

private lemma v_band_constant :
    (389 / 1000 : ℝ) < ∑ j ∈ range 8,
      (6000000 / (6000000 - (vStart j : ℝ))) *
        Real.log (((vStart j : ℝ) + 73749) / vStart j) := by
  have hrat : (389 / 1000 : ℝ) < ∑ j ∈ range 8,
      (6000000 / (6000000 - (vStart j : ℝ))) *
        (73749 / ((vStart j : ℝ) + 73749)) := by
    norm_num [Finset.sum_range_succ, vStart]
  refine hrat.trans_le (Finset.sum_le_sum fun j hj => ?_)
  have hj8 := Finset.mem_range.mp hj
  have h1 : 0 < vStart j := by unfold vStart; omega
  have h2 : vStart j < 6000000 := by unfold vStart; omega
  have hden : (0 : ℝ) < 6000000 - (vStart j : ℝ) :=
    sub_pos.mpr (by exact_mod_cast h2)
  exact mul_le_mul_of_nonneg_left (log_ratio_lower h1) (by positivity)

private lemma u_band_mass_eventual :
    ∀ᶠ t : ℕ in atTop, (657 / 1000 : ℝ) ≤
      ∑ j ∈ range 8, 6000000 / (6000000 - (uStart j : ℝ)) *
        bandMass t (uStart j) (uStart j + 123749) := by
  let W := fun j : ℕ => (6000000 : ℝ) / (6000000 - (uStart j : ℝ))
  have h := tendsto_finsetSum (range 8) fun j _ =>
    (bandMass_limit (uStart j) (uStart j + 123749) (by unfold uStart; omega) (by omega)).const_mul
      (W j)
  have hm : (657 / 1000 : ℝ) <
      ∑ j ∈ range 8, W j * Real.log (((uStart j + 123749 : ℕ) : ℝ) / uStart j) := by
    simpa only [W, Nat.cast_add, Nat.cast_ofNat] using u_band_constant
  exact (h.eventually_const_lt hm).mono fun _ hx => hx.le

private lemma v_band_mass_eventual :
    ∀ᶠ t : ℕ in atTop, (389 / 1000 : ℝ) ≤
      ∑ j ∈ range 8, 6000000 / (6000000 - (vStart j : ℝ)) *
        bandMass t (vStart j) (vStart j + 73749) := by
  let W := fun j : ℕ => (6000000 : ℝ) / (6000000 - (vStart j : ℝ))
  have h := tendsto_finsetSum (range 8) fun j _ =>
    (bandMass_limit (vStart j) (vStart j + 73749) (by unfold vStart; omega) (by omega)).const_mul
      (W j)
  have hm : (389 / 1000 : ℝ) <
      ∑ j ∈ range 8, W j * Real.log (((vStart j + 73749 : ℕ) : ℝ) / vStart j) := by
    simpa only [W, Nat.cast_add, Nat.cast_ofNat] using v_band_constant
  exact (h.eventually_const_lt hm).mono fun _ hx => hx.le

private noncomputable def partnerPrimes (a b x : ℝ) : Finset ℕ :=
  (⌊b * x⌋₊).primesLE \ (⌊a * x⌋₊).primesLE

private lemma weighted_partners (K : ℕ) (hK : 1 ≤ K) (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    ∀ᶠ t : ℕ in atTop, ∀ s p : ℕ, s + 100000 ≤ K → t ^ s ≤ p → p ≤ t ^ (K - 1) →
      (99995 / 100000 : ℝ) * (b - a) * ((t : ℝ) ^ K / p) ≤
        ((partnerPrimes a b ((t : ℝ) ^ K / p)).card : ℝ) * (((K : ℝ) - (s : ℝ)) * Real.log t) := by
  have z := farey_interval_uniform a b ha hab K hK (99999 / 100000) (by norm_num)
  filter_upwards [z, eventually_ge_atTop (2 : ℕ),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop b] with t ht h2 hbt
  intro s p hs hlo hhi
  have hpos : 0 < t := by omega
  have pp : 0 < p := (pow_pos hpos _).trans_le hlo
  have pr : (0 : ℝ) < p := by exact_mod_cast pp
  have tr : (0 : ℝ) < t := by exact_mod_cast hpos
  have tl := Real.log_nonneg (show (1 : ℝ) ≤ t by exact_mod_cast (show 1 ≤ t by omega))
  have sr : (s : ℝ) + 100000 ≤ K := by exact_mod_cast hs
  have lp := Real.log_le_log (pow_pos tr s) (show (t : ℝ) ^ s ≤ p by exact_mod_cast hlo)
  rw [Real.log_pow] at lp
  have hb := ha.trans hab
  have lb := Real.log_le_log hb hbt
  let x := (t : ℝ) ^ K / p
  have xp : 0 < x := by dsimp [x]; positivity
  have raw := ht p pp hhi
  change (99999 / 100000 : ℝ) * (b - a) * x ≤
    ((partnerPrimes a b x).card : ℝ) * Real.log (b * x) at raw
  have lelog : Real.log (b * x) ≤ (100001 / 100000) * (((K : ℝ) - (s : ℝ)) * Real.log t) := by
    rw [Real.log_mul hb.ne' xp.ne']
    dsimp [x]
    rw [Real.log_div (pow_pos tr _).ne' pr.ne', Real.log_pow]
    nlinarith only [lp, lb, mul_nonneg (sub_nonneg.mpr sr) tl, tl]
  have bound := raw.trans (mul_le_mul_of_nonneg_left lelog (Nat.cast_nonneg _))
  nlinarith only [bound, mul_nonneg (sub_nonneg.mpr hab.le) xp.le]

private lemma least_of_pair {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hle : p ≤ q) :
    (p * q).minFac = p := by
  have hn : p * q ≠ 1 := by have := hp.two_le; have := hq.two_le; nlinarith
  have h := Nat.minFac_prime hn
  have d := Nat.minFac_dvd (p * q)
  have u := Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p q)
  rcases h.dvd_mul.mp d with d | d
  · exact (Nat.prime_dvd_prime_iff_eq h hp).mp d
  · have e := (Nat.prime_dvd_prime_iff_eq h hq).mp d
    omega

private noncomputable def boundedSemis (a b X zlo zhi : ℕ) : Finset ℕ :=
  (Ioc (a * X) (b * X)).filter fun u =>
    Odd u ∧ zlo < u.minFac ∧ u.minFac ≤ zhi ∧ u.minFac.Prime ∧ (u / u.minFac).Prime

private lemma bounded_pair_membership {a b X zlo zhi p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hz : 2 ≤ zlo) (hzp : zlo < p) (hpz : p ≤ zhi)
    (hbot : a * X < p * q) (htop : p * q ≤ b * X) (hsq : p * p ≤ a * X) :
    (p * q).minFac = p ∧ p * q ∈ boundedSemis a b X zlo zhi := by
  have pq : p ≤ q := by
    by_contra! h
    have := Nat.mul_le_mul_left p h.le
    omega
  have hmin := least_of_pair hp hq pq
  refine ⟨hmin, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hbot, htop⟩, ?_, ?_⟩⟩
  · exact (hp.odd_of_ne_two (by omega)).mul (hq.odd_of_ne_two (by omega))
  · rw [hmin, Nat.mul_div_cancel_left _ hp.pos]
    exact ⟨hzp, hpz, hp, hq⟩

private lemma summed_bounded_partner_count (P : Finset ℕ) (Q : ℕ → Finset ℕ)
    (a b X zlo zhi : ℕ) (hz : 2 ≤ zlo)
    (hp : ∀ p ∈ P, p.Prime ∧ zlo < p ∧ p ≤ zhi ∧ p * p ≤ a * X)
    (hq : ∀ p ∈ P, ∀ q ∈ Q p, q.Prime ∧ a * X < p * q ∧ p * q ≤ b * X) :
    ∑ p ∈ P, (Q p).card ≤ (boundedSemis a b X zlo zhi).card := by
  classical
  have fact {p q} (h : p ∈ P) (k : q ∈ Q p) := bounded_pair_membership
    (hp _ h).1 (hq _ h _ k).1 hz (hp _ h).2.1 (hp _ h).2.2.1
    (hq _ h _ k).2.1 (hq _ h _ k).2.2 (hp _ h).2.2.2
  rw [← Finset.card_sigma]
  refine Finset.card_le_card_of_injOn (fun x : Sigma (fun _ : ℕ => ℕ) => x.1 * x.2) ?_ ?_
  · rintro ⟨p, q⟩ h
    obtain ⟨i, j⟩ := Finset.mem_sigma.mp h
    exact (fact i j).2
  · rintro ⟨p, q⟩ h ⟨u, v⟩ k eq
    obtain ⟨i, j⟩ := Finset.mem_sigma.mp h
    obtain ⟨m, n⟩ := Finset.mem_sigma.mp k
    change p * q = u * v at eq
    have same : p = u := (fact i j).1.symm.trans ((congrArg Nat.minFac eq).trans (fact m n).1)
    subst u
    obtain rfl := Nat.eq_of_mul_eq_mul_left (hp _ i).1.pos eq
    rfl

private lemma partner_range (a b X p q : ℕ) (hp : 0 < p)
    (hq : q ∈ partnerPrimes a b ((X : ℝ) / p)) :
    q.Prime ∧ a * X < p * q ∧ p * q ≤ b * X := by
  obtain ⟨upper, lower⟩ := Finset.mem_sdiff.mp hq
  obtain ⟨hu, pr⟩ := Nat.mem_primesLE.mp upper
  have lo : ⌊(a : ℝ) * (X / p : ℝ)⌋₊ < q :=
    lt_of_not_ge fun h => lower (Nat.mem_primesLE.mpr ⟨h, pr⟩)
  have l := (Nat.floor_lt (by positivity)).mp lo
  have u := (Nat.le_floor_iff (by positivity)).mp hu
  have pp : (0 : ℝ) < p := by exact_mod_cast hp
  rw [← mul_div_assoc] at l u
  have ll := (div_lt_iff₀ pp).mp l
  have uu := (le_div_iff₀ pp).mp u
  exact ⟨pr, by exact_mod_cast (by linarith only [ll] : (a : ℝ) * X < p * q),
    by exact_mod_cast (by linarith only [uu] : (p : ℝ) * q ≤ b * X)⟩

private lemma reweight_step {c x p d L k m : ℝ} (hp : 0 < p) (hd : 0 < d) (hk : 0 ≤ k)
    (h : c * (x / p) ≤ m * (d * L)) : c * x * (k / d) * p⁻¹ ≤ m * (k * L) := by
  have h1 := mul_le_mul_of_nonneg_right h (div_nonneg hk hd.le)
  have hp0 : p ≠ 0 := hp.ne'
  have hd0 : d ≠ 0 := hd.ne'
  calc
    c * x * (k / d) * p⁻¹ = c * (x / p) * (k / d) := by field_simp
    _ ≤ m * (d * L) * (k / d) := h1
    _ = m * (k * L) := by field_simp

private lemma u_semiprime_lower (a b : ℕ) (ha : 1 ≤ a) (hab : a < b) :
    ∀ᶠ t : ℕ in atTop,
      (99995 / 100000 : ℝ) * ((b : ℝ) - a) * (t : ℝ) ^ 6000000 * (657 / 1000) ≤
        ((boundedSemis a b (t ^ 6000000) (t ^ 2000001) (t ^ 2990000)).card : ℝ) *
          (6000000 * Real.log t) := by
  classical
  have ar : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have abr : (a : ℝ) < b := by exact_mod_cast hab
  filter_upwards [u_band_mass_eventual,
    weighted_partners 6000000 (by decide) a b ar abr, eventually_ge_atTop (2 : ℕ)]
    with t hb ht ht2
  let J := range 8
  let B := fun j => primesUpTo (t ^ (uStart j + 123749)) \ primesUpTo (t ^ (uStart j))
  let X := t ^ 6000000
  let Q := fun p : ℕ => partnerPrimes a b ((t : ℝ) ^ 6000000 / p)
  have memB {j p : ℕ} (h : p ∈ B j) : p.Prime ∧ t ^ (uStart j) < p ∧ p ≤ t ^ (uStart j + 123749) := by
    obtain ⟨u, l⟩ := Finset.mem_sdiff.mp h
    obtain ⟨pr, le⟩ := mem_primesUpTo.mp u
    exact ⟨pr, lt_of_not_ge fun hh => l (mem_primesUpTo.mpr ⟨pr, hh⟩), le⟩
  have order {i k : ℕ} (h : i ≤ k) := Nat.pow_le_pow_right (by omega : 0 < t) h
  have sep {i j : ℕ} (h : i < j) : Disjoint (B i) (B j) := by
    apply Finset.disjoint_left.mpr
    intro p hi hj
    exact (not_lt_of_ge ((memB hi).2.2.trans
      (order (show uStart i + 123749 ≤ uStart j by unfold uStart; omega)))) (memB hj).2.1
  have disj : (J : Set ℕ).PairwiseDisjoint B := by
    intro i _ j _ h
    rcases lt_or_gt_of_ne h with h | h
    · exact sep h
    · exact (sep h).symm
  have hhi299 {j p : ℕ} (hj : j ∈ J) (hm : p ∈ B j) : p ≤ t ^ 2990000 := by
    have hj' := Finset.mem_range.mp hj
    exact (memB hm).2.2.trans (order (by unfold uStart; omega))
  have total := summed_bounded_partner_count (J.biUnion B) Q a b X (t ^ 2000001) (t ^ 2990000)
    (ht2.trans (Nat.le_self_pow (by decide) _))
    (fun p hp => by
      obtain ⟨j, hj, hm⟩ := Finset.mem_biUnion.mp hp
      have hi299 := hhi299 hj hm
      have hi300 : p ≤ t ^ 3000000 := hi299.trans (order (by decide))
      have sq := Nat.mul_le_mul hi300 hi300
      have eq : t ^ 3000000 * t ^ 3000000 = X := (pow_add t 3000000 3000000).symm
      exact ⟨(memB hm).1, (order (by unfold uStart; omega)).trans_lt (memB hm).2.1, hi299,
        (sq.trans_eq eq).trans (by simpa using Nat.mul_le_mul_right X ha)⟩)
    (fun p hp q hq => by
      obtain ⟨j, _, hm⟩ := Finset.mem_biUnion.mp hp
      exact partner_range a b X p q (memB hm).1.pos (by simpa only [X, Nat.cast_pow] using hq))
  rw [Finset.sum_biUnion disj] at total
  have totalR : (∑ j ∈ J, ∑ p ∈ B j, ((Q p).card : ℝ)) ≤
      ((boundedSemis a b X (t ^ 2000001) (t ^ 2990000)).card : ℝ) := by exact_mod_cast total
  let C : ℝ := (99995 / 100000) * ((b : ℝ) - a) * (t : ℝ) ^ 6000000
  have byband (j : ℕ) (hj : j ∈ J) :
      C * (6000000 / (6000000 - (uStart j : ℝ)) * bandMass t (uStart j) (uStart j + 123749)) ≤
        (∑ p ∈ B j, ((Q p).card : ℝ)) * (6000000 * Real.log t) := by
    have jl := Finset.mem_range.mp hj
    have js : uStart j + 100000 ≤ 6000000 := by unfold uStart; omega
    have den : 0 < 6000000 - (uStart j : ℝ) :=
      sub_pos.mpr (by exact_mod_cast (show uStart j < 6000000 by unfold uStart; omega))
    unfold bandMass
    rw [← mul_assoc, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun p hp => ?_
    have h := ht (uStart j) p js (memB hp).2.1.le ((hhi299 hj hp).trans (order (by decide)))
    have pp : (0 : ℝ) < p := by exact_mod_cast (memB hp).1.pos
    exact reweight_step pp den (by norm_num) h
  have sumB := Finset.sum_le_sum byband
  rw [← Finset.mul_sum, ← Finset.sum_mul] at sumB
  have cNN : 0 ≤ C := by dsimp only [C]; positivity
  have Lnn : 0 ≤ 6000000 * Real.log (t : ℝ) := by positivity
  exact (mul_le_mul_of_nonneg_left hb cNN).trans
    (sumB.trans (mul_le_mul_of_nonneg_right totalR Lnn))

private lemma v_semiprime_lower (a b : ℕ) (ha : 1 ≤ a) (hab : a < b) :
    ∀ᶠ t : ℕ in atTop,
      (99995 / 100000 : ℝ) * ((b : ℝ) - a) * (t : ℝ) ^ 6000000 * (389 / 1000) ≤
        ((boundedSemis a b (t ^ 6000000) (t ^ 2400001) (t ^ 2990000)).card : ℝ) *
          (6000000 * Real.log t) := by
  classical
  have ar : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have abr : (a : ℝ) < b := by exact_mod_cast hab
  filter_upwards [v_band_mass_eventual,
    weighted_partners 6000000 (by decide) a b ar abr, eventually_ge_atTop (2 : ℕ)]
    with t hb ht ht2
  let J := range 8
  let B := fun j => primesUpTo (t ^ (vStart j + 73749)) \ primesUpTo (t ^ (vStart j))
  let X := t ^ 6000000
  let Q := fun p : ℕ => partnerPrimes a b ((t : ℝ) ^ 6000000 / p)
  have memB {j p : ℕ} (h : p ∈ B j) : p.Prime ∧ t ^ (vStart j) < p ∧ p ≤ t ^ (vStart j + 73749) := by
    obtain ⟨u, l⟩ := Finset.mem_sdiff.mp h
    obtain ⟨pr, le⟩ := mem_primesUpTo.mp u
    exact ⟨pr, lt_of_not_ge fun hh => l (mem_primesUpTo.mpr ⟨pr, hh⟩), le⟩
  have order {i k : ℕ} (h : i ≤ k) := Nat.pow_le_pow_right (by omega : 0 < t) h
  have sep {i j : ℕ} (h : i < j) : Disjoint (B i) (B j) := by
    apply Finset.disjoint_left.mpr
    intro p hi hj
    exact (not_lt_of_ge ((memB hi).2.2.trans
      (order (show vStart i + 73749 ≤ vStart j by unfold vStart; omega)))) (memB hj).2.1
  have disj : (J : Set ℕ).PairwiseDisjoint B := by
    intro i _ j _ h
    rcases lt_or_gt_of_ne h with h | h
    · exact sep h
    · exact (sep h).symm
  have hhi299 {j p : ℕ} (hj : j ∈ J) (hm : p ∈ B j) : p ≤ t ^ 2990000 := by
    have hj' := Finset.mem_range.mp hj
    exact (memB hm).2.2.trans (order (by unfold vStart; omega))
  have total := summed_bounded_partner_count (J.biUnion B) Q a b X (t ^ 2400001) (t ^ 2990000)
    (ht2.trans (Nat.le_self_pow (by decide) _))
    (fun p hp => by
      obtain ⟨j, hj, hm⟩ := Finset.mem_biUnion.mp hp
      have hi299 := hhi299 hj hm
      have hi300 : p ≤ t ^ 3000000 := hi299.trans (order (by decide))
      have sq := Nat.mul_le_mul hi300 hi300
      have eq : t ^ 3000000 * t ^ 3000000 = X := (pow_add t 3000000 3000000).symm
      exact ⟨(memB hm).1, (order (by unfold vStart; omega)).trans_lt (memB hm).2.1, hi299,
        (sq.trans_eq eq).trans (by simpa using Nat.mul_le_mul_right X ha)⟩)
    (fun p hp q hq => by
      obtain ⟨j, _, hm⟩ := Finset.mem_biUnion.mp hp
      exact partner_range a b X p q (memB hm).1.pos (by simpa only [X, Nat.cast_pow] using hq))
  rw [Finset.sum_biUnion disj] at total
  have totalR : (∑ j ∈ J, ∑ p ∈ B j, ((Q p).card : ℝ)) ≤
      ((boundedSemis a b X (t ^ 2400001) (t ^ 2990000)).card : ℝ) := by exact_mod_cast total
  let C : ℝ := (99995 / 100000) * ((b : ℝ) - a) * (t : ℝ) ^ 6000000
  have byband (j : ℕ) (hj : j ∈ J) :
      C * (6000000 / (6000000 - (vStart j : ℝ)) * bandMass t (vStart j) (vStart j + 73749)) ≤
        (∑ p ∈ B j, ((Q p).card : ℝ)) * (6000000 * Real.log t) := by
    have jl := Finset.mem_range.mp hj
    have js : vStart j + 100000 ≤ 6000000 := by unfold vStart; omega
    have den : 0 < 6000000 - (vStart j : ℝ) :=
      sub_pos.mpr (by exact_mod_cast (show vStart j < 6000000 by unfold vStart; omega))
    unfold bandMass
    rw [← mul_assoc, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun p hp => ?_
    have h := ht (vStart j) p js (memB hp).2.1.le ((hhi299 hj hp).trans (order (by decide)))
    have pp : (0 : ℝ) < p := by exact_mod_cast (memB hp).1.pos
    exact reweight_step pp den (by norm_num) h
  have sumB := Finset.sum_le_sum byband
  rw [← Finset.mul_sum, ← Finset.sum_mul] at sumB
  have cNN : 0 ≤ C := by dsimp only [C]; positivity
  have Lnn : 0 ≤ 6000000 * Real.log (t : ℝ) := by positivity
  exact (mul_le_mul_of_nonneg_left hb cNN).trans
    (sumB.trans (mul_le_mul_of_nonneg_right totalR Lnn))

private lemma asym_rectangle_count {ι : Type*} [DecidableEq ι]
    (J : Finset ι) (U V : ι → Finset ℕ) (T : Finset ℕ) (AU AV : ℕ → Finset ℕ)
    (hsep : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (U i) (U j))
    (hpair : ∀ i ∈ J, ∀ u ∈ U i, ∀ v ∈ V i,
      u + v ∈ T ∧ u ∈ AU (u + v) ∧ v ∈ AV (u + v)) :
    ∑ i ∈ J, (U i).card * (V i).card ≤
      ∑ n ∈ T, ((AU n).filter (fun u => n - u ∈ AV n)).card := by
  classical
  let R := fun i => (U i).product (V i)
  have disj : Set.PairwiseDisjoint (↑J) R := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro w hw hw'
    exact Finset.disjoint_left.mp (hsep i hi j hj hij)
      (Finset.mem_product.mp hw).1 (Finset.mem_product.mp hw').1
  have point (w : ℕ × ℕ) (hw : w ∈ J.biUnion R) :
      w.1 + w.2 ∈ T ∧ w.1 ∈ AU (w.1 + w.2) ∧ w.2 ∈ AV (w.1 + w.2) := by
    obtain ⟨i, hi, hw⟩ := Finset.mem_biUnion.mp hw
    exact hpair i hi _ (Finset.mem_product.mp hw).1 _ (Finset.mem_product.mp hw).2
  have lands : ((J.biUnion R : Finset _) : Set (ℕ × ℕ)).MapsTo (fun w => w.1 + w.2) T :=
    fun w hw => (point w hw).1
  calc
    (∑ i ∈ J, (U i).card * (V i).card) = (J.biUnion R).card := by
      rw [Finset.card_biUnion disj]; simp [R]
    _ = ∑ n ∈ T, ((J.biUnion R).filter (fun w => w.1 + w.2 = n)).card :=
      Finset.card_eq_sum_card_fiberwise lands
    _ ≤ ∑ n ∈ T, ((AU n).filter (fun u => n - u ∈ AV n)).card := by
      refine Finset.sum_le_sum fun n _ => ?_
      refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
      · rintro ⟨u, v⟩ hw
        obtain ⟨hw, eq⟩ := Finset.mem_filter.mp hw
        obtain ⟨_, hu, hv⟩ := point (u, v) hw
        dsimp at eq
        subst eq
        exact Finset.mem_filter.mpr ⟨hu, by simpa using hv⟩
      · rintro ⟨u, v⟩ hw ⟨a, b⟩ hz eq
        have h := (Finset.mem_filter.mp hw).2
        have g := (Finset.mem_filter.mp hz).2
        dsimp at h g eq
        exact Prod.ext eq (by omega)

private noncomputable def sideSet (n : ℕ) : Finset ℕ :=
  (Icc ((n + 2) / 3) (2 * n / 3)).filter fun u =>
    ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ < u.minFac ∧ u.minFac.Prime ∧ (u / u.minFac).Prime

private noncomputable def capCut (n : ℕ) : ℕ :=
  ⌊Real.exp (Real.log (n : ℝ) / 2 - 2 * Real.log (n : ℝ) ^ (2 / 3 : ℝ))⌋₊

private noncomputable def highCut (n : ℕ) : ℕ :=
  ⌊(n : ℝ) ^ (2 / 5 : ℝ)⌋₊

private noncomputable def targetPairs (n : ℕ) : Finset ℕ :=
  ((sideSet n).filter (fun u => n - u ∈ sideSet n)).filter fun u =>
    u.minFac ≤ capCut n ∧ (n - u).minFac ≤ capCut n ∧ highCut n < (n - u).minFac

private lemma cube_floor_le {n z : ℕ} (h : n ≤ z ^ 3) :
    ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ ≤ z := by
  have hh := Real.rpow_le_rpow (Nat.cast_nonneg n)
    (show (n : ℝ) ≤ (z : ℝ) ^ (3 : ℕ) by exact_mod_cast h) (by norm_num : (0 : ℝ) ≤ 1 / 3)
  rw [← Real.rpow_natCast_mul (Nat.cast_nonneg z)] at hh
  norm_num at hh
  simpa only [Nat.floor_natCast] using Nat.floor_mono hh

private lemma twoFifths_floor_le {t n : ℕ} (ht : 3001000 ≤ t) (hn : n ≤ 3001000 * t ^ 6000000) :
    highCut n ≤ t ^ 2400001 := by
  have hn1 : n ≤ t ^ 6000001 := by
    have hmul : 3001000 * t ^ 6000000 ≤ t * t ^ 6000000 := Nat.mul_le_mul_right _ ht
    rw [← pow_succ'] at hmul
    exact hn.trans hmul
  have hn2 : n ^ 2 ≤ (t ^ 2400001) ^ 5 := by
    calc
      n ^ 2 ≤ (t ^ 6000001) ^ 2 := Nat.pow_le_pow_left hn1 2
      _ = t ^ 12000002 := (pow_mul t 6000001 2).symm
      _ ≤ t ^ 12000005 := Nat.pow_le_pow_right (by omega) (by decide)
      _ = (t ^ 2400001) ^ 5 := pow_mul t 2400001 5
  have hcast : ((n : ℝ) ^ (2 : ℕ)) ≤ (((t ^ 2400001 : ℕ) : ℝ) ^ (5 : ℕ)) := by
    exact_mod_cast hn2
  have hh := Real.rpow_le_rpow (by positivity) hcast (by norm_num : (0 : ℝ) ≤ 1 / 5)
  rw [← Real.rpow_natCast_mul (Nat.cast_nonneg n),
    ← Real.rpow_natCast_mul (Nat.cast_nonneg (t ^ 2400001))] at hh
  norm_num at hh
  rw [← Nat.cast_pow] at hh
  unfold highCut
  simpa only [Nat.floor_natCast] using Nat.floor_mono hh

private lemma cap_floor_ge {t n : ℕ} (ht : 3001000 ≤ t) (hlogt : 2000 ≤ Real.log (t : ℝ))
    (hn : 3000000 * t ^ 6000000 < n) :
    t ^ 2990000 ≤ capCut n := by
  have htpos : 0 < t := by omega
  have htR : (0 : ℝ) < t := by exact_mod_cast htpos
  have hn_gt : t ^ 6000000 < n :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide)) hn
  have hpow_pos : (0 : ℝ) < ((t ^ 6000000 : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (pow_pos htpos _)
  let y : ℝ := Real.log (n : ℝ)
  have hy_ge : 6000000 * Real.log (t : ℝ) ≤ y := by
    have hlog := Real.log_le_log hpow_pos (by exact_mod_cast hn_gt.le : ((t ^ 6000000 : ℕ) : ℝ) ≤ n)
    rw [Nat.cast_pow, Real.log_pow] at hlog
    simpa [y] using hlog
  have hy_cube : (2000 : ℝ) ^ (3 : ℕ) ≤ y := by nlinarith
  have hy0 : 0 < y := by linarith
  have hy_third : 2000 ≤ y ^ (1 / 3 : ℝ) := by
    have hh := Real.rpow_le_rpow (by norm_num) hy_cube (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2000)] at hh
    norm_num at hh
    exact hh
  have hy_twothirds : 2 * y ^ (2 / 3 : ℝ) ≤ y / 1000 := by
    have hmul := mul_le_mul_of_nonneg_right hy_third (Real.rpow_nonneg hy0.le (2 / 3 : ℝ))
    rw [← Real.rpow_add hy0] at hmul
    norm_num at hmul
    linarith
  have hexp_arg : Real.log (((t ^ 2990000 : ℕ) : ℝ)) ≤ y / 2 - 2 * y ^ (2 / 3 : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
    push_cast
    linarith
  have hp299 : (0 : ℝ) < ((t ^ 2990000 : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (pow_pos htpos _)
  have hexp := Real.exp_le_exp.mpr hexp_arg
  rw [Real.exp_log hp299] at hexp
  exact Nat.le_floor hexp

private def stripIdx : Finset ℕ := Ico 1001000 2000000

private lemma strip_target_count (t : ℕ) (ht : 3001000 ≤ t) (hlogt : 2000 ≤ Real.log (t : ℝ)) :
    let X := t ^ 6000000
    ∑ i ∈ stripIdx,
      (boundedSemis i (i + 1) X (t ^ 2000001) (t ^ 2990000)).card *
        (boundedSemis (3000000 - i) (3000999 - i) X (t ^ 2400001) (t ^ 2990000)).card ≤
      ∑ n ∈ (Ioc (3000000 * X) (3001000 * X)).filter Even, (targetPairs n).card := by
  classical
  dsimp only
  let X := t ^ 6000000
  let AU (n : ℕ) := (sideSet n).filter fun u => u.minFac ≤ capCut n
  let AV (n : ℕ) := (sideSet n).filter fun v => v.minFac ≤ capCut n ∧ highCut n < v.minFac
  have hrect := asym_rectangle_count stripIdx
    (fun i => boundedSemis i (i + 1) X (t ^ 2000001) (t ^ 2990000))
    (fun i => boundedSemis (3000000 - i) (3000999 - i) X (t ^ 2400001) (t ^ 2990000))
    ((Ioc (3000000 * X) (3001000 * X)).filter Even) AU AV
    (fun i _ j _ ne => by
      apply Finset.disjoint_left.mpr
      intro u ui uj
      obtain ⟨l, r⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp ui).1
      obtain ⟨m, n⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp uj).1
      rcases lt_or_gt_of_ne ne with lt | lt
      · exact (not_lt_of_ge (r.trans (Nat.mul_le_mul_right _ lt))) m
      · exact (not_lt_of_ge (n.trans (Nat.mul_le_mul_right _ lt))) l)
    (fun i hi u hu v hv => by
      obtain ⟨ui, uo, uzlo, uzhi, up1, up2⟩ := Finset.mem_filter.mp hu
      obtain ⟨vi, vo, vzlo, vzhi, vp1, vp2⟩ := Finset.mem_filter.mp hv
      obtain ⟨sum, us, vs⟩ := farey_strip_geometry X i u v hi ui vi
      obtain ⟨hsum_lo, hsum_hi⟩ := Finset.mem_Ioc.mp sum
      have cube : u + v ≤ (t ^ 2000001) ^ 3 := by
        have e : (t ^ 2000001) ^ 3 = t ^ 3 * X := by
          dsimp [X]
          rw [← pow_mul, ← pow_add]
        rw [e]
        exact hsum_hi.trans (Nat.mul_le_mul_right _ (ht.trans (Nat.le_self_pow (by decide) _)))
      have zcube := cube_floor_le cube
      have vz_cube : t ^ 2000001 ≤ t ^ 2400001 :=
        Nat.pow_le_pow_right (by omega) (by decide)
      have hcap := cap_floor_ge ht hlogt hsum_lo
      have hhigh := twoFifths_floor_le ht hsum_hi
      refine ⟨Finset.mem_filter.mpr ⟨sum, uo.add_odd vo⟩, ?_, ?_⟩
      · exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨us, zcube.trans_lt uzlo, up1, up2⟩, uzhi.trans hcap⟩
      · exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨vs, (zcube.trans vz_cube).trans_lt vzlo, vp1, vp2⟩,
            vzhi.trans hcap, hhigh.trans_lt vzlo⟩)
  refine hrect.trans (Finset.sum_le_sum fun n _ => Finset.card_le_card fun u hu => ?_)
  obtain ⟨huA, hvA⟩ := Finset.mem_filter.mp hu
  obtain ⟨hus, hucap⟩ := Finset.mem_filter.mp huA
  obtain ⟨hvs, hvcap, hvhigh⟩ := Finset.mem_filter.mp hvA
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hus, hvs⟩, hucap, hvcap, hvhigh⟩

private noncomputable def uDensity : ℝ := (99995 / 100000) * (657 / 1000)
private noncomputable def vDensity : ℝ := (99995 / 100000) * (389 / 1000)

private lemma strip_target_mass :
    ∀ᶠ t : ℕ in atTop,
      let X := t ^ 6000000
      let L := 6000000 * Real.log t
      (999000 : ℝ) * 999 * (uDensity * (X : ℝ)) * (vDensity * (X : ℝ)) ≤
        (∑ n ∈ (Ioc (3000000 * X) (3001000 * X)).filter Even, ((targetPairs n).card : ℝ)) * L ^ 2 := by
  classical
  let U := fun t i => boundedSemis i (i + 1) (t ^ 6000000) (t ^ 2000001) (t ^ 2990000)
  let V := fun t i => boundedSemis (3000000 - i) (3000999 - i) (t ^ 6000000) (t ^ 2400001) (t ^ 2990000)
  let X := fun t : ℕ => t ^ 6000000
  let L := fun t : ℕ => 6000000 * Real.log t
  have each (i : ℕ) (hi : i ∈ stripIdx) : ∀ᶠ t : ℕ in atTop,
      uDensity * (X t : ℝ) ≤ ((U t i).card : ℝ) * L t ∧
      999 * (vDensity * (X t : ℝ)) ≤ ((V t i).card : ℝ) * L t := by
    obtain ⟨il, iu⟩ := Finset.mem_Ico.mp hi
    filter_upwards [u_semiprime_lower i (i + 1) (by omega) (by omega),
      v_semiprime_lower (3000000 - i) (3000999 - i) (by omega) (by omega)] with t h k
    have diff : ((3000999 - i : ℕ) : ℝ) - ((3000000 - i : ℕ) : ℝ) = 999 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [diff] at k
    push_cast at h
    have eqx : (X t : ℝ) = (t : ℝ) ^ 6000000 := Nat.cast_pow ..
    dsimp only [uDensity, vDensity]
    rw [eqx]
    exact ⟨by linarith, by linarith⟩
  have hlog_ev := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (2000 : ℝ)
  filter_upwards [(eventually_all_finset stripIdx).2 each,
    eventually_ge_atTop (3001000 : ℕ), hlog_ev] with t hall ht hlogt
  have Lnn : 0 ≤ L t := by dsimp [L]; positivity
  have counted := strip_target_count t ht hlogt
  have castCount : (∑ i ∈ stripIdx, ((U t i).card : ℝ) * ((V t i).card : ℝ)) ≤
      ∑ n ∈ (Ioc (3000000 * X t) (3001000 * X t)).filter Even,
        ((targetPairs n).card : ℝ) := by exact_mod_cast counted
  have per (i : ℕ) (hi : i ∈ stripIdx) :
      999 * (uDensity * (X t : ℝ)) * (vDensity * (X t : ℝ)) ≤
        ((U t i).card : ℝ) * ((V t i).card : ℝ) * (L t) ^ 2 := by
    have hu := (hall i hi).1
    have hv := (hall i hi).2
    have hmul := mul_le_mul hu hv (by dsimp [vDensity]; positivity)
      (mul_nonneg (Nat.cast_nonneg _) Lnn)
    nlinarith only [hmul]
  have s := Finset.sum_le_sum per
  rw [← Finset.sum_mul] at s
  have ncard : stripIdx.card = 999000 := by rw [stripIdx, Nat.card_Ico]
  simp only [Finset.sum_const, nsmul_eq_mul, ncard, Nat.cast_ofNat] at s
  have rhs := mul_le_mul_of_nonneg_right castCount (sq_nonneg (L t))
  rw [Finset.sum_mul] at rhs
  dsimp only
  linarith

private noncomputable def volTerm (n : ℕ) : ℝ :=
  ((Icc ((n + 2) / 3) (2 * n / 3)).card : ℝ) * (n.totient : ℝ) / (n : ℝ) *
    ∏ p ∈ ((Icc 2 n.sqrt).filter Nat.Prime).filter (fun p => ¬ p ∣ n), (1 - 2 / (p : ℝ))

private lemma even_volTerm_sum_Icc (a b : ℕ) (ha : 2 ≤ a) (hab : a ≤ b) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ 2 < p ∧ p ≤ (2 * a).sqrt) :
    (∑ m ∈ Icc a b, volTerm (2 * m)) ≤
      ((2 * (b : ℝ) / 3 + 1) / 2) *
        (((b : ℝ) - a) * (∏ p ∈ P, (1 - 1 / (p : ℝ)) ^ 2) + ∏ p ∈ P, (1 - 1 / (p : ℝ))) := by
  classical
  let locF (p k : ℕ) : ℝ := (if p ∣ k then 1 / (p : ℝ) else 0) + (1 - 2 / (p : ℝ))
  let K := (2 * (b : ℝ) / 3 + 1) / 2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have each (m : ℕ) (hm : m ∈ Icc a b) : volTerm (2 * m) ≤ K * ∏ p ∈ P, locF p m := by
    obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
    have hn : 0 < 2 * m := by omega
    have hs : insert 2 P ⊆ (Icc 2 (2 * m).sqrt).filter Nat.Prime := by
      intro p h
      rcases Finset.mem_insert.mp h with h | h
      · subst p
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_sqrt.mpr (by omega)⟩,
          Nat.prime_two⟩
      · obtain ⟨pr, gt, up⟩ := hp p h
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨gt.le, up.trans (Nat.sqrt_le_sqrt (by omega))⟩, pr⟩
    have ht := terminal_multiplier_le (2 * m) hn (insert 2 P) hs
    change _ ≤ ∏ p ∈ insert 2 P, locF p (2 * m) at ht
    rw [Finset.prod_insert (by intro h; have := (hp 2 h).2.1; omega)] at ht
    have factor : locF 2 (2 * m) = 1 / 2 := by simp [locF]
    have oddfactor (p : ℕ) (h : p ∈ P) : locF p (2 * m) = locF p m := by
      obtain ⟨pr, gt, _⟩ := hp p h
      have nd : ¬ p ∣ 2 := by
        intro hd
        have := Nat.le_of_dvd (by decide : 0 < 2) hd
        omega
      simp [locF, pr.dvd_mul, nd]
    rw [factor, Finset.prod_congr rfl oddfactor] at ht
    have width : ((Icc ((2 * m + 2) / 3) (2 * (2 * m) / 3)).card : ℝ) ≤ 2 * (b : ℝ) / 3 + 1 := by
      have H : 3 * (Icc ((2 * m + 2) / 3) (2 * (2 * m) / 3)).card ≤ 2 * b + 3 := by
        rw [Nat.card_Icc]; omega
      have H' : 3 * ((Icc ((2 * m + 2) / 3) (2 * (2 * m) / 3)).card : ℝ) ≤ 2 * b + 3 := by
        exact_mod_cast H
      linarith
    have pos : 0 ≤ ∏ p ∈ P, locF p m := by
      refine Finset.prod_nonneg fun p h => ?_
      have hh : (2 : ℝ) ≤ p := by exact_mod_cast (hp p h).1.two_le
      have nn : 0 ≤ 1 - 2 / (p : ℝ) := sub_nonneg.mpr ((div_le_one (by linarith)).mpr hh)
      dsimp [locF]
      split_ifs <;> positivity
    unfold volTerm
    calc
      ((Icc ((2 * m + 2) / 3) (2 * (2 * m) / 3)).card : ℝ) * ↑(2 * m).totient / ↑(2 * m) *
          ∏ p ∈ ((Icc 2 (2 * m).sqrt).filter Nat.Prime).filter (fun p => ¬ p ∣ 2 * m),
            (1 - 2 / (p : ℝ)) =
        ((Icc ((2 * m + 2) / 3) (2 * (2 * m) / 3)).card : ℝ) *
          ((↑(2 * m).totient / ↑(2 * m)) *
            ∏ p ∈ ((Icc 2 (2 * m).sqrt).filter Nat.Prime).filter (fun p => ¬ p ∣ 2 * m),
              (1 - 2 / (p : ℝ))) := by ring
      _ ≤ ((Icc ((2 * m + 2) / 3) (2 * (2 * m) / 3)).card : ℝ) *
            ((1 / 2) * ∏ p ∈ P, locF p m) :=
        mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)
      _ ≤ (2 * (b : ℝ) / 3 + 1) * ((1 / 2) * ∏ p ∈ P, locF p m) :=
        mul_le_mul_of_nonneg_right width (mul_nonneg (by norm_num) pos)
      _ = K * ∏ p ∈ P, locF p m := by dsimp [K]; ring
  refine (Finset.sum_le_sum each).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hK
  simpa only [Nat.cast_sub hab, locF] using interval_sieve_mean a b P (fun p h => (hp p h).1)

private lemma sum_to_even_half (X : ℕ) (F V : ℕ → ℝ) (hF : ∀ n, 0 ≤ F n)
    (h : ∀ n ≥ 3000000 * X, Even n → F n ≤ (189 / 1000 : ℝ) * V n) :
    (∑ n ∈ (Ioc (3000000 * X) (3001000 * X)).filter Even, F n) ≤
      (189 / 1000 : ℝ) * ∑ m ∈ Icc (1500000 * X) (1500500 * X), V (2 * m) := by
  classical
  let B := (Icc (3000000 * X) (3001000 * X)).filter Even
  have he : B = (Icc (1500000 * X) (1500500 * X)).image (2 * ·) := by
    ext n
    simp only [B, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, even_iff_two_dvd]
    constructor
    · rintro ⟨⟨hl, hu⟩, k, hk⟩
      exact ⟨k, by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨by omega, ⟨k, rfl⟩⟩
  have sub : (Ioc (3000000 * X) (3001000 * X)).filter Even ⊆ B := by
    intro n hn
    obtain ⟨i, e⟩ := Finset.mem_filter.mp hn
    obtain ⟨l, u⟩ := Finset.mem_Ioc.mp i
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨l.le, u⟩, e⟩
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg sub fun n _ _ => hF n) ?_
  rw [he, Finset.sum_image (by intro a _ b _ eq; dsimp at eq; omega), Finset.mul_sum]
  exact Finset.sum_le_sum fun m hm => h _ (by have := (Finset.mem_Icc.mp hm).1; omega) ⟨m, by omega⟩

private lemma normalized_contradiction (x L A S : ℝ) (hx : 1 ≤ x)
    (hL : 0 ≤ L) (hA : 0 ≤ A) (ha : A ≤ 1) (herr : 10000 * L ^ 2 ≤ x)
    (hprod : A * L ≤ (4 * 100001 / 100000) / (1779 / 1000))
    (hlo : 999000 * 999 * (uDensity * x) * (vDensity * x) ≤ S * L ^ 2)
    (hhi : S ≤ (189 / 1000) * ((3001000 * x / 3 + 1) / 2) * (500 * x * A ^ 2 + A)) : False := by
  have xx : 0 ≤ x := by linarith
  have j := mul_self_le_mul_self (mul_nonneg hA hL) hprod
  have inner : (500 * x * A ^ 2 + A) * L ^ 2 ≤
      x * (500 * ((4 * 100001 / 100000) / (1779 / 1000)) ^ 2 + 1 / 10000) := by
    nlinarith only [mul_le_mul_of_nonneg_left j xx,
      mul_le_mul_of_nonneg_right ha (sq_nonneg L), herr]
  have outer : (3001000 * x / 3 + 1) / 2 ≤ 500168 * x := by linarith
  have v := mul_le_mul_of_nonneg_left inner
    (by positivity : 0 ≤ (189 / 1000 : ℝ) * ((3001000 * x / 3 + 1) / 2))
  have w := mul_le_mul_of_nonneg_right outer
    (by positivity : 0 ≤ (189 / 1000 : ℝ) *
      (x * (500 * ((4 * 100001 / 100000) / (1779 / 1000)) ^ 2 + 1 / 10000)))
  dsimp only [uDensity, vDensity] at hlo
  nlinarith only [hlo, mul_le_mul_of_nonneg_right hhi (sq_nonneg L), v, w,
    sq_pos_of_pos (by linarith : 0 < x)]

end
end Refuteecae07782613a7260fbbcaa1Aux

open Refuteecae07782613a7260fbbcaa1Aux FareySharpPairing Finset Filter in
theorem Conjectures.Cuts.Refuteecae07782613a7260fbbcaa1 : ¬ (have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → Finset ℕ := fun (x2 : ℕ) => Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x2); have x3 : ℕ → Finset ℕ := fun (x3 : ℕ) => {x4 ∈ x1 x3 | ⌊(↑x3 : ℝ) ^ (1 / 3 : ℝ)⌋₊ < x4.minFac ∧ Nat.Prime x4.minFac ∧ Nat.Prime (x4 / x4.minFac)}; have x4 : ℕ → ℝ := fun (x4 : ℕ) => (↑(x1 x4).card : ℝ) * (↑x4.totient : ℝ) / (↑x4 : ℝ) * ∏ x5 ∈ x2 x4.sqrt with ¬x5 ∣ x4, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)); have x5 : ℕ → Finset ℕ := fun (x5 : ℕ) => {x6 ∈ x3 x5 | x5 - x6 ∈ x3 x5}; have x6 : ℕ → ℕ := fun (x6 : ℕ) => ⌊Real.exp (Real.log (↑x6 : ℝ) / (2 : ℝ) - (2 : ℝ) * Real.log (↑x6 : ℝ) ^ (2 / 3 : ℝ))⌋₊; have x7 : ℕ → ℕ := fun (x7 : ℕ) => ⌊(↑x7 : ℝ) ^ (2 / 5 : ℝ)⌋₊; ∃ (x8 : ℕ), ∀ (x9 : ℕ), x8 ≤ x9 → Even x9 → (↑{x12 ∈ x5 x9 | x12.minFac ≤ x6 x9 ∧ (x9 - x12).minFac ≤ x6 x9 ∧ x7 x9 < (x9 - x12).minFac}.card : ℝ) ≤ (189 / 1000 : ℝ) * x4 x9) := by
  classical
  rintro ⟨N, hN⟩
  obtain ⟨t, ⟨lower, mert⟩, ht⟩ :=
    ((strip_target_mass.and FareySharpMertens.scaled_product_eventually_le).and
      (eventually_ge_atTop (max N 360000000000000000))).exists
  have htN := (le_max_left N 360000000000000000).trans ht
  have hbig := (le_max_right N 360000000000000000).trans ht
  let X := t ^ 6000000
  let L : ℝ := 6000000 * Real.log t
  let A := FareySharpMertens.A t
  let P := FareySharpMertens.primes t
  let F := fun n => ((targetPairs n).card : ℝ)
  have tx : t ≤ X := Nat.le_self_pow (by decide) t
  have pm (p : ℕ) (hp : p ∈ P) : p.Prime ∧ 2 < p ∧ p ≤ (2 * (1500000 * X)).sqrt := by
    obtain ⟨ne, h⟩ := Finset.mem_erase.mp hp
    obtain ⟨lt, pr⟩ := Nat.mem_primesBelow.mp h
    refine ⟨pr, by have := pr.two_le; omega, Nat.le_sqrt.mpr ?_⟩
    have sq := Nat.mul_self_le_mul_self (show p ≤ t ^ 3000000 by omega)
    have e : t ^ 3000000 * t ^ 3000000 = X := (pow_add t 3000000 3000000).symm
    omega
  have nn (p : ℕ) (hp : p ∈ P) : 0 ≤ 1 - 1 / (p : ℝ) := by
    have o : (1 : ℝ) ≤ p := by exact_mod_cast (pm p hp).1.one_le
    simpa [one_div] using sub_nonneg.mpr (inv_le_one_of_one_le₀ o)
  have vol := even_volTerm_sum_Icc (1500000 * X) (1500500 * X) (by omega) (by omega) P pm
  rw [Finset.prod_pow] at vol
  have summed := sum_to_even_half X F volTerm (fun _ => Nat.cast_nonneg _) (fun n hn he => by
    have raw := hN n (by omega) he
    dsimp only at raw
    have hset : targetPairs n = {x12 ∈ {x6 ∈ {x4 ∈ Icc ((n + 2) / 3) (2 * n / 3) |
        ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ < x4.minFac ∧ Nat.Prime x4.minFac ∧ Nat.Prime (x4 / x4.minFac)} |
        n - x6 ∈ {x4 ∈ Icc ((n + 2) / 3) (2 * n / 3) |
        ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ < x4.minFac ∧ Nat.Prime x4.minFac ∧ Nat.Prime (x4 / x4.minFac)}} |
        x12.minFac ≤ ⌊Real.exp (Real.log (n : ℝ) / 2 - 2 * Real.log (n : ℝ) ^ (2 / 3 : ℝ))⌋₊ ∧
        (n - x12).minFac ≤ ⌊Real.exp (Real.log (n : ℝ) / 2 - 2 * Real.log (n : ℝ) ^ (2 / 3 : ℝ))⌋₊ ∧
        ⌊(n : ℝ) ^ (2 / 5 : ℝ)⌋₊ < (n - x12).minFac} := by
      ext u
      simp [targetPairs, sideSet, capCut, highCut]
    have hvol : volTerm n = ((Icc ((n + 2) / 3) (2 * n / 3)).card : ℝ) * (n.totient : ℝ) / (n : ℝ) *
        ∏ x5 ∈ filter Nat.Prime (Icc 2 n.sqrt) with ¬ x5 ∣ n, (1 - 2 / (x5 : ℝ)) := by
      unfold volTerm
      congr 1
    dsimp only [F]
    rwa [hset, hvol])
  have hi := summed.trans (mul_le_mul_of_nonneg_left vol (by norm_num))
  have tr : (360000000000000000 : ℝ) ≤ t := by exact_mod_cast hbig
  have lnn := Real.log_nonneg (by linarith : (1 : ℝ) ≤ t)
  have logle := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < t)
  have l2 := mul_self_le_mul_self lnn (by linarith : Real.log t ≤ t)
  have pw : (t : ℝ) ^ 3 ≤ (t : ℝ) ^ 6000000 := pow_le_pow_right₀ (by linarith) (by omega)
  have err : 10000 * L ^ 2 ≤ (X : ℝ) := by
    dsimp only [X, L]
    rw [Nat.cast_pow]
    nlinarith only [pw, l2, mul_le_mul_of_nonneg_right tr (sq_nonneg (t : ℝ))]
  have e := Real.sum_le_exp_of_nonneg (by norm_num : 0 ≤ (5761 / 10000 : ℝ)) 8
  norm_num [Finset.sum_range_succ, Nat.factorial_succ] at e
  have eg := Real.exp_lt_exp.mpr farey_gamma_lower
  have g : (1779 / 1000 : ℝ) ≤ Real.exp Real.eulerMascheroniConstant := by linarith
  change L * A ≤ _ at mert
  rw [Real.exp_neg] at mert
  have ap : A * L ≤ (4 * 100001 / 100000) / (1779 / 1000) := by
    have inv := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1779 / 1000) g
    rw [one_div] at inv
    nlinarith only [mert, inv]
  apply normalized_contradiction (X : ℝ) L A _
  · exact_mod_cast (show 1 ≤ X by omega)
  · dsimp [L]; positivity
  · exact Finset.prod_nonneg nn
  · exact Finset.prod_le_one₀ nn (fun _ _ => sub_le_self _ (by positivity))
  · exact err
  · exact ap
  · exact lower
  · push_cast at hi
    convert hi using 1
    dsimp only [A, FareySharpMertens.A, P]
    ring
