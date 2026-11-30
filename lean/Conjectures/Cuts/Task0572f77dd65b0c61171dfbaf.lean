import Mathlib
import Conjectures.Goldbach.CentralSieveUpper

/-!
Unconditional proof of the Romanov fourth moment bound (L-goldbach-cut-0572f77dd65b0c61171dfbaf).

Credits and references:
- Proof structure following Discussion 5950: expand the fourth power into k-tuples (1 <= k <= 4)
  of distinct binary shifts, bound each simultaneous prime count uniformly via the Selberg upper
  sieve, and average the resulting singular-series factors over shift differences 2^h - 1.
- Reuses the verified Selberg sieve engine from Conjectures.Goldbach.CentralSieveUpper
  (OAI.Problem337.SelbergOptimal, OAI.Problem337.SelbergError, OAI.Problem337.PrimePairSieve,
  OAI.Problem337.zmod_predicate_Ico_discrepancy, and CentralSelberg).
- Adapts the dyadic order-averaging architecture of Conjectures.Goldbach.BinaryShiftSieveCost
  for the generalized singular-series weight 64000 / p.
-/

namespace RomanovFourthMoment

noncomputable section

open scoped BigOperators
open Finset

/-! ### Section 1: Generalized binary-shift singular-series average -/

private def primes5 (h : ℕ) : Finset ℕ :=
  (2 ^ h - 1).primeFactors.filter (fun p => 5 ≤ p)

private def pool5 (m : ℕ) : Finset ℕ :=
  (Finset.Icc 1 m).biUnion primes5

private def wM (p : ℕ) : ℝ := 64000 / (p : ℝ)
private def weightM (s : Finset ℕ) : ℝ := ∏ p ∈ s, wM p
private def massM (s : Finset ℕ) : ℝ := ∏ p ∈ s, (1 + wM p)
private def W16 (h : ℕ) : ℝ := ∏ p ∈ primes5 h, (1 + 16 / (p : ℝ))
private def ord2 (p : ℕ) : ℕ := orderOf (2 : ZMod p)
private def period5 (s : Finset ℕ) : ℕ := s.lcm ord2

private lemma info5 {m p : ℕ} (h : p ∈ pool5 m) : p.Prime ∧ 5 ≤ p := by
  obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp h
  exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hj).1, (Finset.mem_filter.mp hj).2⟩

private lemma powpred5 (p h : ℕ) : ord2 p ∣ h ↔ p ∣ 2 ^ h - 1 := by
  have h1 : 1 ≤ (2 : ℕ) ^ h := Nat.one_le_pow _ _ (by decide)
  rw [ord2, orderOf_dvd_iff_pow_eq_one, ← ZMod.natCast_eq_zero_iff, Nat.cast_sub h1]
  simp [sub_eq_zero]

private lemma mem_primes5 {L p h : ℕ} (hp : p ∈ pool5 L) (hh : 0 < h) :
    p ∈ primes5 h ↔ ord2 p ∣ h := by
  have hpos : 1 < (2 : ℕ) ^ h := one_lt_pow₀ (by decide) (by omega)
  simp only [primes5, Finset.mem_filter, Nat.mem_primeFactors, powpred5]
  have hi := info5 hp
  have hne : (2 : ℕ) ^ h - 1 ≠ 0 := by omega
  tauto

private lemma ord2_pos {L p : ℕ} (hp : p ∈ pool5 L) : 0 < ord2 p := by
  obtain ⟨j, hj, hm⟩ := Finset.mem_biUnion.mp hp
  have h1 := (Finset.mem_Icc.mp hj).1
  exact Nat.pos_of_dvd_of_pos ((mem_primes5 hp h1).mp hm) h1

private lemma pool5_card (m : ℕ) : (pool5 m).card ≤ m * m := by
  apply Finset.card_biUnion_le.trans
  calc
    _ ≤ ∑ _h ∈ Finset.Icc 1 m, m := by
      apply Finset.sum_le_sum
      intro h hh
      have h1 := (Finset.mem_Icc.mp hh).1
      let n : ℕ := 2 ^ h - 1
      have hpow : 1 < (2 : ℕ) ^ h := one_lt_pow₀ (by decide) (by omega)
      have hprod := Nat.le_of_dvd (show 0 < n by dsimp [n]; omega) (Nat.prod_primeFactors_dvd n)
      have h2 : 2 ^ n.primeFactors.card ≤ ∏ p ∈ n.primeFactors, p := by
        calc
          _ = ∏ _p ∈ n.primeFactors, 2 := by simp
          _ ≤ _ := Finset.prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
      have hpow' : 2 ^ n.primeFactors.card ≤ (2 : ℕ) ^ h :=
        (h2.trans hprod).trans (Nat.sub_le ..)
      exact (Finset.card_filter_le ..).trans
        (((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow').trans (Finset.mem_Icc.mp hh).2)
    _ = _ := by simp [Nat.card_Icc]

private lemma wM_nonneg (p : ℕ) : 0 ≤ wM p := by
  dsimp [wM]; positivity

private lemma pool5_growth :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, massM (pool5 (4 ^ k)) ≤ C * (2 : ℝ) ^ k := by
  obtain ⟨K, hK⟩ := exists_nat_gt (Real.exp 512000 + 4)
  let D := ∑ p ∈ K.primesLE, |wM p|
  refine ⟨Real.exp (D + 64000) * 2, by positivity, ?_⟩
  intro k
  let m : ℕ := 4 ^ k
  let y : ℕ := 16 ^ (k + 1)
  let S := pool5 m
  have hy : 1 ≤ y := Nat.one_le_pow _ _ (by decide)
  have hYr : (0 : ℝ) < y := by exact_mod_cast hy
  have hm : m * m ≤ y := by
    dsimp [m, y]; rw [← mul_pow, pow_succ]; norm_num
  have point (p : ℕ) (hp : p ∈ S) : wM p ≤
      (if p ≤ K then |wM p| else 0) +
      (if p ≤ y then Real.log p / p / 8 else 0) + 64000 / (y : ℝ) := by
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (info5 hp).1.pos
    by_cases h : p ≤ K
    · rw [ite_eq_left h]
      apply (le_abs_self _).trans
      apply (le_add_of_nonneg_right ?_).trans (le_add_of_nonneg_right (by positivity))
      split_ifs <;> positivity
    rw [ite_eq_right h, zero_add]
    have hpr : (K : ℝ) < p := by exact_mod_cast (lt_of_not_ge h)
    by_cases hpy : p ≤ y
    · rw [ite_eq_left hpy]
      have hlog : (512000 : ℝ) ≤ Real.log p := by
        rw [← Real.exp_le_exp, Real.exp_log hp0]
        linarith
      have hterm : wM p ≤ Real.log p / p / 8 := by
        dsimp [wM]
        rw [div_div]
        apply (div_le_div_iff₀ hp0 (by positivity)).mpr
        nlinarith [mul_le_mul_of_nonneg_right hlog hp0.le]
      exact hterm.trans (le_add_of_nonneg_right (by positivity))
    · rw [ite_eq_right hpy, zero_add]
      dsimp [wM]
      exact div_le_div_of_nonneg_left (by norm_num) hYr (by exact_mod_cast (le_of_not_ge hpy))
  have hs := Finset.sum_le_sum point
  simp only [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    ← Finset.sum_div] at hs
  have hD : (∑ p ∈ S.filter (fun p => p ≤ K), |wM p|) ≤ D :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => Nat.mem_primesLE.mpr
      ⟨(Finset.mem_filter.mp hp).2, (info5 (Finset.mem_filter.mp hp).1).1⟩)
      (fun _ _ _ => abs_nonneg _)
  have hY : (∑ p ∈ S.filter (fun p => p ≤ y), Real.log p / p) ≤ 2 * Real.log y := by
    apply (Finset.sum_le_sum_of_subset_of_nonneg (t := y.primesLE) ?_
      (by intros; positivity)).trans (CentralSelberg.weighted_harmonic y hy)
    intro p hp
    exact Nat.mem_primesLE.mpr
      ⟨(Finset.mem_filter.mp hp).2, (info5 (Finset.mem_filter.mp hp).1).1⟩
  have hc : (S.card : ℝ) ≤ y := by exact_mod_cast (pool5_card m).trans hm
  have hc' : (S.card : ℝ) * (64000 / y) ≤ 64000 := by
    rw [← mul_div_assoc, div_le_iff₀ hYr]; linarith
  have hprod : massM S ≤ Real.exp (∑ p ∈ S, wM p) := by
    rw [Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun p _ => by linarith [wM_nonneg p])
      (fun p _ => by linarith [Real.add_one_le_exp (wM p)])
  have hly : Real.log (y : ℝ) = (k + 1 : ℕ) * 4 * Real.log 2 := by
    dsimp [y]; push_cast
    rw [Real.log_pow, show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; push_cast; ring
  apply hprod.trans
  calc
    _ ≤ Real.exp (D + 64000 + ((k + 1 : ℕ) : ℝ) * Real.log 2) :=
      Real.exp_le_exp.mpr (by linarith only [hs, hD, hY, hc', hly])
    _ = _ := by
      rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2), pow_succ]
      ring

private lemma expansion5 (s : Finset ℕ) : massM s = ∑ t ∈ s.powerset, weightM t :=
  Finset.prod_one_add s

private lemma period5_pos {s : Finset ℕ} {L : ℕ} (h : s ⊆ pool5 L) : 0 < period5 s :=
  Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (fun _ hp => (ord2_pos (h hp)).ne'))

private lemma contained5 {s : Finset ℕ} {L h : ℕ} (hs : s ⊆ pool5 L) (hh : 0 < h) :
    s ⊆ primes5 h ↔ period5 s ∣ h := by
  rw [period5, Finset.lcm_dvd_iff]
  exact ⟨fun h p hp => (mem_primes5 (hs hp) hh).mp (h hp),
    fun h p hp => (mem_primes5 (hs hp) hh).mpr (h p hp)⟩

private lemma hits5 (L d : ℕ) : ((Finset.Icc 1 L).filter (fun h => d ∣ h)).card = L / d := by
  rw [← Nat.card_multiples' L d]
  congr 1
  ext h
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  omega

private lemma count_identity5 (L : ℕ) :
    ∑ h ∈ Finset.Icc 1 L, massM (primes5 h) =
      ∑ s ∈ (pool5 L).powerset, ((L / period5 s : ℕ) : ℝ) * weightM s := by
  classical
  let P := (pool5 L).powerset
  have row (h : ℕ) (hh : h ∈ Finset.Icc 1 L) : massM (primes5 h) =
      ∑ s ∈ P, if period5 s ∣ h then weightM s else 0 := by
    rw [expansion5, ← Finset.sum_filter]
    congr 1
    ext s
    simp only [P, Finset.mem_filter, Finset.mem_powerset]
    have hsub : primes5 h ⊆ pool5 L := fun p hp => Finset.mem_biUnion.mpr ⟨h, hh, hp⟩
    constructor
    · intro hs
      exact ⟨hs.trans hsub, (contained5 (hs.trans hsub) (Finset.mem_Icc.mp hh).1).mp hs⟩
    · rintro ⟨hs, hd⟩
      exact (contained5 hs (Finset.mem_Icc.mp hh).1).mpr hd
  rw [Finset.sum_congr rfl row, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hits5]

private lemma average_massM : ∃ A : ℝ, 0 < A ∧ ∀ L : ℕ,
    ∑ h ∈ Finset.Icc 1 L, massM (primes5 h) ≤ A * (L : ℝ) := by
  classical
  obtain ⟨C, hC, growth⟩ := pool5_growth
  refine ⟨5 * C, by positivity, ?_⟩
  intro L
  let P := (pool5 L).powerset
  let U (k : ℕ) := P.filter (fun s => period5 s ≤ 4 ^ k)
  let v (s : Finset ℕ) := ((L / period5 s : ℕ) : ℝ) * weightM s
  have wt (s : Finset ℕ) : 0 ≤ weightM s :=
    Finset.prod_nonneg fun p _ => wM_nonneg p
  have band {S : Finset (Finset ℕ)} {b k : ℕ} (hb : 0 < b) (hS : S ⊆ U k)
      (hlo : ∀ s ∈ S, b ≤ period5 s) :
      ∑ s ∈ S, v s ≤ ((L : ℝ) / b) * (C * (2 : ℝ) ^ k) := by
    have sub (s : Finset ℕ) (hs : s ∈ S) : s ⊆ pool5 L :=
      Finset.mem_powerset.mp (Finset.mem_filter.mp (hS hs)).1
    have sub' : S ⊆ (pool5 (4 ^ k)).powerset := by
      intro s hs
      apply Finset.mem_powerset.mpr
      have hp := period5_pos (sub s hs)
      have hupper := (Finset.mem_filter.mp (hS hs)).2
      have hin := (contained5 (sub s hs) hp).mpr (dvd_refl (period5 s))
      intro p hps
      exact Finset.mem_biUnion.mpr ⟨period5 s, Finset.mem_Icc.mpr ⟨hp, hupper⟩, hin hps⟩
    calc
      _ ≤ ∑ s ∈ S, ((L : ℝ) / b) * weightM s := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_right _ (wt s)
        exact Nat.cast_div_le.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg L)
          (by exact_mod_cast hb) (by exact_mod_cast hlo s hs))
      _ = ((L : ℝ) / b) * ∑ s ∈ S, weightM s := (Finset.mul_sum ..).symm
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply (Finset.sum_le_sum_of_subset_of_nonneg sub' (fun s _ _ => wt s)).trans
        rw [← expansion5]; exact growth k
  have cumulative (k : ℕ) : ∑ s ∈ U k, v s ≤ C * L * (5 - 4 / (2 : ℝ) ^ k) := by
    induction k with
    | zero =>
      have h := band (k := 0) (b := 1) (S := U 0) (by decide) (fun _ h => h)
        (fun s hs => period5_pos (Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1))
      norm_num [mul_comm] at h ⊢
      exact h
    | succ k ih =>
      let T := U (k + 1) \ U k
      have hu : U k ⊆ U (k + 1) := by
        intro s hs
        obtain ⟨hp, hl⟩ := Finset.mem_filter.mp hs
        exact Finset.mem_filter.mpr ⟨hp, hl.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩
      have h := band (k := k + 1) (b := 4 ^ k) (S := T) (by positivity) Finset.sdiff_subset (by
        intro s hs
        obtain ⟨hmem, hn⟩ := Finset.mem_sdiff.mp hs
        have hP := (Finset.mem_filter.mp hmem).1
        exact le_of_lt (lt_of_not_ge fun hle => hn (Finset.mem_filter.mpr ⟨hP, hle⟩)))
      have he : (∑ s ∈ T, v s) + (∑ s ∈ U k, v s) = ∑ s ∈ U (k + 1), v s :=
        Finset.sum_sdiff hu
      rw [← he]
      apply (add_le_add h ih).trans_eq
      push_cast
      rw [show (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k by rw [← mul_pow]; norm_num, pow_succ]
      field_simp; ring
  rw [count_identity5]
  change (∑ s ∈ P, v s) ≤ _
  have eq : ∑ s ∈ U L, v s = ∑ s ∈ P, v s := by
    apply Finset.sum_subset (Finset.filter_subset ..)
    intro s hs hnot
    have hlt : 4 ^ L < period5 s := lt_of_not_ge fun h => hnot (Finset.mem_filter.mpr ⟨hs, h⟩)
    have hL := L.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide : 2 ≤ 4) L)
    simp [v, Nat.div_eq_of_lt (hL.trans hlt)]
  rw [← eq]
  have hrem := mul_nonneg (mul_nonneg hC.le (Nat.cast_nonneg (α := ℝ) L))
    (show 0 ≤ 4 / (2 : ℝ) ^ L by positivity)
  exact (cumulative L).trans (by linarith only [hrem])

private lemma W16_one_le (h : ℕ) : 1 ≤ W16 h := by
  apply Finset.one_le_prod₀
  intro p _
  linarith [show (0 : ℝ) ≤ 16 / (p : ℝ) by positivity]

private lemma W16_pow6_le_massM (h : ℕ) : W16 h ^ 6 ≤ massM (primes5 h) := by
  unfold W16 massM
  rw [← Finset.prod_pow]
  apply Finset.prod_le_prod₀
  · intro p _; positivity
  · intro p hp
    have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2
    let t : ℝ := 16 / (p : ℝ)
    have ht0 : 0 ≤ t := by dsimp [t]; positivity
    have ht4 : t ≤ 4 := by
      dsimp [t]; rw [div_le_iff₀ (by linarith)]; linarith
    have ht2 : t ^ 2 ≤ 4 * t := by nlinarith
    have ht3 : t ^ 3 ≤ 16 * t := by nlinarith
    have ht4p : t ^ 4 ≤ 64 * t := by nlinarith
    have ht5 : t ^ 5 ≤ 256 * t := by nlinarith
    have ht6 : t ^ 6 ≤ 1024 * t := by nlinarith
    have hpoly : (1 + t) ^ 6 = 1 + 6 * t + 15 * t ^ 2 + 20 * t ^ 3 + 15 * t ^ 4 + 6 * t ^ 5 + t ^ 6 := by
      ring
    have hbound : (1 + t) ^ 6 ≤ 1 + 4000 * t := by linarith
    have hw : 1 + 4000 * t = 1 + wM p := by dsimp [t, wM]; ring
    linarith

private lemma average_W16_pow6 :
    ∃ A : ℝ, 0 < A ∧ ∀ L : ℕ, ∑ h ∈ Finset.Icc 1 L, W16 h ^ 6 ≤ A * (L : ℝ) := by
  obtain ⟨A, hA, havg⟩ := average_massM
  refine ⟨A, hA, fun L => ?_⟩
  exact (Finset.sum_le_sum (fun h _ => W16_pow6_le_massM h)).trans (havg L)

/-! ### Section 2: Uniform k-tuple Selberg upper bound sieve -/

private def ShiftRoot (S : Finset ℕ) (d : ℕ) :=
  {x : ZMod d // (∏ e ∈ S, (x - ((2 ^ e : ℕ) : ZMod d))) = 0}

private def shiftRootCount (S : Finset ℕ) (d : ℕ) : ℕ :=
  Nat.card (ShiftRoot S d)

private def shiftRootEquiv (S : Finset ℕ) (a b : ℕ) (hab : a.Coprime b) :
    ShiftRoot S (a * b) ≃ ShiftRoot S a × ShiftRoot S b := by
  let e := ZMod.chineseRemainder hab
  apply (Equiv.subtypeEquiv e.toEquiv ?_).trans Equiv.subtypeProdEquivProd
  intro x
  change (∏ k ∈ S, (x - ((2 ^ k : ℕ) : ZMod (a * b)))) = 0 ↔
    (∏ k ∈ S, ((e x).1 - ((2 ^ k : ℕ) : ZMod a))) = 0 ∧
      (∏ k ∈ S, ((e x).2 - ((2 ^ k : ℕ) : ZMod b))) = 0
  have h := e.injective.eq_iff (a := ∏ k ∈ S, (x - ((2 ^ k : ℕ) : ZMod (a * b)))) (b := 0)
  rw [map_prod, map_zero] at h
  have hfst : (∏ k ∈ S, e (x - ((2 ^ k : ℕ) : ZMod (a * b)))).1 =
      ∏ k ∈ S, ((e x).1 - ((2 ^ k : ℕ) : ZMod a)) := by
    rw [Prod.fst_prod]
    apply Finset.prod_congr rfl
    intro k _
    simp only [map_sub, map_natCast, Prod.fst_sub, Prod.fst_natCast]
  have hsnd : (∏ k ∈ S, e (x - ((2 ^ k : ℕ) : ZMod (a * b)))).2 =
      ∏ k ∈ S, ((e x).2 - ((2 ^ k : ℕ) : ZMod b)) := by
    rw [Prod.snd_prod]
    apply Finset.prod_congr rfl
    intro k _
    simp only [map_sub, map_natCast, Prod.snd_sub, Prod.snd_natCast]
  rw [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, hfst, hsnd] at h
  exact h.symm

private lemma shiftRootCount_mul (S : Finset ℕ) (a b : ℕ) (hab : a.Coprime b) :
    shiftRootCount S (a * b) = shiftRootCount S a * shiftRootCount S b := by
  unfold shiftRootCount
  rw [Nat.card_congr (shiftRootEquiv S a b hab), Nat.card_prod]

private lemma shiftRootCount_one (S : Finset ℕ) : shiftRootCount S 1 = 1 := by
  unfold shiftRootCount ShiftRoot
  have e : {x : ZMod 1 // (∏ k ∈ S, (x - ((2 ^ k : ℕ) : ZMod 1))) = 0} ≃ ZMod 1 :=
    Equiv.subtypeUnivEquiv (fun _ => Subsingleton.elim _ _)
  rw [Nat.card_congr e, Nat.card_zmod]

private lemma shiftRootCount_eq_filter_card (S : Finset ℕ) (d : ℕ) [NeZero d] :
    shiftRootCount S d =
      (Finset.univ.filter (fun x : ZMod d => (∏ k ∈ S, (x - ((2 ^ k : ℕ) : ZMod d))) = 0)).card := by
  classical
  unfold shiftRootCount ShiftRoot
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma shiftRootCount_prime (S : Finset ℕ) (p : ℕ) (hp : p.Prime) :
    shiftRootCount S p = (S.image (fun k => ((2 ^ k : ℕ) : ZMod p))).card := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  have hroots :
      (Finset.univ.filter (fun x : ZMod p => (∏ k ∈ S, (x - ((2 ^ k : ℕ) : ZMod p))) = 0)) =
        S.image (fun k => ((2 ^ k : ℕ) : ZMod p)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.prod_eq_zero_iff,
      sub_eq_zero, Finset.mem_image]
    constructor
    · rintro ⟨k, hk, hkx⟩; exact ⟨k, hk, hkx.symm⟩
    · rintro ⟨k, hk, hkx⟩; exact ⟨k, hk, hkx.symm⟩
  rw [shiftRootCount_eq_filter_card, hroots]

private lemma shiftRootCount_prime_pos (S : Finset ℕ) (hS : S.Nonempty) (p : ℕ) (hp : p.Prime) :
    0 < shiftRootCount S p := by
  rw [shiftRootCount_prime S p hp]
  exact Finset.card_pos.mpr (hS.image _)

private lemma shiftRootCount_prime_le (S : Finset ℕ) (p : ℕ) (hp : p.Prime) :
    shiftRootCount S p ≤ S.card := by
  rw [shiftRootCount_prime S p hp]
  exact Finset.card_image_le

private lemma shiftRootCount_prime_eq_card_of_good (S : Finset ℕ) (p : ℕ) (hp : p.Prime)
    (hp2 : 2 < p) (hgood : ∀ e ∈ S, ∀ f ∈ S, e < f → ¬ p ∣ 2 ^ (f - e) - 1) :
    shiftRootCount S p = S.card := by
  let : Fact p.Prime := ⟨hp⟩
  rw [shiftRootCount_prime S p hp]
  apply Finset.card_image_of_injOn
  intro e he f hf hef
  dsimp only at hef
  by_contra hne
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hpow : (2 : ZMod p) ^ e * ((2 : ZMod p) ^ (f - e) - 1) = 0 := by
      have hcast : ((2 ^ e : ℕ) : ZMod p) = (2 : ZMod p) ^ e := by push_cast; rfl
      have hcast' : ((2 ^ f : ℕ) : ZMod p) = (2 : ZMod p) ^ f := by push_cast; rfl
      rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' hlt.le]
      rw [← hcast, ← hcast', hef, sub_self]
    have hfac : (2 : ZMod p) ^ (f - e) - 1 = 0 := by
      rcases mul_eq_zero.mp hpow with hzero | hzero
      · exact absurd hzero (pow_ne_zero e h2ne)
      · exact hzero
    have hdvd : p ∣ 2 ^ (f - e) - 1 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ (by decide))]
      simpa using hfac
    exact hgood e he f hf hlt hdvd
  · have hpow : (2 : ZMod p) ^ f * ((2 : ZMod p) ^ (e - f) - 1) = 0 := by
      have hcast : ((2 ^ e : ℕ) : ZMod p) = (2 : ZMod p) ^ e := by push_cast; rfl
      have hcast' : ((2 ^ f : ℕ) : ZMod p) = (2 : ZMod p) ^ f := by push_cast; rfl
      rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' hgt.le]
      rw [← hcast, ← hcast', hef, sub_self]
    have hfac : (2 : ZMod p) ^ (e - f) - 1 = 0 := by
      rcases mul_eq_zero.mp hpow with hzero | hzero
      · exact absurd hzero (pow_ne_zero f h2ne)
      · exact hzero
    have hdvd : p ∣ 2 ^ (e - f) - 1 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ (by decide))]
      simpa using hfac
    exact hgood f hf e he hgt hdvd

private lemma shiftRootCount_prod_primes (S : Finset ℕ) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime) :
    shiftRootCount S (∏ p ∈ s, p) = ∏ p ∈ s, shiftRootCount S p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [shiftRootCount_one]
  | @insert p s hp ih =>
    have hpp := hs p (Finset.mem_insert_self p s)
    have hsp : ∀ q ∈ s, q.Prime := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    have hcop : p.Coprime (∏ q ∈ s, q) := by
      apply Nat.Coprime.prod_right
      intro q hq
      apply (Nat.coprime_primes hpp (hsp q hq)).mpr
      intro heq
      exact hp (heq ▸ hq)
    rw [Finset.prod_insert hp, shiftRootCount_mul S p _ hcop, ih hsp, Finset.prod_insert hp]

private lemma shiftRootCount_squarefree_le (S : Finset ℕ) (d : ℕ) (hd : Squarefree d) :
    shiftRootCount S d ≤ S.card ^ d.primeFactors.card := by
  calc
    shiftRootCount S d = shiftRootCount S (∏ p ∈ d.primeFactors, p) := by
      rw [Nat.prod_primeFactors_of_squarefree hd]
    _ = ∏ p ∈ d.primeFactors, shiftRootCount S p :=
      shiftRootCount_prod_primes S d.primeFactors (fun p hp => (Nat.mem_primeFactors.mp hp).1)
    _ ≤ ∏ _p ∈ d.primeFactors, S.card :=
      Finset.prod_le_prod fun p hp =>
        shiftRootCount_prime_le S p (Nat.mem_primeFactors.mp hp).1
    _ = S.card ^ d.primeFactors.card := by simp

private def shiftDensity (S : Finset ℕ) : ArithmeticFunction ℝ where
  toFun d := (shiftRootCount S d : ℝ) / (d : ℝ)
  map_zero' := by simp

private lemma shiftDensity_apply (S : Finset ℕ) (d : ℕ) :
    shiftDensity S d = (shiftRootCount S d : ℝ) / (d : ℝ) := rfl

private lemma shiftDensity_isMultiplicative (S : Finset ℕ) :
    (shiftDensity S).IsMultiplicative := by
  constructor
  · simp [shiftDensity_apply, shiftRootCount_one]
  · intro a b hab
    simp only [shiftDensity_apply, shiftRootCount_mul S a b hab, Nat.cast_mul, mul_div_mul_comm]

private def primes5LE (y : ℕ) : Finset ℕ :=
  y.primesLE.filter (fun p => 5 ≤ p)

private def prim5 (y : ℕ) : ℕ :=
  ∏ p ∈ primes5LE y, p

private lemma prim5_pos (y : ℕ) : 0 < prim5 y :=
  Finset.prod_pos fun p hp => (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1).pos

private lemma prim5_ne_zero (y : ℕ) : prim5 y ≠ 0 := (prim5_pos y).ne'

private lemma prim5_squarefree (y : ℕ) : Squarefree (prim5 y) := by
  classical
  have haux : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) → Squarefree (∏ p ∈ s, p) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert p s hp ih =>
      intro hs
      have hpp := hs p (Finset.mem_insert_self p s)
      have hsp : ∀ q ∈ s, q.Prime := fun q hq => hs q (Finset.mem_insert_of_mem hq)
      have hcop : p.Coprime (∏ q ∈ s, q) := by
        apply Nat.Coprime.prod_right
        intro q hq
        exact (Nat.coprime_primes hpp (hsp q hq)).mpr (fun heq => hp (heq ▸ hq))
      rw [Finset.prod_insert hp]
      exact (Nat.squarefree_mul hcop).mpr ⟨hpp.squarefree, ih hsp⟩
  exact haux (primes5LE y) (fun p hp => Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1)

private lemma primeFactors_prim5 (y : ℕ) : (prim5 y).primeFactors = primes5LE y :=
  Nat.primeFactors_prod (fun p hp => Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1)

private def shiftSieve (X y : ℕ) (S : Finset ℕ) (hS : S.Nonempty) (hS4 : S.card ≤ 4) :
    BoundingSieve :=
  OAI.Problem337.PrimePairSieve.imageSieve
    (Finset.Ico X (2 * X))
    (fun n => ∏ e ∈ S, (n - 2 ^ e))
    (prim5 y)
    (prim5_squarefree y)
    (shiftDensity S)
    (shiftDensity_isMultiplicative S)
    (fun p hp _ => by
      rw [shiftDensity_apply]
      exact div_pos (by exact_mod_cast shiftRootCount_prime_pos S hS p hp)
        (by exact_mod_cast hp.pos))
    (fun p hp hdvd => by
      have hp5 : 5 ≤ p := by
        have hmem : p ∈ (prim5 y).primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hp, hdvd, prim5_ne_zero y⟩
        rw [primeFactors_prim5] at hmem
        exact (Finset.mem_filter.mp hmem).2
      rw [shiftDensity_apply, div_lt_one (by exact_mod_cast hp.pos)]
      have hle : shiftRootCount S p ≤ 4 := (shiftRootCount_prime_le S p hp).trans hS4
      exact_mod_cast lt_of_le_of_lt hle (by omega : 4 < p))

private lemma shiftSieve_rem_lcm_bound (X y : ℕ) (S : Finset ℕ)
    (hS : S.Nonempty) (hS4 : S.card ≤ 4) (hfit : ∀ e ∈ S, 2 ^ e ≤ X)
    (a : ℕ) (ha : a ∈ (prim5 y).divisors) (b : ℕ) (hb : b ∈ (prim5 y).divisors) :
    |(shiftSieve X y S hS hS4).rem (Nat.lcm a b)| ≤
      (S.card : ℝ) ^ a.primeFactors.card * (S.card : ℝ) ^ b.primeFactors.card := by
  classical
  let d := Nat.lcm a b
  have ha0 : a ≠ 0 := (Nat.pos_of_mem_divisors ha).ne'
  have hb0 : b ≠ 0 := (Nat.pos_of_mem_divisors hb).ne'
  have hd0 : d ≠ 0 := Nat.lcm_ne_zero ha0 hb0
  let : NeZero d := ⟨hd0⟩
  have hdP : d ∣ prim5 y := Nat.lcm_dvd (Nat.dvd_of_mem_divisors ha) (Nat.dvd_of_mem_divisors hb)
  have hdsq : Squarefree d := (prim5_squarefree y).squarefree_of_dvd hdP
  have hrem : (shiftSieve X y S hS hS4).rem d =
      (((Finset.Ico X (2 * X)).filter (fun n => d ∣ ∏ e ∈ S, (n - 2 ^ e))).card : ℝ) -
        shiftDensity S d * ((Finset.Ico X (2 * X)).card : ℝ) := by
    unfold shiftSieve
    exact OAI.Problem337.PrimePairSieve.imageSieve_rem ..
  have hIco : Finset.Ico X (2 * X) = Finset.Ico X (X + X) := by rw [two_mul]
  have hcard : (Finset.Ico X (2 * X)).card = X := by
    rw [Nat.card_Ico]; omega
  have hfilter :
      (Finset.Ico X (2 * X)).filter (fun n => d ∣ ∏ e ∈ S, (n - 2 ^ e)) =
        (Finset.Ico X (X + X)).filter
          (fun n : ℕ => (∏ e ∈ S, ((n : ZMod d) - ((2 ^ e : ℕ) : ZMod d))) = 0) := by
    rw [hIco]
    apply Finset.filter_congr
    intro n hn
    have hnX : X ≤ n := (Finset.mem_Ico.mp hn).1
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_prod]
    have hprod : (∏ e ∈ S, ((n - 2 ^ e : ℕ) : ZMod d)) =
        ∏ e ∈ S, ((n : ZMod d) - ((2 ^ e : ℕ) : ZMod d)) := by
      apply Finset.prod_congr rfl
      intro e he
      exact Nat.cast_sub ((hfit e he).trans hnX)
    rw [hprod]
  have hdisc := OAI.Problem337.zmod_predicate_Ico_discrepancy d
    (fun x : ZMod d => (∏ e ∈ S, (x - ((2 ^ e : ℕ) : ZMod d))) = 0) X X
  rw [← shiftRootCount_eq_filter_card S d] at hdisc
  have hrem_le : |(shiftSieve X y S hS hS4).rem d| ≤ (shiftRootCount S d : ℝ) := by
    rw [hrem, hcard, hfilter, shiftDensity_apply]
    simpa [div_mul_eq_mul_div, mul_div_assoc, mul_comm] using hdisc
  have hpf : d.primeFactors ⊆ a.primeFactors ∪ b.primeFactors := by
    intro p hp
    obtain ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp hp
    have hmul : p ∣ a * b := hpd.trans (Nat.lcm_dvd_mul a b)
    rcases hpp.dvd_mul.mp hmul with hpa | hpb
    · exact Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hpp, hpa, ha0⟩)
    · exact Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hpp, hpb, hb0⟩)
  have hcard_pf : d.primeFactors.card ≤ a.primeFactors.card + b.primeFactors.card :=
    (Finset.card_le_card hpf).trans (Finset.card_union_le _ _)
  have hrc : shiftRootCount S d ≤ S.card ^ (a.primeFactors.card + b.primeFactors.card) :=
    (shiftRootCount_squarefree_le S d hdsq).trans
      (Nat.pow_le_pow_right (Finset.card_pos.mpr hS) hcard_pf)
  calc
    |(shiftSieve X y S hS hS4).rem d| ≤ (shiftRootCount S d : ℝ) := hrem_le
    _ ≤ ((S.card ^ (a.primeFactors.card + b.primeFactors.card) : ℕ) : ℝ) := by
      exact_mod_cast hrc
    _ = (S.card : ℝ) ^ a.primeFactors.card * (S.card : ℝ) ^ b.primeFactors.card := by
      rw [pow_add]; push_cast; rfl

private lemma shiftSieve_err_bound (X y z : ℕ) (S : Finset ℕ)
    (hS : S.Nonempty) (hS4 : S.card ≤ 4) (hfit : ∀ e ∈ S, 2 ^ e ≤ X) (hz : 1 ≤ z) :
    let s := shiftSieve X y S hS hS4
    s.errSum (BoundingSieve.lambdaSquared (OAI.Problem337.SelbergOptimal.optimalWeight s z)) ≤
      ((z : ℝ) * (1 + Real.log (z : ℝ)) ^ S.card) ^ 2 := by
  intro s
  have herr := OAI.Problem337.SelbergError.errSum_lambdaSquared_le_sq s
    (OAI.Problem337.SelbergOptimal.optimalWeight s z)
    (fun d => (S.card : ℝ) ^ d.primeFactors.card)
    (fun a ha b hb => shiftSieve_rem_lcm_bound X y S hS hS4 hfit a ha b hb)
  have hmass :
      (∑ d ∈ s.prodPrimes.divisors,
        |OAI.Problem337.SelbergOptimal.optimalWeight s z d| *
          (S.card : ℝ) ^ d.primeFactors.card) ≤
        (z : ℝ) * (1 + Real.log (z : ℝ)) ^ S.card := by
    calc
      _ ≤ ∑ d ∈ s.prodPrimes.divisors,
          if d ≤ z then (S.card : ℝ) ^ d.primeFactors.card else 0 := by
        apply Finset.sum_le_sum
        intro d hd
        by_cases hdz : d ≤ z
        · rw [ite_eq_left hdz]
          have hw : |OAI.Problem337.SelbergOptimal.optimalWeight s z d| ≤ 1 := by
            rw [OAI.Problem337.SelbergOptimal.optimalWeight_formula s z d
              (Nat.dvd_of_mem_divisors hd)]
            convert OAI.Problem337.SelbergOptimal.abs_normalized_complement_le_one s hz
              (Nat.dvd_of_mem_divisors hd) using 1
            unfold OAI.Problem337.SelbergOptimal.complementNormalizer
            congr 1
            ring
          simpa using mul_le_mul_of_nonneg_right hw
            (by positivity : 0 ≤ (S.card : ℝ) ^ d.primeFactors.card)
        · rw [ite_eq_right hdz,
            OAI.Problem337.SelbergOptimal.optimalWeight_eq_zero_of_lt s (lt_of_not_ge hdz)]
          simp
      _ = ∑ d ∈ s.prodPrimes.divisors.filter (fun d => d ≤ z),
          (S.card : ℝ) ^ d.primeFactors.card := (Finset.sum_filter _ _).symm
      _ ≤ _ := OAI.Problem337.SelbergError.sum_squarefree_pow_le _ S.card z
        (fun d hd => s.squarefree_of_mem_divisors_prodPrimes (Finset.mem_filter.mp hd).1)
        (by
          intro d hd
          obtain ⟨hdP, hdz⟩ := Finset.mem_filter.mp hd
          exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hdP, hdz⟩)
  exact herr.trans (pow_le_pow_left₀ (Finset.sum_nonneg (by intros; positivity)) hmass 2)

private def sWgt (S : Finset ℕ) (p : ℕ) : ℝ :=
  shiftDensity S p * (1 - shiftDensity S p)⁻¹

private def sMass (S : Finset ℕ) (y : ℕ) : ℝ :=
  ∏ p ∈ primes5LE y, (1 + sWgt S p)

private lemma sWgt_pos (S : Finset ℕ) (hS : S.Nonempty) (hS4 : S.card ≤ 4)
    (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) : 0 < sWgt S p := by
  have hpos : 0 < shiftDensity S p := by
    rw [shiftDensity_apply]
    exact div_pos (by exact_mod_cast shiftRootCount_prime_pos S hS p hp)
      (by exact_mod_cast hp.pos)
  have hlt : shiftDensity S p < 1 := by
    rw [shiftDensity_apply, div_lt_one (by exact_mod_cast hp.pos)]
    exact_mod_cast lt_of_le_of_lt ((shiftRootCount_prime_le S p hp).trans hS4) (by omega)
  exact mul_pos hpos (inv_pos.mpr (by linarith))

private lemma sWgt_ratio (S : Finset ℕ) (hS : S.Nonempty) (hS4 : S.card ≤ 4)
    (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    sWgt S p / (1 + sWgt S p) = shiftDensity S p := by
  have hlt : shiftDensity S p < 1 := by
    rw [shiftDensity_apply, div_lt_one (by exact_mod_cast hp.pos)]
    exact_mod_cast lt_of_le_of_lt ((shiftRootCount_prime_le S p hp).trans hS4) (by omega)
  have hpos := sWgt_pos S hS hS4 p hp hp5
  unfold sWgt at *
  field_simp
  ring

private lemma shiftSieve_normalizer_eq_sum (X y z : ℕ) (S : Finset ℕ)
    (hS : S.Nonempty) (hS4 : S.card ≤ 4) :
    OAI.Problem337.SelbergOptimal.normalizer (shiftSieve X y S hS hS4) z =
      ∑ t ∈ (primes5LE y).powerset,
        if (∏ p ∈ t, p) ≤ z then ∏ p ∈ t, sWgt S p else 0 := by
  classical
  let P := prim5 y
  let idx (t : Finset ℕ) : ℕ := ∏ p ∈ t, p
  have hprime (t : Finset ℕ) (ht : t ∈ (primes5LE y).powerset) : ∀ p ∈ t, p.Prime :=
    fun p hp => Nat.prime_of_mem_primesLE (Finset.mem_filter.mp ((Finset.mem_powerset.mp ht) hp)).1
  have hfac (t : Finset ℕ) (ht : t ∈ (primes5LE y).powerset) : (idx t).primeFactors = t :=
    Nat.primeFactors_prod (hprime t ht)
  have hmap : P.divisors = (primes5LE y).powerset.image idx := by
    ext d
    constructor
    · intro hd
      have hsq := (prim5_squarefree y).squarefree_of_dvd (Nat.dvd_of_mem_divisors hd)
      have hmono := Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) (prim5_ne_zero y)
      rw [primeFactors_prim5] at hmono
      exact Finset.mem_image.mpr
        ⟨d.primeFactors, Finset.mem_powerset.mpr hmono, Nat.prod_primeFactors_of_squarefree hsq⟩
    · intro hd
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hd
      exact Nat.mem_divisors.mpr
        ⟨Finset.prod_dvd_prod_of_subset _ _ _ (Finset.mem_powerset.mp ht), prim5_ne_zero y⟩
  unfold OAI.Problem337.SelbergOptimal.normalizer
  change (∑ d ∈ P.divisors, if d ≤ z then (shiftSieve X y S hS hS4).selbergTerms d else 0) = _
  rw [hmap, Finset.sum_image (fun a ha b hb hh =>
    (hfac a ha).symm.trans ((congrArg Nat.primeFactors hh).trans (hfac b hb)))]
  refine Finset.sum_congr rfl fun t ht => ?_
  split_ifs
  · rw [BoundingSieve.selbergTerms_apply]
    change shiftDensity S (idx t) *
        ∏ p ∈ (idx t).primeFactors, (1 - shiftDensity S p)⁻¹ = ∏ p ∈ t, sWgt S p
    rw [hfac t ht]
    dsimp only [idx]
    rw [(shiftDensity_isMultiplicative S).map_prod_of_prime t (hprime t ht)]
    exact Finset.prod_mul_distrib.symm
  · rfl

private lemma shiftSieve_retained (X y : ℕ) (S : Finset ℕ)
    (hS : S.Nonempty) (hS4 : S.card ≤ 4) (hy : 2 ≤ y) :
    sMass S y ≤
      2 * OAI.Problem337.SelbergOptimal.normalizer (shiftSieve X y S hS hS4) (y ^ (4 * S.card)) := by
  classical
  let k := S.card
  have hkpos : 0 < k := Finset.card_pos.mpr hS
  let T := (primes5LE y).powerset
  let idx (t : Finset ℕ) : ℕ := ∏ p ∈ t, p
  let W (t : Finset ℕ) : ℝ := ∏ p ∈ t, sWgt S p
  have hinfo {p : ℕ} (hp : p ∈ primes5LE y) : p.Prime ∧ 5 ≤ p :=
    ⟨Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩
  have wp (t : Finset ℕ) (ht : t ∈ T) : 0 ≤ W t :=
    Finset.prod_nonneg fun p hp =>
      (sWgt_pos S hS hS4 p (hinfo ((Finset.mem_powerset.mp ht) hp)).1
        (hinfo ((Finset.mem_powerset.mp ht) hp)).2).le
  have total : (∑ t ∈ T, W t) = sMass S y := (Finset.prod_one_add _).symm
  have hlogy : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast hy)
  have heavy_point (t : Finset ℕ) (ht : t ∈ T) :
      (if y ^ (4 * k) < idx t then W t else 0) * ((4 * k : ℕ) * Real.log (y : ℝ)) ≤
        W t * Real.log (idx t : ℝ) := by
    have hip : 0 < idx t :=
      Finset.prod_pos fun p hp => (hinfo ((Finset.mem_powerset.mp ht) hp)).1.pos
    split_ifs with hl
    · apply mul_le_mul_of_nonneg_left _ (wp t ht)
      have hlog := Real.log_le_log
        (show (0 : ℝ) < ((y ^ (4 * k) : ℕ) : ℝ) by positivity)
        (show ((y ^ (4 * k) : ℕ) : ℝ) ≤ (idx t : ℝ) by exact_mod_cast hl.le)
      simpa only [Nat.cast_pow, Real.log_pow] using hlog
    · rw [zero_mul]
      exact mul_nonneg (wp t ht) (Real.log_nonneg (by exact_mod_cast hip))
  have mean := CentralSelberg.powerset_moment (primes5LE y) (sWgt S) (fun p => Real.log (p : ℝ))
    (fun p hp => (sWgt_pos S hS hS4 p (hinfo hp).1 (hinfo hp).2).le)
  have hsumlog (t : Finset ℕ) (ht : t ∈ T) :
      Real.log (idx t : ℝ) = ∑ p ∈ t, Real.log (p : ℝ) := by
    unfold idx
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp
    exact_mod_cast (hinfo ((Finset.mem_powerset.mp ht) hp)).1.ne_zero
  have hbound :
      (∑ p ∈ primes5LE y, sWgt S p / (1 + sWgt S p) * Real.log (p : ℝ)) ≤
        (2 * k : ℕ) * Real.log (y : ℝ) := by
    calc
      _ ≤ ∑ p ∈ primes5LE y, (k : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) := by
        apply Finset.sum_le_sum
        intro p hp
        have ⟨hpp, hp5⟩ := hinfo hp
        rw [sWgt_ratio S hS hS4 p hpp hp5, shiftDensity_apply]
        have hrc : (shiftRootCount S p : ℝ) ≤ (k : ℝ) := by
          exact_mod_cast shiftRootCount_prime_le S p hpp
        have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpp.one_le)
        have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
        rw [div_mul_eq_mul_div, mul_div_assoc]
        exact mul_le_mul_of_nonneg_right hrc (div_nonneg hlogp hp0.le)
      _ = (k : ℝ) * ∑ p ∈ primes5LE y, Real.log (p : ℝ) / (p : ℝ) := (Finset.mul_sum ..).symm
      _ ≤ (k : ℝ) * ∑ p ∈ y.primesLE, Real.log (p : ℝ) / (p : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg k)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) (by intros; positivity)
      _ ≤ (k : ℝ) * (2 * Real.log (y : ℝ)) :=
        mul_le_mul_of_nonneg_left (CentralSelberg.weighted_harmonic y (by omega))
          (Nat.cast_nonneg k)
      _ = ((2 * k : ℕ) : ℝ) * Real.log (y : ℝ) := by push_cast; ring
  have hmass : 0 ≤ sMass S y := Finset.prod_nonneg fun p hp => by
    linarith [sWgt_pos S hS hS4 p (hinfo hp).1 (hinfo hp).2]
  have hmoment : (∑ t ∈ T, W t * Real.log (idx t : ℝ)) ≤
      sMass S y * (((2 * k : ℕ) : ℝ) * Real.log (y : ℝ)) := by
    calc
      _ = ∑ t ∈ (primes5LE y).powerset, (∏ p ∈ t, sWgt S p) * (∑ p ∈ t, Real.log (p : ℝ)) :=
        Finset.sum_congr rfl fun t ht => by rw [hsumlog t ht]
      _ = sMass S y * ∑ p ∈ primes5LE y, sWgt S p / (1 + sWgt S p) * Real.log (p : ℝ) := mean
      _ ≤ _ := mul_le_mul_of_nonneg_left hbound hmass
  have hheavy :
      (∑ t ∈ T, if y ^ (4 * k) < idx t then W t else 0) * (((4 * k : ℕ) : ℝ) * Real.log (y : ℝ)) ≤
        sMass S y * (((2 * k : ℕ) : ℝ) * Real.log (y : ℝ)) := by
    rw [Finset.sum_mul]
    exact (Finset.sum_le_sum heavy_point).trans hmoment
  have hsplit :
      (∑ t ∈ T, if idx t ≤ y ^ (4 * k) then W t else 0) +
        (∑ t ∈ T, if y ^ (4 * k) < idx t then W t else 0) = sMass S y := by
    rw [← Finset.sum_add_distrib, ← total]
    apply Finset.sum_congr rfl
    intro t _
    by_cases h : idx t ≤ y ^ (4 * k)
    · simp [h, not_lt.mpr h]
    · simp [h, lt_of_not_ge h]
  have hcoeff : 0 < ((2 * k : ℕ) : ℝ) * Real.log (y : ℝ) := by positivity
  have htail : 2 * (∑ t ∈ T, if y ^ (4 * k) < idx t then W t else 0) ≤ sMass S y := by
    have h4 : (((4 * k : ℕ) : ℝ) * Real.log (y : ℝ)) = 2 * (((2 * k : ℕ) : ℝ) * Real.log (y : ℝ)) := by
      push_cast; ring
    rw [h4] at hheavy
    nlinarith
  rw [shiftSieve_normalizer_eq_sum]
  change sMass S y ≤ 2 * (∑ t ∈ T, if idx t ≤ y ^ (4 * k) then W t else 0)
  linarith

private def orderedPairs (S : Finset ℕ) : Finset (ℕ × ℕ) :=
  (S ×ˢ S).filter (fun q => q.1 < q.2)

private lemma prod_biUnion_le_of_one_le {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ)
    (hf : ∀ b, 1 ≤ f b) :
    (∏ b ∈ s.biUnion t, f b) ≤ ∏ a ∈ s, ∏ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.prod_insert ha]
    have hunion : (∏ b ∈ t a ∪ s.biUnion t, f b) ≤
        (∏ b ∈ t a, f b) * (∏ b ∈ s.biUnion t, f b) := by
      rw [← Finset.prod_union_inter (s₁ := t a) (s₂ := s.biUnion t)]
      have hinter : 1 ≤ ∏ b ∈ t a ∩ s.biUnion t, f b := Finset.one_le_prod₀ (fun b _ => hf b)
      have hpos : 0 ≤ ∏ b ∈ t a ∪ s.biUnion t, f b :=
        Finset.prod_nonneg (fun b _ => le_trans zero_le_one (hf b))
      nlinarith
    have hta_pos : 0 ≤ ∏ b ∈ t a, f b :=
      Finset.prod_nonneg (fun b _ => le_trans zero_le_one (hf b))
    exact hunion.trans (mul_le_mul_of_nonneg_left ih hta_pos)

private lemma inv_one_sub_pow4_le (p : ℕ) (hp5 : 5 ≤ p) :
    ((1 - (p : ℝ)⁻¹)⁻¹) ^ 4 ≤ 1 + 16 / (p : ℝ) := by
  have hpR : (5 : ℝ) ≤ p := by exact_mod_cast hp5
  have hp0 : (0 : ℝ) < p := by linarith
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have h1 : (1 - (p : ℝ)⁻¹)⁻¹ = (p : ℝ) / ((p : ℝ) - 1) := by field_simp
  rw [h1, div_pow, div_le_iff₀ (pow_pos hp1 4)]
  have hpoly :
      (1 + 16 / (p : ℝ)) * ((p : ℝ) - 1) ^ 4 - (p : ℝ) ^ 4 =
        ((12 * (p : ℝ) - 58) * (p : ℝ) ^ 3 + (92 * (p : ℝ) - 63) * (p : ℝ) + 16) / (p : ℝ) := by
    field_simp; ring
  have hnum : 0 ≤ (12 * (p : ℝ) - 58) * (p : ℝ) ^ 3 + (92 * (p : ℝ) - 63) * (p : ℝ) + 16 := by
    nlinarith [pow_pos hp0 3]
  have hdiv : 0 ≤ ((12 * (p : ℝ) - 58) * (p : ℝ) ^ 3 + (92 * (p : ℝ) - 63) * (p : ℝ) + 16) / (p : ℝ) :=
    div_nonneg hnum hp0.le
  linarith

private lemma shiftSieve_euler_mass (S : Finset ℕ) (y : ℕ)
    (hS : S.Nonempty) (hS4 : S.card ≤ 4) :
    (Real.log ((y : ℝ) + 1)) ^ S.card ≤
      81 * (∏ q ∈ orderedPairs S, W16 (q.2 - q.1)) * sMass S y := by
  classical
  let k := S.card
  let T := y.primesLE
  let badPrimes := (orderedPairs S).biUnion (fun q => primes5 (q.2 - q.1))
  let loc (p : ℕ) : ℝ := if p ∈ badPrimes then 1 + 16 / (p : ℝ) else 1
  let wfac (p : ℕ) : ℝ := if 5 ≤ p then 1 + sWgt S p else 1
  let sfac (p : ℕ) : ℝ := if p = 2 then 16 else if p = 3 then 81 / 16 else 1
  have hloc_point (p : ℕ) (hp : p ∈ T) :
      ((1 - (p : ℝ)⁻¹)⁻¹) ^ k ≤ sfac p * loc p * wfac p := by
    have hpP := Nat.prime_of_mem_primesLE hp
    have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hpP.two_le
    have hbase1 : 1 ≤ (1 - (p : ℝ)⁻¹)⁻¹ := by
      rw [one_le_inv₀ (by
        have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
        linarith)]
      have : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
      linarith
    have hpow4 : ((1 - (p : ℝ)⁻¹)⁻¹) ^ k ≤ ((1 - (p : ℝ)⁻¹)⁻¹) ^ 4 :=
      pow_le_pow_right₀ hbase1 hS4
    by_cases h2 : p = 2
    · subst h2
      have hnot5 : ¬ (5 : ℕ) ≤ 2 := by omega
      have hnotb : 2 ∉ badPrimes := by
        simp only [badPrimes, Finset.mem_biUnion, primes5, Finset.mem_filter]
        rintro ⟨_, _, _, h5⟩; omega
      simp only [sfac, loc, wfac, hnot5, hnotb, if_true, if_false, mul_one]
      have : ((1 - (2 : ℝ)⁻¹)⁻¹) ^ 4 = 16 := by norm_num
      linarith
    · by_cases h3 : p = 3
      · subst h3
        have hnot5 : ¬ (5 : ℕ) ≤ 3 := by omega
        have hnotb : 3 ∉ badPrimes := by
          simp only [badPrimes, Finset.mem_biUnion, primes5, Finset.mem_filter]
          rintro ⟨_, _, _, h5⟩; omega
        simp only [sfac, loc, wfac, h2, hnot5, hnotb, if_true, if_false, mul_one]
        have : ((1 - (3 : ℝ)⁻¹)⁻¹) ^ 4 = 81 / 16 := by norm_num
        linarith
      · have hp5 : 5 ≤ p := by
          have := hpP.two_le
          by_contra hlt
          have h4 : p = 4 := by omega
          subst h4
          exact absurd hpP (by decide)
        have hsf : sfac p = 1 := by simp [sfac, h2, h3]
        have hwf : wfac p = 1 + sWgt S p := by simp [wfac, hp5]
        have hwpos : 0 < sWgt S p := sWgt_pos S hS hS4 p hpP hp5
        rw [hsf, hwf, one_mul]
        by_cases hbad : p ∈ badPrimes
        · simp only [loc, hbad, if_true]
          have h4 := hpow4.trans (inv_one_sub_pow4_le p hp5)
          have hge1 : 1 ≤ 1 + sWgt S p := by linarith
          nlinarith [show (0 : ℝ) ≤ 1 + 16 / (p : ℝ) by positivity]
        · simp only [loc, hbad, if_false, one_mul]
          have hgood : ∀ e ∈ S, ∀ f ∈ S, e < f → ¬ p ∣ 2 ^ (f - e) - 1 := by
            intro e he f hf hlt hdvd
            apply hbad
            refine Finset.mem_biUnion.mpr ⟨(e, f),
              Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨he, hf⟩, hlt⟩, ?_⟩
            have hne0 : 2 ^ (f - e) - 1 ≠ 0 := by
              have : 1 < 2 ^ (f - e) := one_lt_pow₀ (by decide) (by omega)
              omega
            exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpP, hdvd, hne0⟩, hp5⟩
          have hrc : shiftRootCount S p = k :=
            shiftRootCount_prime_eq_card_of_good S p hpP (by omega) hgood
          have hdens : shiftDensity S p = (k : ℝ) / (p : ℝ) := by
            rw [shiftDensity_apply, hrc]
          have hkp : (k : ℝ) / (p : ℝ) < 1 := by
            rw [div_lt_one (by positivity : (0 : ℝ) < p)]
            exact_mod_cast lt_of_le_of_lt hS4 (by omega : 4 < p)
          have hw_eq : 1 + sWgt S p = (1 - (k : ℝ) / (p : ℝ))⁻¹ := by
            unfold sWgt; rw [hdens]
            have hne : 1 - (k : ℝ) / (p : ℝ) ≠ 0 := by linarith
            calc
              1 + (k : ℝ) / (p : ℝ) * (1 - (k : ℝ) / (p : ℝ))⁻¹
                = (1 - (k : ℝ) / (p : ℝ)) * (1 - (k : ℝ) / (p : ℝ))⁻¹ +
                  (k : ℝ) / (p : ℝ) * (1 - (k : ℝ) / (p : ℝ))⁻¹ := by rw [mul_inv_cancel₀ hne]
              _ = ((1 - (k : ℝ) / (p : ℝ)) + (k : ℝ) / (p : ℝ)) * (1 - (k : ℝ) / (p : ℝ))⁻¹ := by
                rw [← add_mul]
              _ = (1 - (k : ℝ) / (p : ℝ))⁻¹ := by ring
          rw [hw_eq, inv_pow]
          apply inv_anti₀ (by linarith)
          have hbern := one_add_mul_le_pow (a := -(p : ℝ)⁻¹) (by
            have : (p : ℝ)⁻¹ ≤ 1 / 5 := by
              rw [inv_eq_one_div]
              exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp5)
            linarith) k
          simpa [sub_eq_add_neg, div_eq_mul_inv, mul_comm] using hbern
  have hsf_prod : (∏ p ∈ T, sfac p) ≤ 81 := by
    have hsplit : ∀ p : ℕ, sfac p = (if p = 2 then (16 : ℝ) else 1) * (if p = 3 then 81 / 16 else 1) := by
      intro p; dsimp [sfac]; split_ifs <;> first | omega | norm_num
    simp_rw [hsplit, Finset.prod_mul_distrib]
    have h2 : (∏ p ∈ T, if p = 2 then (16 : ℝ) else 1) ≤ 16 := by
      rw [Finset.prod_ite_eq']; split_ifs <;> norm_num
    have h3 : (∏ p ∈ T, if p = 3 then (81 / 16 : ℝ) else 1) ≤ 81 / 16 := by
      rw [Finset.prod_ite_eq']; split_ifs <;> norm_num
    have h2nn : 0 ≤ (∏ p ∈ T, if p = 2 then (16 : ℝ) else 1) :=
      Finset.prod_nonneg (fun _ _ => by split_ifs <;> norm_num)
    have h3nn : 0 ≤ (∏ p ∈ T, if p = 3 then (81 / 16 : ℝ) else 1) :=
      Finset.prod_nonneg (fun _ _ => by split_ifs <;> norm_num)
    nlinarith
  have hloc_prod : (∏ p ∈ T, loc p) ≤ ∏ q ∈ orderedPairs S, W16 (q.2 - q.1) := by
    have hfilt : (∏ p ∈ T, loc p) = ∏ p ∈ T.filter (fun p => p ∈ badPrimes), (1 + 16 / (p : ℝ)) := by
      dsimp [loc]; rw [Finset.prod_filter]
    rw [hfilt]
    have hsub : T.filter (fun p => p ∈ badPrimes) ⊆ badPrimes := fun _ hp => (Finset.mem_filter.mp hp).2
    have h1 : (∏ p ∈ T.filter (fun p => p ∈ badPrimes), (1 + 16 / (p : ℝ))) ≤
        ∏ p ∈ badPrimes, (1 + 16 / (p : ℝ)) :=
      Finset.prod_le_prod_of_subset_of_one_le₀ hsub
        (fun p _ => by positivity) (fun p _ _ => by linarith [show (0 : ℝ) ≤ 16 / (p : ℝ) by positivity])
    exact h1.trans (prod_biUnion_le_of_one_le (orderedPairs S) (fun q => primes5 (q.2 - q.1))
      (fun p => 1 + 16 / (p : ℝ)) (fun p => by linarith [show (0 : ℝ) ≤ 16 / (p : ℝ) by positivity]))
  have hwf_prod : (∏ p ∈ T, wfac p) = sMass S y := by
    dsimp [wfac, sMass, primes5LE, T]
    rw [Finset.prod_filter]
  have hloc_nn : 0 ≤ ∏ p ∈ T, loc p :=
    Finset.prod_nonneg (fun _ _ => by dsimp [loc]; split_ifs <;> positivity)
  have hwf_nn : 0 ≤ sMass S y :=
    Finset.prod_nonneg fun p hp => by
      have hpP := Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1
      have hp5 := (Finset.mem_filter.mp hp).2
      linarith [sWgt_pos S hS hS4 p hpP hp5]
  calc
    (Real.log ((y : ℝ) + 1)) ^ k
      ≤ (∏ p ∈ T, (1 - (p : ℝ)⁻¹)⁻¹) ^ k :=
        pow_le_pow_left₀ (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) y]))
          (CentralSelberg.harmonic_product y) k
    _ = ∏ p ∈ T, ((1 - (p : ℝ)⁻¹)⁻¹) ^ k := (Finset.prod_pow ..).symm
    _ ≤ ∏ p ∈ T, sfac p * loc p * wfac p :=
        Finset.prod_le_prod₀ (fun p hp => by
          have hpP := Nat.prime_of_mem_primesLE hp
          have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hpP.two_le
          have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
          positivity) hloc_point
    _ = (∏ p ∈ T, sfac p) * (∏ p ∈ T, loc p) * sMass S y := by
        simp only [Finset.prod_mul_distrib, hwf_prod]
    _ ≤ 81 * (∏ q ∈ orderedPairs S, W16 (q.2 - q.1)) * sMass S y := by
        apply mul_le_mul_of_nonneg_right _ hwf_nn
        exact mul_le_mul hsf_prod hloc_prod hloc_nn (by norm_num)

private def shiftPrimeCount (X : ℕ) (S : Finset ℕ) : ℕ :=
  ((Finset.Ico X (2 * X)).filter (fun n => ∀ e ∈ S, (n - 2 ^ e).Prime)).card

private lemma shiftPrimeCount_le_sifted (X y : ℕ) (S : Finset ℕ)
    (hS : S.Nonempty) (hS4 : S.card ≤ 4) (hfit : ∀ e ∈ S, 2 ^ e + y < X) :
    (shiftPrimeCount X S : ℝ) ≤ (shiftSieve X y S hS hS4).siftedSum := by
  unfold shiftSieve
  rw [OAI.Problem337.PrimePairSieve.imageSieve_siftedSum]
  exact_mod_cast Finset.card_le_card (by
    intro n hn
    obtain ⟨hnI, hpr⟩ := Finset.mem_filter.mp hn
    have hnX : X ≤ n := (Finset.mem_Ico.mp hnI).1
    refine Finset.mem_filter.mpr ⟨hnI, ?_⟩
    rw [prim5]
    apply Nat.Coprime.prod_left
    intro p hp
    have hpP := Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1
    have hpy : p ≤ y := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).1
    apply Nat.Coprime.prod_right
    intro e he
    have hne : Nat.Prime (n - 2 ^ e) := hpr e he
    have hlt : p < n - 2 ^ e := by
      have := hfit e he
      omega
    exact (Nat.coprime_primes hpP hne).mpr hlt.ne)

private lemma uniform_ktuple_sieve_bound :
    ∃ N0 : ℕ, ∀ X ≥ N0, ∀ S : Finset ℕ, S.Nonempty → S.card ≤ 4 →
      (∀ e ∈ S, e ≤ Nat.log 2 X / 2) →
      (shiftPrimeCount X S : ℝ) ≤
        (2 * 81 * (40 : ℝ) ^ 4 + 1) *
          ((X : ℝ) / (Real.log (X : ℝ)) ^ S.card) *
          (∏ q ∈ orderedPairs S, W16 (q.2 - q.1)) := by
  have hlo : (fun x : ℝ => (1 + Real.log x) ^ 8 * (Real.log x) ^ 4) =o[Filter.atTop]
      (fun x : ℝ => x ^ (1 / 5 : ℝ)) := by
    have h1 := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 60 by norm_num)
    have h12 : (fun x : ℝ => (Real.log x) ^ 12) =o[Filter.atTop] (fun x : ℝ => x ^ (1 / 5 : ℝ)) := by
      have hp := h1.pow (show (0 : ℕ) < 12 by decide)
      refine hp.congr' (Filter.Eventually.of_forall fun _ => rfl) ?_
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      norm_num
    have hdom : (fun x : ℝ => (1 + Real.log x) ^ 8 * (Real.log x) ^ 4) =O[Filter.atTop]
        (fun x : ℝ => (Real.log x) ^ 12) := by
      refine Asymptotics.IsBigO.of_bound (2 ^ 8) ?_
      filter_upwards [Filter.eventually_ge_atTop (Real.exp 1)] with x hx
      have hlog1 : 1 ≤ Real.log x := by
        rw [← Real.log_exp 1]
        exact Real.log_le_log (Real.exp_pos 1) hx
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      have hle : 1 + Real.log x ≤ 2 * Real.log x := by linarith
      have h8 : (1 + Real.log x) ^ 8 ≤ (2 * Real.log x) ^ 8 :=
        pow_le_pow_left₀ (by linarith) hle 8
      calc
        (1 + Real.log x) ^ 8 * Real.log x ^ 4
          ≤ (2 * Real.log x) ^ 8 * Real.log x ^ 4 :=
            mul_le_mul_of_nonneg_right h8 (by positivity)
        _ = 2 ^ 8 * Real.log x ^ 12 := by ring
    exact hdom.trans_isLittleO h12
  have hev := (hlo.bound (show (0 : ℝ) < 1 by norm_num))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨R, hR⟩ := hev
  obtain ⟨NR, hNR⟩ := exists_nat_gt (max R ((2 ^ 40 : ℕ) : ℝ))
  refine ⟨max NR (2 ^ 40), ?_⟩
  intro X hX S hS hS4 hSe
  have hX40 : 2 ^ 40 ≤ X := (le_max_right NR _).trans hX
  have hXR : R ≤ (X : ℝ) := by
    have h1 : R ≤ max R ((2 ^ 40 : ℕ) : ℝ) := le_max_left _ _
    have h2 : (NR : ℝ) ≤ (X : ℝ) := by exact_mod_cast (le_max_left _ (2 ^ 40)).trans hX
    linarith
  have hX4_nat : 4 < X := by
    have h4lt : 4 < 2 ^ 40 := by
      calc (4 : ℕ) = 2 ^ 2 := by decide
        _ < 2 ^ 40 := Nat.pow_lt_pow_right (by decide) (by omega)
    exact lt_of_lt_of_le h4lt hX40
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hXgt1 : (1 : ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hlogX_ge1 : 1 ≤ Real.log (X : ℝ) := by
    have h2e : Real.exp 1 ≤ (X : ℝ) := by
      have : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      have hX3 : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 3 ≤ X by omega)
      linarith
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) h2e
  let k := S.card
  let y : ℕ := ⌊(X : ℝ) ^ (1 / 40 : ℝ)⌋₊
  have hy2 : 2 ≤ y := by
    rw [Nat.le_floor_iff (by positivity)]
    have hpow : (2 : ℝ) ^ (40 : ℕ) ≤ (X : ℝ) := by exact_mod_cast hX40
    calc
      (2 : ℝ) = ((2 : ℝ) ^ (40 : ℕ)) ^ (1 / 40 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ (X : ℝ) ^ (1 / 40 : ℝ) := Real.rpow_le_rpow (by positivity) hpow (by norm_num)
  have hy_le : (y : ℝ) ≤ (X : ℝ) ^ (1 / 40 : ℝ) := Nat.floor_le (by positivity)
  have hy_lt : (X : ℝ) ^ (1 / 40 : ℝ) < (y : ℝ) + 1 := Nat.lt_floor_add_one _
  have hfit_y : ∀ e ∈ S, 2 ^ e + y < X := by
    intro e he
    have heL : 2 * e ≤ Nat.log 2 X := by
      have := hSe e he; omega
    have h2e_sq : (2 ^ e) ^ 2 ≤ X := by
      rw [← pow_mul, mul_comm]
      exact (Nat.pow_le_pow_right (by decide) heL).trans (Nat.pow_log_le_self 2 (by omega))
    have h2e_le : ((2 ^ e : ℕ) : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by
      have h1 : ((2 ^ e : ℕ) : ℝ) ^ (2 : ℕ) ≤ (X : ℝ) := by exact_mod_cast h2e_sq
      calc
        ((2 ^ e : ℕ) : ℝ) = (((2 ^ e : ℕ) : ℝ) ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ (X : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    have hhalf : (X : ℝ) ^ (1 / 2 : ℝ) < (X : ℝ) / 2 := by
      have hX4 : (4 : ℝ) < (X : ℝ) := by exact_mod_cast hX4_nat
      rw [← Real.sqrt_eq_rpow, Real.sqrt_lt' (by linarith)]
      nlinarith only [hX4]
    have hy_half : (y : ℝ) < (X : ℝ) / 2 := by
      have h1 : (X : ℝ) ^ (1 / 40 : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hXgt1.le (by norm_num)
      linarith
    have hsumR : ((2 ^ e + y : ℕ) : ℝ) < (X : ℝ) := by rw [Nat.cast_add]; linarith
    exact_mod_cast hsumR
  have hfit : ∀ e ∈ S, 2 ^ e ≤ X := fun e he => by have := hfit_y e he; omega
  let z : ℕ := y ^ (4 * k)
  have hz1 : 1 ≤ z := Nat.one_le_pow _ _ (by omega)
  let s := shiftSieve X y S hS hS4
  have hsel := OAI.Problem337.SelbergOptimal.siftedSum_le s hz1
  have hpr := shiftPrimeCount_le_sifted X y S hS hS4 hfit_y
  have herr := shiftSieve_err_bound X y z S hS hS4 hfit hz1
  have hret := shiftSieve_retained X y S hS hS4 hy2
  have heul := shiftSieve_euler_mass S y hS hS4
  have htot : s.totalMass = (X : ℝ) := by
    change ((Finset.Ico X (2 * X)).card : ℝ) = (X : ℝ)
    rw [Nat.card_Ico]; exact_mod_cast (show 2 * X - X = X by omega)
  -- Main term bound
  have hlogy : (1 / 40 : ℝ) * Real.log (X : ℝ) ≤ Real.log ((y : ℝ) + 1) := by
    have h1 : Real.log ((X : ℝ) ^ (1 / 40 : ℝ)) ≤ Real.log ((y : ℝ) + 1) :=
      Real.log_le_log (Real.rpow_pos_of_pos hXpos _) hy_lt.le
    simpa [Real.log_rpow hXpos] using h1
  have hlogk : ((1 / 40 : ℝ) * Real.log (X : ℝ)) ^ k ≤ (Real.log ((y : ℝ) + 1)) ^ k :=
    pow_le_pow_left₀ (by positivity) hlogy k
  have h40k : (40 : ℝ) ^ k ≤ (40 : ℝ) ^ 4 := pow_le_pow_right₀ (by norm_num) hS4
  have hnorm_pos : 0 < OAI.Problem337.SelbergOptimal.normalizer s z :=
    OAI.Problem337.SelbergOptimal.normalizer_pos s hz1
  have hW_ge1 : 1 ≤ ∏ q ∈ orderedPairs S, W16 (q.2 - q.1) :=
    Finset.one_le_prod₀ (fun q _ => W16_one_le (q.2 - q.1))
  have hmain :
      s.totalMass / OAI.Problem337.SelbergOptimal.normalizer s z ≤
        (2 * 81 * (40 : ℝ) ^ 4) * ((X : ℝ) / (Real.log (X : ℝ)) ^ k) *
          (∏ q ∈ orderedPairs S, W16 (q.2 - q.1)) := by
    rw [htot, div_le_iff₀ hnorm_pos]
    have hstep1 :
        (Real.log (X : ℝ)) ^ k ≤
          (40 : ℝ) ^ 4 * 81 * (∏ q ∈ orderedPairs S, W16 (q.2 - q.1)) *
            (2 * OAI.Problem337.SelbergOptimal.normalizer s z) := by
      have h1 : (Real.log (X : ℝ)) ^ k ≤ (40 : ℝ) ^ k * (Real.log ((y : ℝ) + 1)) ^ k := by
        have h40eq : Real.log (X : ℝ) = (40 : ℝ) * ((1 / 40 : ℝ) * Real.log (X : ℝ)) := by ring
        calc
          (Real.log (X : ℝ)) ^ k = ((40 : ℝ) * ((1 / 40 : ℝ) * Real.log (X : ℝ))) ^ k := by
            rw [← h40eq]
          _ = (40 : ℝ) ^ k * ((1 / 40 : ℝ) * Real.log (X : ℝ)) ^ k := mul_pow ..
          _ ≤ (40 : ℝ) ^ k * (Real.log ((y : ℝ) + 1)) ^ k :=
            mul_le_mul_of_nonneg_left hlogk (by positivity)
      have h2 : (40 : ℝ) ^ k * (Real.log ((y : ℝ) + 1)) ^ k ≤
          (40 : ℝ) ^ 4 * (Real.log ((y : ℝ) + 1)) ^ k :=
        mul_le_mul_of_nonneg_right h40k (pow_nonneg (Real.log_nonneg (by linarith)) k)
      have h3 : 81 * (∏ q ∈ orderedPairs S, W16 (q.2 - q.1)) * sMass S y ≤
          81 * (∏ q ∈ orderedPairs S, W16 (q.2 - q.1)) *
            (2 * OAI.Problem337.SelbergOptimal.normalizer s z) :=
        mul_le_mul_of_nonneg_left hret (by positivity)
      have h4 := heul.trans h3
      have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ (40 : ℝ) ^ 4)
      calc
        (Real.log (X : ℝ)) ^ k ≤ (40 : ℝ) ^ 4 * (Real.log ((y : ℝ) + 1)) ^ k := h1.trans h2
        _ ≤ (40 : ℝ) ^ 4 * (81 * (∏ q ∈ orderedPairs S, W16 (q.2 - q.1)) *
              (2 * OAI.Problem337.SelbergOptimal.normalizer s z)) := h5
        _ = _ := by ring
    have hlogk_pos : 0 < (Real.log (X : ℝ)) ^ k := pow_pos (by linarith) k
    have hXmul := mul_le_mul_of_nonneg_left hstep1 hXpos.le
    have hrhs_eq :
        2 * 81 * (40 : ℝ) ^ 4 * ((X : ℝ) / (Real.log (X : ℝ)) ^ k) *
          (∏ q ∈ orderedPairs S, W16 (q.2 - q.1)) *
          OAI.Problem337.SelbergOptimal.normalizer s z =
        ((X : ℝ) * ((40 : ℝ) ^ 4 * 81 * (∏ q ∈ orderedPairs S, W16 (q.2 - q.1)) *
          (2 * OAI.Problem337.SelbergOptimal.normalizer s z))) / (Real.log (X : ℝ)) ^ k := by
      ring
    rw [hrhs_eq, le_div_iff₀ hlogk_pos]
    exact hXmul
  -- Error term bound
  have hz_le_rpow : (z : ℝ) ≤ (X : ℝ) ^ (2 / 5 : ℝ) := by
    have h1 : (z : ℝ) ≤ ((X : ℝ) ^ (1 / 40 : ℝ)) ^ (4 * k) := by
      dsimp [z]; push_cast
      exact pow_le_pow_left₀ (Nat.cast_nonneg y) hy_le (4 * k)
    have h2 : ((X : ℝ) ^ (1 / 40 : ℝ)) ^ (4 * k) ≤ ((X : ℝ) ^ (1 / 40 : ℝ)) ^ (16 : ℕ) :=
      pow_le_pow_right₀ (Real.one_le_rpow hXgt1.le (by norm_num)) (by omega)
    have h3 : ((X : ℝ) ^ (1 / 40 : ℝ)) ^ (16 : ℕ) = (X : ℝ) ^ (2 / 5 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; norm_num
    linarith
  have hz_le_X : (z : ℝ) ≤ (X : ℝ) :=
    hz_le_rpow.trans (by
      calc (X : ℝ) ^ (2 / 5 : ℝ) ≤ (X : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hXgt1.le (by norm_num)
        _ = (X : ℝ) := Real.rpow_one _)
  have hlogz_le : Real.log (z : ℝ) ≤ Real.log (X : ℝ) :=
    Real.log_le_log (by exact_mod_cast hz1) hz_le_X
  have herr_le :
      ((z : ℝ) * (1 + Real.log (z : ℝ)) ^ k) ^ 2 ≤
        (X : ℝ) / (Real.log (X : ℝ)) ^ k := by
    have hlogz_nn : 0 ≤ Real.log (z : ℝ) := Real.log_nonneg (by exact_mod_cast hz1)
    have h1 : (1 + Real.log (z : ℝ)) ^ k ≤ (1 + Real.log (X : ℝ)) ^ 4 := by
      calc
        (1 + Real.log (z : ℝ)) ^ k ≤ (1 + Real.log (X : ℝ)) ^ k :=
          pow_le_pow_left₀ (by linarith) (by linarith) k
        _ ≤ (1 + Real.log (X : ℝ)) ^ 4 := pow_le_pow_right₀ (by linarith) hS4
    have h2 : ((z : ℝ) * (1 + Real.log (z : ℝ)) ^ k) ^ 2 ≤
        (X : ℝ) ^ (4 / 5 : ℝ) * (1 + Real.log (X : ℝ)) ^ 8 := by
      have hsq : (z : ℝ) ^ 2 ≤ (X : ℝ) ^ (4 / 5 : ℝ) := by
        calc
          (z : ℝ) ^ 2 ≤ ((X : ℝ) ^ (2 / 5 : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg z) hz_le_rpow 2
          _ = (X : ℝ) ^ (4 / 5 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; norm_num
      have hsq1 : ((1 + Real.log (z : ℝ)) ^ k) ^ 2 ≤ (1 + Real.log (X : ℝ)) ^ 8 := by
        calc
          ((1 + Real.log (z : ℝ)) ^ k) ^ 2 ≤ ((1 + Real.log (X : ℝ)) ^ 4) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h1 2
          _ = (1 + Real.log (X : ℝ)) ^ 8 := by ring
      rw [mul_pow]
      exact mul_le_mul hsq hsq1 (by positivity) (by positivity)
    have hR_app := hR (X : ℝ) hXR
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul] at hR_app
    have h3 : (X : ℝ) ^ (4 / 5 : ℝ) * (1 + Real.log (X : ℝ)) ^ 8 * (Real.log (X : ℝ)) ^ 4 ≤ (X : ℝ) := by
      calc
        (X : ℝ) ^ (4 / 5 : ℝ) * (1 + Real.log (X : ℝ)) ^ 8 * (Real.log (X : ℝ)) ^ 4
          = (X : ℝ) ^ (4 / 5 : ℝ) * ((1 + Real.log (X : ℝ)) ^ 8 * (Real.log (X : ℝ)) ^ 4) := by ring
        _ ≤ (X : ℝ) ^ (4 / 5 : ℝ) * (X : ℝ) ^ (1 / 5 : ℝ) :=
          mul_le_mul_of_nonneg_left hR_app (by positivity)
        _ = (X : ℝ) := by
          rw [← Real.rpow_add hXpos]; norm_num
    have hlogk4 : (Real.log (X : ℝ)) ^ k ≤ (Real.log (X : ℝ)) ^ 4 :=
      pow_le_pow_right₀ hlogX_ge1 hS4
    rw [le_div_iff₀ (pow_pos (by linarith) k)]
    have h4 : ((z : ℝ) * (1 + Real.log (z : ℝ)) ^ k) ^ 2 * (Real.log (X : ℝ)) ^ k ≤
        (X : ℝ) ^ (4 / 5 : ℝ) * (1 + Real.log (X : ℝ)) ^ 8 * (Real.log (X : ℝ)) ^ 4 :=
      mul_le_mul h2 hlogk4 (by positivity) (by positivity)
    exact h4.trans h3
  have herr_W : ((z : ℝ) * (1 + Real.log (z : ℝ)) ^ k) ^ 2 ≤
      ((X : ℝ) / (Real.log (X : ℝ)) ^ k) * (∏ q ∈ orderedPairs S, W16 (q.2 - q.1)) := by
    calc
      _ ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ k := herr_le
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hW_ge1
  calc
    (shiftPrimeCount X S : ℝ)
      ≤ s.siftedSum := hpr
    _ ≤ s.totalMass / OAI.Problem337.SelbergOptimal.normalizer s z +
        s.errSum (BoundingSieve.lambdaSquared (OAI.Problem337.SelbergOptimal.optimalWeight s z)) := hsel
    _ ≤ (2 * 81 * (40 : ℝ) ^ 4) * ((X : ℝ) / (Real.log (X : ℝ)) ^ k) *
          (∏ q ∈ orderedPairs S, W16 (q.2 - q.1)) +
        ((X : ℝ) / (Real.log (X : ℝ)) ^ k) * (∏ q ∈ orderedPairs S, W16 (q.2 - q.1)) := by
      exact add_le_add hmain (herr.trans herr_W)
    _ = _ := by ring

/-! ### Section 3: Summing singular-series products over k-subsets and fourth-moment expansion -/

private lemma orderedPairs_card_le_six (S : Finset ℕ) (hS4 : S.card ≤ 4) :
    (orderedPairs S).card ≤ 6 := by
  have h1 : 2 * (orderedPairs S).card ≤ S.card * (S.card - 1) := by
    let swap : ℕ × ℕ → ℕ × ℕ := fun q => (q.2, q.1)
    let U := orderedPairs S
    let V := U.image swap
    have hdisj : Disjoint U V := by
      rw [Finset.disjoint_left]
      intro q hqU hqV
      obtain ⟨_, hlt⟩ := Finset.mem_filter.mp hqU
      obtain ⟨r, hrU, hrq⟩ := Finset.mem_image.mp hqV
      obtain ⟨_, hrlt⟩ := Finset.mem_filter.mp hrU
      have h1 : r.2 = q.1 := congrArg Prod.fst hrq
      have h2 : r.1 = q.2 := congrArg Prod.snd hrq
      omega
    have hcardV : V.card = U.card := by
      apply Finset.card_image_of_injective
      intro a b h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    have hsub : U ∪ V ⊆ (S ×ˢ S).filter (fun q => q.1 ≠ q.2) := by
      intro q hq
      rcases Finset.mem_union.mp hq with hqU | hqV
      · obtain ⟨hp, hlt⟩ := Finset.mem_filter.mp hqU
        exact Finset.mem_filter.mpr ⟨hp, hlt.ne⟩
      · obtain ⟨r, hrU, rfl⟩ := Finset.mem_image.mp hqV
        obtain ⟨hp, hlt⟩ := Finset.mem_filter.mp hrU
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hlt.ne'⟩
    have hoff : ((S ×ˢ S).filter (fun q => q.1 ≠ q.2)).card = S.card * S.card - S.card := by
      have htot := Finset.card_filter_add_card_filter_not (s := S ×ˢ S) (p := fun q => q.1 = q.2)
      have hdiag : ((S ×ˢ S).filter (fun q => q.1 = q.2)).card = S.card := by
        have heq : (S ×ˢ S).filter (fun q => q.1 = q.2) = S.image (fun x => (x, x)) := by
          ext ⟨a, b⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨ha, _⟩, rfl⟩; exact ⟨a, ha, rfl, rfl⟩
          · rintro ⟨x, hx, rfl, rfl⟩; exact ⟨⟨hx, hx⟩, rfl⟩
        rw [heq, Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h)]
      rw [Finset.card_product, hdiag] at htot
      have hne_eq : (S ×ˢ S).filter (fun q => q.1 ≠ q.2) = (S ×ˢ S).filter (fun q => ¬ q.1 = q.2) := rfl
      rw [hne_eq]
      omega
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, hcardV, hoff] at hle
    have hmul : S.card * S.card - S.card = S.card * (S.card - 1) := by
      rw [Nat.mul_sub_left_distrib, mul_one]
    rw [hmul] at hle
    dsimp only [U] at hle
    omega
  have : S.card * (S.card - 1) ≤ 12 := by
    have : S.card - 1 ≤ 3 := by omega
    exact Nat.mul_le_mul hS4 this
  omega

private lemma prod_le_sum_pow6 {α : Type*} (T : Finset α) (hT : T.Nonempty) (hT6 : T.card ≤ 6)
    (f : α → ℝ) (hf : ∀ x ∈ T, 1 ≤ f x) :
    (∏ x ∈ T, f x) ≤ ∑ x ∈ T, f x ^ 6 := by
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image T f hT
  have hm1 : 1 ≤ f m := hf m hm
  calc
    (∏ x ∈ T, f x) ≤ ∏ _x ∈ T, f m :=
      Finset.prod_le_prod₀ (fun x hx => le_trans zero_le_one (hf x hx)) hmax
    _ = f m ^ T.card := by simp
    _ ≤ f m ^ 6 := pow_le_pow_right₀ hm1 hT6
    _ ≤ ∑ x ∈ T, f x ^ 6 :=
      Finset.single_le_sum (fun x hx => pow_nonneg (le_trans zero_le_one (hf x hx)) 6) hm

private lemma sum_orderedPairs_W16_pow6 (L : ℕ) (A : ℝ) (_hA : 0 < A)
    (havg : ∑ h ∈ Finset.Icc 1 L, W16 h ^ 6 ≤ A * (L : ℝ)) :
    ∑ q ∈ orderedPairs (Finset.Icc 1 L), W16 (q.2 - q.1) ^ 6 ≤ A * (L : ℝ) ^ 2 := by
  let f : ℕ × ℕ → ℕ × ℕ := fun q => (q.1, q.2 - q.1)
  have hinj : Set.InjOn f (orderedPairs (Finset.Icc 1 L)) := by
    intro a ha b hb hab
    dsimp only [f] at hab
    have ha1 := (Finset.mem_filter.mp ha).2
    have hb1 := (Finset.mem_filter.mp hb).2
    have ⟨h1, h2⟩ := Prod.mk.inj hab
    exact Prod.ext h1 (by omega)
  have hsub : (orderedPairs (Finset.Icc 1 L)).image f ⊆ (Finset.Icc 1 L) ×ˢ (Finset.Icc 1 L) := by
    intro r hr
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨hp, hlt⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hp
    obtain ⟨hq1_lo, hq1_hi⟩ := Finset.mem_Icc.mp hq1
    obtain ⟨hq2_lo, hq2_hi⟩ := Finset.mem_Icc.mp hq2
    dsimp only [f]
    exact Finset.mem_product.mpr ⟨hq1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  calc
    ∑ q ∈ orderedPairs (Finset.Icc 1 L), W16 (q.2 - q.1) ^ 6
      = ∑ r ∈ (orderedPairs (Finset.Icc 1 L)).image f, W16 r.2 ^ 6 := by
        rw [Finset.sum_image hinj]
    _ ≤ ∑ r ∈ (Finset.Icc 1 L) ×ˢ (Finset.Icc 1 L), W16 r.2 ^ 6 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = (L : ℝ) * ∑ h ∈ Finset.Icc 1 L, W16 h ^ 6 := by
        rw [Finset.sum_product]
        dsimp only
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        have : L + 1 - 1 = L := by omega
        rw [this]
    _ ≤ (L : ℝ) * (A * (L : ℝ)) := mul_le_mul_of_nonneg_left havg (Nat.cast_nonneg L)
    _ = A * (L : ℝ) ^ 2 := by ring

private lemma sum_ksubsets_W16 (k L : ℕ) (hk2 : 2 ≤ k) (hk4 : k ≤ 4) (A : ℝ) (hA : 0 < A)
    (havg : ∑ h ∈ Finset.Icc 1 L, W16 h ^ 6 ≤ A * (L : ℝ)) :
    ∑ S ∈ (Finset.Icc 1 L).powersetCard k, ∏ q ∈ orderedPairs S, W16 (q.2 - q.1) ≤
      A * (L : ℝ) ^ k := by
  classical
  have h1 :
      ∑ S ∈ (Finset.Icc 1 L).powersetCard k, ∏ q ∈ orderedPairs S, W16 (q.2 - q.1) ≤
        ∑ S ∈ (Finset.Icc 1 L).powersetCard k, ∑ q ∈ orderedPairs S, W16 (q.2 - q.1) ^ 6 := by
    apply Finset.sum_le_sum
    intro S hS
    have hcard : S.card = k := (Finset.mem_powersetCard.mp hS).2
    have hne : (orderedPairs S).Nonempty := by
      have h2 : 1 < S.card := by omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h2
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hlt⟩⟩
      · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩, hgt⟩⟩
    exact prod_le_sum_pow6 (orderedPairs S) hne (orderedPairs_card_le_six S (by omega))
      (fun q => W16 (q.2 - q.1)) (fun q _ => W16_one_le _)
  have h2 :
      ∑ S ∈ (Finset.Icc 1 L).powersetCard k, ∑ q ∈ orderedPairs S, W16 (q.2 - q.1) ^ 6 =
        ∑ q ∈ orderedPairs (Finset.Icc 1 L),
          (((Finset.Icc 1 L).powersetCard k).filter (fun S => q.1 ∈ S ∧ q.2 ∈ S)).card *
            W16 (q.2 - q.1) ^ 6 := by
    have hinner (S : Finset ℕ) (hS : S ∈ (Finset.Icc 1 L).powersetCard k) :
        ∑ q ∈ orderedPairs S, W16 (q.2 - q.1) ^ 6 =
          ∑ q ∈ orderedPairs (Finset.Icc 1 L),
            if q.1 ∈ S ∧ q.2 ∈ S then W16 (q.2 - q.1) ^ 6 else 0 := by
      rw [← Finset.sum_filter]
      congr 1
      ext ⟨a, b⟩
      have hsub := (Finset.mem_powersetCard.mp hS).1
      simp only [orderedPairs, Finset.mem_filter, Finset.mem_product]
      exact ⟨fun ⟨⟨ha, hb⟩, hlt⟩ => ⟨⟨⟨hsub ha, hsub hb⟩, hlt⟩, ha, hb⟩,
        fun ⟨⟨_, hlt⟩, ha, hb⟩ => ⟨⟨ha, hb⟩, hlt⟩⟩
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro q _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hfiber (q : ℕ × ℕ) (hq : q ∈ orderedPairs (Finset.Icc 1 L)) :
      (((Finset.Icc 1 L).powersetCard k).filter (fun S => q.1 ∈ S ∧ q.2 ∈ S)).card ≤
        L ^ (k - 2) := by
    have hlt : q.1 < q.2 := (Finset.mem_filter.mp hq).2
    let strip : Finset ℕ → Finset ℕ := fun S => (S.erase q.2).erase q.1
    have hinj : Set.InjOn strip
        (((Finset.Icc 1 L).powersetCard k).filter (fun S => q.1 ∈ S ∧ q.2 ∈ S)) := by
      intro S₁ hS₁ S₂ hS₂ heq
      obtain ⟨_, h1a, h1b⟩ := Finset.mem_filter.mp hS₁
      obtain ⟨_, h2a, h2b⟩ := Finset.mem_filter.mp hS₂
      have h1a' : q.1 ∈ S₁.erase q.2 := Finset.mem_erase.mpr ⟨hlt.ne, h1a⟩
      have h2a' : q.1 ∈ S₂.erase q.2 := Finset.mem_erase.mpr ⟨hlt.ne, h2a⟩
      have he1 : S₁.erase q.2 = S₂.erase q.2 := by
        dsimp only [strip] at heq
        rw [← Finset.insert_erase h1a', ← Finset.insert_erase h2a', heq]
      rw [← Finset.insert_erase h1b, ← Finset.insert_erase h2b, he1]
    have hsub :
        ((((Finset.Icc 1 L).powersetCard k).filter (fun S => q.1 ∈ S ∧ q.2 ∈ S)).image strip) ⊆
          (Finset.Icc 1 L).powersetCard (k - 2) := by
      intro T hT
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hT
      obtain ⟨hSp, ha, hb⟩ := Finset.mem_filter.mp hS
      obtain ⟨hSsub, hScard⟩ := Finset.mem_powersetCard.mp hSp
      refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
      · intro x hx
        exact hSsub (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
      · have ha' : q.1 ∈ S.erase q.2 := Finset.mem_erase.mpr ⟨hlt.ne, ha⟩
        rw [Finset.card_erase_of_mem ha', Finset.card_erase_of_mem hb, hScard]
        omega
    calc
      (((Finset.Icc 1 L).powersetCard k).filter (fun S => q.1 ∈ S ∧ q.2 ∈ S)).card
        = ((((Finset.Icc 1 L).powersetCard k).filter (fun S => q.1 ∈ S ∧ q.2 ∈ S)).image strip).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ ((Finset.Icc 1 L).powersetCard (k - 2)).card := Finset.card_le_card hsub
      _ = L.choose (k - 2) := by
          rw [Finset.card_powersetCard, Nat.card_Icc]
          have : L + 1 - 1 = L := by omega
          rw [this]
      _ ≤ L ^ (k - 2) := Nat.choose_le_pow L (k - 2)
  calc
    ∑ S ∈ (Finset.Icc 1 L).powersetCard k, ∏ q ∈ orderedPairs S, W16 (q.2 - q.1)
      ≤ ∑ q ∈ orderedPairs (Finset.Icc 1 L),
          (((Finset.Icc 1 L).powersetCard k).filter (fun S => q.1 ∈ S ∧ q.2 ∈ S)).card *
            W16 (q.2 - q.1) ^ 6 := h1.trans_eq h2
    _ ≤ ∑ q ∈ orderedPairs (Finset.Icc 1 L), (L : ℝ) ^ (k - 2) * W16 (q.2 - q.1) ^ 6 := by
      apply Finset.sum_le_sum
      intro q hq
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast hfiber q hq
    _ = (L : ℝ) ^ (k - 2) * ∑ q ∈ orderedPairs (Finset.Icc 1 L), W16 (q.2 - q.1) ^ 6 :=
      (Finset.mul_sum ..).symm
    _ ≤ (L : ℝ) ^ (k - 2) * (A * (L : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left (sum_orderedPairs_W16_pow6 L A hA havg) (by positivity)
    _ = A * (L : ℝ) ^ k := by
      rw [mul_left_comm, ← pow_add, Nat.sub_add_cancel hk2]

private lemma fourth_moment_expand (X L : ℕ) :
    ∑ n ∈ Finset.Ico X (2 * X),
      (((Finset.Icc 1 L).filter (fun e => (n - 2 ^ e).Prime)).card) ^ 4 ≤
      256 * ∑ k ∈ Finset.Icc 1 4,
        ∑ S ∈ (Finset.Icc 1 L).powersetCard k, shiftPrimeCount X S := by
  classical
  let B := Finset.Icc 1 L
  let Tup := Fintype.piFinset (fun _ : Fin 4 => B)
  have hpow4 (n : ℕ) :
      ((B.filter (fun e => (n - 2 ^ e).Prime)).card) ^ 4 =
        (Tup.filter (fun t => ∀ i : Fin 4, (n - 2 ^ (t i)).Prime)).card := by
    have hcard :
        (Tup.filter (fun t => ∀ i : Fin 4, (n - 2 ^ (t i)).Prime)) =
          Fintype.piFinset (fun _ : Fin 4 => B.filter (fun e => (n - 2 ^ e).Prime)) := by
      ext t
      simp only [Tup, Finset.mem_filter, Fintype.mem_piFinset]
      exact ⟨fun ⟨h1, h2⟩ i => ⟨h1 i, h2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩
    rw [hcard, Fintype.card_piFinset]
    simp
  have hswap :
      ∑ n ∈ Finset.Ico X (2 * X),
        ((B.filter (fun e => (n - 2 ^ e).Prime)).card) ^ 4 =
        ∑ t ∈ Tup, shiftPrimeCount X (Finset.univ.image t) := by
    simp_rw [hpow4]
    calc
      ∑ n ∈ Finset.Ico X (2 * X), (Tup.filter (fun t => ∀ i : Fin 4, (n - 2 ^ (t i)).Prime)).card
        = ∑ n ∈ Finset.Ico X (2 * X), ∑ t ∈ Tup,
            if ∀ i : Fin 4, (n - 2 ^ (t i)).Prime then 1 else 0 := by
          apply Finset.sum_congr rfl
          intro n _
          rw [Finset.card_filter]
      _ = ∑ t ∈ Tup, ∑ n ∈ Finset.Ico X (2 * X),
            if ∀ i : Fin 4, (n - 2 ^ (t i)).Prime then 1 else 0 := Finset.sum_comm
      _ = ∑ t ∈ Tup, shiftPrimeCount X (Finset.univ.image t) := by
          apply Finset.sum_congr rfl
          intro t _
          rw [← Finset.card_filter]
          unfold shiftPrimeCount
          congr 1
          ext n
          simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hn, hall⟩
            exact ⟨hn, fun e ⟨i, hi⟩ => hi ▸ hall i⟩
          · rintro ⟨hn, hall⟩
            exact ⟨hn, fun i => hall (t i) ⟨i, rfl⟩⟩
  rw [hswap]
  let AllS := (Finset.Icc 1 4).biUnion (fun k => B.powersetCard k)
  have himg : ∀ t ∈ Tup, Finset.univ.image t ∈ AllS := by
    intro t ht
    refine Finset.mem_biUnion.mpr ⟨(Finset.univ.image t).card, ?_, Finset.mem_powersetCard.mpr ⟨?_, rfl⟩⟩
    · refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
      · exact Finset.card_pos.mpr ⟨t 0, Finset.mem_image_of_mem t (Finset.mem_univ 0)⟩
      · exact (Finset.card_image_le).trans (by simp)
    · intro e he
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
      exact Fintype.mem_piFinset.mp ht i
  have hfiber (S : Finset ℕ) (hS : S ∈ AllS) :
      (Tup.filter (fun t => Finset.univ.image t = S)).card ≤ 256 := by
    have hS4 : S.card ≤ 4 := by
      obtain ⟨k, hk, hSk⟩ := Finset.mem_biUnion.mp hS
      rw [(Finset.mem_powersetCard.mp hSk).2]
      exact (Finset.mem_Icc.mp hk).2
    have hsub : Tup.filter (fun t => Finset.univ.image t = S) ⊆
        Fintype.piFinset (fun _ : Fin 4 => S) := by
      intro t ht
      rw [Fintype.mem_piFinset]
      intro i
      rw [← (Finset.mem_filter.mp ht).2]
      exact Finset.mem_image_of_mem t (Finset.mem_univ i)
    calc
      (Tup.filter (fun t => Finset.univ.image t = S)).card
        ≤ (Fintype.piFinset (fun _ : Fin 4 => S)).card := Finset.card_le_card hsub
      _ = S.card ^ 4 := by rw [Fintype.card_piFinset]; simp
      _ ≤ 4 ^ 4 := Nat.pow_le_pow_left hS4 4
      _ = 256 := by norm_num
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 4 : Set ℕ) (fun k => B.powersetCard k) := by
    intro k₁ _ k₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro S h1 h2
    exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
  calc
    ∑ t ∈ Tup, shiftPrimeCount X (Finset.univ.image t)
      = ∑ S ∈ AllS, ∑ t ∈ Tup.filter (fun t => Finset.univ.image t = S), shiftPrimeCount X S := by
        rw [← Finset.sum_fiberwise_of_maps_to himg]
        apply Finset.sum_congr rfl
        intro S _
        apply Finset.sum_congr rfl
        intro t ht
        rw [(Finset.mem_filter.mp ht).2]
    _ = ∑ S ∈ AllS, (Tup.filter (fun t => Finset.univ.image t = S)).card * shiftPrimeCount X S := by
        apply Finset.sum_congr rfl
        intro S _
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ S ∈ AllS, 256 * shiftPrimeCount X S :=
        Finset.sum_le_sum fun S hS => Nat.mul_le_mul_right _ (hfiber S hS)
    _ = 256 * ∑ S ∈ AllS, shiftPrimeCount X S := (Finset.mul_sum ..).symm
    _ = 256 * ∑ k ∈ Finset.Icc 1 4, ∑ S ∈ B.powersetCard k, shiftPrimeCount X S := by
        rw [Finset.sum_biUnion hdisj]

private lemma split_interval_card (n L : ℕ) :
    ({e ∈ Finset.Icc 1 (L / 2) | (n - 2 ^ e).Prime}.card +
      {e ∈ Finset.Icc (L / 2 + 1) L | (n - 2 ^ e).Prime}.card) =
      {e ∈ Finset.Icc 1 L | (n - 2 ^ e).Prime}.card := by
  have hdisj : Disjoint (Finset.Icc 1 (L / 2)) (Finset.Icc (L / 2 + 1) L) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    have := Finset.mem_Icc.mp h1
    have := Finset.mem_Icc.mp h2
    omega
  have hunion : Finset.Icc 1 (L / 2) ∪ Finset.Icc (L / 2 + 1) L = Finset.Icc 1 L := by
    ext e
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj),
    ← Finset.filter_union, hunion]

private lemma log_half_le_real_log (X : ℕ) (hX : 1 ≤ X) :
    ((Nat.log 2 X / 2 : ℕ) : ℝ) ≤ Real.log (X : ℝ) := by
  have hpow : (2 : ℕ) ^ (2 * (Nat.log 2 X / 2)) ≤ X :=
    (Nat.pow_le_pow_right (by decide) (by omega : 2 * (Nat.log 2 X / 2) ≤ Nat.log 2 X)).trans
      (Nat.pow_log_le_self 2 (by omega))
  have hpowR : ((2 : ℝ) ^ (2 * (Nat.log 2 X / 2))) ≤ (X : ℝ) := by exact_mod_cast hpow
  have hlog : Real.log ((2 : ℝ) ^ (2 * (Nat.log 2 X / 2))) ≤ Real.log (X : ℝ) :=
    Real.log_le_log (by positivity) hpowR
  rw [Real.log_pow] at hlog
  push_cast at hlog
  have h2log2 : (1 : ℝ) ≤ 2 * Real.log 2 := by
    have h4 : Real.exp 1 ≤ (4 : ℝ) := Real.exp_one_lt_d9.le.trans (by norm_num)
    have hl : (1 : ℝ) ≤ Real.log (4 : ℝ) := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) h4
    have h4eq : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
    linarith
  nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 X / 2)]

private theorem main_bound :
    ∃ (C : ℝ), 0 < C ∧ ∃ (N0 : ℕ), ∀ X ≥ N0,
      have L : ℕ := Nat.log 2 X / 2
      have odds : Finset ℕ := Finset.filter Odd (Finset.Ico X (2 * X))
      have r1 : ℕ → ℕ := fun n => {e ∈ Finset.Icc 1 (L / 2) | Nat.Prime (n - 2 ^ e)}.card
      have r2 : ℕ → ℕ := fun n => {e ∈ Finset.Icc (L / 2 + 1) L | Nat.Prime (n - 2 ^ e)}.card
      ((∑ n ∈ odds, (r1 n + r2 n) ^ 4 : ℕ) : ℝ) ≤ C * (X : ℝ) := by
  obtain ⟨A, hA, havg⟩ := average_W16_pow6
  obtain ⟨N0, hsieve⟩ := uniform_ktuple_sieve_bound
  let K : ℝ := 2 * 81 * (40 : ℝ) ^ 4 + 1
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨256 * K * (1 + 3 * A), by positivity, max N0 4, ?_⟩
  intro X hX
  have hXN0 : N0 ≤ X := (le_max_left _ _).trans hX
  have hX4 : 4 ≤ X := (le_max_right _ _).trans hX
  have hlogX_pos : 0 < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast lt_of_lt_of_le (by decide : 1 < 4) hX4)
  let L : ℕ := Nat.log 2 X / 2
  have hL_le : (L : ℝ) ≤ Real.log (X : ℝ) := log_half_le_real_log X (by omega)
  have hodds :
      ∑ n ∈ Finset.filter Odd (Finset.Ico X (2 * X)),
        ({e ∈ Finset.Icc 1 (L / 2) | (n - 2 ^ e).Prime}.card +
          {e ∈ Finset.Icc (L / 2 + 1) L | (n - 2 ^ e).Prime}.card) ^ 4 ≤
        ∑ n ∈ Finset.Ico X (2 * X),
          ({e ∈ Finset.Icc 1 L | (n - 2 ^ e).Prime}.card) ^ 4 := by
    calc
      _ = ∑ n ∈ Finset.filter Odd (Finset.Ico X (2 * X)),
            ({e ∈ Finset.Icc 1 L | (n - 2 ^ e).Prime}.card) ^ 4 := by
        apply Finset.sum_congr rfl
        intro n _
        rw [split_interval_card n L]
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset ..)
  have hstep :
      ((∑ n ∈ Finset.filter Odd (Finset.Ico X (2 * X)),
          ({e ∈ Finset.Icc 1 (L / 2) | (n - 2 ^ e).Prime}.card +
            {e ∈ Finset.Icc (L / 2 + 1) L | (n - 2 ^ e).Prime}.card) ^ 4 : ℕ) : ℝ) ≤
        256 * ∑ k ∈ Finset.Icc 1 4,
          ∑ S ∈ (Finset.Icc 1 L).powersetCard k, (shiftPrimeCount X S : ℝ) := by
    have hnat := hodds.trans (fourth_moment_expand X L)
    exact_mod_cast hnat
  have hk_bound (k : ℕ) (hk : k ∈ Finset.Icc 1 4) :
      ∑ S ∈ (Finset.Icc 1 L).powersetCard k, (shiftPrimeCount X S : ℝ) ≤
        (if k = 1 then K * (X : ℝ) else K * A * (X : ℝ)) := by
    have ⟨hk1, hk4⟩ := Finset.mem_Icc.mp hk
    have hsum1 :
        ∑ S ∈ (Finset.Icc 1 L).powersetCard k, (shiftPrimeCount X S : ℝ) ≤
          K * ((X : ℝ) / (Real.log (X : ℝ)) ^ k) *
            ∑ S ∈ (Finset.Icc 1 L).powersetCard k, ∏ q ∈ orderedPairs S, W16 (q.2 - q.1) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro S hS
      obtain ⟨hSsub, hScard⟩ := Finset.mem_powersetCard.mp hS
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      have hS4' : S.card ≤ 4 := by omega
      have hSe : ∀ e ∈ S, e ≤ L := fun e he => (Finset.mem_Icc.mp (hSsub he)).2
      simpa [hScard, K] using hsieve X hXN0 S hSne hS4' hSe
    have hLk : (L : ℝ) ^ k / (Real.log (X : ℝ)) ^ k ≤ 1 := by
      rw [div_le_one (pow_pos hlogX_pos k)]
      exact pow_le_pow_left₀ (Nat.cast_nonneg L) hL_le k
    by_cases hk_eq1 : k = 1
    · subst hk_eq1
      simp only [if_true]
      have h1 :
          ∑ S ∈ (Finset.Icc 1 L).powersetCard 1, ∏ q ∈ orderedPairs S, W16 (q.2 - q.1) = (L : ℝ) := by
        have hterm (S : Finset ℕ) (hS : S ∈ (Finset.Icc 1 L).powersetCard 1) :
            ∏ q ∈ orderedPairs S, W16 (q.2 - q.1) = 1 := by
          have hempty : orderedPairs S = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro q hq
            obtain ⟨hp, hlt⟩ := Finset.mem_filter.mp hq
            obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
            obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hS).2
            rw [ha, Finset.mem_singleton] at h1 h2
            omega
          rw [hempty, Finset.prod_empty]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
          Nat.card_Icc, Nat.choose_one_right, nsmul_eq_mul, mul_one]
        have : L + 1 - 1 = L := by omega
        rw [this]
      rw [h1] at hsum1
      calc
        _ ≤ K * ((X : ℝ) / (Real.log (X : ℝ)) ^ 1) * (L : ℝ) := hsum1
        _ = K * (X : ℝ) * ((L : ℝ) ^ 1 / (Real.log (X : ℝ)) ^ 1) := by ring
        _ ≤ K * (X : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hLk (by positivity)
        _ = K * (X : ℝ) := mul_one _
    · simp only [hk_eq1, if_false]
      have hk2 : 2 ≤ k := by omega
      have hsub := sum_ksubsets_W16 k L hk2 hk4 A hA (havg L)
      calc
        _ ≤ K * ((X : ℝ) / (Real.log (X : ℝ)) ^ k) * (A * (L : ℝ) ^ k) :=
          hsum1.trans (mul_le_mul_of_nonneg_left hsub (by positivity))
        _ = K * A * (X : ℝ) * ((L : ℝ) ^ k / (Real.log (X : ℝ)) ^ k) := by ring
        _ ≤ K * A * (X : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hLk (by positivity)
        _ = K * A * (X : ℝ) := mul_one _
  have hsum_k :
      (∑ k ∈ Finset.Icc 1 4,
        ∑ S ∈ (Finset.Icc 1 L).powersetCard k, (shiftPrimeCount X S : ℝ)) ≤
        K * (1 + 3 * A) * (X : ℝ) := by
    calc
      _ ≤ ∑ k ∈ Finset.Icc 1 4, (if k = 1 then K * (X : ℝ) else K * A * (X : ℝ)) :=
        Finset.sum_le_sum hk_bound
      _ = K * (1 + 3 * A) * (X : ℝ) := by
        rw [show (Finset.Icc 1 4 : Finset ℕ) = {1, 2, 3, 4} by decide]
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
          Finset.sum_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self,
          not_false_eq_true, if_true, if_false]
        ring
  calc
    _ ≤ 256 * ∑ k ∈ Finset.Icc 1 4,
          ∑ S ∈ (Finset.Icc 1 L).powersetCard k, (shiftPrimeCount X S : ℝ) := hstep
    _ ≤ 256 * (K * (1 + 3 * A) * (X : ℝ)) := mul_le_mul_of_nonneg_left hsum_k (by norm_num)
    _ = 256 * K * (1 + 3 * A) * (X : ℝ) := by ring

end

end RomanovFourthMoment

theorem Conjectures.Cuts.Task0572f77dd65b0c61171dfbaf : (∃ (x1 : ℝ),   (0 : ℝ) < x1 ∧     ∃ (x2 : ℕ),       ∀ x3 ≥ x2,         have x5 : ℕ := Nat.log (2 : ℕ) x3 / (2 : ℕ);         have x6 : Finset ℕ := Finset.filter Odd (Finset.Ico x3 ((2 : ℕ) * x3));         have x7 : ℕ → ℕ := fun (x7 : ℕ) => {x8 ∈ Finset.Icc (1 : ℕ) (x5 / (2 : ℕ)) | Nat.Prime (x7 - (2 : ℕ) ^ x8)}.card;         have x8 : ℕ → ℕ := fun (x8 : ℕ) => {x9 ∈ Finset.Icc (x5 / (2 : ℕ) + (1 : ℕ)) x5 | Nat.Prime (x8 - (2 : ℕ) ^ x9)}.card;         ↑(∑ x9 ∈ x6, (x7 x9 + x8 x9) ^ (4 : ℕ)) ≤ x1 * ↑x3) :=
  RomanovFourthMoment.main_bound
