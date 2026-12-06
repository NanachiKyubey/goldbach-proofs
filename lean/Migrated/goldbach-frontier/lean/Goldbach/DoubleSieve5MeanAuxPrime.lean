import Goldbach.DoubleSieve5MeanAuxFibre
import Goldbach.DoubleSieve5ProfilesAuxPhysical
import Goldbach.MajorArcSqrtAuxCharacter

/-! Uniform subinterval means for the degree-one terms of all three signed weights. -/

namespace Goldbach.DS5Mean

open Finset DS5Plan DS5Profile
open SieveRangeMean (phi_eq_one_iff)
open scoped Classical

noncomputable section

def logPrime (n : ℕ) : ℝ := if n.Prime then Real.log (n : ℝ) else 0

private theorem logPrime_nonneg (n : ℕ) : 0 ≤ logPrime n := by
  unfold logPrime
  split_ifs <;> first | exact Real.log_natCast_nonneg _ | exact le_rfl

theorem prime_prefix_bound (H : DirichletLZerosOnLine) :
    ∃ C : ℝ, 0 < C ∧ ∀ X n : ℕ, 3 ≤ X → n ≤ Y X →
      |(∑ j ∈ Ioc 0 n, logPrime j) - n| ≤ C * Real.sqrt (x X) * L X ^ 2 := by
  obtain ⟨K, hK, hG⟩ := majorArc_character_bound H
  refine ⟨8 * K + 4, by positivity, ?_⟩
  intro X n hX hnY
  have hx : 1 ≤ x X := Nat.one_le_cast.mpr (by omega)
  have hL := PowerSavingGap.one_le_L X
  by_cases hn : 2 ≤ n
  · let χ : DirichletCharacter ℂ 1 := 1
    have hχ (m : ℕ) : χ (m : ZMod 1) = 1 := by
      rw [Subsingleton.elim (m : ZMod 1) (1 : ZMod 1)]
      exact map_one χ
    have he (m : ℕ) : e (m * 0) = 1 := by simp [e]
    have hI : Icc 1 n = Ioc 0 n := by ext m; simp only [mem_Icc, mem_Ioc]; omega
    have hC := hG 1 χ n 0 hn (by norm_num)
    simp only [χ, if_true, abs_zero, mul_zero, add_zero, Real.sqrt_one, mul_one] at hC
    simp only [expSum, hI, hχ, χ, he, mul_one, sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul,
      mul_one] at hC
    have hsplit : (∑ j ∈ Ioc 0 n, ArithmeticFunction.vonMangoldt j) =
        (∑ j ∈ Ioc 0 n, logPrime j) + ∑ j ∈ Ioc 0 n, Exc.npL j := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      by_cases hj : j.Prime
      · simp [logPrime, Exc.npL, hj, ArithmeticFunction.vonMangoldt_apply_prime]
      · simp [logPrime, Exc.npL, hj]
    have hreal : |(∑ j ∈ Ioc 0 n, ArithmeticFunction.vonMangoldt j) - n| ≤
        K * Real.sqrt n * Real.log (2 * n) ^ 2 := by
      simp only [vM, ← Complex.ofReal_sum] at hC
      have he : (↑(∑ j ∈ Ioc 0 n, ArithmeticFunction.vonMangoldt j) : ℂ) - (n : ℂ) =
          ((∑ j ∈ Ioc 0 n, ArithmeticFunction.vonMangoldt j) - (n : ℝ) : ℝ) := by
        rw [Complex.ofReal_sub, Complex.ofReal_natCast]
      rw [he, Complex.norm_real, Real.norm_eq_abs] at hC
      simpa only [Nat.cast_one, mul_one] using hC
    have hlog : Real.log (2 * (n : ℝ)) ≤ 2 * L X := by
      have hY : (Y X : ℝ) = 2 * x X := by simp [Y, x]
      have hn' : (n : ℝ) ≤ 2 * x X := (Nat.cast_le.mpr hnY).trans_eq hY
      have h := Real.log_le_log (by positivity : (0 : ℝ) < 2 * n)
        (show 2 * (n : ℝ) ≤ (2 * x X) ^ (2 : ℕ) from by nlinarith only [hn', hx])
      rw [Real.log_pow] at h
      have hb := Real.log_natCast_nonneg (2 * X)
      rw [Nat.cast_mul] at hb
      norm_num at h hb
      unfold L
      linarith
    have hlog' : Real.log (n : ℝ) ≤ L X := by
      have h := Real.log_le_log (by positivity : (0 : ℝ) < n) (Nat.cast_le.mpr hnY)
      have hY : (Y X : ℝ) = 2 * x X := by simp [Y, x]
      rw [hY] at h
      unfold L
      linarith
    have hsqrt : Real.sqrt (n : ℝ) ≤ 2 * Real.sqrt (x X) := by
      have hY : (Y X : ℝ) = 2 * x X := by simp [Y, x]
      have h := Real.sqrt_le_sqrt ((Nat.cast_le.mpr hnY).trans_eq hY)
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at h
      have h₂ : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
      exact h.trans (mul_le_mul_of_nonneg_right h₂ (Real.sqrt_nonneg _))
    have hnp := Exc.sum_npL_le (N := n) (by omega)
    have hnp' : (∑ j ∈ Ioc 0 n, Exc.npL j) ≤ 4 * Real.sqrt (x X) * L X ^ 2 := by
      have hlog₂ : Real.log (n : ℝ) ≤ L X ^ 2 := hlog'.trans (by nlinarith)
      refine hnp.trans ?_
      calc _ ≤ 2 * (2 * Real.sqrt (x X)) * L X ^ 2 := by
            gcongr
        _ = _ := by ring
    have hreal' : |(∑ j ∈ Ioc 0 n, ArithmeticFunction.vonMangoldt j) - n| ≤
        8 * K * Real.sqrt (x X) * L X ^ 2 := by
      refine hreal.trans ?_
      calc _ ≤ K * (2 * Real.sqrt (x X)) * (2 * L X) ^ 2 := by
            gcongr
            have h' := Real.log_natCast_nonneg (2 * n)
            simpa [Nat.cast_mul] using h'
        _ = _ := by ring
    have hnon := sum_nonneg (fun j (_ : j ∈ Ioc 0 n) => Exc.npL_nonneg j)
    have hcalc : (∑ j ∈ Ioc 0 n, logPrime j) - (n : ℝ) =
        ((∑ j ∈ Ioc 0 n, ArithmeticFunction.vonMangoldt j) - n) - ∑ j ∈ Ioc 0 n, Exc.npL j := by
      rw [hsplit]
      ring
    rw [hcalc]
    calc _ ≤ |(∑ j ∈ Ioc 0 n, ArithmeticFunction.vonMangoldt j) - n| + (∑ j ∈ Ioc 0 n, Exc.npL j) := by
          simpa only [abs_of_nonneg hnon] using (abs_sub
            ((∑ j ∈ Ioc 0 n, ArithmeticFunction.vonMangoldt j) - (n : ℝ)) (∑ j ∈ Ioc 0 n, Exc.npL j))
      _ ≤ _ := (add_le_add hreal' hnp').trans_eq (by ring)
  · have hn' : n = 0 ∨ n = 1 := by omega
    have hbig : 1 ≤ (8 * K + 4) * Real.sqrt (x X) * L X ^ 2 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_sqrt.mpr hx))
        (one_le_pow₀ hL)
    rcases hn' with rfl | rfl
    · simpa [logPrime] using zero_le_one.trans hbig
    · simpa [logPrime] using hbig

private theorem logPrime_subinterval (H : DirichletLZerosOnLine) (ε : ℝ) (hε : 0 < ε) :
    sr2Eventually fun X => ∀ a b : ℕ, a ≤ b → b ≤ Y X →
      |(∑ n ∈ Ioc a b, logPrime n) - (b - a : ℝ)| ≤ ε * x X := by
  obtain ⟨C, hC, hP⟩ := prime_prefix_bound H
  obtain ⟨X₀, hX₀, hb⟩ := ps_log_budget_of (2 * C / ε) (1 / 2) 2 (by norm_num)
  refine ⟨X₀, hX₀, ?_⟩
  intro X hX a b hab hbY
  have hX₃ := hX₀.trans hX
  have hbudget := hb X hX
  have hpos : 0 ≤ 2 * C / ε := by positivity
  rw [abs_of_nonneg hpos, ← Real.sqrt_eq_rpow] at hbudget
  have h := mul_le_mul_of_nonneg_left hbudget (show 0 ≤ ε * Real.sqrt (x X) by positivity)
  have hs : 2 * (C * Real.sqrt (x X) * L X ^ 2) ≤ ε * x X := by
    have hs₀ : (ε * Real.sqrt (x X)) * (2 * C / ε * L X ^ 2) =
        2 * (C * Real.sqrt (x X) * L X ^ 2) := by field_simp [hε.ne']
    have hx : 0 ≤ x X := Nat.cast_nonneg _
    rw [hs₀, mul_assoc ε, Real.mul_self_sqrt hx] at h
    exact h
  have hc := sum_Ioc_consecutive logPrime a.zero_le hab
  rw [add_comm] at hc
  have hin := eq_sub_of_add_eq hc
  rw [hin, show (∑ n ∈ Ioc 0 b, logPrime n) - (∑ n ∈ Ioc 0 a, logPrime n) - (b - a : ℝ) =
      ((∑ n ∈ Ioc 0 b, logPrime n) - b) - ((∑ n ∈ Ioc 0 a, logPrime n) - a) by ring]
  exact (abs_sub _ _).trans ((add_le_add (hP X b hX₃ hbY) (hP X a hX₃ (hab.trans hbY))).trans
    (by simpa only [two_mul] using hs))

theorem clipped_interval {I : ℕ → Finset ℕ} (hI : IntervalSupport I) (X lo hi : ℕ)
    (hne : (Ioc lo hi ∩ I X).Nonempty) : ∃ a b : ℕ, a ≤ b ∧ b ≤ hi ∧ Ioc lo hi ∩ I X = Ioc a b := by
  let S := Ioc lo hi ∩ I X
  let m := S.min' hne
  let b := S.max' hne
  have hm : m ∈ S := min'_mem _ _
  have hb : b ∈ S := max'_mem _ _
  have hm₀ : 0 < m := (Nat.zero_le _).trans_lt (mem_Ioc.mp (mem_inter.mp hm).1).1
  have hmb : m ≤ b := min'_le S _ hb
  refine ⟨m - 1, b, (Nat.sub_le ..).trans hmb, (mem_Ioc.mp (mem_inter.mp hb).1).2, ?_⟩
  change S = _
  ext n
  constructor
  · intro hn
    have hlo : m ≤ n := min'_le S _ hn
    exact mem_Ioc.mpr ⟨by omega, le_max' S _ hn⟩
  · intro hn
    obtain ⟨hnm, hnb⟩ := mem_Ioc.mp hn
    have hmn : m ≤ n := by omega
    refine mem_inter.mpr ⟨mem_Ioc.mpr
      ⟨(mem_Ioc.mp (mem_inter.mp hm).1).1.trans_le hmn, hnb.trans (mem_Ioc.mp (mem_inter.mp hb).1).2⟩,
      hI X hmn hnb (mem_inter.mp hm).2 (mem_inter.mp hb).2⟩

/-- A constant coefficient on the primes has the expected uniform degree-one mean.
The interval may be the core or either shoulder-extended support. -/
theorem prime_support_mean (H : DirichletLZerosOnLine) {I : ℕ → Finset ℕ} (hI : IntervalSupport I)
    (hscale : ∀ X, 16 ≤ X → ∀ n ∈ I X, x X / 16 ≤ (n : ℝ) ∧ n ≤ Y X) :
    SubintervalMean (fun X n => if n ∈ I X ∧ n.Prime then Real.log (x X) else 0) I 1 := by
  intro ε hε
  let δ := min 1 (ε / 2)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ₁ : δ ≤ 1 := min_le_left ..
  have hδε : δ ≤ ε / 2 := min_le_right ..
  obtain ⟨X₀, _, hlogPrime⟩ := logPrime_subinterval H δ hδ
  let T := max 8 (48 / ε)
  refine ⟨max 16 (max X₀ ⌈Real.exp T⌉₊), by omega, ?_⟩
  intro X hX lo hi _ hhi
  have hX₁ : 16 ≤ X := (le_max_left ..).trans hX
  have hX₀' : X₀ ≤ X := (le_max_left ..).trans ((le_max_right ..).trans hX)
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  have hlog : T ≤ Real.log (x X) := (Real.le_log_iff_exp_le hx).mpr
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right ..).trans ((le_max_right ..).trans hX))))
  have hlog₈ : 8 ≤ Real.log (x X) := (le_max_left ..).trans hlog
  have hlog₀ : 0 < Real.log (x X) := by linarith
  let S := Ioc lo hi ∩ I X
  let a (n : ℕ) : ℝ := if n.Prime then Real.log (x X) else 0
  have hmass : dsMassIv (fun X n => if n ∈ I X ∧ n.Prime then Real.log (x X) else 0) X lo hi = ∑ n ∈ S, a n := by
    unfold dsMassIv S
    rw [← filter_mem_eq_inter, sum_filter]
    exact sum_congr rfl fun n _ => by by_cases h : n ∈ I X <;> simp [h, a]
  rw [hmass, one_mul]
  change |(∑ n ∈ S, a n) - (S.card : ℝ)| ≤ ε * x X
  by_cases hS : S.Nonempty
  · obtain ⟨lo', hi', hl', hh', hEq⟩ := clipped_interval hI X lo hi hS
    change S = Ioc lo' hi' at hEq
    have hb := hlogPrime X hX₀' lo' hi' hl' (hh'.trans hhi)
    rw [← hEq] at hb
    have hcard : (S.card : ℝ) = (hi' : ℝ) - lo' := by rw [hEq, Nat.card_Ioc, Nat.cast_sub hl']
    rw [← hcard] at hb
    have hSle : (S.card : ℝ) ≤ 2 * x X := by
      have hsub : S ⊆ Ioc 0 (Y X) := fun n hn => mem_Ioc.mpr
        ⟨(Nat.zero_le _).trans_lt (mem_Ioc.mp (mem_inter.mp hn).1).1, (mem_Ioc.mp (mem_inter.mp hn).1).2.trans hhi⟩
      have he := card_le_card hsub
      rw [Nat.card_Ioc, Nat.sub_zero] at he
      exact (Nat.cast_le.mpr he).trans_eq (by simp [Y, x])
    have hsum : (∑ n ∈ S, logPrime n) ≤ 3 * x X := by
      have hδx := mul_le_mul_of_nonneg_right hδ₁ hx.le
      linarith [le_abs_self ((∑ n ∈ S, logPrime n) - S.card), hb]
    have hdiff (n : ℕ) (hn : n ∈ S) : |a n - logPrime n| ≤ (8 / Real.log (x X)) * logPrime n := by
      by_cases hp : n.Prime
      · simp only [a, logPrime, if_pos hp]
        obtain ⟨hmin, hmax⟩ := hscale X hX₁ n (mem_inter.mp hn).2
        have hmax' : (n : ℝ) ≤ 2 * x X := (Nat.cast_le.mpr hmax).trans_eq (by simp [Y, x])
        have h := log_scaled_close (by omega) hmin hmax'
        rw [← div_self hlog₀.ne', ← sub_div, abs_div, abs_of_pos hlog₀] at h
        have hl : |Real.log (n : ℝ) - Real.log (x X)| ≤ 4 := (div_le_div_iff_of_pos_right hlog₀).mp h
        have hnlog : Real.log (x X) / 2 ≤ Real.log (n : ℝ) := by linarith [neg_abs_le (Real.log (n : ℝ) - Real.log (x X))]
        rw [abs_sub_comm]
        refine hl.trans ?_
        calc (4 : ℝ) = (8 / Real.log (x X)) * (Real.log (x X) / 2) := by field_simp; norm_num
          _ ≤ _ := mul_le_mul_of_nonneg_left hnlog (by positivity)
      · simp [a, logPrime, hp]
    have hcomp : |(∑ n ∈ S, a n) - ∑ n ∈ S, logPrime n| ≤ ε / 2 * x X := by
      rw [← sum_sub_distrib]
      have h1 := (abs_sum_le_sum_abs _ _).trans (sum_le_sum hdiff)
      rw [← mul_sum] at h1
      refine h1.trans ?_
      have h2 : 8 / Real.log (x X) ≤ ε / 6 := by
        have ht : 48 / ε ≤ Real.log (x X) := (le_max_right ..).trans hlog
        have hh := (div_le_iff₀ hε).mp ht
        rw [div_le_iff₀ hlog₀]
        linarith only [hh]
      exact (mul_le_mul h2 hsum (sum_nonneg fun n _ => logPrime_nonneg n) (by positivity)).trans_eq (by ring)
    calc _ ≤ |(∑ n ∈ S, a n) - ∑ n ∈ S, logPrime n| + |(∑ n ∈ S, logPrime n) - S.card| := abs_sub_le _ _ _
      _ ≤ ε / 2 * x X + δ * x X := add_le_add hcomp hb
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hδε hx.le]
  · rw [not_nonempty_iff_eq_empty.mp hS]
    simp [le_of_lt (mul_pos hε hx)]

def primePart (W : DSWeight) : DSWeight := fun X n => if n.Prime then W X n else 0

private theorem weight_prime_eq {g : Layout} {τ : Table} {I : ℕ → Finset ℕ} (hg : ¬ g.admit g.H)
    (ht : g.cutoff ≤ 1 / 2) {X n : ℕ} (hX : 512 ≤ X) (hn : n ∈ I X) (hp : n.Prime)
    (hmin : x X / 16 ≤ (n : ℝ)) :
    weight g τ I X n = ((τ.constant : ℝ) / 10 ^ 8) * Real.log (x X) := by
  have hx : (512 : ℝ) ≤ x X := by unfold x; exact_mod_cast hX
  have hy : 1 < x (Y X) := Nat.one_lt_cast.mpr (by unfold Y; omega)
  have hY : x (Y X) = 2 * x X := by simp [Y, x]
  have hz : sr2Z (Y X) g.cutoff ≤ n := by
    apply Nat.ceil_le.mpr
    refine (Real.rpow_le_rpow_of_exponent_le hy.le ht).trans ?_
    rw [← Real.sqrt_eq_rpow, hY]
    apply (Real.sqrt_le_left (Nat.cast_nonneg n)).mpr
    calc 2 * x X ≤ (x X / 16) ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ x X by positivity)]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hmin 2
  have hφ : srPhi (sr2Z (Y X) g.cutoff) n = 1 := phi_eq_one_iff.mpr ⟨hp.pos, fun q hq => by
    rw [hp.primeFactors, mem_singleton] at hq
    simpa [hq] using hz⟩
  rw [weight, if_pos hn, supportedScore, if_pos ⟨hp.one_lt, hp.squarefree, hφ⟩]
  change Real.log (x X) * score g τ (relativePrimeVector n) = _
  rw [score_prime hg τ hp, mul_comm]

theorem primePart_table_mean (H : DirichletLZerosOnLine) (g : Layout) (τ : Table) {I : ℕ → Finset ℕ}
    (hg : ¬ g.admit g.H) (ht : g.cutoff ≤ 1 / 2) (hI : IntervalSupport I)
    (hscale : ∀ X, 16 ≤ X → ∀ n ∈ I X, x X / 16 ≤ (n : ℝ) ∧ n ≤ Y X) :
    SubintervalMean (primePart (weight g τ I)) I ((τ.constant : ℝ) / 10 ^ 8) := by
  intro ε hε
  let d := (τ.constant : ℝ) / 10 ^ 8
  let f : DSWeight := fun X n => if n ∈ I X ∧ n.Prime then Real.log (x X) else 0
  let δ := ε / (|d| + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨X₀, _, hmain⟩ := prime_support_mean H hI hscale δ hδ
  refine ⟨max 512 X₀, by omega, ?_⟩
  intro X hX lo hi hlo hhi
  have h₀ : 512 ≤ X := (le_max_left ..).trans hX
  have he (n : ℕ) : primePart (weight g τ I) X n = d * f X n := by
    by_cases hp : n.Prime
    · by_cases hn : n ∈ I X
      · simp only [primePart, f, hp, hn, and_self, if_true]
        exact weight_prime_eq hg ht h₀ hn hp (hscale X (by omega) n hn).1
      · simp [primePart, weight, f, hp, hn]
    · simp [primePart, f, hp]
  have heq : dsMassIv (primePart (weight g τ I)) X lo hi = d * dsMassIv f X lo hi := by
    unfold dsMassIv
    simp_rw [he, mul_sum]
  rw [heq, ← mul_sub, abs_mul]
  have hb := hmain X ((le_max_right ..).trans hX) lo hi hlo hhi
  simp only [one_mul] at hb
  refine (mul_le_mul_of_nonneg_left hb (abs_nonneg _)).trans ?_
  have htδ : |d| * δ ≤ ε := by
    calc _ ≤ (|d| + 1) * δ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by norm_num)) hδ.le
      _ = _ := by dsimp [δ]; rw [mul_comm, div_mul_cancel₀ _ (by positivity)]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right htδ (Nat.cast_nonneg _)

private theorem core_scale (X : ℕ) (_ : 16 ≤ X) (n : ℕ) (hn : n ∈ dsIv false X) :
    x X / 16 ≤ (n : ℝ) ∧ n ≤ Y X := by
  simp only [dsIv, dsLo, dsHi, Bool.false_eq_true, if_false, mem_Ioc] at hn
  have h : X ≤ n * 16 := by omega
  exact ⟨(div_le_iff₀ (by norm_num)).mpr (by unfold x; exact_mod_cast h), by unfold Y; omega⟩

private theorem extended_scale (right : Bool) (X : ℕ) (_ : 16 ≤ X) (n : ℕ)
    (hn : n ∈ (if right then rightExtended else leftExtended) X) : x X / 16 ≤ (n : ℝ) ∧ n ≤ Y X := by
  have hx : 0 ≤ x X := Nat.cast_nonneg _
  cases right <;> obtain ⟨hI, hlo, _⟩ := mem_filter.mp hn <;>
    exact ⟨by dsimp [epsShoulder] at hlo; linarith, (mem_Icc.mp hI).2⟩

private theorem properCover_eq_zero_of_prime {X n : ℕ} (hp : n.Prime) : properCover X n = 0 := by
  unfold properCover
  split_ifs
  · have hn : (n.divisors.filter fun d : ℕ => 1 < d ∧ d < n ∧ d ^ 2 ≤ n ∧
        ∃ b ∈ Icc 0 leftLayout.H, |Real.log d / Real.log n - (b : ℝ) / leftLayout.H| ≤ 256 / (10 : ℝ) ^ 36) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro d hd
      obtain ⟨hdiv, hlo, hhi, _⟩ := mem_filter.mp hd
      rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mem_divisors hdiv) with h | h <;> omega
    rw [hn]
    simp
  · rfl

/-- The exact constant terms in the three frozen `tableMeans` integrals are their
uniform prime contributions. The composite terms still use their signed scores. -/
theorem table_prime_parts_mean (H : DirichletLZerosOnLine) (M Wp Qp : Table) :
    SubintervalMean (primePart (weight leftLayout M (dsIv false))) (dsIv false) ((M.constant : ℝ) / 10 ^ 8) ∧
    SubintervalMean (primePart (weight rightLayout Wp rightExtended)) rightExtended ((Wp.constant : ℝ) / 10 ^ 8) ∧
    SubintervalMean (primePart (augmented Qp)) leftExtended ((Qp.constant : ℝ) / 10 ^ 8) := by
  have hleft : ¬ leftLayout.admit leftLayout.H := by norm_num [leftLayout, Layout.admit]
  have hright : ¬ rightLayout.admit rightLayout.H := by norm_num [rightLayout, Layout.admit]
  have hc₁ : leftLayout.cutoff ≤ 1 / 2 := by norm_num [leftLayout, Layout.cutoff]
  have hc₂ : rightLayout.cutoff ≤ 1 / 2 := by norm_num [rightLayout, Layout.cutoff]
  refine ⟨primePart_table_mean H leftLayout M hleft hc₁ core_interval_support core_scale,
    primePart_table_mean H rightLayout Wp hright hc₂ (extended_interval_support true) (extended_scale true), ?_⟩
  have he : primePart (augmented Qp) = primePart (weight leftLayout Qp leftExtended) := by
    funext X n
    unfold primePart augmented
    by_cases hp : n.Prime <;> simp [hp, properCover_eq_zero_of_prime]
  rw [he]
  exact primePart_table_mean H leftLayout Qp hleft hc₁ (extended_interval_support false) (extended_scale false)

end

end Goldbach.DS5Mean
