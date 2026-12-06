import GoldbachBridge.OddMultiplierMoment
import GoldbachBridge.PrimeUnitModel
import Mathlib.Algebra.BigOperators.Associated

namespace GoldbachBridge.RoughReflection

open Finset
open scoped Classical

private theorem shifted_multiples_le (L N d : ℕ) :
    ((Ioc L (L+N)).filter (d ∣ ·)).card ≤ ((Ioc 0 N).filter (d ∣ ·)).card + 1 := by
  let F (a b : ℕ) := (Ioc a b).filter (d ∣ ·)
  have hd : Disjoint (F 0 L) (F L (L+N)) := by
    apply disjoint_left.mpr
    intro n hn hm
    exact (mem_Ioc.mp (mem_filter.mp hn).1).2.not_gt (mem_Ioc.mp (mem_filter.mp hm).1).1
  have heq : F 0 L ∪ F L (L+N) = F 0 (L+N) := by
    ext n
    simp only [F,mem_union,mem_filter,mem_Ioc]
    omega
  have h := card_union_of_disjoint hd
  rw [heq] at h
  simp only [F,Nat.Ioc_filter_dvd_card_eq_div] at h ⊢
  have := Nat.add_div_le_div_add_div_add_one L N d
  omega

private noncomputable def truncatedOddMultiplier (n y : ℕ) : ℝ :=
  ∏ p ∈ ((Icc 3 y).filter Nat.Prime).filter (· ∣ n), (1+1/((p:ℝ)-2))

private theorem truncated_set_eq {n : ℕ} (hn : 0 < n) (y : ℕ) :
    ((Icc 3 y).filter Nat.Prime).filter (· ∣ n) =
      (n.primeFactors.filter (2 < ·)).filter (· ≤ y) := by
  ext p
  simp only [mem_filter,mem_Icc]
  constructor
  · rintro ⟨⟨⟨hl,hu⟩,hp⟩,hd⟩
    exact ⟨⟨hp.mem_primeFactors hd hn.ne',hl⟩,hu⟩
  · rintro ⟨⟨hp,hl⟩,hu⟩
    exact ⟨⟨⟨hl,hu⟩,Nat.prime_of_mem_primeFactors hp⟩,Nat.dvd_of_mem_primeFactors hp⟩

private theorem multiplier_integers (y : ℕ) (hy : 2 ≤ y) :
    (∏ p ∈ Icc 3 y, (1+1/((p:ℝ)-2))) = y-1 := by
  induction y,hy using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [prod_Icc_succ_top (by omega) _,ih,Nat.cast_add_one]
    have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
    field_simp [show (n:ℝ)+1-2 ≠ 0 by linarith]
    ring

private theorem truncated_moment_shift (L N y : ℕ) (hy : 2 ≤ y) :
    (∑ n ∈ Ioc L (L+N), (truncatedOddMultiplier n y)^2) ≤ 8*(N:ℝ)+(y:ℝ)^2 := by
  let P := (Icc 3 y).filter Nat.Prime
  let b (p : ℕ) := (1+1/((p:ℝ)-2))^2-1
  let B (s : Finset ℕ) := ∏ p ∈ s, b p
  let D (s : Finset ℕ) := ∏ p ∈ s, p
  have factor (p : ℕ) (hp : 2<p) : 1 ≤ 1+1/((p:ℝ)-2) := by
    have hreal : (2:ℝ)<p := by exact_mod_cast hp
    linarith only [one_div_nonneg.mpr (sub_nonneg.mpr hreal.le)]
  have hb (p) (hp : p ∈ P) : 0 ≤ b p :=
    sub_nonneg.mpr (one_le_pow₀ (factor p (mem_Icc.mp (mem_filter.mp hp).1).1))
  have expansion (n : ℕ) : (truncatedOddMultiplier n y)^2 =
      ∑ s ∈ P.powerset, if D s ∣ n then B s else 0 := by
    unfold truncatedOddMultiplier
    rw [← prod_pow]
    change (∏ p ∈ P.filter (· ∣ n), (1+1/((p:ℝ)-2))^2) = _
    simp_rw [show ∀ p : ℕ, (1+1/((p:ℝ)-2))^2 = 1+b p by intro p; dsimp [b]; ring]
    rw [prod_one_add,← sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext s
    simp only [mem_powerset,mem_filter]
    constructor
    · intro h
      exact ⟨fun p hp => (mem_filter.mp (h hp)).1,
        prod_primes_dvd n (fun p hp => (mem_filter.mp (mem_filter.mp (h hp)).1).2.prime)
          (fun p hp => (mem_filter.mp (h hp)).2)⟩
    · rintro ⟨hs,hd⟩ p hp
      exact mem_filter.mpr ⟨hs hp,(dvd_prod_of_mem (fun p : ℕ => p) hp).trans hd⟩
  have groups (l : ℕ) : (∑ n ∈ Ioc l (l+N), (truncatedOddMultiplier n y)^2) =
      ∑ s ∈ P.powerset, (((Ioc l (l+N)).filter (D s ∣ ·)).card:ℝ)*B s := by
    simp_rw [expansion]
    rw [sum_comm]
    apply sum_congr rfl
    intro s _
    rw [← sum_filter,sum_const,nsmul_eq_mul]
  have hbase : (∑ n ∈ Ioc 0 N, (truncatedOddMultiplier n y)^2) ≤ 8*(N:ℝ) := by
    apply le_trans _ (oddPrimeMultiplier_sq_sum_le N)
    apply sum_le_sum
    intro n hn
    have hn' := (mem_Ioc.mp hn).1
    rw [truncatedOddMultiplier,truncated_set_eq hn' y,oddPrimeMultiplier]
    apply pow_le_pow_left₀ (prod_nonneg (fun p hp => zero_le_one.trans
      (factor p (mem_filter.mp (mem_filter.mp hp).1).2)))
    exact prod_le_prod_of_subset_of_one_le (filter_subset ..)
      (fun p hp => zero_le_one.trans (factor p (mem_filter.mp (mem_filter.mp hp).1).2))
      (fun p hp _ => factor p (mem_filter.mp hp).2)
  have hextra : (∑ s ∈ P.powerset, B s) ≤ (y:ℝ)^2 := by
    change (∑ s ∈ P.powerset, ∏ p ∈ s, b p) ≤ _
    rw [← prod_one_add]
    simp_rw [show ∀ p : ℕ, 1+b p = (1+1/((p:ℝ)-2))^2 by intro p; dsimp [b]; ring]
    rw [prod_pow]
    have he := prod_le_prod_of_subset_of_one_le (filter_subset Nat.Prime (Icc 3 y))
      (fun p hp => zero_le_one.trans (factor p (mem_Icc.mp (mem_filter.mp hp).1).1))
      (fun p hp _ => factor p (mem_Icc.mp hp).1)
    rw [multiplier_integers y hy] at he
    exact pow_le_pow_left₀ (prod_nonneg (fun p hp => zero_le_one.trans
      (factor p (mem_Icc.mp (mem_filter.mp hp).1).1))) (he.trans (by linarith)) 2
  rw [groups]
  calc
    _ ≤ ∑ s ∈ P.powerset, ((((Ioc 0 N).filter (D s ∣ ·)).card:ℝ)+1)*B s := by
      apply sum_le_sum
      intro s hs
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast shifted_multiples_le L N (D s))
        (prod_nonneg fun p hp => hb p (mem_powerset.mp hs hp))
    _ = (∑ n ∈ Ioc 0 N, (truncatedOddMultiplier n y)^2) + ∑ s ∈ P.powerset, B s := by
      simp only [add_mul,one_mul,sum_add_distrib]
      congr 1
      simpa only [zero_add] using (groups 0).symm
    _ ≤ _ := add_le_add hbase hextra

private theorem multiplier_tail {n y : ℕ} (hn : 0<n) (hy : 3≤y) (hc : (n.primeFactors.card:ℝ) ≤ y-2) :
    oddPrimeMultiplier n ≤ truncatedOddMultiplier n y * Real.exp 1 := by
  let S := n.primeFactors.filter (2 < ·)
  let U := S.filter (fun p => ¬p≤y)
  let t := (y:ℝ)-2
  have ht : 0<t := sub_pos.mpr (by exact_mod_cast (show 2 < y by omega))
  have hpos (p : ℕ) (hp : 2<p) : 0≤1+1/((p:ℝ)-2) := by
    have h : (2:ℝ)<p := by exact_mod_cast hp
    linarith [one_div_nonneg.mpr (sub_nonneg.mpr h.le)]
  have htail : (∏ p ∈ U, (1+1/((p:ℝ)-2))) ≤ Real.exp 1 := by
    calc
      _ ≤ ∏ _p ∈ U, Real.exp (1/t) := by
        apply prod_le_prod (fun p hp => hpos p (mem_filter.mp (mem_filter.mp hp).1).2)
        intro p hp
        have hpr : (y:ℝ)≤p := by exact_mod_cast (le_of_lt (lt_of_not_ge (mem_filter.mp hp).2))
        have hdiv := one_div_le_one_div_of_le ht (show t ≤ (p:ℝ)-2 by dsimp [t]; linarith only [hpr])
        linarith only [hdiv,Real.add_one_le_exp (1/t)]
      _ = Real.exp ((U.card:ℝ)*(1/t)) := by rw [prod_const,Real.exp_nat_mul]
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        rw [← div_eq_mul_one_div]
        apply (div_le_one ht).mpr
        exact (Nat.cast_le.mpr (card_le_card ((filter_subset ..).trans (filter_subset ..))) :
          (U.card:ℝ) ≤ n.primeFactors.card).trans hc
  rw [oddPrimeMultiplier,← prod_filter_mul_prod_filter_not S (· ≤ y),
    truncatedOddMultiplier,truncated_set_eq hn y]
  exact mul_le_mul_of_nonneg_left htail
    (prod_nonneg (fun p hp => hpos p (mem_filter.mp (mem_filter.mp hp).1).2))

/-- A second moment on a translated interval. The additive loss depends only
on the logarithmic prime-factor cutoff, not on the length of the initial segment. -/
theorem shifted_multiplier_second_moment (L N y : ℕ) (hy : 3≤y)
    (hlog : Real.log ((L+N:ℕ):ℝ) ≤ ((y:ℝ)-2)*Real.log 2) :
    (∑ n ∈ Ioc L (L+N), (oddPrimeMultiplier n)^2) ≤ (Real.exp 1)^2*(8*(N:ℝ)+(y:ℝ)^2) := by
  calc
    _ ≤ ∑ n ∈ Ioc L (L+N), (Real.exp 1)^2*(truncatedOddMultiplier n y)^2 := by
      apply sum_le_sum
      intro n hn
      obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
      have hpos : 0<n := by omega
      have hc := (primeFactors_card_mul_log_two_le hpos).trans ((Real.log_le_log
        (Nat.cast_pos.mpr hpos) (Nat.cast_le.mpr hu)).trans hlog)
      have h := pow_le_pow_left₀ (zero_le_one.trans (one_le_oddPrimeMultiplier n))
        (multiplier_tail hpos hy ((mul_le_mul_iff_left₀ (by positivity : (0:ℝ)<Real.log 2)).mp hc)) 2
      simpa only [mul_pow,mul_comm _ ((Real.exp 1)^2)] using h
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (truncated_moment_shift L N y (by omega)) (sq_nonneg _)

/-- A uniform local second moment at every width between √X and X.
The only dependence on the location in the incomplete-period bound is logarithmic. -/
theorem square_root_window_multiplier_moment {X : ℕ} {W : ℝ} (hX : 4≤X)
    (hroot : Real.sqrt X ≤ W) (hW : W ≤ X) :
    (∑ Y ∈ Ioc X (X+⌈W⌉₊), (oddPrimeMultiplier Y)^2) ≤ (500*(Real.exp 1)^2)*W := by
  let L := Real.log (X:ℝ)
  let y := ⌈4*L⌉₊+2
  have hx : (4:ℝ) ≤ X := by exact_mod_cast hX
  have hx₀ : (0:ℝ) < X := by linarith
  have hL : 1 ≤ L := by
    have h := Real.log_le_log (by norm_num : (0:ℝ)<3) (by linarith : (3:ℝ) ≤ X)
    dsimp [L]
    linarith only [h,Real.log_three_gt_d9]
  have hL₀ : 0 ≤ L := by linarith only [hL]
  have hceil := Nat.le_ceil (4*L)
  have hy' : (y:ℝ) = (⌈4*L⌉₊:ℝ)+2 := by simp [y]
  have hy : 3 ≤ y := by
    have : (3:ℝ)≤y := by rw [hy']; linarith
    exact_mod_cast this
  have hroot₁ : (1:ℝ)≤Real.sqrt X := Real.one_le_sqrt.mpr (by linarith)
  have hW₁ := hroot₁.trans hroot
  have hN : (⌈W⌉₊:ℝ) ≤ W+1 := (Nat.ceil_lt_add_one (by linarith)).le
  have hxN : (X+⌈W⌉₊:ℕ) ≤ X^2 := by
    have hn := Nat.ceil_le.mpr hW
    nlinarith only [hn,hX]
  have hxo : (0:ℝ)<(X+⌈W⌉₊:ℕ) := by exact_mod_cast (show 0<X+⌈W⌉₊ by omega)
  have hxlog := Real.log_le_log hxo (by exact_mod_cast hxN : ((X+⌈W⌉₊:ℕ):ℝ) ≤ (X:ℝ)^2)
  rw [Real.log_pow,Nat.cast_ofNat] at hxlog
  have hlog₂ : (1:ℝ)/2 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hlog : Real.log ((X+⌈W⌉₊:ℕ):ℝ) ≤ ((y:ℝ)-2)*Real.log 2 := by
    apply hxlog.trans
    change 2*L ≤ _
    calc
      _ = (4*L)*(1/2) := by ring
      _ ≤ _ := mul_le_mul (by rw [hy']; linarith only [hceil]) hlog₂ (by norm_num)
        (by rw [hy']; linarith only [hceil,hL])
  have hymax : (y:ℝ) ≤ 7*L := by
    rw [hy']
    linarith only [Nat.ceil_lt_add_one (show 0≤4*L by positivity),hL]
  have hex := Real.pow_div_factorial_le_exp (L/2) (by positivity) 2
  rw [Real.exp_half,Real.exp_log hx₀] at hex
  norm_num at hex
  have hysq : (y:ℝ)^2 ≤ 392*W := by
    have hb := pow_le_pow_left₀ (Nat.cast_nonneg y : (0:ℝ) ≤ y) hymax 2
    nlinarith only [hb,hex,hroot]
  apply (shifted_multiplier_second_moment X ⌈W⌉₊ y hy hlog).trans
  calc
    _ ≤ (Real.exp 1)^2*(500*W) := mul_le_mul_of_nonneg_left (by linarith only [hysq,hN,hW₁]) (sq_nonneg _)
    _ = _ := by ring

end GoldbachBridge.RoughReflection
