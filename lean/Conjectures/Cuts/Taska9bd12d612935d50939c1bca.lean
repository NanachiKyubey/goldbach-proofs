import Mathlib

open Finset Real

namespace GoldbachSquareDivisors

-- The following three totient inequalities are adapted from the Apache-2.0
-- Goldbach community proof by weihe01, commit 09857a7485b186bb8109a37c651a96613a3351cb.
private lemma totient_div_self_eq_prod (d : ℕ) (hd : d ≠ 0) :
    (d : ℝ) / (d.totient : ℝ) = ∏ p ∈ d.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
  have h1 := congrArg (fun x : ℚ => (x : ℝ)) (Nat.totient_eq_mul_prod_factors d)
  simp only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_one,
    Rat.cast_inv] at h1
  have htot0 : (d.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hd)).ne'
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  have hprod0 : (∏ p ∈ d.primeFactors, (1 - (p : ℝ)⁻¹)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    intro heq
    have : (1 : ℝ) = (p : ℝ)⁻¹ := by linarith
    have : (p : ℝ) = 1 := by
      have := congrArg Inv.inv this
      simpa using this.symm
    linarith
  have hrec : (∏ p ∈ d.primeFactors, (1 - (p : ℝ)⁻¹))⁻¹ =
      ∏ p ∈ d.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
    rw [← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    field_simp [hp0, (by linarith : (p : ℝ) - 1 ≠ 0)]
  rw [← hrec, h1]
  field_simp [hd0, hprod0]

private lemma prod_succ_div_eq_add_one (k : ℕ) :
    (∏ i : Fin k, (((i.1 : ℝ) + 2) / ((i.1 : ℝ) + 1))) = (k : ℝ) + 1 := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    have hm : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hm]
    push_cast
    ring

private lemma div_totient_le_log_add_one {f : ℕ} (hf : 1 ≤ f) :
    (f : ℝ) / (f.totient : ℝ) ≤ (Nat.log 2 f + 1 : ℝ) := by
  rw [totient_div_self_eq_prod f (by omega)]
  let S := f.primeFactors
  let k := S.card
  let e := S.orderIsoOfFin rfl
  have he_pr : ∀ i : Fin k, (e i : ℕ).Prime := fun i => Nat.prime_of_mem_primeFactors (e i).2
  have he_ge : ∀ i : Fin k, i.1 + 2 ≤ (e i : ℕ) := by
    intro ⟨i, hi⟩
    induction i with
    | zero => exact (he_pr ⟨0, hi⟩).two_le
    | succ m ih =>
      have hm : m < k := Nat.lt_of_succ_lt hi
      have hlt : (e ⟨m, hm⟩ : ℕ) < (e ⟨m + 1, hi⟩ : ℕ) :=
        e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))
      have ihm : m + 2 ≤ (e ⟨m, hm⟩ : ℕ) := ih hm
      dsimp only at hlt ⊢
      omega
  have hprod_eq : (∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1))) =
      ∏ i : Fin k, (((e i : ℕ) : ℝ) / (((e i : ℕ) : ℝ) - 1)) := by
    rw [← Finset.prod_coe_sort S (fun p => (p : ℝ) / ((p : ℝ) - 1))]
    exact (Equiv.prod_comp e.toEquiv (fun x : S => ((x : ℕ) : ℝ) / (((x : ℕ) : ℝ) - 1))).symm
  have hprod_le : (∏ i : Fin k, (((e i : ℕ) : ℝ) / (((e i : ℕ) : ℝ) - 1))) ≤
      ∏ i : Fin k, (((i.1 : ℝ) + 2) / ((i.1 : ℝ) + 1)) := by
    apply Finset.prod_le_prod₀
    · intro i _
      have hi2 : (2 : ℝ) ≤ (e i : ℕ) := by exact_mod_cast (he_pr i).two_le
      have h1 : (0 : ℝ) < ((e i : ℕ) : ℝ) - 1 := by linarith
      positivity
    · intro i _
      have hge : (i.1 : ℝ) + 2 ≤ ((e i : ℕ) : ℝ) := by exact_mod_cast he_ge i
      have h1 : (0 : ℝ) < ((e i : ℕ) : ℝ) - 1 := by linarith
      have h2 : (0 : ℝ) < (i.1 : ℝ) + 1 := by positivity
      rw [div_le_div_iff₀ h1 h2]
      nlinarith
  have h2pow : 2 ^ k ≤ f := by
    calc 2 ^ k = ∏ _ ∈ S, 2 := by simp [k]
      _ ≤ ∏ p ∈ S, p := Finset.prod_le_prod
          (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
      _ ≤ f := Nat.le_of_dvd hf (Nat.prod_primeFactors_dvd f)
  have hk_log : k ≤ Nat.log 2 f := Nat.le_log_of_pow_le Nat.one_lt_two h2pow
  have hk_R : (k : ℝ) + 1 ≤ (Nat.log 2 f : ℝ) + 1 := by
    exact_mod_cast Nat.add_le_add_right hk_log 1
  calc (∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1)))
      = ∏ i : Fin k, (((e i : ℕ) : ℝ) / (((e i : ℕ) : ℝ) - 1)) := hprod_eq
    _ ≤ ∏ i : Fin k, (((i.1 : ℝ) + 2) / ((i.1 : ℝ) + 1)) := hprod_le
    _ = (k : ℝ) + 1 := prod_succ_div_eq_add_one k
    _ ≤ (Nat.log 2 f + 1 : ℝ) := hk_R


private theorem residue_count (X q a : ℕ) :
    ((Icc 1 X).filter (fun k => Nat.mod k q = Nat.mod a q)).card ≤ X/q+1 := by
  let S := (Icc 1 X).filter (fun k => Nat.mod k q = Nat.mod a q)
  let f := fun k : ℕ => k/q
  have hm : Set.MapsTo f (S : Set ℕ) (range (X/q+1) : Finset ℕ) := by
    intro k hk
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Icc.mp (mem_filter.mp hk).1).2))
  have hi : (S : Set ℕ).InjOn f := by
    intro i hi j hj h
    have hm := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
    change i/q = j/q at h
    have hx := Nat.mod_add_div i q
    have hy := Nat.mod_add_div j q
    change i % q = j % q at hm
    rw [hm,h] at hx
    omega
  simpa only [card_range] using card_le_card_of_injOn f hm hi

private theorem pointwise (X q a : ℕ) (hx : 4≤X) (hq : q ∈ Icc 1 X) :
    |(∑ k ∈ (Icc 1 X).filter (fun (k:ℕ) => HMod.hMod k q = HMod.hMod a q),
      ArithmeticFunction.vonMangoldt k) - (X:ℝ)/(q.totient:ℝ)| ≤
      6*(X:ℝ)*log (X:ℝ)/(q:ℝ) := by
  obtain ⟨hq1,hqx⟩ := mem_Icc.mp hq
  have hxR : (4:ℝ) ≤ X := by exact_mod_cast hx
  have hlog : 1 ≤ log (X:ℝ) := by
    calc 1 = log (exp 1) := (log_exp 1).symm
         _ ≤ _ := log_le_log (exp_pos _) (exp_one_lt_three.le.trans (by linarith))
  have hqR : 0<(q:ℝ) := by exact_mod_cast hq1
  let S := (Icc 1 X).filter (fun (k:ℕ) => HMod.hMod k q = HMod.hMod a q)
  have hs : (∑ k ∈ S, ArithmeticFunction.vonMangoldt k) ≤ (S.card:ℝ)*log (X:ℝ) := by
    calc
      _ ≤ ∑ _k ∈ S, log (X:ℝ) := by
        apply sum_le_sum
        intro k hk
        obtain ⟨hk1,hkx⟩ := mem_Icc.mp (mem_filter.mp hk).1
        exact ArithmeticFunction.vonMangoldt_le_log.trans (log_le_log
          (by exact_mod_cast hk1) (by exact_mod_cast hkx))
      _ = _ := by simp
  have hcount : S.card*q ≤ 2*X := by
    calc
      _ ≤ (X/q+1)*q := Nat.mul_le_mul_right _ (residue_count X q a)
      _ ≤ _ := by rw [Nat.add_mul,one_mul]; have hh := Nat.div_mul_le_self X q; omega
  have hcR : (S.card:ℝ)*(q:ℝ) ≤ 2*(X:ℝ) := by exact_mod_cast hcount
  have hlogq := Real.natLog_le_logb q 2
  rw [Real.logb] at hlogq
  have h2 : (1/2:ℝ)≤log 2 := by linarith [Real.log_two_gt_d9]
  have hbase := (le_div_iff₀ (by linarith : 0<log 2)).mp hlogq
  have hqxL := log_le_log hqR (by exact_mod_cast hqx : (q:ℝ)≤X)
  have hg := div_totient_le_log_add_one hq1
  have htot : (q:ℝ)/(q.totient:ℝ) ≤ 3*log (X:ℝ) := by
    nlinarith only [hg,hbase,hqxL,hlog,mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (Nat.log 2 q))]
  have hmain : ((X:ℝ)/(q.totient:ℝ))*(q:ℝ) ≤ 3*(X:ℝ)*log (X:ℝ) := by
    calc _ = (X:ℝ)*((q:ℝ)/(q.totient:ℝ)) := by ring
         _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left htot (Nat.cast_nonneg X)]
  change |(∑ k ∈ S, ArithmeticFunction.vonMangoldt k) - _| ≤ _
  rw [abs_le]
  have hnn : 0 ≤ ∑ k ∈ S, ArithmeticFunction.vonMangoldt k := sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  have hxprod : 0 ≤ (X:ℝ)*log (X:ℝ) := by positivity
  have hQ : 0 ≤ (X:ℝ)/(q.totient:ℝ) := by positivity
  constructor
  · apply neg_le_sub_iff_le_add.mpr
    have h3 : (X:ℝ)/(q.totient:ℝ) ≤ 6*(X:ℝ)*log (X:ℝ)/(q:ℝ) :=
      (le_div_iff₀ hqR).mpr (by linarith only [hmain,hxprod])
    linarith
  · apply (le_div_iff₀ hqR).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hs hqR.le,
      mul_le_mul_of_nonneg_right hcR (show 0≤log (X:ℝ) by linarith),
      mul_nonneg hQ hqR.le,hxprod]

private theorem square_tail (L X : ℕ) (hL : 1≤L) :
    (∑ d ∈ Ioc L X, 1/(d:ℝ)^2) ≤ 1/(L:ℝ) := by
  by_cases h : L≤X
  · suffices H : (∑ d ∈ Ioc L X, 1/(d:ℝ)^2) ≤ 1/(L:ℝ)-1/(X:ℝ) by
      linarith [show 0 ≤ 1/(X:ℝ) by positivity]
    induction X,h using Nat.le_induction with
    | base => simp
    | succ b hb ih =>
      have hset : Ioc L (b+1) = insert (b+1) (Ioc L b) := by
        ext d
        simp only [mem_Ioc,mem_insert]
        omega
      rw [hset,sum_insert (by simp)]
      have hpos : 0 < (b:ℝ) := by exact_mod_cast (show 0<b by omega)
      have hf : 1/((b:ℝ)+1)^2 ≤ 1/(b:ℝ) - 1/((b:ℝ)+1) := by
        field_simp
        nlinarith
      push_cast
      linarith only [hf,ih]
  · have he : Ioc L X = ∅ := Ioc_eq_empty_of_le (by omega)
    rw [he,sum_empty]
    positivity

private theorem multiples_mass (X d : ℕ) (hd : 0<d) :
    (∑ q ∈ (Icc 1 X).filter (fun q => d^2 ∣ q), 1/(q:ℝ)) ≤
      (1+log (X:ℝ))/(d:ℝ)^2 := by
  let s := (Icc 1 X).filter fun q => d^2 ∣ q
  let t := (Icc 1 X).image fun k => d^2*k
  have hp : 0<d^2 := pow_pos hd 2
  have sub : s ⊆ t := by
    intro q hq
    obtain ⟨hi,k,hk⟩ := mem_filter.mp hq
    obtain ⟨h1,hX⟩ := mem_Icc.mp hi
    have hk1 : 1≤k := by
      cases k with
      | zero => simp at hk; omega
      | succ _ => omega
    have hkX : k≤X := by
      have hle := Nat.mul_le_mul_right k (show 1≤d^2 from hp)
      rw [one_mul,←hk] at hle
      omega
    exact mem_image.mpr ⟨k,mem_Icc.mpr ⟨hk1,hkX⟩,hk.symm⟩
  have harm : (∑ k ∈ Icc 1 X, 1/(k:ℝ)) ≤ 1+log (X:ℝ) := by
    simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div] using harmonic_le_one_add_log X
  calc
    _ ≤ ∑ q ∈ t, 1/(q:ℝ) := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
    _ = ∑ k ∈ Icc 1 X, (1/(d:ℝ)^2)*(1/(k:ℝ)) := by
      dsimp only [t]
      rw [sum_image (fun i _ j _ h => Nat.eq_of_mul_eq_mul_left hp h)]
      apply sum_congr rfl
      intro k _
      push_cast
      ring
    _ = (1/(d:ℝ)^2)*(∑ k ∈ Icc 1 X, 1/(k:ℝ)) := (mul_sum ..).symm
    _ ≤ _ := by simpa [div_eq_mul_inv,mul_comm] using
      mul_le_mul_of_nonneg_left harm (show 0≤1/(d:ℝ)^2 by positivity)

private theorem big_mass (X L : ℕ) (hx : 4≤X) (hL : 1≤L) :
    (∑ q ∈ (Icc 1 X).filter (fun q => (q.divisors.filter (fun d => L<d ∧ d^2 ∣ q)).Nonempty),
      1/(q:ℝ)) ≤ (1+log (X:ℝ))/(L:ℝ) := by
  let U := Icc 1 X
  let D := Ioc L X
  let S := U.filter (fun q => (q.divisors.filter (fun d => L<d ∧ d^2 ∣ q)).Nonempty)
  have hterm (q : ℕ) (hq : q ∈ S) :
      1/(q:ℝ) ≤ ∑ d ∈ D, if d^2 ∣ q then 1/(q:ℝ) else 0 := by
    obtain ⟨hu,d,hd⟩ := mem_filter.mp hq
    obtain ⟨hdiv,hld,hdq⟩ := mem_filter.mp hd
    have hqx := (mem_Icc.mp hu).2
    have hdx := (Nat.le_of_dvd (show 0<q from (mem_Icc.mp hu).1) (Nat.dvd_of_mem_divisors hdiv)).trans hqx
    have h := single_le_sum (f := fun k : ℕ => if k^2 ∣ q then 1/(q:ℝ) else 0)
      (s := D) (fun k _ => by positivity) (mem_Ioc.mpr ⟨hld,hdx⟩ : d∈D)
    simpa [hdq] using h
  have hnn : 0 ≤ 1+log (X:ℝ) := by
    have h := log_nonneg (show (1:ℝ)≤X by exact_mod_cast (show 1≤X by omega))
    linarith
  calc
    _ ≤ ∑ q ∈ S, ∑ d ∈ D, if d^2 ∣ q then 1/(q:ℝ) else 0 := sum_le_sum hterm
    _ ≤ ∑ q ∈ U, ∑ d ∈ D, if d^2 ∣ q then 1/(q:ℝ) else 0 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sum_nonneg (fun _ _ => by positivity))
    _ = ∑ d ∈ D, ∑ q ∈ U.filter (fun q => d^2 ∣ q), 1/(q:ℝ) := by
      rw [sum_comm]
      simp only [sum_filter]
    _ ≤ ∑ d ∈ D, (1+log (X:ℝ))/(d:ℝ)^2 :=
      sum_le_sum (fun d hd => multiples_mass X d (by have := (mem_Ioc.mp hd).1; omega))
    _ = (1+log (X:ℝ))*(∑ d ∈ D, 1/(d:ℝ)^2) := by rw [mul_sum]; simp only [mul_one_div]
    _ ≤ _ := by simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left (square_tail L X hL) hnn

end GoldbachSquareDivisors

theorem Conjectures.Cuts.Taska9bd12d612935d50939c1bca : (have x1 : ℕ → ℕ → ℕ → ℝ := fun (x1 x2 x3 : ℕ) => |∑ x4 ∈ Finset.Icc (1 : ℕ) x1 with x4 % x2 = x3 % x2, (ArithmeticFunction.vonMangoldt : ℕ → ℝ) x4 - (↑x1 : ℝ) / (↑x2.totient : ℝ)|; let x2 : ℕ → ℕ → Prop := fun (x2 x3 : ℕ) => {x4 ∈ x3.divisors | x2 < x4 ∧ x4 ^ (2 : ℕ) ∣ x3}.Nonempty; ∀ (x3 x4 : ℕ), (4 : ℕ) ≤ x3 → (1 : ℕ) ≤ x4 → (∀ x7 ∈ Finset.Icc (1 : ℕ) x3, ∀ (x9 : ℕ), x1 x3 x7 x9 ≤ (6 : ℝ) * (↑x3 : ℝ) * Real.log (↑x3 : ℝ) / (↑x7 : ℝ)) ∧ ∑ x7 ∈ Finset.Icc (1 : ℕ) x3 with (x2 x4) x7, (6 : ℝ) * (↑x3 : ℝ) * Real.log (↑x3 : ℝ) / (↑x7 : ℝ) ≤ (12 : ℝ) * (↑x3 : ℝ) * Real.log (↑x3 : ℝ) ^ (2 : ℕ) / (↑x4 : ℝ)) := by
  intro E big X L hX hL
  refine ⟨fun q hq a => GoldbachSquareDivisors.pointwise X q a hX hq, ?_⟩
  have hS := GoldbachSquareDivisors.big_mass X L hX hL
  have hlog : 1 ≤ Real.log (X:ℝ) := by
    calc 1 = Real.log (Real.exp 1) := (Real.log_exp _).symm
         _ ≤ _ := Real.log_le_log (Real.exp_pos _) (Real.exp_one_lt_three.le.trans
           (by exact_mod_cast (show 3 ≤ X by omega)))
  let S := (Icc 1 X).filter (big L)
  change (∑ q ∈ S, 1/(q:ℝ)) ≤ _ at hS
  calc
    _ = (6*(X:ℝ)*Real.log (X:ℝ))*(∑ q ∈ S, 1/(q:ℝ)) := by
      change (∑ q ∈ S, 6*(X:ℝ)*Real.log (X:ℝ)/(q:ℝ)) = _
      rw [mul_sum]; simp only [mul_one_div]
    _ ≤ (6*(X:ℝ)*Real.log (X:ℝ))*((1+Real.log (X:ℝ))/(L:ℝ)) :=
      mul_le_mul_of_nonneg_left hS (by positivity)
    _ ≤ _ := by
      have hLp : 0 < (L:ℝ) := by exact_mod_cast hL
      rw [← mul_div_assoc, div_le_div_iff_of_pos_right hLp]
      nlinarith only [mul_le_mul_of_nonneg_right hlog (show 0≤(X:ℝ)*Real.log (X:ℝ) by positivity)]
