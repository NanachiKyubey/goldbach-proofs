import Mathlib
import Conjectures.QuadraticPrimes.FirstFactorEdgeBands

namespace Refute7b88ba7b823d73d93a45114a

open Conjectures.TwinPrimes.CofactorTwoLinearSieve_aux
open Conjectures.QuadraticPrimes.SwitchedCofactorSmallSieveAux
open OAI.Problem337 Finset
noncomputable section

theorem direct_upper (N y z : ℕ) (hz : 1 ≤ z) :
    (((range N).filter fun t => (wheel y).Coprime (value 1 0 t)).card : ℝ) ≤
      N / GoldbachSelberg.denominator 2 (wheel y) z + (z : ℝ)^2 * (1+Real.log z)^4 := by
  let s := PrimePairSieve.imageSieve (range N) (value 1 0) (wheel y)
    (wheel_sq y) (goldbachSieveDensity 2) (goldbachSieveDensity_isMultiplicative 2)
    (fun q hq _ => goldbachSieveDensity_prime_pos _ _ hq)
    (fun q hq _ => goldbachSieveDensity_prime_lt_one _ _ hq (fun _ => dvd_refl _))
  have hP := wheel_sq y
  have hf := wheel_factors y
  have hrem (d : ℕ) [NeZero d] (hd : d ∣ wheel y) :
      |s.rem d| ≤ goldbachSieveRootCount 2 d := by
    have sub := Nat.primeFactors_mono hd hP.ne_zero
    rw [hf] at sub
    have hc : Nat.Coprime 1 d := Nat.coprime_one_left d
    have H := affine_discrepancy N 1 0 d (hP.squarefree_of_dvd hd)
      (fun q hq => (mem_split (sub hq)).2.2) hc
    dsimp only [s]
    rw [PrimePairSieve.imageSieve_rem, card_range, goldbachSieveDensity_apply]
    convert H using 2 <;> ring
  have hh := SelbergOptimal.siftedSum_le_log_error s hz (by
    intro a ha b hb
    letI : NeZero a := ⟨(Nat.pos_of_mem_divisors ha).ne'⟩
    letI : NeZero b := ⟨(Nat.pos_of_mem_divisors hb).ne'⟩
    letI : NeZero (Nat.lcm a b) := ⟨Nat.lcm_ne_zero (NeZero.ne a) (NeZero.ne b)⟩
    have ha' : a ∣ wheel y := Nat.dvd_of_mem_divisors ha
    have hb' : b ∣ wheel y := Nat.dvd_of_mem_divisors hb
    apply (hrem _ (Nat.lcm_dvd ha' hb')).trans
    exact_mod_cast (goldbachSieveRootCount_lcm_le 2 a b).trans (Nat.mul_le_mul
      (goldbachSieveRootCount_le_two_pow 2 a (hP.squarefree_of_dvd ha'))
      (goldbachSieveRootCount_le_two_pow 2 b (hP.squarefree_of_dvd hb'))))
  have hnorm : SelbergOptimal.normalizer s z = GoldbachSelberg.denominator 2 (wheel y) z := by
    unfold SelbergOptimal.normalizer GoldbachSelberg.denominator
    apply sum_congr rfl
    intro d _
    rw [BoundingSieve.selbergTerms_apply]
    rfl
  rw [hnorm] at hh
  dsimp only [s] at hh
  rw [PrimePairSieve.imageSieve_siftedSum] at hh
  simpa only [PrimePairSieve.imageSieve, card_range] using hh

open Filter in
theorem rough_log_upper :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ x : ℕ, N ≤ x →
      (((Finset.Ioc (x/2) x).filter (fun k => Nat.nthRoot 5 (x^2) < (4*k^2+1).minFac)).card : ℝ) *
        Real.log (x:ℝ) ≤ C * (x:ℝ) := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 CentralSelberg.scales
  have logEventually := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1
  obtain ⟨L,hL⟩ := eventually_atTop.1 logEventually
  let A := eulerConstant
  have hA : 0 < A := eulerConstant_pos
  refine ⟨2*(96*A+18), by positivity, max 100 (max M L), ?_⟩
  intro x hx
  have hxM : M ≤ x := (le_max_left M L).trans ((le_max_right 100 _).trans hx)
  have hxL : L ≤ x := (le_max_right M L).trans ((le_max_right 100 _).trans hx)
  have hx100 : 100 ≤ x := (le_max_left 100 _).trans hx
  have hx0 : 0 < x := by omega
  have hx1 : 1 < x := by omega
  let n := x + 1
  have hnM : M ≤ n := by omega
  have hnL : L ≤ n := by omega
  have hlog1 : 1 ≤ Real.log (n:ℝ) := hL n hnL
  have hlogx0 : 0 < Real.log (x:ℝ) := Real.log_pos (by exact_mod_cast hx1)
  have hlogxn : Real.log (x:ℝ) ≤ Real.log (n:ℝ) :=
    Real.log_le_log (by exact_mod_cast hx0) (by exact_mod_cast (show x ≤ n by omega))
  obtain ⟨y,hy,hny,herr⟩ := hM n hnM
  let z := y^8
  let E := (z:ℝ)^2*(1+Real.log (z:ℝ))^4
  have hz : 1 ≤ z := Nat.one_le_pow _ _ (by omega : 0<y)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hE18 : E*(Real.log (n:ℝ))^2 ≤ 18*(n:ℝ) := by
    have hstep : E*(Real.log (n:ℝ))^2 ≤ (E + 2*(y:ℝ))*(Real.log (n:ℝ))^2 :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (sq_nonneg _)
    dsimp only [E, z] at hstep
    exact hstep.trans herr
  have hy16 : (y:ℝ)^16 ≤ 18*(n:ℝ) := by
    have hh : (y:ℝ)^16 ≤ E := by
      dsimp only [E, z]
      have hlogz : 0 ≤ Real.log ((y^8:ℕ):ℝ) :=
        Real.log_nonneg (by exact_mod_cast Nat.one_le_pow 8 y (by omega : 0 < y))
      calc (y:ℝ)^16 = ((y^8:ℕ):ℝ)^2 := by push_cast; ring
        _ ≤ _ := le_mul_of_one_le_right (sq_nonneg _)
          (one_le_pow₀ (by linarith : (1:ℝ) ≤ 1+Real.log ((y^8:ℕ):ℝ)))
    calc (y:ℝ)^16 ≤ E := hh
      _ ≤ E*(Real.log (n:ℝ))^2 :=
        le_mul_of_one_le_right hE (by nlinarith [hlog1])
      _ ≤ 18*(n:ℝ) := hE18
  have hy5 : y^5 ≤ x^2 := by
    have h1 : (y:ℝ)^5 ≤ (y:ℝ)^16 :=
      pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ y)) (by norm_num)
    have h3 : (18:ℝ)*(n:ℝ) ≤ (x:ℝ)^2 := by
      dsimp only [n]; push_cast
      have hx100' : (100:ℝ) ≤ x := by exact_mod_cast hx100
      nlinarith
    exact_mod_cast (h1.trans (hy16.trans h3))
  have hyz0 : y ≤ Nat.nthRoot 5 (x^2) := by
    by_contra! h
    have h' : x^2 < y^5 := (Nat.nthRoot_lt_iff (by decide : (5:ℕ) ≠ 0)).mp h
    omega
  let D := GoldbachSelberg.denominator 2 (wheel y) z
  have hD : 0 < D := GoldbachSelberg.denominator_pos 2 _ (dvd_refl _) (wheel_sq y) hz
  have hDA : (2/3:ℝ)*Real.log ((y:ℝ)+1) ≤ A*(2*D) := by
    have h1 : (2/3:ℝ)*Real.log ((y:ℝ)+1) ≤ A*splitMass 2 y := euler_lower y
    have h2 : splitMass 2 y ≤ 2*D := by
      dsimp only [D, z]
      exact split_retained 2 y (dvd_refl _) hy
    linarith [mul_le_mul_of_nonneg_left h2 hA.le]
  have hlogxD : Real.log (x:ℝ) ≤ 96*A*D := by
    have h3 : Real.log ((y:ℝ)+1) ≤ 3*A*D := by linarith
    linarith
  have hmain : ((n:ℝ)/D)*Real.log (x:ℝ) ≤ 96*A*(n:ℝ) := by
    have H := mul_le_mul_of_nonneg_left hlogxD (show 0 ≤ (n:ℝ)/D by positivity)
    have hD0 : D ≠ 0 := hD.ne'
    convert H using 1
    field_simp
  have herr' : E*Real.log (x:ℝ) ≤ 18*(n:ℝ) := by
    calc E*Real.log (x:ℝ) ≤ E*Real.log (n:ℝ) := mul_le_mul_of_nonneg_left hlogxn hE
      _ ≤ E*(Real.log (n:ℝ))^2 :=
        mul_le_mul_of_nonneg_left (by nlinarith [hlog1] : Real.log (n:ℝ) ≤ (Real.log (n:ℝ))^2) hE
      _ ≤ 18*(n:ℝ) := hE18
  let T := (Finset.Ioc (x/2) x).filter (fun k => Nat.nthRoot 5 (x^2) < (4*k^2+1).minFac)
  have sub : T ⊆ (range n).filter (fun t => (wheel y).Coprime (value 1 0 t)) := by
    intro k hk
    obtain ⟨hkI, hfac⟩ := Finset.mem_filter.mp hk
    have hkI' := Finset.mem_Ioc.mp hkI
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (by dsimp only [n]; omega), ?_⟩
    unfold wheel
    rw [Nat.coprime_prod_left_iff]
    intro q hq
    apply (mem_split hq).1.coprime_iff_not_dvd.mpr
    intro hd
    have Hq := Nat.minFac_le_of_dvd (mem_split hq).1.two_le hd
    have hv' : value 1 0 k = 4*k^2+1 := by unfold value; ring
    rw [hv'] at Hq
    have hqle : q ≤ y := (mem_split hq).2.1
    omega
  have hcard : (T.card : ℝ) ≤ (n:ℝ)/D + E := by
    have H : (((range n).filter fun t => (wheel y).Coprime (value 1 0 t)).card : ℝ) ≤
        (n:ℝ)/D + E := by
      dsimp only [D, E, z]
      exact direct_upper n y (y^8) hz
    exact (Nat.cast_le.mpr (Finset.card_le_card sub)).trans H
  have hmid : (T.card : ℝ)*Real.log (x:ℝ) ≤ (96*A+18)*(n:ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hcard hlogx0.le
    have h2 : ((n:ℝ)/D + E)*Real.log (x:ℝ) =
        ((n:ℝ)/D)*Real.log (x:ℝ) + E*Real.log (x:ℝ) := by ring
    have h3 : 96*A*(n:ℝ) + 18*(n:ℝ) = (96*A+18)*(n:ℝ) := by ring
    linarith
  have hx1' : (1:ℝ) ≤ x := by exact_mod_cast hx1.le
  have hn2 : (n:ℝ) ≤ 2*(x:ℝ) := by
    dsimp only [n]; push_cast
    linarith
  calc (T.card : ℝ)*Real.log (x:ℝ) ≤ (96*A+18)*(n:ℝ) := hmid
    _ ≤ (96*A+18)*(2*(x:ℝ)) := mul_le_mul_of_nonneg_left hn2 (by positivity)
    _ = 2*(96*A+18)*(x:ℝ) := by ring

private lemma cube_mod_nine (k : ℕ) : k ^ 3 % 9 ≠ 5 := by
  have hk : k ^ 3 % 9 = (k % 9) ^ 3 % 9 := Nat.pow_mod k 3 9
  rw [hk]
  set j := k % 9
  have hj : j < 9 := Nat.mod_lt k (by decide)
  interval_cases j <;> decide

theorem not_terminal_band_lower :
    ¬ (have x1 : ℕ → ℕ := fun (x1 : ℕ) => (4 : ℕ) * x1 ^ (2 : ℕ) + (1 : ℕ);
       have x2 : ℕ → Finset ℕ := fun (x2 : ℕ) => Finset.Ioc (x2 / (2 : ℕ)) x2;
       have x3 : ℕ → ℕ → Finset ℕ := fun (x3 x4 : ℕ) => {x5 ∈ x2 x3 | x4 < (x1 x5).minFac};
       ∃ (x4 : ℝ), (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 →
         (4 : ℕ) * x6 ^ (2 : ℕ) + (1 : ℕ) ≤ x7 ^ (3 : ℕ) →
         (x7 - (1 : ℕ)) ^ (3 : ℕ) < (4 : ℕ) * x6 ^ (2 : ℕ) + (1 : ℕ) →
         x4 * ↑x6 / √(Real.log ↑x6) ≤ ↑(x3 x6 x7).card) := by
  intro h
  obtain ⟨c, hc, N, hN⟩ := h
  obtain ⟨C, hC, N₀, hN₀⟩ := rough_log_upper
  have hlogEv : ∀ᶠ x : ℕ in Filter.atTop, C^2/c^2 < Real.log (x:ℝ) :=
    (Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_gt_atTop (C^2/c^2)
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp hlogEv
  set K := max (max N N₀) (max T 1)
  set x := 9*K+1
  have hxN : N ≤ x := by dsimp only [x, K]; omega
  have hxN₀ : N₀ ≤ x := by dsimp only [x, K]; omega
  have hxT : T ≤ x := by dsimp only [x, K]; omega
  have hlogx : C^2/c^2 < Real.log (x:ℝ) := hT x hxT
  have hx1 : 1 ≤ x := by dsimp only [x, K]; omega
  set m := 4*x^2+1
  set z := Nat.nthRoot 3 m + 1
  have hz1 : m ≤ z^3 := le_of_lt (Nat.lt_pow_nthRoot_add_one (by decide : (3:ℕ) ≠ 0) m)
  have hz1' : 1 ≤ z := by dsimp only [z]; omega
  have hm9 : m % 9 = 5 := by
    have hmm : m = 9*(36*K^2+8*K)+5 := by
      dsimp only [m, x]
      ring
    rw [hmm]; omega
  have hz2 : (z-1)^3 < m := by
    have hsub1 : z - 1 = Nat.nthRoot 3 m := Nat.add_sub_cancel _ _
    rw [hsub1]
    have hle : (Nat.nthRoot 3 m)^3 ≤ m := Nat.pow_nthRoot_le (Or.inl (by decide))
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso
      have hbad : m % 9 ≠ 5 := by
        rw [← heq]; exact cube_mod_nine _
      exact hbad hm9
  have hzr : Nat.nthRoot 5 (x^2) ≤ z := by
    have h1 : x^2 ≤ z^3 := le_trans (by dsimp only [m]; omega) hz1
    have h2 : z^3 < (z+1)^3 := Nat.pow_lt_pow_left (by omega) (by norm_num)
    have h3 : (z+1)^3 ≤ (z+1)^5 := pow_le_pow_right₀ (by omega) (by norm_num)
    have h5 : x^2 < (z+1)^5 := by omega
    exact (Nat.lt_succ_iff).mp ((Nat.nthRoot_lt_iff (by decide : (5:ℕ) ≠ 0)).mpr h5)
  have hsub : {t ∈ Finset.Ioc (x/2) x | z < (4*t^2+1).minFac} ⊆
      (Finset.Ioc (x/2) x).filter (fun k => Nat.nthRoot 5 (x^2) < (4*k^2+1).minFac) := by
    intro t ht
    rw [Finset.mem_filter] at ht ⊢
    exact ⟨ht.1, lt_of_le_of_lt hzr ht.2⟩
  have hcardZ : (({t ∈ Finset.Ioc (x/2) x | z < (4*t^2+1).minFac}).card : ℝ) ≤
      (((Finset.Ioc (x/2) x).filter (fun k => Nat.nthRoot 5 (x^2) < (4*k^2+1).minFac)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hUpper : (((Finset.Ioc (x/2) x).filter
      (fun k => Nat.nthRoot 5 (x^2) < (4*k^2+1).minFac)).card : ℝ) * Real.log (x:ℝ) ≤ C*(x:ℝ) :=
    hN₀ x hxN₀
  have hlow : c * (x:ℝ) / Real.sqrt (Real.log (x:ℝ)) ≤
      (({t ∈ Finset.Ioc (x/2) x | z < (4*t^2+1).minFac}).card : ℝ) :=
    hN x z hxN hz1 hz2
  have hlogx0 : 0 < Real.log (x:ℝ) := lt_trans (by positivity) hlogx
  have hxpos : (0:ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have hs0 : 0 < Real.sqrt (Real.log (x:ℝ)) := Real.sqrt_pos.mpr hlogx0
  have hs2 : (Real.sqrt (Real.log (x:ℝ)))^2 = Real.log (x:ℝ) := Real.sq_sqrt hlogx0.le
  have hcomb : c * (x:ℝ) / Real.sqrt (Real.log (x:ℝ)) ≤ C*(x:ℝ)/Real.log (x:ℝ) := by
    have hstep : c * (x:ℝ) / Real.sqrt (Real.log (x:ℝ)) ≤
        (((Finset.Ioc (x/2) x).filter
          (fun k => Nat.nthRoot 5 (x^2) < (4*k^2+1).minFac)).card : ℝ) := hlow.trans hcardZ
    have hstep2 : (((Finset.Ioc (x/2) x).filter
        (fun k => Nat.nthRoot 5 (x^2) < (4*k^2+1).minFac)).card : ℝ) ≤ C*(x:ℝ)/Real.log (x:ℝ) := by
      rw [le_div_iff₀ hlogx0]
      linarith [hUpper]
    exact hstep.trans hstep2
  have hmul : c * (x:ℝ) * Real.log (x:ℝ) ≤ C*(x:ℝ)*Real.sqrt (Real.log (x:ℝ)) :=
    (div_le_div_iff₀ hs0 hlogx0).mp hcomb
  have hcs : c * Real.sqrt (Real.log (x:ℝ)) ≤ C := by
    have h1 : c * Real.log (x:ℝ) ≤ C*Real.sqrt (Real.log (x:ℝ)) := by
      nlinarith [hmul, hxpos]
    nlinarith [hs0, hs2]
  have hbig : C < c * Real.sqrt (Real.log (x:ℝ)) := by
    have h1 : Real.sqrt (C^2/c^2) < Real.sqrt (Real.log (x:ℝ)) :=
      Real.sqrt_lt_sqrt (by positivity) hlogx
    have h2 : Real.sqrt (C^2/c^2) = C / c := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_sq hC.le, Real.sqrt_sq hc.le]
    rw [h2] at h1
    have h3 : C < Real.sqrt (Real.log (x:ℝ)) * c := (div_lt_iff₀ hc).mp h1
    linarith
  linarith

end

end Refute7b88ba7b823d73d93a45114a

open Refute7b88ba7b823d73d93a45114a in
theorem Conjectures.Cuts.Refutee1590220f8cbcf2b66b1cc26 : ¬ (have x1 : ℕ → ℕ := fun (x1 : ℕ) => (4 : ℕ) * x1 ^ (2 : ℕ) + (1 : ℕ); have x2 : ℕ → Finset ℕ := fun (x2 : ℕ) => Finset.Ioc (x2 / (2 : ℕ)) x2; have x3 : ℕ → ℕ → Finset ℕ := fun (x3 x4 : ℕ) => {x5 ∈ x2 x3 | x4 < (x1 x5).minFac}; ∃ (x4 : ℝ), (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → (4 : ℕ) * x6 ^ (2 : ℕ) + (1 : ℕ) ≤ x7 ^ (3 : ℕ) → (x7 - (1 : ℕ)) ^ (3 : ℕ) < (4 : ℕ) * x6 ^ (2 : ℕ) + (1 : ℕ) → x4 * ↑x6 / √(Real.log ↑x6) ≤ ↑(x3 x6 x7).card) := by
  first
  | exact Refute7b88ba7b823d73d93a45114a.not_terminal_band_lower
  | exact Refute7b88ba7b823d73d93a45114a.cube_mod_nine
  | exact Refute7b88ba7b823d73d93a45114a.rough_log_upper
  | exact Refute7b88ba7b823d73d93a45114a.direct_upper
