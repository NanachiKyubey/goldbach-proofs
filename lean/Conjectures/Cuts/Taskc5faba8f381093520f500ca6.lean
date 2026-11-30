import Mathlib
import Conjectures.Goldbach.Type2FixedTargetReciprocalError

section

open GoldbachTransitionSquare

namespace GoldbachType2ActualDiagonal

noncomputable def centralEnd (n : ℕ) : ℕ := ⌊(n:ℝ)^(2/3:ℝ)⌋₊

noncomputable def transitionPrimeCut (n : ℕ) : ℕ := ⌊(n:ℝ)^(7/12:ℝ)⌋₊

noncomputable def radiusNumerator (n : ℕ) : ℕ := 256*cutoffB n*(Nat.log 2 (n+2))^2

end GoldbachType2ActualDiagonal

end

section

/-! Bounded weighted removal of proper prime powers and small prime factors
from a Vaughan band, with the improvement needed for a band as long as n^(2/3). -/

open Finset MeasureTheory GoldbachTransitionSquare
open scoped Interval

namespace GoldbachType2SparsePrimeTrim

noncomputable section

def primePast (K b : ℕ) : ℝ := if K<b then primeWeight b else 0

def primeBefore (K b : ℕ) : ℝ := if b≤K then primeWeight b else 0

theorem abs_primePast_le (K b : ℕ) : |primePast K b| ≤ ArithmeticFunction.vonMangoldt b := by
  unfold primePast
  split_ifs
  · exact abs_primeWeight_le b
  · simp [ArithmeticFunction.vonMangoldt_nonneg]

theorem abs_primeBefore_le (K b : ℕ) : |primeBefore K b| ≤ ArithmeticFunction.vonMangoldt b := by
  unfold primeBefore
  split_ifs
  · exact abs_primeWeight_le b
  · simp [ArithmeticFunction.vonMangoldt_nonneg]

theorem band_diff (U L B K m : ℕ) :
    band U L B ArithmeticFunction.vonMangoldt m - band U L B (primePast K) m =
      band U L B properWeight m + band U L B (primeBefore K) m := by
  rw [band_prime_split U L B m]
  have hp : primeWeight = fun b => primePast K b + primeBefore K b := by
    funext b
    by_cases H : K<b
    · simp [primePast,primeBefore,H,not_le_of_gt H]
    · simp [primePast,primeBefore,H,le_of_not_gt H]
  rw [hp,band_add]
  ring

theorem inv_sqrt_sum (B : ℕ) : ∑ a ∈ Icc 1 B, (Real.sqrt (a:ℝ))⁻¹ ≤ 2*Real.sqrt B := by
  induction B with
  | zero => simp
  | succ B ih =>
      rw [show ∑ a ∈ Icc 1 B.succ, (Real.sqrt (a:ℝ))⁻¹ =
          (∑ a ∈ Icc 1 B, (Real.sqrt (a:ℝ))⁻¹)+(Real.sqrt (B.succ:ℝ))⁻¹ by
        exact sum_Icc_succ_top (by omega) _]
      have hp : 0<Real.sqrt (B.succ:ℝ) := Real.sqrt_pos.2 (by positivity)
      have hstep : (Real.sqrt (B.succ:ℝ))⁻¹ ≤ 2*(Real.sqrt (B.succ:ℝ)-Real.sqrt B) := by
        rw [← one_div,div_le_iff₀ hp]
        have h1 : (Real.sqrt (B.succ:ℝ))^2 = (B:ℝ)+1 := by
          rw [Real.sq_sqrt (by positivity)]; push_cast; ring
        have h2 : (Real.sqrt (B:ℝ))^2 = (B:ℝ) := Real.sq_sqrt (by positivity)
        nlinarith [sq_nonneg (Real.sqrt (B.succ:ℝ)-Real.sqrt B)]
      linarith

theorem proper_hyperbola_sqrt (n B : ℕ) (hn : 1≤n) :
    (∑ m ∈ Icc 1 n, ∑ a ∈ m.divisors, if a≤B then properWeight (m/a) else 0) ≤
      (4*Real.sqrt n*Real.sqrt B)*Real.log n := by
  rw [finite_divisor_hyperbola n (fun a b => if a≤B then properWeight b else 0)]
  let A := 2*Real.sqrt n*Real.log n
  have hln := Real.log_nonneg (show (1:ℝ)≤n by exact_mod_cast hn)
  have hA : 0≤A := by dsimp [A]; positivity
  have localBound (a : ℕ) (ha : a∈Icc 1 n) :
      (∑ b ∈ Icc 1 (n/a), properWeight b) ≤ A*(Real.sqrt (a:ℝ))⁻¹ := by
    obtain ⟨ha1,han⟩ := mem_Icc.mp ha
    have ha' : (0:ℝ)<a := by exact_mod_cast ha1
    have hapos : 1≤n/a := Nat.div_pos han ha1
    have hlog : Real.log ((n/a:ℕ):ℝ) ≤ Real.log n :=
      Real.log_le_log (by exact_mod_cast hapos) (by exact_mod_cast Nat.div_le_self n a)
    have hs : Real.sqrt ((n/a:ℕ):ℝ) ≤ Real.sqrt n / Real.sqrt a := by
      rw [← Real.sqrt_div' _ ha'.le]
      exact Real.sqrt_le_sqrt ((le_div_iff₀ ha').mpr (by exact_mod_cast Nat.div_mul_le_self n a))
    calc
      _ ≤ 2*Real.sqrt ((n/a:ℕ):ℝ)*Real.log ((n/a:ℕ):ℝ) := properWeight_sum_le (n/a) hapos
      _ ≤ 2*(Real.sqrt n / Real.sqrt a)*Real.log n := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hs (by norm_num)) hlog
          (Real.log_nonneg (by exact_mod_cast hapos)) (by positivity)
      _ = _ := by dsimp [A]; ring
  calc
    _ ≤ ∑ a ∈ Icc 1 n, if a≤B then A*(Real.sqrt (a:ℝ))⁻¹ else 0 := by
      refine sum_le_sum fun a ha => ?_
      by_cases h : a≤B
      · simpa only [ite_eq_left h] using localBound a ha
      · simp [h]
    _ ≤ ∑ a ∈ Icc 1 B, A*(Real.sqrt (a:ℝ))⁻¹ := by
      rw [←sum_filter]
      exact sum_le_sum_of_subset_of_nonneg
        (fun a ha => mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp ha).1).1,(mem_filter.mp ha).2⟩)
        (fun _ _ _ => by positivity)
    _ = A*(∑ a ∈ Icc 1 B, (Real.sqrt (a:ℝ))⁻¹) := (mul_sum ..).symm
    _ ≤ A*(2*Real.sqrt B) := mul_le_mul_of_nonneg_left (inv_sqrt_sum B) hA
    _ = _ := by dsimp [A]; ring

theorem band_proper_l1_sqrt (n U L B : ℕ) (hn : 1≤n) {T : ℝ} (hT : 0≤T)
    (hdiv : ∀ a≤n, (a.divisors.card:ℝ)≤T) :
    ∑ m ∈ Icc 1 n, |band U L B properWeight m| ≤
      T*(4*Real.sqrt n*Real.sqrt B*Real.log n) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (proper_hyperbola_sqrt n B hn) hT)
  rw [mul_sum]
  refine sum_le_sum fun m hm => ?_
  rw [← Real.norm_eq_abs,band]
  refine (norm_sum_le _ _).trans ?_
  rw [sum_filter,mul_sum]
  refine sum_le_sum fun a ha => ?_
  have divBound := (abs_lowMoebiusWeight_le U a).trans
    (hdiv a ((Nat.le_of_dvd (mem_Icc.mp hm).1 (Nat.dvd_of_mem_divisors ha)).trans (mem_Icc.mp hm).2))
  by_cases hb : L < a ∧ a≤B ∧ U < m/a
  · simp only [ite_eq_left hb,ite_eq_left hb.2.1,norm_mul,Real.norm_eq_abs,
      abs_of_nonneg (properWeight_nonneg _)]
    exact mul_le_mul_of_nonneg_right divBound (properWeight_nonneg _)
  · simp only [ite_eq_right hb]
    split_ifs
    · exact mul_nonneg hT (properWeight_nonneg _)
    · simp

theorem band_proper_l2_sqrt (n U L B : ℕ) (hn : 1≤n) {T : ℝ} (hT : 0≤T)
    (hdiv : ∀ a≤n, (a.divisors.card:ℝ)≤T) :
    ∑ m ∈ range (n+1), (band U L B properWeight m)^2 ≤
      (T^2*Real.log n)*(T*(4*Real.sqrt n*Real.sqrt B*Real.log n)) := by
  have hparts : range (n+1) = insert 0 (Icc 1 n) := by
    ext m; simp only [mem_range,mem_insert,mem_Icc]; omega
  rw [hparts,sum_insert (by simp)]
  simp only [band,Nat.divisors_zero,filter_empty,sum_empty,zero_pow (by decide : 2 ≠ 0),zero_add]
  change (∑ m ∈ Icc 1 n, (band U L B properWeight m)^2) ≤ _
  have hlog := Real.log_nonneg (show (1:ℝ)≤n by exact_mod_cast hn)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (band_proper_l1_sqrt n U L B hn hT hdiv) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun m hm => ?_
  rw [← sq_abs,sq]
  exact mul_le_mul_of_nonneg_right
    (band_uniform_bound n U L B m (mem_Icc.mp hm).2 hn hdiv abs_properWeight_le) (abs_nonneg _)

theorem band_before_eq_zero {m B K : ℕ} (U L : ℕ) (hm : B*K < m) :
    band U L B (primeBefore K) m = 0 := by
  unfold band
  refine sum_eq_zero fun a ha => ?_
  obtain ⟨had,_,hB,_⟩ := mem_filter.mp ha
  have hmul : (m/a)*a = m := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors had)
  have hn : ¬m/a≤K := by
    intro h
    have z := Nat.mul_le_mul hB h
    rw [mul_comm a (m/a),hmul] at z
    exact (not_le_of_gt hm) z
  simp only [primeBefore,ite_eq_right hn,mul_zero]

theorem band_before_l2 (n U L B K : ℕ) (hn : 1≤n) {T : ℝ}
    (hdiv : ∀ a≤n, (a.divisors.card:ℝ)≤T) :
    ∑ m ∈ range (n+1), (band U L B (primeBefore K) m)^2 ≤
      ((B*K+1:ℕ):ℝ)*(T^2*Real.log n)^2 := by
  let S := (range (n+1)).filter fun m => m≤B*K
  let V := (T^2*Real.log n)^2
  have hs : (∑ m ∈ range (n+1), (band U L B (primeBefore K) m)^2) =
      ∑ m ∈ S, (band U L B (primeBefore K) m)^2 := by
    unfold S
    rw [sum_filter]
    refine sum_congr rfl fun m hm => ?_
    by_cases ha : m≤B*K
    · simp [ha]
    · simp [ha,band_before_eq_zero U L (lt_of_not_ge ha)]
  have hcard : S.card ≤ B*K+1 := by
    have hS : S ⊆ range (B*K+1) := fun m hm => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hm).2)
    simpa using card_le_card hS
  rw [hs]
  calc
    _ ≤ ∑ _m ∈ S, V := by
      refine sum_le_sum fun m hm => ?_
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (band_uniform_bound n U L B m
        (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hm).1)) hn hdiv (abs_primeBefore_le K)) 2
    _ = (S.card:ℝ)*V := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)

def energy (n : ℕ) (w : ℕ → ℝ) : ℝ := ∑ m ∈ range (n+1), (w m)^2

theorem trim_l2 (n U L B K : ℕ) (hn : 1≤n) {T : ℝ} (hT : 0≤T)
    (hdiv : ∀ a≤n, (a.divisors.card:ℝ)≤T) :
    energy n (fun m => band U L B ArithmeticFunction.vonMangoldt m - band U L B (primePast K) m) ≤
      2*((T^2*Real.log n)*(T*(4*Real.sqrt n*Real.sqrt B*Real.log n)) +
        ((B*K+1:ℕ):ℝ)*(T^2*Real.log n)^2) := by
  unfold energy
  simp_rw [band_diff]
  calc
    _ ≤ ∑ m ∈ range (n+1), 2*((band U L B properWeight m)^2+(band U L B (primeBefore K) m)^2) := by
      refine sum_le_sum fun m _ => ?_
      nlinarith [sq_nonneg (band U L B properWeight m-band U L B (primeBefore K) m)]
    _ ≤ _ := by
      rw [←mul_sum,sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (add_le_add (band_proper_l2_sqrt n U L B hn hT hdiv)
        (band_before_l2 n U L B K hn hdiv)) (by norm_num)

theorem pair_symm (s : Set ℝ) (n : ℕ) (u v : ℕ → ℝ) :
    pairIntegral s n u v = pairIntegral s n v u := by
  unfold pairIntegral
  simp only [mul_comm (fourierSum n u _) (fourierSum n v _)]

theorem pair_sub_left (s : Set ℝ) (hs : MeasurableSet s) (n : ℕ) (u u' v : ℕ → ℝ) :
    pairIntegral s n u v - pairIntegral s n u' v = pairIntegral s n (fun k => u k-u' k) v := by
  unfold pairIntegral
  rw [←intervalIntegral.integral_sub (integrable_pair s hs n u v) (integrable_pair s hs n u' v)]
  apply intervalIntegral.integral_congr
  intro t _
  by_cases ht : t∈s
  · simp only [Set.indicator_of_mem ht,fourierSum_sub]
    ring
  · simp only [Set.indicator_of_notMem ht,sub_zero]

theorem pair_perturbation (s : Set ℝ) (hs : MeasurableSet s) (n : ℕ) (u u' v v' : ℕ → ℝ) :
    pairIntegral s n u v - pairIntegral s n u' v' = pairIntegral s n (fun k => u k-u' k) v +
      pairIntegral s n (fun k => v k-v' k) u' := by
  calc
    _ = (pairIntegral s n u v-pairIntegral s n u' v) +
        (pairIntegral s n u' v-pairIntegral s n u' v') := by ring
    _ = _ := by
      rw [pair_sub_left s hs n u u' v,pair_symm s n u' v,pair_symm s n u' v',pair_sub_left s hs n]

theorem pair_norm_sqrt (s : Set ℝ) (hs : MeasurableSet s) (n : ℕ) {u v : ℕ → ℝ}
    {A B : ℝ} (hA0 : 0<A) (hB0 : 0<B) (hA : energy n u≤A) (hB : energy n v≤B) :
    ‖pairIntegral s n u v‖ ≤ Real.sqrt A*Real.sqrt B := by
  let ratio := Real.sqrt B/Real.sqrt A
  have ha := Real.sqrt_pos.2 hA0
  have hb := Real.sqrt_pos.2 hB0
  have hratio : 0<ratio := div_pos hb ha
  have h := pairIntegral_le_energy s hs n u v hratio
  refine h.trans (le_trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hA hratio.le) (mul_le_mul_of_nonneg_left hB (inv_nonneg.mpr hratio.le))) (by norm_num)) ?_)
  apply le_of_eq
  calc
    (1/2:ℝ)*(ratio*A+ratio⁻¹*B) = (1/2:ℝ)*(ratio*(Real.sqrt A)^2 + ratio⁻¹*(Real.sqrt B)^2) := by
      rw [Real.sq_sqrt hA0.le,Real.sq_sqrt hB0.le]
    _ = _ := by unfold ratio; field_simp; ring

theorem pair_perturbation_sqrt (s : Set ℝ) (hs : MeasurableSet s) (n : ℕ) {u u' v v' : ℕ → ℝ}
    {A B : ℝ} (hA0 : 0<A) (hB0 : 0<B) (hu : energy n (fun k => u k-u' k) ≤ A)
    (hv : energy n (fun k => v k-v' k) ≤ A) (hu' : energy n u'≤B) (hv' : energy n v≤B) :
    ‖pairIntegral s n u v - pairIntegral s n u' v'‖ ≤ 2*Real.sqrt A*Real.sqrt B := by
  rw [pair_perturbation s hs n]
  exact (norm_add_le ..).trans ((add_le_add (pair_norm_sqrt s hs n hA0 hB0 hu hv')
    (pair_norm_sqrt s hs n hA0 hB0 hv hu')).trans_eq (by ring))


end
end GoldbachType2SparsePrimeTrim

end

section

/-! An explicit sublinear loss for trimming the two transition/core Vaughan
bands before resolving the equal-prime contributions. -/

open Finset MeasureTheory GoldbachTransitionSquare GoldbachType2SparsePrimeTrim
  GoldbachType2ActualDiagonal

namespace GoldbachType2TrimSaving

noncomputable section

private theorem divisor_envelope : ∃ D : ℝ, 1≤D ∧ ∀ n m : ℕ, m≤n →
    (m.divisors.card:ℝ) ≤ D*(n:ℝ)^(1/576:ℝ) := by
  obtain ⟨C,hC,hdiv⟩ := divisorPower 576 (by decide)
  refine ⟨C^(1/576:ℝ),Real.one_le_rpow hC (by norm_num),?_⟩
  intro n m hmn
  by_cases hm : 0 < m
  · have hc0 : 0≤C := zero_le_one.trans hC
    have hmnR : (m:ℝ)≤n := by exact_mod_cast hmn
    have hs := (hdiv m hm).trans (mul_le_mul_of_nonneg_left hmnR hc0)
    have hr := Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg m.divisors.card) 576) hs
      (show (0:ℝ)≤1/576 by norm_num)
    rw [← Real.rpow_natCast,← Real.rpow_mul (Nat.cast_nonneg m.divisors.card),
      Real.mul_rpow hc0 (Nat.cast_nonneg n)] at hr
    norm_num at hr
    exact hr
  · have hz : m=0 := by omega
    simp only [hz,Nat.divisors_zero,card_empty,Nat.cast_zero]
    positivity

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1800000 in
theorem pair_trim_saving : ∃ C : ℝ, 0<C ∧ ∀ (s : Set ℝ), MeasurableSet s →
    ∀ (n U L B K L' B' K' : ℕ), 1≤n →
    (B:ℝ)≤(n:ℝ)^(2/3:ℝ) → (B':ℝ)≤(n:ℝ)^(2/3:ℝ) →
    ((B*K:ℕ):ℝ)≤(n:ℝ)^(11/12:ℝ) → ((B'*K':ℕ):ℝ)≤(n:ℝ)^(11/12:ℝ) →
    ‖pairIntegral s n (band U L B ArithmeticFunction.vonMangoldt) (band U L' B' ArithmeticFunction.vonMangoldt) -
      pairIntegral s n (band U L B (primePast K)) (band U L' B' (primePast K'))‖ ≤ C*(n:ℝ)^(31/32:ℝ) := by
  obtain ⟨D,hD,hDdiv⟩ := divisor_envelope
  let H : ℝ := 576*D^2
  let C₀ : ℝ := 2*(H*2304*D+2*H^2)
  let C₁ : ℝ := 2*H^2
  have hC₀ : 0<C₀ := by dsimp [C₀,H]; positivity
  have hC₁ : 0<C₁ := by dsimp [C₁,H]; positivity
  refine ⟨2*Real.sqrt C₀*Real.sqrt C₁,by positivity,?_⟩
  intro s hs n U L B K L' B' K' hn hB hB' hBK hBK'
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
  have hn0 : 0<(n:ℝ) := zero_lt_one.trans_le hn1
  let z := (n:ℝ)^(1/576:ℝ)
  let T := D*z
  have hz : 1≤z := Real.one_le_rpow hn1 (by norm_num)
  have hz0 : 0<z := zero_lt_one.trans_le hz
  have zp (a : ℕ) : z^a = (n:ℝ)^((a:ℝ)/576) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hn0.le]
    congr 1
    ring
  have z576 : z^576 = (n:ℝ) := by rw [zp]; norm_num
  have z384 : z^384 = (n:ℝ)^(2/3:ℝ) := by rw [zp]; norm_num
  have z528 : z^528 = (n:ℝ)^(11/12:ℝ) := by rw [zp]; norm_num
  have z558 : z^558 = (n:ℝ)^(31/32:ℝ) := by rw [zp]; norm_num
  have hlog0 : 0≤Real.log n := Real.log_nonneg hn1
  have hlog := (Real.log_le_rpow_div (x:=(n:ℝ)) hn0.le (by norm_num : (0:ℝ)<1/576)).trans_eq
    (show (n:ℝ)^(1/576:ℝ)/(1/576:ℝ)=576*z by dsimp [z]; ring)
  have hsqrtn : Real.sqrt n = z^288 := by
    rw [show (n:ℝ)=(z^288)^2 by rw [←z576]; ring, Real.sqrt_sq (by positivity)]
  have hT : 0≤T := by dsimp [T]; positivity
  have hdiv (m : ℕ) (hm : m≤n) : (m.divisors.card:ℝ)≤T := hDdiv n m hm
  have hW0 : 0≤T^2*Real.log n := mul_nonneg (sq_nonneg _) hlog0
  have hW : T^2*Real.log n ≤ H*z^3 := by
    exact (mul_le_mul_of_nonneg_left hlog (sq_nonneg T)).trans_eq (by dsimp [H,T]; ring)
  have hW2 : (T^2*Real.log n)^2 ≤ H^2*z^6 :=
    (pow_le_pow_left₀ hW0 hW 2).trans_eq (by ring)
  have htotal (L B : ℕ) {w : ℕ → ℝ} (hw : ∀ b, |w b|≤ArithmeticFunction.vonMangoldt b) :
      energy n (band U L B w) ≤ C₁*z^582 := by
    have hnp : ((n+1:ℕ):ℝ) ≤ 2*z^576 := by
      push_cast
      rw [←z576]
      linarith [one_le_pow₀ hz (n := 576)]
    refine (band_l2 n U L B hn hdiv hw).trans ?_
    exact (mul_le_mul hnp hW2 (sq_nonneg _) (by positivity)).trans_eq (by dsimp [C₁]; ring)
  have hdrop (L B K : ℕ) (hB : (B:ℝ)≤(n:ℝ)^(2/3:ℝ)) (hBK : ((B*K:ℕ):ℝ)≤(n:ℝ)^(11/12:ℝ)) :
      energy n (fun m => band U L B ArithmeticFunction.vonMangoldt m-band U L B (primePast K) m) ≤ C₀*z^534 := by
    have hsqrtB : Real.sqrt B ≤ z^192 := by
      rw [←z384] at hB
      exact (Real.sqrt_le_sqrt hB).trans_eq (by
        rw [show z^384=(z^192)^2 by ring, Real.sqrt_sq (by positivity)])
    have hnB : ((B*K+1:ℕ):ℝ)≤2*z^528 := by
      have hb1 : ((B*K:ℕ):ℝ)≤z^528 := hBK.trans_eq z528.symm
      rw [Nat.cast_add,Nat.cast_one]
      linarith [one_le_pow₀ hz (n := 528)]
    have hP : T*(4*Real.sqrt n*Real.sqrt B*Real.log n) ≤ 2304*D*z^482 := by
      have h1 := mul_le_mul_of_nonneg_left hsqrtB (show 0≤4*Real.sqrt n by positivity)
      have h2 := mul_le_mul h1 hlog hlog0 (show 0≤4*Real.sqrt n*z^192 by positivity)
      exact (mul_le_mul_of_nonneg_left h2 hT).trans_eq (by rw [hsqrtn]; dsimp [T]; ring)
    have hL1 : (T^2*Real.log n)*(T*(4*Real.sqrt n*Real.sqrt B*Real.log n)) ≤ H*2304*D*z^534 := by
      have hmul := mul_le_mul hW hP (show 0≤T*(4*Real.sqrt n*Real.sqrt B*Real.log n) by positivity)
        (show 0≤H*z^3 by positivity)
      calc
        _ ≤ H*z^3*(2304*D*z^482) := hmul
        _ = H*2304*D*z^485 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz (by decide)) (by positivity)
    have hL2 : ((B*K+1:ℕ):ℝ)*(T^2*Real.log n)^2 ≤ 2*H^2*z^534 :=
      (mul_le_mul hnB hW2 (sq_nonneg _) (by positivity)).trans_eq (by ring)
    refine (trim_l2 n U L B K hn hT hdiv).trans ?_
    exact (mul_le_mul_of_nonneg_left (add_le_add hL1 hL2) (by norm_num : (0:ℝ)≤2)).trans_eq (by dsimp [C₀]; ring)
  have hMang (b : ℕ) : |ArithmeticFunction.vonMangoldt b|≤ArithmeticFunction.vonMangoldt b :=
    (abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg).le
  refine (pair_perturbation_sqrt s hs n (by positivity : 0<C₀*z^534) (by positivity : 0<C₁*z^582)
    (hdrop L B K hB hBK) (hdrop L' B' K' hB' hBK') (htotal L B (abs_primePast_le K))
    (htotal L' B' hMang)).trans_eq ?_
  rw [Real.sqrt_mul hC₀.le,Real.sqrt_mul hC₁.le,
    show z^534=(z^267)^2 by ring,show z^582=(z^291)^2 by ring,
    Real.sqrt_sq (show 0≤z^267 by positivity),Real.sqrt_sq (show 0≤z^291 by positivity),←z558]
  ring

def frozenDeep (n : ℕ) : Set ℝ := (wide n (cutoffB n) (radiusNumerator n))ᶜ

def full23 (n : ℕ) : ℂ := pairIntegral (frozenDeep n) n
  (band (cutoffU n) (cutoffL n) (cutoffB n) ArithmeticFunction.vonMangoldt)
  (band (cutoffU n) (cutoffB n) (centralEnd n) ArithmeticFunction.vonMangoldt)

def full33 (n : ℕ) : ℂ := pairIntegral (frozenDeep n) n
  (band (cutoffU n) (cutoffB n) (centralEnd n) ArithmeticFunction.vonMangoldt)
  (band (cutoffU n) (cutoffB n) (centralEnd n) ArithmeticFunction.vonMangoldt)

def prime23 (n : ℕ) : ℂ := pairIntegral (frozenDeep n) n
  (band (cutoffU n) (cutoffL n) (cutoffB n) (primePast (transitionPrimeCut n)))
  (band (cutoffU n) (cutoffB n) (centralEnd n) (primePast (cutoffL n)))

def prime33 (n : ℕ) : ℂ := pairIntegral (frozenDeep n) n
  (band (cutoffU n) (cutoffB n) (centralEnd n) (primePast (cutoffL n)))
  (band (cutoffU n) (cutoffB n) (centralEnd n) (primePast (cutoffL n)))

theorem b23_b33_trim_saving : ∃ C : ℝ, 0<C ∧ ∀ n ≥ 1,
    ‖full23 n-prime23 n‖ ≤ C*(n:ℝ)^(31/32:ℝ) ∧
    ‖full33 n-prime33 n‖ ≤ C*(n:ℝ)^(31/32:ℝ) := by
  obtain ⟨C,hC,h⟩ := pair_trim_saving
  refine ⟨C,hC,?_⟩
  intro n hn
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans_le hn1
  have hB : (cutoffB n:ℝ)≤(n:ℝ)^(1/3:ℝ) := Nat.floor_le (by positivity)
  have hA : (centralEnd n:ℝ)≤(n:ℝ)^(2/3:ℝ) := Nat.floor_le (by positivity)
  have hK : (transitionPrimeCut n:ℝ)≤(n:ℝ)^(7/12:ℝ) := Nat.floor_le (by positivity)
  have hK' : (cutoffL n:ℝ)≤(n:ℝ)^(1/4:ℝ) := Nat.floor_le (by positivity)
  have hB' := hB.trans (Real.rpow_le_rpow_of_exponent_le hn1 (show (1/3:ℝ)≤2/3 by norm_num))
  have hP : ((cutoffB n*transitionPrimeCut n:ℕ):ℝ)≤(n:ℝ)^(11/12:ℝ) := by
    rw [Nat.cast_mul]
    exact (mul_le_mul hB hK (by positivity) (by positivity)).trans_eq (by rw [← Real.rpow_add hn0]; norm_num)
  have hP' : ((centralEnd n*cutoffL n:ℕ):ℝ)≤(n:ℝ)^(11/12:ℝ) := by
    rw [Nat.cast_mul]
    exact (mul_le_mul hA hK' (by positivity) (by positivity)).trans_eq (by rw [← Real.rpow_add hn0]; norm_num)
  have hs : MeasurableSet (frozenDeep n) := (wide_measurable ..).compl
  exact ⟨h _ hs n _ _ _ _ _ _ _ hn hB' hA hP hP',h _ hs n _ _ _ _ _ _ _ hn hA hA hP' hP'⟩


end
end GoldbachType2TrimSaving

end

open Finset MeasureTheory Filter Topology GoldbachTransitionSquare
  GoldbachType2TrimSaving GoldbachType2SparsePrimeTrim GoldbachType2ActualDiagonal
open scoped Interval

private theorem negligible_power {f : ℕ → ℂ} {θ : ℝ} (hθ : θ<1)
    (hBound : ∃ C : ℝ, 0<C ∧ ∃ N : ℕ, ∀ n ≥ N, ‖f n‖ ≤ C*(n:ℝ)^θ) :
    ∀ e : ℝ, 0<e → ∃ N : ℕ, ∀ n : ℕ, N≤n → ‖f n‖≤e*(n:ℝ) := by
  intro e he
  obtain ⟨C,hC,N,hN⟩ := hBound
  have hSmall : 0 < 1-θ := sub_pos.2 hθ
  have hLim : Tendsto (fun n : ℕ => C*(n:ℝ)^(-(1-θ))) atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => (n:ℝ)^(-(1-θ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hSmall).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul h
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hLim.eventually_lt_const he)
  refine ⟨max 1 (max N M),?_⟩
  intro n hn
  have hn1 : 1≤n := (le_max_left _ _).trans hn
  have hnN : N≤n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hnM : M≤n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hp : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  calc
    _ ≤ C*(n:ℝ)^θ := hN n hnN
    _ = C*(n:ℝ)^(-(1-θ)+1) := by rw [show -(1-θ)+1=θ by ring]
    _ = (C*(n:ℝ)^(-(1-θ)))*(n:ℝ) := by
      rw [Real.rpow_add hp,Real.rpow_one,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hM n hnM).le hp.le

set_option maxHeartbeats 1800000 in
theorem Conjectures.Cuts.Taskc5faba8f381093520f500ca6 :
    (have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x1) : ℂ) * Complex.I); have x2 : ℕ → ℝ → ℕ := fun (x2 : ℕ) (x3 : ℝ) => ⌊(↑x2 : ℝ) ^ x3⌋₊; have x3 : ℕ → ℕ → ℝ := fun (x3 x4 : ℕ) => ∑ x5 ∈ x4.divisors with x2 x3 (1 / 16 : ℝ) < x5, (↑((ArithmeticFunction.moebius : ℕ → ℤ) x5) : ℝ); have x4 : ℕ → (ℕ → ℝ) → ℕ → ℝ := fun (x4 : ℕ) (x5 : ℕ → ℝ) (x6 : ℕ) => ∑ x7 ∈ x6.divisors with x2 x4 (1 / 3 : ℝ) < x7 ∧ x7 ≤ x2 x4 (2 / 3 : ℝ) ∧ x2 x4 (1 / 16 : ℝ) < x6 / x7, x3 x4 x7 * x5 (x6 / x7); have x5 : ℕ → ℕ → ℝ := fun (x5 x6 : ℕ) => if Nat.Prime x6 ∧ x2 x5 (1 / 4 : ℝ) < x6 then Real.log (↑x6 : ℝ) else (0 : ℝ); have x6 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x6 : ℕ) (x7 : ℕ → ℝ) (x8 : ℝ) => ∑ x9 ∈ Finset.range (x6 + (1 : ℕ)), (↑(x7 x9) : ℂ) * x1 ((↑x9 : ℝ) * x8); have x7 : Set ℝ → ℕ → (ℝ → ℂ) → ℂ := fun (x7 : Set ℝ) (x8 : ℕ) (x9 : ℝ → ℂ) => ∫ (x10 : ℝ) in (0 : ℝ)..(1 : ℝ), x7.indicator (fun (x11 : ℝ) => x9 x11 * x1 (-(↑x8 : ℝ) * x11)) x10; have x8 : Set ℝ → ℕ → (ℕ → ℝ) → ℂ := fun (x8 : Set ℝ) (x9 : ℕ) (x10 : ℕ → ℝ) => x7 x8 x9 fun (x11 : ℝ) => x6 x9 (x4 x9 x10) x11 * x6 x9 (x4 x9 x10) x11; ∀ (x9 : ℝ), (0 : ℝ) < x9 → ∃ (x11 : ℕ), ∀ x12 ≥ x11, ∀ (x14 : Set ℝ), MeasurableSet x14 → ‖x8 x14 x12 (⇑ArithmeticFunction.vonMangoldt : ℕ → ℝ) - x8 x14 x12 (x5 x12)‖ ≤ x9 * (↑x12 : ℝ)) := by
  dsimp only
  obtain ⟨C,hC,hCbound⟩ := pair_trim_saving
  have hBig : ∃ D : ℝ, 0<D ∧ ∃ N : ℕ, ∀ n ≥ N,
      ‖((C*(n:ℝ)^(31/32:ℝ):ℝ):ℂ)‖ ≤ D*(n:ℝ)^(31/32:ℝ) := by
    refine ⟨C,hC,1,fun n _ => ?_⟩
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hPrime (K : ℕ) : primePast K = fun p : ℕ => if p.Prime ∧ K < p then Real.log (p:ℝ) else 0 := by
    funext p
    by_cases hp : p.Prime <;> by_cases hk : K < p <;> simp [primePast,primeWeight,hp,hk]
  intro e he
  obtain ⟨N,hN⟩ := negligible_power (θ := (31/32:ℝ)) (by norm_num) hBig e he
  refine ⟨max 1 N, ?_⟩
  intro n hn s hs
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hnN : N ≤ n := (le_max_right _ _).trans hn
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 := zero_lt_one.trans_le hnR
  have hA : (centralEnd n:ℝ)≤(n:ℝ)^(2/3:ℝ) := Nat.floor_le (by positivity)
  have hK : (cutoffL n:ℝ)≤(n:ℝ)^(1/4:ℝ) := Nat.floor_le (by positivity)
  have hP : ((centralEnd n*cutoffL n:ℕ):ℝ)≤(n:ℝ)^(11/12:ℝ) := by
    rw [Nat.cast_mul]
    exact (mul_le_mul hA hK (by positivity) (by positivity)).trans_eq (by rw [← Real.rpow_add hn0]; norm_num)
  have hLoss := hCbound s hs n (cutoffU n) (cutoffB n) (centralEnd n) (cutoffL n)
    (cutoffB n) (centralEnd n) (cutoffL n) hn1 hA hA hP hP
  rw [hPrime] at hLoss
  have hSm := hN n hnN
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hSm
  exact hLoss.trans hSm
