import Mathlib
import Conjectures.Goldbach.MinorSavingIffMajorUpper
import Conjectures.Goldbach.DeepPrimeMovingDiagonal

open Finset Filter MeasureTheory
open Conjectures.Goldbach.MinorSavingIffMajorUpper_aux (S E w major minor conv)

-- Pseudo-Lycoris identified the upper comparison in Goldbach Discussion 4358.
-- The coefficient identity uses contribution 3313. The Bessel estimate uses 3726 and 2394.
-- Smoothing and the rational denominator range follow the analytic setup of Li and Liu, arXiv 2610.26756.
-- child 1 zh: 对指定区间内每个分母指数，所有充分大区块中的偶数，其原题单位半径主弧实部不超过同块平滑素数和的有理主弧实部加 37n/50。
-- child 1 en: For every denominator exponent in the given interval and every even target in every sufficiently large block, the original unit-radius major coefficient is at most the smoothed block major coefficient plus 37n/50.
-- child 2 zh: 存在该区间内一个分母指数，使同一平滑素数和在对应有理主弧补集上的四次矩至多为常数乘以 X 的 5/2 次幂和对数的 104 次幂。
-- child 2 en: For some exponent in that interval, the fourth moment of the same smoothed prime sum off the corresponding rational major arcs is bounded by a constant times X^(5/2) times (log X)^104.
theorem Conjectures.Cuts.Cut71326c8637c140137ace8b92
    (h₁ :
      let φ (x : ℝ) := 1 - Real.smoothTransition (16*x-14)
      let w (k : ℕ) := if k.Prime then Real.log (k:ℝ) else 0
      let E (t : ℝ) := Complex.exp (((2*Real.pi*t:ℝ):ℂ)*Complex.I)
      let S (N : ℕ) (u : ℕ → ℝ) (t : ℝ) := ∑ k ∈ Finset.range (N+1), ((u k*w k:ℝ):ℂ)*E ((k:ℝ)*t)
      let J (X : ℕ) := Nat.log 8 (4*X/(⌊(X:ℝ)/(Real.log (X:ℝ))^4⌋₊+1))+1
      let W (X k : ℕ) := φ ((k:ℝ)/(4*(X:ℝ)))-φ ((8:ℝ)^(J X)*k/(4*(X:ℝ)))
      let A (Y P : ℝ) := {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ (q:ℝ) ≤ P ∧ a ≤ q ∧ a.Coprime q ∧ |t-(a:ℝ)/q| ≤ P/((q:ℝ)*Y)}
      let M (n : ℕ) (s : ℝ → ℂ) (B : Set ℝ) := (∫ t in (0:ℝ)..1, B.indicator (fun t => (s t)^2*E (-(n:ℝ)*t)) t).re
      ∀ θ ∈ Set.Ioo (4/9:ℝ) (9/20), ∀ᶠ X : ℕ in Filter.atTop,
        ∀ n ∈ Finset.Icc X (2*X), Even n →
          M n (S n (fun _ => 1)) (A n (((Nat.log 2 (n+2))^2 : ℕ):ℝ)) ≤
            M n (S (4*X) (W X)) (A X ((X:ℝ)^θ)) + (37/50:ℝ)*n)
    (h₂ :
      let φ (x : ℝ) := 1 - Real.smoothTransition (16*x-14)
      let w (k : ℕ) := if k.Prime then Real.log (k:ℝ) else 0
      let E (t : ℝ) := Complex.exp (((2*Real.pi*t:ℝ):ℂ)*Complex.I)
      let S (N : ℕ) (u : ℕ → ℝ) (t : ℝ) := ∑ k ∈ Finset.range (N+1), ((u k*w k:ℝ):ℂ)*E ((k:ℝ)*t)
      let J (X : ℕ) := Nat.log 8 (4*X/(⌊(X:ℝ)/(Real.log (X:ℝ))^4⌋₊+1))+1
      let W (X k : ℕ) := φ ((k:ℝ)/(4*(X:ℝ)))-φ ((8:ℝ)^(J X)*k/(4*(X:ℝ)))
      let A (Y P : ℝ) := {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ (q:ℝ) ≤ P ∧ a ≤ q ∧ a.Coprime q ∧ |t-(a:ℝ)/q| ≤ P/((q:ℝ)*Y)}
      ∃ θ ∈ Set.Ioo (4/9:ℝ) (9/20), ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in Filter.atTop,
        (∫ t in (0:ℝ)..1, (A X ((X:ℝ)^θ))ᶜ.indicator (fun t => ‖S (4*X) (W X) t‖^4) t) ≤
          K*(X:ℝ)^(5/2:ℝ)*(Real.log (X:ℝ))^104) :
    (let w := fun k : ℕ => if Nat.Prime k then Real.log (k:ℝ) else 0; let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (w : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (w k:ℂ)*E ((k:ℝ)*t)); let Q := fun n : ℕ => (Nat.log 2 (n+2))^2; let f := fun (n : ℕ) (t : ℝ) => (S n w t)^2*E (-(n:ℝ)*t); let A := fun (n : ℕ) (r : ℕ → ℕ → ℝ) => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q n ∧ a ≤ q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ r q a * (Q n:ℝ)/((q:ℝ)*(n:ℝ))}; let T := fun (n : ℕ) (r : ℕ → ℕ → ℝ) => (intervalIntegral (fun t => (A n r)ᶜ.indicator (f n) t) (0:ℝ) 1 MeasureTheory.volume).re; ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ X ≥ N, ∃ D : Finset ℕ, (D.card:ℝ) ≤ C*(X:ℝ)^((4:ℝ)/7) ∧ ∀ n ∈ Finset.Icc X (2*X), Even n → n ∉ D → ∃ r : ℕ → ℕ → ℝ, (∀ q a, (1/2:ℝ) ≤ r q a ∧ r q a ≤ 2) ∧ -(3/4:ℝ)*(n:ℝ) ≤ T n r) := by
  classical
  have glue
      (b : ℕ → ℕ → ℝ) (A : ℕ → Set ℝ)
      (hweight : ∀ X k, 0 ≤ b X k ∧ b X k ≤ w k) (hA : ∀ X, MeasurableSet (A X))
      (hM : ∀ᶠ X : ℕ in atTop, ∀ n ∈ Icc X (2*X), Even n →
        (major n).re ≤ (∫ t in (0:ℝ)..1, (A X).indicator (fun t => (S (4*X) (b X) t)^2 * E (-(n:ℝ)*t)) t).re + (37/50:ℝ)*n)
      (hF : ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop,
        (∫ t in (0:ℝ)..1, (A X)ᶜ.indicator (fun t => ‖S (4*X) (b X) t‖^4) t) ≤ K*(X:ℝ)^(5/2:ℝ)*(Real.log (X:ℝ))^104) :
      ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ X ≥ N, ∃ D : Finset ℕ, (D.card:ℝ) ≤ C*(X:ℝ)^(4/7:ℝ) ∧
        ∀ n ∈ Icc X (2*X), Even n → n ∉ D → -(3/4:ℝ)*(n:ℝ) ≤ (minor n).re := by
    classical
    have whole (Y n : ℕ) (hny : n ≤ Y) (u : ℕ → ℝ) :
        (∫ t in (0:ℝ)..1, (S Y u t)^2 * E (-(n:ℝ)*t)) = (conv u u n : ℂ) := by
      let I := range (Y+1)
      let f (k j : ℕ) (t : ℝ) := ((u k:ℂ)*(u j:ℂ))*E ((((k:ℤ)+j-n:ℤ):ℝ)*t)
      have hf k j : Continuous (f k j) := by dsimp [f,E]; fun_prop
      have eqn t : (S Y u t)^2 * E (-(n:ℝ)*t) = ∑ k ∈ I, ∑ j ∈ I, f k j t := by
        delta S
        simp only [sq,sum_mul,mul_sum,I]
        refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
        dsimp [f]
        push_cast
        rw [show ((k:ℝ)+j-n)*t=((k:ℝ)*t+j*t) + -(n:ℝ)*t by ring,
          Conjectures.Goldbach.MinorSavingIffMajorUpper_aux.phase_add,
          Conjectures.Goldbach.MinorSavingIffMajorUpper_aux.phase_add]
        ring
      have row (k : ℕ) : (∫ t in (0:ℝ)..1, ∑ j ∈ I, f k j t) =
          if k ≤ n then (u k:ℂ)*(u (n-k):ℂ) else 0 := by
        rw [intervalIntegral.integral_finsetSum (fun j _ => (hf k j).intervalIntegrable _ _)]
        simp only [f,intervalIntegral.integral_const_mul,Conjectures.Goldbach.MinorSavingIffMajorUpper_aux.fourier_mode]
        by_cases hk : k ≤ n
        · rw [ite_eq_left hk,sum_eq_single_of_mem (n-k) (show n-k ∈ I from mem_range.mpr (by omega))]
          · simp [show (k:ℤ)+((n-k:ℕ):ℤ)-n=0 by omega]
          · intro j _ hj
            simp [show (k:ℤ)+j-n ≠ 0 by omega]
        · rw [ite_eq_right hk]
          exact sum_eq_zero fun j _ => by simp [show (k:ℤ)+j-n ≠ 0 by omega]
      simp_rw [eqn]
      rw [intervalIntegral.integral_finsetSum (fun k _ =>
        (continuous_finsetSum I (fun j _ => hf k j)).intervalIntegrable _ _)]
      simp_rw [row]
      rw [←sum_filter]
      have eqI : I.filter (fun k => k ≤ n) = range (n+1) := by ext k; simp [I]; omega
      rw [eqI]
      delta conv
      simp
    obtain ⟨K,hK,h4⟩ := hF
    have logsmall : ∀ᶠ X : ℕ in atTop, (Real.log (X:ℝ))^104 ≤ (X:ℝ)^(1/14:ℝ) := by
      have h := (isLittleO_log_rpow_rpow_atTop (s := (1/14:ℝ)) 104 (by norm_num)).bound (by norm_num : (0:ℝ) < 1)
      filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with X hX
      change ‖(Real.log (X:ℝ))^(104:ℝ)‖ ≤ 1*‖(X:ℝ)^(1/14:ℝ)‖ at hX
      rw [show (104:ℝ)=((104:ℕ):ℝ) by norm_num,Real.rpow_natCast,Real.norm_eq_abs,
        abs_of_nonneg (by positivity),Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),one_mul] at hX
      exact hX
    refine ⟨10000*K, by positivity, eventually_atTop.1 ?_⟩
    filter_upwards [hM,h4,logsmall,eventually_ge_atTop (1:ℕ)] with X hm hq hl hX
    let H := S (4*X) (b X)
    let F (n : ℕ) := fun t => (H t)^2*E (-(n:ℝ)*t)
    let M (n : ℕ) := ∫ t in (0:ℝ)..1, (A X).indicator (F n) t
    let m (n : ℕ) := ∫ t in (0:ℝ)..1, (A X)ᶜ.indicator (F n) t
    let D := (Icc X (2*X)).filter fun n => (X:ℝ)/100 < ‖m n‖
    have hc : Continuous H := by
      change Continuous (fun t => ∑ k ∈ range (4*X+1), (b X k:ℂ) * E ((k:ℝ)*t))
      dsimp [E]
      fun_prop
    have comp n (hn : n ∈ Icc X (2*X)) : (M n).re+(m n).re ≤ conv w w n := by
      have hp : Continuous (F n) := by
        apply (hc.pow 2).mul
        dsimp [E]; fun_prop
      have hh := Conjectures.Goldbach.MinorSavingIffMajorUpper_aux.indicator_integral_split (hA X) (hp.intervalIntegrable 0 1)
      have hfull := whole (4*X) n (by have := (mem_Icc.mp hn).2; omega) (b X)
      have eqn := congrArg Complex.re (hh.trans hfull)
      change (M n).re + (m n).re = conv (b X) (b X) n at eqn
      rw [eqn]
      exact sum_le_sum fun k _ => mul_le_mul (hweight X k).2 (hweight X (n-k)).2 (hweight _ _).1 ((hweight X k).1.trans (hweight X k).2)
    have hmass : (∑ n ∈ D, ‖m n‖^2) ≤ ∫ t in (0:ℝ)..1, (A X)ᶜ.indicator (fun t => ‖H t‖^4) t := by
      have hh := TypeTwoDiagonal.fixed_bessel (A X)ᶜ (hA X).compl (fun t => (H t)^2) (hc.pow 2) D
      have eqn (n : ℕ) : m n = TypeTwoDiagonal.coefficient (A X)ᶜ (fun t => (H t)^2) n := by
        dsimp only [m,TypeTwoDiagonal.coefficient,TypeTwoDiagonal.unitMeasure]
        rw [intervalIntegral.integral_of_le zero_le_one]
        rfl
      simp_rw [eqn]
      apply hh.trans_eq
      rw [intervalIntegral.integral_of_le zero_le_one]
      dsimp [TypeTwoDiagonal.mass,TypeTwoDiagonal.unitMeasure]
      congr 1
      funext t
      by_cases ht : t ∈ (A X)ᶜ
      · simp only [Set.indicator_of_mem ht,norm_pow]; ring
      · simp [ht]
    have hx : 0 < (X:ℝ) := by exact_mod_cast hX
    refine ⟨D, ?_, ?_⟩
    · apply le_of_mul_le_mul_right (a := ((X:ℝ)/100)^2) _ (by positivity)
      calc
        _ = ∑ _n ∈ D, ((X:ℝ)/100)^2 := by simp [nsmul_eq_mul]
        _ ≤ ∑ n ∈ D, ‖m n‖^2 := sum_le_sum fun n hn =>
          pow_le_pow_left₀ (by positivity) (mem_filter.mp hn).2.le 2
        _ ≤ _ := hmass.trans hq
        _ ≤ K*(X:ℝ)^(5/2:ℝ)*(X:ℝ)^(1/14:ℝ) := mul_le_mul_of_nonneg_left hl (by positivity)
        _ = _ := by
          rw [mul_assoc K,←Real.rpow_add hx,show (5/2+1/14:ℝ) = 2 + 4/7 by norm_num,Real.rpow_add hx,Real.rpow_two]
          ring
    · intro n hi he hd
      have hmn : ‖m n‖ ≤ (X:ℝ)/100 := le_of_not_gt (fun h => hd (mem_filter.mpr ⟨hi,h⟩))
      have hab := (neg_le_abs (m n).re).trans (Complex.abs_re_le_norm (m n))
      have hmaj : (major n).re ≤ (M n).re + (37/50:ℝ)*n := hm n hi he
      have hre := Conjectures.Goldbach.MinorSavingIffMajorUpper_aux.re_major_add_minor n
      have hxn : (X:ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hi).1
      linarith only [comp n hi, hmn, hab, hmaj, hre, hxn]
  let φ (x : ℝ) := 1 - Real.smoothTransition (16*x-14)
  let J (X : ℕ) := Nat.log 8 (4*X/(⌊(X:ℝ)/(Real.log (X:ℝ))^4⌋₊+1))+1
  let W (X k : ℕ) := φ ((k:ℝ)/(4*(X:ℝ))) - φ ((8:ℝ)^(J X)*k/(4*(X:ℝ)))
  let b (X k : ℕ) := W X k * w k
  let A (Y P : ℝ) := {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ (q:ℝ) ≤ P ∧ a ≤ q ∧ a.Coprime q ∧ |t-(a:ℝ)/q| ≤ P/((q:ℝ)*Y)}
  let M (n : ℕ) (s : ℝ → ℂ) (B : Set ℝ) := (∫ t in (0:ℝ)..1, B.indicator (fun t => (s t)^2*E (-(n:ℝ)*t)) t).re
  change ∀ θ ∈ Set.Ioo (4/9:ℝ) (9/20), ∀ᶠ X : ℕ in atTop,
    ∀ n ∈ Icc X (2*X), Even n →
      M n (S n (fun k => 1*w k)) (A n (((Nat.log 2 (n+2))^2 : ℕ):ℝ)) ≤
        M n (S (4*X) (b X)) (A X ((X:ℝ)^θ)) + (37/50:ℝ)*n at h₁
  change ∃ θ ∈ Set.Ioo (4/9:ℝ) (9/20), ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop,
    (∫ t in (0:ℝ)..1, (A X ((X:ℝ)^θ))ᶜ.indicator (fun t => ‖S (4*X) (b X) t‖^4) t) ≤
      K*(X:ℝ)^(5/2:ℝ)*(Real.log (X:ℝ))^104 at h₂
  obtain ⟨θ,hθ,hfour⟩ := h₂
  have hW (X k : ℕ) : 0 ≤ b X k ∧ b X k ≤ w k := by
    have hw : 0 ≤ w k := by
      delta w
      split_ifs with hk
      · exact Real.log_nonneg (by exact_mod_cast hk.one_le)
      · exact le_rfl
    have hpow : 1 ≤ (8:ℝ)^(J X) := one_le_pow₀ (by norm_num)
    have harg : (k:ℝ)/(4*X) ≤ (8:ℝ)^(J X)*k/(4*X) :=
      div_le_div_of_nonneg_right (le_mul_of_one_le_left (Nat.cast_nonneg _) hpow) (by positivity)
    have hh := Real.smoothTransition.monotone (show 16*((k:ℝ)/(4*X))-14 ≤
      16*((8:ℝ)^(J X)*k/(4*X))-14 by linarith only [harg])
    have h₀ : 0 ≤ W X k := by dsimp [W,φ]; linarith only [hh]
    have hOne : W X k ≤ 1 := by
      dsimp [W,φ]
      linarith only [Real.smoothTransition.le_one (16*((8:ℝ)^(J X)*k/(4*X))-14),
        Real.smoothTransition.nonneg (16*((k:ℝ)/(4*X))-14)]
    exact ⟨mul_nonneg h₀ hw,mul_le_of_le_one_left hw hOne⟩
  have hA (Y P : ℝ) : MeasurableSet (A Y P) := by
    let I := {p : ℕ × ℕ // 1 ≤ p.1 ∧ (p.1:ℝ) ≤ P ∧ p.2 ≤ p.1 ∧ p.2.Coprime p.1}
    have eqn : A Y P = ⋃ i : I, {t : ℝ | |t-(i.val.2:ℝ)/i.val.1| ≤ P/((i.val.1:ℝ)*Y)} := by
      ext t
      constructor
      · rintro ⟨q,a,hq,hp,ha,hc,ht⟩
        exact Set.mem_iUnion.mpr ⟨⟨(q,a),hq,hp,ha,hc⟩,ht⟩
      · intro h
        obtain ⟨⟨⟨q,a⟩,hq,hp,ha,hc⟩,ht⟩ := Set.mem_iUnion.mp h
        exact ⟨q,a,hq,hp,ha,hc,ht⟩
    rw [eqn]
    exact MeasurableSet.iUnion fun i => measurableSet_le
      (show Continuous (fun t : ℝ => |t-(i.val.2:ℝ)/i.val.1|) by fun_prop).measurable measurable_const
  have hu (n : ℕ) : A n (((Nat.log 2 (n+2))^2 : ℕ):ℝ) = Conjectures.Goldbach.MinorSavingIffMajorUpper_aux.arcs n := by
    ext t
    delta Conjectures.Goldbach.MinorSavingIffMajorUpper_aux.arcs Conjectures.Goldbach.MinorSavingIffMajorUpper_aux.Q
    simp only [A,Set.mem_ofPred_eq,Nat.cast_le]
  have hunit (n : ℕ) : (major n).re = M n (S n w) (Conjectures.Goldbach.MinorSavingIffMajorUpper_aux.arcs n) := rfl
  have hmaj : ∀ᶠ X : ℕ in atTop, ∀ n ∈ Icc X (2*X), Even n →
      (major n).re ≤ M n (S (4*X) (b X)) (A X ((X:ℝ)^θ)) + (37/50:ℝ)*n := by
    filter_upwards [h₁ θ hθ] with X h
    intro n hn he
    rw [hunit]
    simpa only [one_mul,hu] using h n hn he
  obtain ⟨C,hC,N,hN⟩ := glue b (fun X => A X ((X:ℝ)^θ)) hW (fun X => hA _ _) hmaj hfour
  refine ⟨C,hC,N,?_⟩
  intro X hX
  obtain ⟨D,hD,hd⟩ := hN X hX
  refine ⟨D,hD,?_⟩
  intro n hn he hnot
  refine ⟨fun _ _ => (1:ℝ),fun _ _ => by constructor <;> norm_num,?_⟩
  dsimp only
  simp only [one_mul]
  exact hd n hn he hnot
