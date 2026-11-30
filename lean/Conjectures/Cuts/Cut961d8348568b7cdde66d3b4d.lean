import Mathlib

open Finset Filter

-- child 1 zh: 在扩大的二进区间内，冯·曼戈尔特卷积低于固定正线性阈值的偶数至多有常数乘 X 的三分之二次方个。
-- child 1 en: On the enlarged dyadic interval count the even targets with Mangoldt convolution below a fixed positive linear floor, with exponent two thirds.
-- child 2 zh: 一致限制高次素数幂造成的损失，使冯·曼戈尔特卷积至多为素数对数目的四倍对数平方权，再加任意小的线性误差。
-- child 2 en: Bound the Mangoldt convolution by the ordered prime pair count times four log squared plus an arbitrarily small linear allowance, uniformly up to twice the scale.

theorem Conjectures.Cuts.Cut961d8348568b7cdde66d3b4d
    (hweighted : by
      classical
      let W := fun m : ℕ => ∑ k ∈ range (m + 1),
        ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt (m-k)
      exact ∃ a K : ℝ, 0 < a ∧ 0 < K ∧ ∃ T : ℕ, ∀ X ≥ T,
        (((Icc (X/2) (2*X)).filter (fun m => Even m ∧ W m < a*(X:ℝ))).card : ℝ) ≤
          K * (X:ℝ) ^ (2/3:ℝ))
    (hremove : by
      classical
      let W := fun m : ℕ => ∑ k ∈ range (m + 1),
        ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt (m-k)
      let G := fun m : ℕ => ((Icc 2 m).filter (fun p => Nat.Prime p ∧ Nat.Prime (m-p))).card
      exact ∀ b : ℝ, 0 < b → ∃ T : ℕ, ∀ X ≥ T, ∀ m ≤ 2*X,
        W m ≤ b*(X:ℝ) + 4*(Real.log (X:ℝ))^2 * (G m:ℝ)) : (by
  classical
  exact let G := fun m : ℕ => ((Finset.Icc 2 m).filter (fun p => Nat.Prime p ∧ Nat.Prime (m-p))).card; ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ T : ℕ, ∀ X ≥ T, let L := Nat.log 2 X / 2; let E := (Finset.Ico X (2*X)).filter (fun n => Even n ∧ ∃ e ∈ Finset.Icc 1 L, (G (n-2^e):ℝ) < c*(X:ℝ)/(Real.log (X:ℝ))^2); (E.card:ℝ) ≤ C*(X:ℝ)^((3:ℝ)/4)) := by
  classical
  dsimp only at hweighted hremove ⊢
  obtain ⟨a, K, ha, hK, T, hT⟩ := hweighted
  obtain ⟨U, hU⟩ := hremove (a/2) (by positivity)
  -- Absorb the number of binary shifts into the difference of exponents.
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsmall := ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/12)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).bound hlog2
  obtain ⟨V, hV⟩ := eventually_atTop.1 hsmall
  refine ⟨a/8, K, by positivity, hK, max (max T U) (max V 4), ?_⟩
  intro X hX
  have ht : T ≤ X := by omega
  have hu : U ≤ X := by omega
  have hv : V ≤ X := by omega
  have hx4 : 4 ≤ X := by omega
  have hx1 : (1:ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hx : (0:ℝ) < X := zero_lt_one.trans hx1
  have hlog : 0 < (Real.log (X:ℝ))^2 := sq_pos_of_pos (Real.log_pos hx1)
  let W (m : ℕ) := ∑ k ∈ range (m+1),
    ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt (m-k)
  let G (m : ℕ) := ((Icc 2 m).filter (fun p => Nat.Prime p ∧ Nat.Prime (m-p))).card
  let I := Icc 1 (Nat.log 2 X / 2)
  let B := (Icc (X/2) (2*X)).filter (fun m => Even m ∧ W m < a*(X:ℝ))
  let E := (Ico X (2*X)).filter (fun n => Even n ∧ ∃ e ∈ I,
    (G (n-2^e):ℝ) < (a/8)*(X:ℝ)/(Real.log (X:ℝ))^2)
  change (E.card:ℝ) ≤ _
  have cover : E ⊆ I.biUnion (fun e => B.image (fun m => m + 2^e)) := by
    intro n hn
    obtain ⟨hnI, hEven, e, heI, hthin⟩ := mem_filter.mp hn
    obtain ⟨hlo, hhi⟩ := mem_Ico.mp hnI
    obtain ⟨hepos, hele⟩ := mem_Icc.mp heI
    have hnext : e+1 ≤ Nat.log 2 X := by omega
    have hp := (Nat.pow_le_pow_right (by decide : 0 < 2) hnext).trans
      (Nat.pow_log_le_self 2 (by omega : X ≠ 0))
    rw [pow_succ] at hp
    have hshift : 2^e ≤ n := by omega
    have hevenShift := Even.pow_of_ne_zero (by decide : Even (2:ℕ)) (by omega : e ≠ 0)
    have hm : Even (n-2^e) := (Nat.even_sub hshift).2 (iff_of_true hEven hevenShift)
    have hWnd : n-2^e ∈ Icc (X/2) (2*X) := mem_Icc.mpr ⟨by omega, by omega⟩
    have hconv : W (n-2^e) ≤ (a/2)*(X:ℝ) + 4*(Real.log (X:ℝ))^2*(G (n-2^e):ℝ) :=
      hU X hu (n-2^e) (mem_Icc.mp hWnd).2
    have hprod := (lt_div_iff₀ hlog).mp hthin
    have hb : n-2^e ∈ B := mem_filter.mpr ⟨hWnd, hm, by linarith only [hconv, hprod]⟩
    exact mem_biUnion.mpr ⟨e, heI, mem_image.mpr ⟨n-2^e, hb, Nat.sub_add_cancel hshift⟩⟩
  have count : E.card ≤ I.card * B.card := calc
    _ ≤ _ := card_le_card cover
    _ ≤ ∑ e ∈ I, (B.image (fun m => m+2^e)).card := card_biUnion_le
    _ ≤ ∑ _e ∈ I, B.card := sum_le_sum (fun _ _ => card_image_le)
    _ = _ := by simp
  have hlog' : Real.log X ≤ Real.log 2 * (X:ℝ)^(1/12:ℝ) := by
    simpa only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (Real.log_natCast_nonneg X),
      abs_of_nonneg (Real.rpow_nonneg hx.le _)] using hV X hv
  have hI : (I.card:ℝ) ≤ (X:ℝ) ^ (1/12:ℝ) := calc
    _ = ((Nat.log 2 X / 2 : ℕ) : ℝ) := by simp [I]
    _ ≤ Real.log X / Real.log 2 :=
      (Nat.cast_le.mpr (Nat.div_le_self _ _)).trans (Real.natLog_le_logb X 2)
    _ ≤ _ := (div_le_iff₀ hlog2).2 (by simpa only [mul_comm] using hlog')
  have hB : (B.card:ℝ) ≤ K*(X:ℝ)^(2/3:ℝ) := hT X ht
  calc
    (E.card:ℝ) ≤ (I.card:ℝ)*B.card := by exact_mod_cast count
    _ ≤ (X:ℝ)^(1/12:ℝ) * (K*(X:ℝ)^(2/3:ℝ)) :=
      mul_le_mul hI hB (Nat.cast_nonneg _) (Real.rpow_nonneg hx.le _)
    _ = K*(X:ℝ)^(3/4:ℝ) := by
      rw [show (3/4:ℝ) = 1/12 + 2/3 by norm_num, Real.rpow_add hx]
      ring
