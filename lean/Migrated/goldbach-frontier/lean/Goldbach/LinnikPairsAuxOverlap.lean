import Goldbach.LinnikDefs
import Goldbach.GeneralModel
import Goldbach.PowerSavingElementary
import Goldbach.PowerSavingGapAuxModel
import Goldbach.PowerSavingGapAuxPrime
import Goldbach.PowerSavingGapAuxWeights
import Goldbach.PowerSavingShellAuxArc

/-! The Johnston–Trudgian count and centering on the two actual overlap intervals. -/

namespace Goldbach

open Filter Finset Linnik
open scoped Classical Topology

noncomputable section

theorem lk_jt_overlap_of : lk_jt_overlap := by
  intro H ε hε
  obtain ⟨N₀, hN₀⟩ := H ε hε
  filter_upwards [eventually_ge_atTop N₀] with N hN
  intro h _ hh he
  have hcount : overlapPairs N h = jtPairs N h := by
    unfold overlapPairs jtPairs
    congr 1
    ext p
    simp only [mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨hp, hpN⟩, hp', hph'⟩
      exact ⟨⟨hp, by omega⟩, hp', hph', by omega⟩
    · rintro ⟨⟨hp, _⟩, hp', hph', hphN⟩
      exact ⟨⟨hp, by omega⟩, hp', hph'⟩
  rw [hcount]
  exact hN₀ N hN h (by assumption) hh he

theorem lk_weighted_overlap_of (harith : lk_arithmetic) : lk_weighted_overlap := by
  intro H ε hε
  filter_upwards [lk_jt_overlap_of H (2 * ε) (by positivity),
    eventually_ge_atTop (2 : ℕ)] with N hjt hN
  intro h hh hlt he
  let S := Icc 1 (N - h)
  let good : ℕ → Prop := fun m => m.Prime ∧ (m + h).Prime
  let a : ℕ → ℝ := fun m => ArithmeticFunction.vonMangoldt m *
    ArithmeticFunction.vonMangoldt (m + h)
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
  have hn : ∀ m ∈ S, 0 < m ∧ m ≤ N ∧ 0 < m + h ∧ m + h ≤ N := by
    intro m hm
    have := mem_Icc.mp hm
    omega
  have hgood : (∑ m ∈ S.filter good, a m) ≤ (overlapPairs N h : ℝ) * Real.log N ^ 2 := by
    unfold overlapPairs
    change _ ≤ ((S.filter good).card : ℝ) * _
    calc
      _ ≤ ∑ _m ∈ S.filter good, Real.log N * Real.log N := by
        apply sum_le_sum
        intro m hm
        have ⟨hmS, _⟩ := mem_filter.mp hm
        have ⟨hm₁, hmN, hm₂, hmhN⟩ := hn m hmS
        apply mul_le_mul
        · exact ArithmeticFunction.vonMangoldt_le_log.trans
            (Real.log_le_log (Nat.cast_pos.mpr hm₁) (Nat.cast_le.mpr hmN))
        · exact ArithmeticFunction.vonMangoldt_le_log.trans
            (Real.log_le_log (Nat.cast_pos.mpr hm₂) (Nat.cast_le.mpr hmhN))
        · exact ArithmeticFunction.vonMangoldt_nonneg
        · exact hlog.le
      _ = _ := by rw [sum_const, nsmul_eq_mul, sq]
  have hrest : (∑ m ∈ S.filter (fun m => ¬good m), a m) ≤
      4 * Real.sqrt N * Real.log N ^ 2 := by
    apply Exc.pair_sum_le (by omega : 1 ≤ N) _ (fun m => m + h)
    · exact fun m hm => ⟨(hn m (mem_filter.mp hm).1).1, (hn m (mem_filter.mp hm).1).2.1⟩
    · exact fun m hm => (hn m (mem_filter.mp hm).1).2.2
    · intro m _ k _ hmk
      exact Nat.add_right_cancel hmk
    · exact fun m hm => (mem_filter.mp hm).2
  have hprime : (overlapPairs N h : ℝ) * Real.log N ^ 2 ≤ (Cs + ε) * N * series h := by
    calc
      _ ≤ ((C₁ + 2 * ε) * C₂ * (N : ℝ) / Real.log N ^ 2 * shiftFactor h) *
          Real.log N ^ 2 := mul_le_mul_of_nonneg_right (hjt h hh hlt he) (sq_nonneg _)
      _ = _ := by
        rw [series, if_pos ⟨hh, he⟩, harith.1 h hh he, Cs]
        field_simp [hlog.ne']
  unfold subCount
  rw [Exc.re_sum_vM_conj _ (fun m => m + h)]
  change (∑ m ∈ S, a m) ≤ _
  rw [← sum_filter_add_sum_filter_not S good a]
  exact add_le_add (hgood.trans hprime) hrest

namespace LinnikPairs

lemma y_cast (X : ℕ) : (Y X : ℝ) = 2 * x X := by simp [Y, x]

lemma y_atTop : Tendsto Y atTop atTop := by
  exact tendsto_atTop.mpr fun b =>
    (eventually_ge_atTop b).mono fun X hX => by unfold Y; omega

lemma log_y_atTop : Tendsto (fun X : ℕ => Real.log (Y X)) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp y_atTop)

lemma eventually_small_shifts (hcut : lk_cutoff) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, ∀ h : ℕ, h ≤ 2^ell (Y X) → (h : ℝ) ≤ δ * Y X := by
  filter_upwards [y_atTop.eventually hcut.2.2.1,
    log_y_atTop.eventually_ge_atTop (max 1 (1 / δ))] with X hcutX hlog
  intro h hh
  have hlog₁ : 1 ≤ Real.log (Y X) := (le_max_left _ _).trans hlog
  have hlogδ : 1 ≤ δ * Real.log (Y X) := by
    rw [mul_comm, ← div_le_iff₀ hδ]
    exact (le_max_right _ _).trans hlog
  have hbig : 1 ≤ δ * (16 * Real.log (Y X) ^ 2) := calc
    1 ≤ δ * Real.log (Y X) := hlogδ
    _ ≤ _ := by gcongr; nlinarith
  calc
    (h : ℝ) ≤ (2 : ℝ)^ell (Y X) := by exact_mod_cast hh
    _ ≤ (Y X : ℝ) / (16 * Real.log (Y X) ^ 2) := hcutX
    _ ≤ δ * Y X := by
      apply (div_le_iff₀ (by positivity : 0 < 16 * Real.log (Y X) ^ 2)).2
      nlinarith only [mul_le_mul_of_nonneg_right hbig (Nat.cast_nonneg (α := ℝ) (Y X))]

lemma eventually_power_log_le (K : ℝ) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, K * x X ^ (5 / 6 : ℝ) * L X ^ n ≤ ε * Y X := by
  obtain ⟨X₀, h₀, hBudget⟩ := ps_log_budget_of (K / ε) (1 / 6) n (by norm_num)
  filter_upwards [eventually_ge_atTop X₀] with X hX
  have hx : 0 < x X := zero_lt_one.trans_le (PowerSavingShell.one_le_x (by omega))
  have hfactor : K * L X ^ n ≤ ε * x X ^ (1 / 6 : ℝ) := by
    rw [mul_comm ε]
    apply (div_le_iff₀ hε).1
    rw [mul_div_right_comm]
    exact (mul_le_mul_of_nonneg_right (le_abs_self _)
      (pow_nonneg (zero_le_one.trans (PowerSavingGap.one_le_L X)) _)).trans (hBudget X hX)
  calc
    _ = K * L X ^ n * x X ^ (5 / 6 : ℝ) := by ring
    _ ≤ (ε * x X ^ (1 / 6 : ℝ)) * x X ^ (5 / 6 : ℝ) := by gcongr
    _ = ε * x X := by rw [mul_assoc, ← Real.rpow_add hx]; norm_num
    _ ≤ ε * Y X := by rw [y_cast]; gcongr; linarith only [hx]

private lemma conj_f (X m : ℕ) : (starRingEnd ℂ) (f X m) = f X m := by
  simp [f, vM, g, model]

private lemma conj_g (X m : ℕ) : (starRingEnd ℂ) (g X m) = g X m := by
  simp [g, model]

private lemma sum_model_mul (X : ℕ) (S : Finset ℕ) (a : ℕ → ℂ) (v : ℕ → ℕ) :
    (∑ m ∈ S, a m * g X (v m)) =
      ∑ d ∈ Icc 1 (Q₀ X), (modelWeight (Q₀ X) d : ℂ) *
        ∑ m ∈ S.filter (fun m => d ∣ v m), a m := by
  simp only [g, model, modelR, Complex.ofReal_sum, sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  exact sum_congr rfl fun d _ => sum_congr rfl fun m _ => by
    split_ifs <;> simp [mul_comm]

private lemma rem_class {d h m : ℕ} (hd : 0 < d) :
    d ∣ m + h ↔ m ≡ d - h % d [MOD d] := by
  rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_natCast_iff, Nat.cast_add,
    Nat.cast_sub (Nat.mod_lt h hd).le, ZMod.natCast_self, zero_sub, ZMod.natCast_mod]
  exact eq_neg_iff_add_eq_zero.symm

private lemma subCount_model_right (X h : ℕ) :
    subCount (f X) (g X) (Y X) h =
      ∑ d ∈ Icc 1 (Q₀ X), (modelWeight (Q₀ X) d : ℂ) *
        classSum (f X) 0 (Y X - h) d (d - h % d) := by
  simp only [subCount, conj_g]
  rw [sum_model_mul]
  apply sum_congr rfl
  intro d hd
  have hd₀ : 0 < d := (mem_Icc.mp hd).1
  congr 1
  unfold classSum
  have hI : Icc 1 (Y X - h) = Ioc 0 (Y X - h) := by
    ext m
    simp only [mem_Icc, mem_Ioc]
    omega
  simp only [hI, rem_class hd₀]

private lemma subCount_model_left (X h : ℕ) :
    subCount (g X) (f X) (Y X) h =
      ∑ d ∈ Icc 1 (Q₀ X), (modelWeight (Q₀ X) d : ℂ) *
        classSum (f X) h (Y X) d h := by
  simp only [subCount, conj_f]
  calc
    _ = ∑ m ∈ Ioc h (Y X), f X m * g X (m - h) := by
      refine sum_bij (fun m _ => m + h) ?_ ?_ ?_ ?_
      · intro m hm
        rw [mem_Icc] at hm
        rw [mem_Ioc]
        omega
      · intro m _ m' _ heq
        exact Nat.add_right_cancel heq
      · intro m hm
        rw [mem_Ioc] at hm
        refine ⟨m - h, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro m _
        rw [Nat.add_sub_cancel, mul_comm]
    _ = _ := by
      rw [sum_model_mul]
      apply sum_congr rfl
      intro d _
      congr 1
      unfold classSum
      apply sum_congr
      · ext m
        simp only [mem_filter]
        exact and_congr_right fun hm => (Nat.modEq_iff_dvd' (mem_Ioc.mp hm).1.le).symm.trans
          Nat.ModEq.comm
      · intros
        rfl

private lemma norm_weighted_classes (X lo hi : ℕ) (res : ℕ → ℕ) (B : ℝ)
    (hB : ∀ d ∈ Icc 1 (Q₀ X), ‖classSum (f X) lo hi d (res d)‖ ≤ B) :
    ‖∑ d ∈ Icc 1 (Q₀ X), (modelWeight (Q₀ X) d : ℂ) *
        classSum (f X) lo hi d (res d)‖ ≤ W₁ X * B := by
  calc
    _ ≤ _ := norm_sum_le _ _
    _ ≤ ∑ d ∈ Icc 1 (Q₀ X), |modelWeight (Q₀ X) d| * B := by
      refine sum_le_sum fun d hd => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hB d hd) (abs_nonneg _)
    _ = _ := by rw [← sum_mul]; rfl

private lemma correlation_split (X h : ℕ) :
    (subCount (f X) (f X) (Y X) h).re - (subCount vM vM (Y X) h).re =
      - (subCount (g X) (g X) (Y X) h).re - (subCount (f X) (g X) (Y X) h).re -
        (subCount (g X) (f X) (Y X) h).re := by
  have hsplit : subCount vM vM (Y X) h =
      subCount (f X) (f X) (Y X) h + subCount (g X) (g X) (Y X) h +
        subCount (f X) (g X) (Y X) h + subCount (g X) (f X) (Y X) h := by
    simp only [subCount, ← sum_add_distrib]
    apply sum_congr rfl
    intro m _
    simp only [f, map_sub]
    ring
  have hre := congrArg Complex.re hsplit
  simp only [Complex.add_re] at hre
  linarith only [hre]

lemma centered_to_model (H : DirichletLZerosOnLine) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ h : ℕ, h ≤ Y X →
      |(subCount (f X) (f X) (Y X) h).re - (subCount vM vM (Y X) h).re +
        ((Y X : ℝ) - h) * ModelCount.sing (Q₀ X) h| ≤ ε * Y X := by
  obtain ⟨C, hC, hprime⟩ := ps_prime_class_of H
  filter_upwards [eventually_ge_atTop (3 : ℕ),
    eventually_power_log_le (6 * C + 27) 4 hε] with X hX hBudget
  intro h hh
  have hR := PowerSavingShell.cutoff_pos (show 1 ≤ X by omega)
  have hx := PowerSavingShell.one_le_x (show 1 ≤ X by omega)
  let T := x X ^ (1 / 3 : ℝ)
  let U := x X ^ (5 / 6 : ℝ)
  let M := (Q₀ X : ℝ) * W X
  obtain ⟨hW, htotal⟩ := ps_model_weights_of _ hR
  have hcutX : Q₀ X ≤ X := Nat.cast_le.mp <| (PowerSavingShell.cutoff_le X).trans <| by
    change x X ^ (1 / 3 : ℝ) ≤ x X
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx
      (show (1 / 3 : ℝ) ≤ 1 by norm_num)
  have hclass (lo hi d res : ℕ) (hlo : lo ≤ hi) (hhi : hi ≤ Y X) (hd : d ∈ Icc 1 (Q₀ X)) :
      ‖classSum (f X) lo hi d res‖ ≤ C * Real.sqrt (x X) * L X ^ 2 + W₁ X := by
    obtain ⟨hd₁, hdQ⟩ := mem_Icc.mp hd
    have hp := hprime X d res lo hi hX hd₁ (hdQ.trans hcutX) hlo hhi
    have hm := ps_model_class_of (Q₀ X) d res lo hi hd₁ hdQ hlo
    have hsplit : classSum (f X) lo hi d res =
        classSum vM lo hi d res - classSum (g X) lo hi d res := by
      simp only [classSum, f, sum_sub_distrib]
    rw [hsplit]
    exact (Exc.norm_sub_le_two _ _ _).trans (add_le_add hp hm)
  have htotal₀ : 0 ≤ W₁ X := by
    unfold W₁ weightTotal
    exact sum_nonneg fun _ _ => abs_nonneg _
  have hW₀ : 0 ≤ W X := by unfold W weightBound; positivity
  have hM : M ≤ 3 * T * L X ^ 2 := by
    calc
      _ ≤ T * (3 * L X ^ 2) := mul_le_mul (PowerSavingShell.cutoff_le X)
        (PowerSavingShell.weight_le (by omega)) hW₀ (Real.rpow_nonneg (by positivity) _)
      _ = _ := by ring
  have hT₂ : T ^ 2 ≤ U := by
    dsimp [T, U]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans hx)]
    apply Real.rpow_le_rpow_of_exponent_le hx
    norm_num
  have hM₂ : M ^ 2 ≤ 9 * U * L X ^ 4 := calc
    _ ≤ (3 * T * L X ^ 2) ^ 2 := pow_le_pow_left₀ (by exact mul_nonneg (by positivity) hW₀) hM 2
    _ = 9 * T ^ 2 * L X ^ 4 := by ring
    _ ≤ _ := by gcongr
  have hTS : T * Real.sqrt (x X) = U := by
    dsimp [T, U]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add (zero_lt_one.trans_le hx)]
    norm_num
  have hmix : W₁ X * (C * Real.sqrt (x X) * L X ^ 2 + W₁ X) ≤
      (3 * C + 9) * U * L X ^ 4 := calc
    _ = (C * Real.sqrt (x X) * L X ^ 2) * W₁ X + W₁ X ^ 2 := by ring
    _ ≤ (C * Real.sqrt (x X) * L X ^ 2) * (3 * T * L X ^ 2) + 9 * U * L X ^ 4 := by
      exact add_le_add (mul_le_mul_of_nonneg_left (htotal.trans hM) (by positivity))
        ((pow_le_pow_left₀ htotal₀ htotal 2).trans hM₂)
    _ = _ := by rw [← hTS]; ring
  have hm₁ : |(subCount (f X) (g X) (Y X) h).re| ≤ (3 * C + 9) * U * L X ^ 4 := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [subCount_model_right]
    exact (norm_weighted_classes _ _ _ _ _ fun d hd =>
      hclass 0 (Y X - h) d _ (Nat.zero_le _) (Nat.sub_le _ _) hd).trans hmix
  have hm₂ : |(subCount (g X) (f X) (Y X) h).re| ≤ (3 * C + 9) * U * L X ^ 4 := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [subCount_model_left]
    exact (norm_weighted_classes _ _ _ _ _ fun d hd => hclass h (Y X) d h hh le_rfl hd).trans hmix
  have hgg := ModelCount.subCount_model_approx (Q₀ X) (Y X) h (W X) hW hh
  rw [one_mul] at hgg
  rw [correlation_split]
  have htriangle (a b c s : ℝ) : |-a - b - c + s| ≤ |a - s| + |b| + |c| := by
    rw [show -a - b - c + s = -((a - s + b) + c) by ring, abs_neg]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  exact (htriangle _ _ _ _).trans <| (add_le_add (add_le_add (hgg.trans hM₂) hm₁) hm₂).trans <|
    (by rw [show 9 * U * L X ^ 4 + (3 * C + 9) * U * L X ^ 4 +
      (3 * C + 9) * U * L X ^ 4 = (6 * C + 27) * U * L X ^ 4 by ring]; exact hBudget)

end LinnikPairs

open LinnikPairs

theorem lk_centering_of (hcut : lk_cutoff) (harith : lk_arithmetic) : lk_centering := by
  intro H ε hε
  filter_upwards [centered_to_model H (show 0 < ε / 2 by positivity),
    harith.2.2 (ε / 2) (by positivity), eventually_small_shifts hcut zero_lt_one]
    with X hModel hSeries hShift
  intro h hh hcutoff he
  have hhR : (h : ℝ) ≤ Y X := by simpa only [one_mul] using hShift h hcutoff
  have hhN : h ≤ Y X := Nat.cast_le.mp hhR
  have htrunc := hSeries h hh hhN he
  rw [← GeneralTargets.sing_eq_singularTrunc] at htrunc
  have hc := hModel h hhN
  have hprod : |((Y X : ℝ) - h) * (series h - ModelCount.sing (Q₀ X) h)| ≤ (ε / 2) * Y X := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hhR), abs_sub_comm, mul_comm]
    exact mul_le_mul htrunc (sub_le_self _ (Nat.cast_nonneg _)) (by positivity) (by positivity)
  calc
    _ ≤ _ := (abs_add_le
      ((subCount (f X) (f X) (Y X) h).re - (subCount vM vM (Y X) h).re +
        ((Y X : ℝ) - h) * ModelCount.sing (Q₀ X) h)
      (((Y X : ℝ) - h) * (series h - ModelCount.sing (Q₀ X) h))).trans_eq' (by ring_nf)
    _ ≤ _ := add_le_add hc hprod
    _ = _ := by ring

end
end Goldbach
