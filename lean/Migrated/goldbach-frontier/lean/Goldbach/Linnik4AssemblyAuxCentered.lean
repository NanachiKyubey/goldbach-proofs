import Goldbach.Linnik4AssemblyAuxCircle
import Goldbach.LinnikAssemblyAuxCentered

/-!
# Module 4H, part 3: the margin and the centred cost

* `lk4_margin_of`: the arithmetic of the frozen constants (the `example` of the Defs file).
* `lk4_centered_cost_of`: on the pricing polytope `|ψ| ≤ (1 - 10⁻⁵) P ≤ P` (for `N ≡ 1` the mirror
  symbol is `ψ ∘ swap` and the facet list is closed under the exchange `u ↔ v`); everywhere
  `P ≥ (A - B)(|u|² + |v|²) ≥ 0` and `|ψ| ≤ Σ|c_m| < 14` on `|u|, |v| ≤ 1`; so
  `|Re ∫ F_W² ψ e(-Nα)| ≤ A E_same + B E_mix + 14 ∫_bad |F_W|²`, and the last term is `o(N)` by
  `lk4_outside_mass`.
-/

namespace Goldbach

open Finset Filter MeasureTheory Linnik Linnik5 Linnik4
open scoped Classical

noncomputable section

namespace Linnik4Assembly

/-! ## The margin -/

lemma margin_arith (c s o lg : ℝ) (hc : 6601/10000 < c) (hs : s < 1952/1000) (ho : 27/50 ≤ o)
    (hl : lg < 694/1000) (t : ℕ) :
    1/100 < 2 * c * (certMain t - tailCoef t * (s - retained4)) -
      (majA * ((1 + kap^2) * ((1 - beta4) * lg + (4 - 1) * 2 * c * (s - o))) +
        majB * ((1 - kap^2) * ((4 - 1) * 2 * c * o))) := by
  have key : ∀ (cm tc : ℝ), 241300793487/250000000000 ≤ cm → 0 ≤ tc → tc ≤ 693987/3125000 →
      1/100 < 2 * c * (cm - tc * (s - 964728963181/500000000000)) -
        (389/2500 * ((1 + (1/5 : ℝ)^2) * ((1 - 4999/10000) * lg + (4 - 1) * 2 * c * (s - o))) +
          5703/40000 * ((1 - (1/5 : ℝ)^2) * ((4 - 1) * 2 * c * o))) := by
    intro cm tc hcm htc0 htc
    set B : ℝ := cm - tc * (s - 964728963181/500000000000) -
      3 * (389/2500) * (1 + (1/5 : ℝ)^2) * s +
      3 * (389/2500 * (1 + (1/5 : ℝ)^2) - 5703/40000 * (1 - (1/5 : ℝ)^2)) * o with hB
    have hB₁ : (241300793487/250000000000 : ℝ) -
        693987/3125000 * (1952/1000 - 964728963181/500000000000) -
        3 * (389/2500) * (1 + (1/5 : ℝ)^2) * (1952/1000) +
        3 * (389/2500 * (1 + (1/5 : ℝ)^2) - 5703/40000 * (1 - (1/5 : ℝ)^2)) * (27/50) < B := by
      rw [hB]
      nlinarith only [hs, ho, hcm, htc0, htc, mul_nonneg htc0 (sub_nonneg.mpr hs.le),
        mul_nonneg (sub_nonneg.mpr htc)
          (show (0 : ℝ) ≤ 1952/1000 - 964728963181/500000000000 by norm_num)]
    have hB₀ : (5/100 : ℝ) < (241300793487/250000000000 : ℝ) -
        693987/3125000 * (1952/1000 - 964728963181/500000000000) -
        3 * (389/2500) * (1 + (1/5 : ℝ)^2) * (1952/1000) +
        3 * (389/2500 * (1 + (1/5 : ℝ)^2) - 5703/40000 * (1 - (1/5 : ℝ)^2)) * (27/50) := by
      norm_num
    have hBpos : (5/100 : ℝ) < B := hB₀.trans hB₁
    have hprod : (6601/10000 : ℝ) * B < c * B :=
      mul_lt_mul_of_pos_right hc (by linarith)
    have hexp : 2 * c * (cm - tc * (s - 964728963181/500000000000)) -
        (389/2500 * ((1 + (1/5 : ℝ)^2) * ((1 - 4999/10000) * lg + (4 - 1) * 2 * c * (s - o))) +
          5703/40000 * ((1 - (1/5 : ℝ)^2) * ((4 - 1) * 2 * c * o))) =
        2 * (c * B) - 389/2500 * (1 + (1/5 : ℝ)^2) * (1 - 4999/10000) * lg := by
      rw [hB]; ring
    rw [hexp]
    nlinarith only [hprod, hB₁, hl]
  unfold certMain tailCoef retained4 majA majB kap beta4
  split_ifs with h0
  · exact key _ _ le_rfl (by norm_num) (by norm_num)
  · exact key _ _ (by norm_num) (by norm_num) le_rfl

lemma selbergCs_eq : selbergCs = 4 := by
  unfold selbergCs selbergC₁
  norm_num

lemma margin4_gt (htwin : lk_twin) (hsum : lk_order_sum) (hodd : lk4_sigma_odd) (t : ℕ) :
    1/100 < margin4 t := by
  have h := margin_arith C₂ sigma sigmaOdd (Real.log 2) htwin.2.1 hsum.2 hodd htwin.2.2.2 t
  unfold margin4 mainFloor4 pairCost4 sameConstant mixConstant
  rw [selbergCs_eq]
  exact h

/-! ## Norm bounds for the symbol and the majorant -/

lemma norm_Ge_le (l : ℕ) (α : ℝ) : ‖Ge l α‖ ≤ l := by
  unfold Ge
  calc ‖∑ ν ∈ evens l, e ((2 : ℝ) ^ ν * α)‖ ≤ ∑ ν ∈ evens l, ‖e ((2 : ℝ) ^ ν * α)‖ :=
        norm_sum_le _ _
    _ = ((evens l).card : ℝ) := by simp [Exc.norm_e]
    _ ≤ l := by
        have : (evens l).card ≤ (Icc 1 l).card := card_filter_le _ _
        simp only [Nat.card_Icc, Nat.add_sub_cancel] at this
        exact_mod_cast this

lemma norm_Go_le (l : ℕ) (α : ℝ) : ‖Go l α‖ ≤ l := by
  unfold Go
  calc ‖∑ ν ∈ odds l, e ((2 : ℝ) ^ ν * α)‖ ≤ ∑ ν ∈ odds l, ‖e ((2 : ℝ) ^ ν * α)‖ :=
        norm_sum_le _ _
    _ = ((odds l).card : ℝ) := by simp [Exc.norm_e]
    _ ≤ l := by
        have : (odds l).card ≤ (Icc 1 l).card := card_filter_le _ _
        simp only [Nat.card_Icc, Nat.add_sub_cancel] at this
        exact_mod_cast this

lemma norm_div_le_one {z : ℂ} {l : ℕ} (h : ‖z‖ ≤ l) : ‖z / (l : ℂ)‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp
  · rw [norm_div, Complex.norm_natCast]
    exact (div_le_one (by exact_mod_cast hl)).mpr h

lemma norm_uv_le (l : ℕ) (α : ℝ) : ‖(uv l α).1‖ ≤ 1 ∧ ‖(uv l α).2‖ ≤ 1 :=
  ⟨norm_div_le_one (norm_Ge_le l α), norm_div_le_one (norm_Go_le l α)⟩

lemma norm_eval_le {m : Mono} {p : ℂ × ℂ} (h1 : ‖p.1‖ ≤ 1) (h2 : ‖p.2‖ ≤ 1) :
    ‖m.eval p‖ ≤ 1 := by
  unfold Mono.eval
  rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, norm_pow,
    Complex.norm_conj, Complex.norm_conj]
  have a := pow_le_one₀ (norm_nonneg _) h1 (n := m.a)
  have b := pow_le_one₀ (norm_nonneg _) h2 (n := m.b)
  have c := pow_le_one₀ (norm_nonneg _) h1 (n := m.c)
  have d := pow_le_one₀ (norm_nonneg _) h2 (n := m.d)
  have a0 := pow_nonneg (norm_nonneg p.1) m.a
  have b0 := pow_nonneg (norm_nonneg p.2) m.b
  have c0 := pow_nonneg (norm_nonneg p.1) m.c
  have d0 := pow_nonneg (norm_nonneg p.2) m.d
  have h := mul_le_mul (mul_le_mul (mul_le_mul a b b0 zero_le_one) c c0 (by norm_num)) d d0
    (by norm_num)
  simpa using h

lemma norm_symbol_le (D : Design) {p : ℂ × ℂ} (h1 : ‖p.1‖ ≤ 1) (h2 : ‖p.2‖ ≤ 1) :
    ‖symbol D p‖ ≤ (D.map fun mc => |mc.2|).sum := by
  induction D with
  | nil => simp [symbol]
  | cons mc D ih =>
    have hs : symbol (mc :: D) p = (mc.2 : ℂ) * mc.1.eval p + symbol D p := by simp [symbol]
    rw [hs, List.map_cons, List.sum_cons]
    refine (norm_add_le _ _).trans (add_le_add ?_ ih)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |mc.2| * ‖mc.1.eval p‖ ≤ |mc.2| * 1 :=
          mul_le_mul_of_nonneg_left (norm_eval_le h1 h2) (abs_nonneg _)
      _ = |mc.2| := mul_one _

lemma abs_sum_designK4 : (designK4.map fun mc => |mc.2|).sum ≤ 14 := by
  simp only [designK4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num [abs_of_pos, abs_of_neg]

lemma abs_sum_designOf (N : ℕ) : ((designOf N).map fun mc => |mc.2|).sum ≤ 14 := by
  unfold designOf
  split_ifs
  · unfold mirror
    rw [List.map_map]
    exact abs_sum_designK4
  · exact abs_sum_designK4

lemma majorant_nonneg (p : ℂ × ℂ) : 0 ≤ majorant p := by
  unfold majorant majA majB
  have h : 2 * |(p.1 * starRingEnd ℂ p.2).re| ≤ ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
    have h1 : |(p.1 * starRingEnd ℂ p.2).re| ≤ ‖p.1‖ * ‖p.2‖ := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, Complex.norm_conj]
    nlinarith [sq_nonneg (‖p.1‖ - ‖p.2‖)]
  have h2 := neg_abs_le (p.1 * starRingEnd ℂ p.2).re
  nlinarith [sq_nonneg ‖p.1‖, sq_nonneg ‖p.2‖]

lemma majorant_swap (p : ℂ × ℂ) : majorant (p.2, p.1) = majorant p := by
  unfold majorant
  simp only
  have : (p.2 * starRingEnd ℂ p.1).re = (p.1 * starRingEnd ℂ p.2).re := by
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rw [this]
  ring

lemma eval_swap (m : Mono) (p : ℂ × ℂ) : m.swap.eval p = m.eval (p.2, p.1) := by
  unfold Mono.swap Mono.eval
  simp only
  ring

lemma symbol_mirror (D : Design) (p : ℂ × ℂ) : symbol (mirror D) p = symbol D (p.2, p.1) := by
  unfold symbol mirror
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun mc _ => ?_
  simp only [Function.comp, eval_swap]

lemma swap_mem_region {F : List HalfSpace} (hswap : ∀ h ∈ F, h.swap ∈ F) {c : ℝ}
    {p : ℂ × ℂ} (hp : p ∈ region2 F c) : (p.2, p.1) ∈ region2 F c := by
  intro h hh
  have := hp h.swap (hswap h hh)
  unfold HalfSpace.swap HalfSpace.eval at this
  unfold HalfSpace.eval
  simp only at this ⊢
  linarith

/-- The pointwise comparison on the circle. -/
lemma symbol_le_pointwise {F : List HalfSpace} (hmaj : lk4_majorant F)
    (hswap : ∀ h ∈ F, h.swap ∈ F) (N l : ℕ) (α : ℝ) :
    ‖symbol (designOf N) (uv l α)‖ ≤ majorant (uv l α) +
      14 * (if uv l α ∈ region2 F (1 + dil) then 0 else 1) := by
  have hb := norm_uv_le l α
  have hP := majorant_nonneg (uv l α)
  split_ifs with hreg
  · have hgood : ‖symbol (designOf N) (uv l α)‖ ≤ (1 - slack4) * majorant (uv l α) := by
      unfold designOf
      split_ifs
      · rw [symbol_mirror]
        have := hmaj _ (swap_mem_region hswap hreg)
        rwa [majorant_swap] at this
      · exact hmaj _ hreg
    have hs : (0 : ℝ) ≤ slack4 := by norm_num [slack4]
    nlinarith
  · have := norm_symbol_le (designOf N) hb.1 hb.2
    have := abs_sum_designOf N
    linarith

lemma isClosed_region2 (F : List HalfSpace) (c : ℝ) : IsClosed (region2 F c) := by
  have h : region2 F c = ⋂ h ∈ F, {p : ℂ × ℂ | h.eval p ≤ c * h.b} := by
    ext p
    simp [region2]
  rw [h]
  refine isClosed_biInter fun h _ => isClosed_le ?_ continuous_const
  unfold HalfSpace.eval
  fun_prop

lemma measurableSet_bad2 (F : List HalfSpace) (c : ℝ) (N : ℕ) :
    MeasurableSet (bad2 F c N 0) := by
  have h : bad2 F c N 0 = circle ∩ (fun α => uv (ell N) (α + 0)) ⁻¹' (region2 F c)ᶜ :=
    Set.ext fun _ => Iff.rfl
  rw [h]
  refine measurableSet_Ico.inter ?_
  exact ((isClosed_region2 F c).preimage
    ((continuous_uv _).comp (continuous_id.add continuous_const))).measurableSet.compl

/-- The unconditional comparison of the centred term with the energies and the outside mass. -/
lemma centered_le_mass {F : List HalfSpace} (hmaj : lk4_majorant F)
    (hswap : ∀ h ∈ F, h.swap ∈ F) (X : ℕ) :
    |(centeredIntegral4 (kapOf (Y X)) (designOf (Y X)) X).re| ≤
      majA * sameEnergy (kapOf (Y X)) X + majB * mixEnergy (kapOf (Y X)) X +
        14 * mass (bad2 F (1 + dil) (Y X) 0) (FW (kapOf (Y X)) X) := by
  set κ := kapOf (Y X)
  set l := ell (Y X)
  set B := bad2 F (1 + dil) (Y X) 0
  have hmeas : MeasurableSet B := measurableSet_bad2 F (1 + dil) (Y X)
  have hcF : Continuous (FW κ X) := LinnikAssembly.continuous_expSum _ _
  have hcu := continuous_uv l
  have hcs : Continuous fun α => symbol (designOf (Y X)) (uv l α) :=
    (continuous_symbol _).comp hcu
  have hc1 : Continuous fun α => (uv l α).1 := continuous_fst.comp hcu
  have hc2 : Continuous fun α => (uv l α).2 := continuous_snd.comp hcu
  have hint1 : Integrable (fun α => ‖FW κ X α‖ ^ 2 * ‖symbol (designOf (Y X)) (uv l α)‖) haar :=
    LinnikAssembly.integrable_haar_real ((hcF.norm.pow 2).mul hcs.norm)
  have hintS : Integrable (fun α => ‖FW κ X α‖ ^ 2 * (‖(uv l α).1‖ ^ 2 + ‖(uv l α).2‖ ^ 2))
      haar := LinnikAssembly.integrable_haar_real
        ((hcF.norm.pow 2).mul ((hc1.norm.pow 2).add (hc2.norm.pow 2)))
  have hintM : Integrable (fun α => ‖FW κ X α‖ ^ 2 *
      (2 * ((uv l α).1 * starRingEnd ℂ (uv l α).2).re)) haar :=
    LinnikAssembly.integrable_haar_real ((hcF.norm.pow 2).mul (continuous_const.mul
      (Complex.continuous_re.comp (hc1.mul (Complex.continuous_conj.comp hc2)))))
  have hintF : Integrable (fun α => ‖FW κ X α‖ ^ 2) haar :=
    LinnikAssembly.integrable_haar_real (hcF.norm.pow 2)
  have hint2 : Integrable (fun α =>
      majA * (‖FW κ X α‖ ^ 2 * (‖(uv l α).1‖ ^ 2 + ‖(uv l α).2‖ ^ 2)) +
      majB * (‖FW κ X α‖ ^ 2 * (2 * ((uv l α).1 * starRingEnd ℂ (uv l α).2).re)) +
      14 * B.indicator (fun α => ‖FW κ X α‖ ^ 2) α) haar :=
    ((hintS.const_mul majA).add (hintM.const_mul majB)).add
      ((hintF.indicator hmeas).const_mul 14)
  have step1 : |(centeredIntegral4 κ (designOf (Y X)) X).re| ≤
      ∫ α, ‖FW κ X α‖ ^ 2 * ‖symbol (designOf (Y X)) (uv l α)‖ ∂haar := by
    refine (Complex.abs_re_le_norm _).trans ?_
    unfold centeredIntegral4
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    refine integral_congr_ae (Filter.Eventually.of_forall fun α => ?_)
    simp only [norm_mul, norm_pow, Exc.norm_e, mul_one]
    rfl
  have step2 : ∫ α, ‖FW κ X α‖ ^ 2 * ‖symbol (designOf (Y X)) (uv l α)‖ ∂haar ≤
      ∫ α, (majA * (‖FW κ X α‖ ^ 2 * (‖(uv l α).1‖ ^ 2 + ‖(uv l α).2‖ ^ 2)) +
        majB * (‖FW κ X α‖ ^ 2 * (2 * ((uv l α).1 * starRingEnd ℂ (uv l α).2).re)) +
        14 * B.indicator (fun α => ‖FW κ X α‖ ^ 2) α) ∂haar := by
    refine integral_mono_ae hint1 hint2 ?_
    have hae : ∀ᵐ α ∂haar, α ∈ circle := by
      unfold haar
      exact ae_restrict_mem measurableSet_Ico
    filter_upwards [hae] with α hα
    have hF0 : 0 ≤ ‖FW κ X α‖ ^ 2 := sq_nonneg _
    have hpt := symbol_le_pointwise hmaj hswap (Y X) l α
    have hmajeq : majorant (uv l α) = majA * (‖(uv l α).1‖ ^ 2 + ‖(uv l α).2‖ ^ 2) +
        majB * (2 * ((uv l α).1 * starRingEnd ℂ (uv l α).2).re) := by
      unfold majorant; ring
    have hind : (if uv l α ∈ region2 F (1 + dil) then (0 : ℝ) else 1) * ‖FW κ X α‖ ^ 2 =
        B.indicator (fun α => ‖FW κ X α‖ ^ 2) α := by
      split_ifs with hreg
      · rw [zero_mul, Set.indicator_of_notMem]
        intro hB
        exact hB.2 (by simpa using hreg)
      · rw [one_mul, Set.indicator_of_mem]
        exact ⟨hα, by simpa using hreg⟩
    show ‖FW κ X α‖ ^ 2 * ‖symbol (designOf (Y X)) (uv l α)‖ ≤ _
    rw [← hind]
    have := mul_le_mul_of_nonneg_left hpt hF0
    rw [hmajeq] at this
    nlinarith
  have step3 : ∫ α, (majA * (‖FW κ X α‖ ^ 2 * (‖(uv l α).1‖ ^ 2 + ‖(uv l α).2‖ ^ 2)) +
        majB * (‖FW κ X α‖ ^ 2 * (2 * ((uv l α).1 * starRingEnd ℂ (uv l α).2).re)) +
        14 * B.indicator (fun α => ‖FW κ X α‖ ^ 2) α) ∂haar =
      majA * sameEnergy κ X + majB * mixEnergy κ X + 14 * mass B (FW κ X) := by
    have hAB : Integrable (fun α =>
        majA * (‖FW κ X α‖ ^ 2 * (‖(uv l α).1‖ ^ 2 + ‖(uv l α).2‖ ^ 2)) +
        majB * (‖FW κ X α‖ ^ 2 * (2 * ((uv l α).1 * starRingEnd ℂ (uv l α).2).re))) haar :=
      (hintS.const_mul majA).add (hintM.const_mul majB)
    have hI : Integrable (fun α => 14 * B.indicator (fun α => ‖FW κ X α‖ ^ 2) α) haar :=
      (hintF.indicator hmeas).const_mul 14
    rw [integral_add hAB hI, integral_add (hintS.const_mul majA)
      (hintM.const_mul majB), integral_const_mul, integral_const_mul, integral_const_mul,
      integral_indicator hmeas]
    rfl
  linarith

end Linnik4Assembly

open Linnik4Assembly

/-- The frozen margins exceed `1/100`. -/
theorem lk4_margin_of (htwin : lk_twin) (hsum : lk_order_sum) (hodd : lk4_sigma_odd) :
    lk4_margin :=
  ⟨margin4_gt htwin hsum hodd 0, margin4_gt htwin hsum hodd 2⟩

/-- The centred cost: the majorant on the pricing polytope and the outside mass. -/
theorem lk4_centered_cost_of {F : List HalfSpace} (hmaj : lk4_majorant F)
    (hswap : ∀ h ∈ F, h.swap ∈ F) (hout : lk4_outside_mass F) : lk4_centered_cost := by
  intro H ε hε
  have hη : 0 < ε / 14 := by positivity
  filter_upwards [hout H kap (ε / 14) hη, hout H (-kap) (ε / 14) hη] with X h1 h2
  show |(centeredIntegral4 (kapOf (Y X)) (designOf (Y X)) X).re| ≤
    majA * sameEnergy (kapOf (Y X)) X + majB * mixEnergy (kapOf (Y X)) X + ε * ((Y X : ℕ) : ℝ)
  have hbase := centered_le_mass hmaj hswap X
  have hm : mass (bad2 F (1 + dil) (Y X) 0) (FW (kapOf (Y X)) X) ≤ ε / 14 * x X := by
    unfold kapOf
    split_ifs
    · exact h1
    · exact h2
  have hx : x X ≤ ((Y X : ℕ) : ℝ) := by
    rw [PowerSavingGap.cast_Y X]
    have : 0 ≤ x X := by unfold x; positivity
    linarith
  have : 14 * (ε / 14 * x X) ≤ ε * ((Y X : ℕ) : ℝ) := by nlinarith
  linarith

end
end Goldbach
