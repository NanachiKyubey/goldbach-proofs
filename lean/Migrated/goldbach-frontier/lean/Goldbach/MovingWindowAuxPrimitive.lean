import Goldbach.MovingWindowAuxIntervals
import Goldbach.MovingWindowAuxPowers
import Goldbach.MovingWindowAuxZeros

/-! Moving-window variance for primitive Dirichlet characters. -/

namespace Goldbach.MovingWindow

open Finset MeasureTheory GlobalTheory.Mem.An GlobalTheory.ExplicitFormulaRight
open scoped Classical Interval

noncomputable section

def centeredWindow {q : ℕ} (χ : DirichletCharacter ℂ q) (s h : ℕ) : ℂ :=
  ∑ n ∈ Ioc s (s + h), majorArcCentered χ n

theorem centeredWindow_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (s h : ℕ) :
    centeredWindow χ s h = (∑ n ∈ Ioc s (s + h), vM n * χ (n : ZMod q)) -
      (if χ = 1 then (h : ℂ) else 0) := by
  simp only [centeredWindow, majorArcCentered, sum_sub_distrib, sum_const,
    Nat.card_Ioc, Nat.add_sub_cancel_left, nsmul_eq_mul]
  by_cases hχ : χ = 1 <;> simp [majorArcPrincipal, hχ]

theorem starts_card_le {X : ℕ} (hX : 1 ≤ X) :
    ((Icc (X / 8) (3 * X)).card : ℝ) ≤ 4 * (X : ℝ) := by
  exact_mod_cast (show (Icc (X / 8) (3 * X)).card ≤ 4 * X by rw [Nat.card_Icc]; omega)

private theorem prefix_sub (f : ℕ → ℂ) {s t : ℕ} (hst : s ≤ t) :
    (∑ n ∈ Icc 0 t, f n) - (∑ n ∈ Icc 0 s, f n) = ∑ n ∈ Ioc s t, f n := by
  have hd : Disjoint (Icc 0 s) (Ioc s t) := disjoint_left.mpr fun n hn ht => by
    exact (not_lt_of_ge (mem_Icc.mp hn).2) (mem_Ioc.mp ht).1
  have hu : Icc 0 s ∪ Ioc s t = Icc 0 t := by
    ext n
    simp only [mem_union, mem_Icc, mem_Ioc]
    omega
  rw [← hu, sum_union hd, add_sub_cancel_left]

/-- Primitive-character variance, with its conductor retained inside the logarithm. -/
theorem primitive_window (H : DirichletLZerosOnLine) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X q h : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → 32 ≤ X → 1 ≤ h → h ≤ X →
      (∑ s ∈ Icc (X / 8) (3 * X), ‖centeredWindow χ s h‖ ^ 2) ≤
        C * (X : ℝ) * h * Real.log (2 * q * X) ^ 4 := by
  obtain ⟨A, hA, hrow⟩ := zero_row_bound
  obtain ⟨B, hB, hrecip⟩ := majorArc_zero_reciprocal_bound H
  obtain ⟨C, hC, hformula⟩ := fixed_height_explicit H
  refine ⟨16 * (2 * C) ^ 2 + 5920 * A * B, by positivity, ?_⟩
  intro X q h _ χ hχ hX hh hhX
  let a := X / 8
  let b := 3 * X + 1
  let T := (X : ℝ) / 16
  let Y := (X : ℝ) / h
  let L := Real.log (2 * (q : ℝ) * X)
  have hXr : (32 : ℝ) ≤ X := by exact_mod_cast hX
  have hXp : 0 < (X : ℝ) := by linarith
  have hhr : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hhp : 0 < (h : ℝ) := by linarith
  have hhXr : (h : ℝ) ≤ X := by exact_mod_cast hhX
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hT : 2 ≤ T := by dsimp only [T]; linarith
  have hTp : 0 < T := by linarith
  have hTX : T ≤ X := by dsimp only [T]; linarith
  have hY : 1 ≤ Y := (le_div_iff₀ hhp).2 (by simpa only [one_mul] using hhXr)
  have hYp : 0 < Y := by linarith
  have hab : a ≤ b := by dsimp only [a, b]; omega
  have habr : (a : ℝ) ≤ (b : ℝ) + h :=
    (Nat.cast_le.mpr hab).trans (le_add_of_nonneg_right hhp.le)
  have hTa : T ≤ (a : ℝ) := by
    have ha' : (X : ℝ) ≤ 16 * (a : ℝ) := by
      exact_mod_cast (show X ≤ 16 * a by dsimp only [a]; omega)
    dsimp only [T]; linarith
  have ha := hTp.trans_le hTa
  have hb : (b : ℝ) + h ≤ 5 * (X : ℝ) := by dsimp only [b]; push_cast; linarith
  have hbT : (b : ℝ) + h ≤ 128 * T := hb.trans (by dsimp only [T]; linarith)
  have hstarts : Ico a b = Icc (X / 8) (3 * X) := Ico_add_one_right_eq_Icc _ _
  have hslots : ((Ico a b).card : ℝ) ≤ 4 * (X : ℝ) := by
    rw [hstarts]
    exact starts_card_le (by omega)
  have hlog : Real.log (2 * (q : ℝ) * T) ^ 2 ≤ L ^ 2 :=
    pow_le_pow_left₀ ((by norm_num : (0 : ℝ) ≤ 1).trans (majorArc_log_one_le hq hT))
      (majorArc_log_mono hq le_rfl hT hTX) 2
  let Z := zeros χ T
  let w (ρ : ℂ) := (zmult χ ρ : ℝ)
  let low := Z.filter (fun ρ => |ρ.im| ≤ Y)
  let high := Z.filter (fun ρ => ¬ |ρ.im| ≤ Y)
  have hlow : low ⊆ Z := filter_subset _ _
  have hhigh : high ⊆ Z := filter_subset _ _
  have hw (ρ : ℂ) : 0 ≤ w ρ := Nat.cast_nonneg _
  have hcrit (ρ : ℂ) (hρ : ρ ∈ Z) : ρ.re = 1 / 2 := by
    obtain ⟨h₀, h₁, _, hz⟩ := mem_zeros.mp hρ
    exact H q χ ρ h₀ h₁ hz
  have hRow (S : Finset ℂ) (hS : S ⊆ Z) (ρ : ℂ) (hρ : ρ ∈ S) :
      (∑ ρ' ∈ S, w ρ' / (1 + |ρ.im - ρ'.im|)) ≤ A * L ^ 2 := by
    have hheight := (mem_zeros.mp (hS hρ)).2.2.1
    rw [sub_zero] at hheight
    exact (hrow q χ hχ hT hheight S hS).trans (mul_le_mul_of_nonneg_left hlog hA.le)
  have hRec (S : Finset ℂ) (hS : S ⊆ Z) : (∑ ρ ∈ S, w ρ / ‖ρ‖) ≤ B * L ^ 2 := by
    calc
      _ ≤ ∑ ρ ∈ Z, w ρ / ‖ρ‖ :=
        sum_le_sum_of_subset_of_nonneg hS (fun ρ _ _ => div_nonneg (hw ρ) (norm_nonneg _))
      _ = zsumR χ 0 T (fun ρ => 1 / ‖ρ‖) := by
        rw [zsumR_eq]
        simp only [Z, zeros, w, div_eq_mul_inv, one_mul]
      _ ≤ _ := (hrecip q χ hχ T hT).2.trans (mul_le_mul_of_nonneg_left hlog hB.le)
  have hLowMass : (∑ ρ ∈ low, w ρ) ≤ 2 * Y * (B * L ^ 2) := by
    calc
      _ ≤ ∑ ρ ∈ low, (2 * Y) * (w ρ / ‖ρ‖) := by
        apply sum_le_sum
        intro ρ hρ
        have hRe := hcrit ρ (hlow hρ)
        have hn : 0 < ‖ρ‖ := by linarith only [Complex.re_le_norm ρ, hRe]
        have hsize := Complex.norm_le_abs_re_add_abs_im ρ
        rw [hRe, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hsize
        have hsmall := (mem_filter.mp hρ).2
        calc
          w ρ = ‖ρ‖ * (w ρ / ‖ρ‖) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (div_nonneg (hw ρ) hn.le)
      _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (hRec low hlow) (by positivity)
  have hHighMass : (∑ ρ ∈ high, w ρ / ‖ρ‖ ^ 2) ≤ (1 / Y) * (B * L ^ 2) := by
    calc
      _ ≤ ∑ ρ ∈ high, (1 / Y) * (w ρ / ‖ρ‖) := by
        apply sum_le_sum
        intro ρ hρ
        have hsize : Y ≤ ‖ρ‖ := (le_of_lt (not_le.mp (mem_filter.mp hρ).2)).trans (Complex.abs_im_le_norm ρ)
        calc
          _ = (1 / ‖ρ‖) * (w ρ / ‖ρ‖) := by simp only [div_eq_mul_inv, ← inv_pow]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hYp hsize) (by positivity [hw ρ])
      _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (hRec high hhigh) (by positivity)
  let P := zeroPrefix low w
  let Q := zeroPrefix high w
  let G := zeroDensity low w
  have hdom : Set.Icc (a : ℝ) ((b : ℝ) + h) ⊆ Set.Ioi 0 := fun _ hx => ha.trans_le hx.1
  have hQ := (continuousOn_zeroPrefix high w).mono hdom
  have hG := (continuousOn_zeroDensity low w).mono hdom
  have hsplit (x : ℝ) : P x + Q x = zsum χ 0 T (fun ρ => (x : ℂ) ^ ρ / ρ) := by
    rw [zsum_eq_sum]
    simp only [P, Q, zeroPrefix, w, Complex.ofReal_natCast]
    exact sum_filter_add_sum_filter_not Z (fun ρ => |ρ.im| ≤ Y) _
  let F (x : ℝ) := ∑ n ∈ Icc 0 ⌊x⌋₊, majorArcCentered χ n
  have hpoint (x : ℝ) (hx : (a : ℝ) ≤ x) (hx' : x ≤ (b : ℝ) + h) :
      ‖F x + (P x + Q x)‖ ≤ C * L ^ 2 := by
    rw [hsplit]
    exact (hformula q χ hχ hT (hTa.trans hx) (hx'.trans hbT)).trans (mul_le_mul_of_nonneg_left hlog hC.le)
  have hcell (s : ℕ) (hs : s ∈ Ico a b) {x : ℝ} (hx : x ∈ Set.Ioo (s : ℝ) ((s : ℝ) + 1)) :
      (a : ℝ) ≤ x ∧ x + h ≤ (b : ℝ) + h := by
    have hs₀ : (a : ℝ) ≤ s := by exact_mod_cast (mem_Ico.mp hs).1
    have hs₁ : (s : ℝ) + 1 ≤ b := by exact_mod_cast (Nat.succ_le_of_lt (mem_Ico.mp hs).2)
    exact ⟨hs₀.trans hx.1.le, by linarith only [hx.2, hs₁]⟩
  have hPdiff (s : ℕ) (hs : s ∈ Ico a b) (x : ℝ) (hx : x ∈ Set.Ioo (s : ℝ) ((s : ℝ) + 1)) :
      P (x + h) - P x = ∫ u in x..x + h, G u :=
    zeroPrefix_sub_eq_integral low w (fun ρ hρ => hcrit ρ (hlow hρ))
      (ha.trans_le (hcell s hs hx).1) (le_add_of_nonneg_right hhp.le)
  have happrox (s : ℕ) (hs : s ∈ Ico a b) (x : ℝ) (hx : x ∈ Set.Ioo (s : ℝ) ((s : ℝ) + 1)) :
      ‖centeredWindow χ s h + (P (x + h) - P x) + (Q (x + h) - Q x)‖ ≤ 2 * C * L ^ 2 := by
    obtain ⟨hx₀, hx₁⟩ := hcell s hs hx
    have hxpos := ha.trans_le hx₀
    have hfloor := Nat.floor_eq_on_Ico s x ⟨hx.1.le, hx.2⟩
    have hD : centeredWindow χ s h = F (x + h) - F x := by
      dsimp only [F]
      rw [Nat.floor_add_natCast hxpos.le h, hfloor, prefix_sub _ (Nat.le_add_right s h)]
      rfl
    calc
      _ = ‖(F (x + h) + (P (x + h) + Q (x + h))) - (F x + (P x + Q x))‖ := by
        rw [hD]; congr 1; abel
      _ ≤ ‖F (x + h) + (P (x + h) + Q (x + h))‖ + ‖F x + (P x + Q x)‖ := norm_sub_le _ _
      _ ≤ _ := by
        have h₀ := hpoint x hx₀ ((le_add_of_nonneg_right hhp.le).trans hx₁)
        have h₁ := hpoint (x + h) (hx₀.trans (le_add_of_nonneg_right hhp.le)) hx₁
        linarith only [h₀, h₁]
  have hGR := window_sum_sq_le hab (by omega : 0 < h) (centeredWindow χ · h) P Q G hQ hG hPdiff happrox
  have hRatio : 4 * ((b : ℝ) + h) / a ≤ 320 := by
    apply (div_le_iff₀ ha).2
    dsimp only [T] at hTa
    linarith only [hb, hTa]
  have hGE : (∫ x in (a : ℝ)..(b : ℝ) + h, ‖G x‖ ^ 2) ≤ 640 * A * B * Y * L ^ 4 := by
    calc
      _ ≤ (4 * ((b : ℝ) + h) / a) * (A * L ^ 2) * ∑ ρ ∈ low, w ρ :=
        zeroDensity_energy low w (fun ρ _ => hw ρ) (fun ρ hρ => hcrit ρ (hlow hρ)) ha habr (hRow low hlow)
      _ ≤ 320 * (A * L ^ 2) * (2 * Y * (B * L ^ 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hRatio (by positivity)) hLowMass
          (sum_nonneg fun ρ _ => hw ρ) (by positivity)
      _ = _ := by ring
  have hQE : (∫ x in (a : ℝ)..(b : ℝ) + h, ‖Q x‖ ^ 2) ≤ 100 * A * B * (X : ℝ) * h * L ^ 4 := by
    have hfactor : 4 * ((b : ℝ) + h) ^ 2 ≤ 100 * (X : ℝ) ^ 2 :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ha.trans_le habr).le hb 2) (by norm_num)).trans_eq (by ring)
    calc
      _ ≤ (4 * ((b : ℝ) + h) ^ 2) * (A * L ^ 2) * ∑ ρ ∈ high, w ρ / ‖ρ‖ ^ 2 :=
        zeroPrefix_energy high w (fun ρ _ => hw ρ) (fun ρ hρ => hcrit ρ (hhigh hρ)) ha habr (hRow high hhigh)
      _ ≤ (100 * (X : ℝ) ^ 2) * (A * L ^ 2) * ((1 / Y) * (B * L ^ 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hfactor (by positivity)) hHighMass
          (sum_nonneg fun ρ _ => div_nonneg (hw ρ) (sq_nonneg _)) (by positivity)
      _ = _ := by dsimp only [Y]; rw [one_div_div]; field_simp
  have hError : 4 * ((Ico a b).card : ℝ) * (2 * C * L ^ 2) ^ 2 ≤
      (16 * (2 * C) ^ 2) * (X : ℝ) * h * L ^ 4 := calc
    _ ≤ 4 * (4 * (X : ℝ)) * (2 * C * L ^ 2) ^ 2 := by gcongr
    _ = (16 * (2 * C) ^ 2) * (X : ℝ) * L ^ 4 := by ring
    _ ≤ _ := by
      calc
        _ ≤ ((16 * (2 * C) ^ 2) * (X : ℝ) * L ^ 4) * h :=
          le_mul_of_one_le_right (by positivity) hhr
        _ = _ := by ring
  have hLow : 4 * (h : ℝ) * ((h + 1 : ℕ) : ℝ) * (∫ x in (a : ℝ)..(b : ℝ) + h, ‖G x‖ ^ 2) ≤
      5120 * A * B * (X : ℝ) * h * L ^ 4 := by
    have hhfactor : 4 * (h : ℝ) * ((h + 1 : ℕ) : ℝ) ≤ 8 * (h : ℝ) ^ 2 := by
      have hf := mul_le_mul_of_nonneg_left (show (h : ℝ) + 1 ≤ 2 * (h : ℝ) by linarith) (show 0 ≤ 4 * (h : ℝ) by positivity)
      push_cast
      nlinarith only [hf]
    calc
      _ ≤ (8 * (h : ℝ) ^ 2) * (640 * A * B * Y * L ^ 4) :=
        mul_le_mul hhfactor hGE (intervalIntegral.integral_nonneg habr fun x _ => sq_nonneg _) (by positivity)
      _ = _ := by dsimp only [Y]; field_simp; ring
  rw [← hstarts]
  refine hGR.trans ((add_le_add (add_le_add hError hLow) (mul_le_mul_of_nonneg_left hQE (by norm_num))).trans_eq ?_)
  dsimp only [L]
  ring

end

end Goldbach.MovingWindow
