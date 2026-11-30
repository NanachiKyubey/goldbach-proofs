import Mathlib
import Conjectures.Cuts.Taskc498ad5f91db46b6f87b2554

/-!
Proof of `Conjectures.Cuts.Task5f859b375754df9a135c4965` (`L-goldbach-cut-5f859b375754df9a135c4965`).

Because `Conjectures.Goldbach.BinaryShiftExceptionUnion` (via `Taskc498ad5f91db46b6f87b2554`) and
`Conjectures.Goldbach.LowSkirtFromShortProgressions` (imported by `BeaumontOneSidedHoleCluster`)
both define `GoldbachGRHWindow.primeLog`, they cannot be imported together. Below we inline only
the disjoint, non-clashing `GoldbachWindow`, `BeaumontPolylogBoundary.largeModulus_V10t`, and
Beaumont high-cell (`typeII_box_cell`, `residual_box_cell`, `masked_window_bessel`) sections
verbatim from those two verified modules, followed by the new power-saving short-interval proof.
-/

section
namespace GoldbachFourthMoment
noncomputable def phase (x : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

theorem phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring
end GoldbachFourthMoment
end

section GoldbachDiscreteWindowEstimate

open Finset MeasureTheory
open scoped ComplexConjugate Interval

namespace GoldbachWindow

open GoldbachFourthMoment (phase phase_add)

/-- The finite Fourier series with coefficient list indexed by `range N`. -/
noncomputable def poly (N : ℕ) (b : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ j ∈ range N, b j * phase ((j : ℝ) * t)

private theorem phase_cont : Continuous phase := by unfold phase; fun_prop

private theorem poly_cont (N : ℕ) (b : ℕ → ℂ) : Continuous (poly N b) := by
  unfold poly
  exact continuous_finsetSum _ fun j _ => continuous_const.mul (phase_cont.comp (by fun_prop))

private theorem phase_int (m : ℤ) : phase (m : ℝ) = 1 := by
  unfold phase
  have h : (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) =
      (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

-- The mode integral uses the same orthogonality as Clrs17, Goldbach PR 158.
private theorem mode_integral (m : ℤ) :
    (∫ t in (0 : ℝ)..1, phase ((m : ℝ) * t)) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst m
    simp [phase]
  let c : ℂ := (m : ℂ) * (2 * Real.pi * Complex.I)
  have he (t : ℝ) : phase ((m : ℝ) * t) = Complex.exp (c * (t : ℂ)) := by
    unfold phase c
    congr 1
    push_cast
    ring
  have hc : c ≠ 0 := by
    dsimp [c]
    exact mul_ne_zero (by exact_mod_cast hm)
      (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero))
        Complex.I_ne_zero)
  simp_rw [he]
  rw [integral_exp_mul_complex hc]
  simp [hm, c, Complex.exp_int_mul_two_pi_mul_I]

private theorem phase_conj (t : ℝ) : conj (phase t) = phase (-t) := by
  unfold phase
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

theorem parseval (N : ℕ) (b : ℕ → ℂ) :
    (∫ t in (0 : ℝ)..1, ‖poly N b t‖^2) = ∑ k ∈ range N, ‖b k‖^2 := by
  let term (k j : ℕ) (t : ℝ) :=
    (conj (b k) * b j) * phase ((((j : ℤ) - (k : ℤ)) : ℝ) * t)
  let cross (t : ℝ) := ∑ k ∈ range N, ∑ j ∈ range N, term k j t
  have hc (k j : ℕ) : Continuous (term k j) := by
    unfold term phase
    fun_prop
  have hcross : Continuous cross := continuous_finsetSum _ fun k _ =>
    continuous_finsetSum _ fun j _ => hc k j
  have hexpand (t : ℝ) : ((‖poly N b t‖^2 : ℝ) : ℂ) = cross t := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    simp only [poly, cross, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    dsimp [term]
    simp only [map_mul, phase_conj]
    simp only [Int.cast_natCast]
    rw [show ((j : ℝ) - (k : ℝ)) * t =
      -((k : ℝ) * t) + (j : ℝ) * t by ring, phase_add]
    ring
  have hint : (∫ t in (0 : ℝ)..1, cross t) = (↑(∑ k ∈ range N, ‖b k‖^2) : ℂ) := by
    dsimp only [cross]
    rw [intervalIntegral.integral_finsetSum
      (fun k _ => (continuous_finsetSum _ fun j _ => hc k j).intervalIntegrable _ _),
      Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [intervalIntegral.integral_finsetSum fun j _ => (hc k j).intervalIntegrable _ _]
    have hmode (j : ℕ) : (∫ t in (0 : ℝ)..1, term k j t) =
        (conj (b k) * b j) * (if j = k then 1 else 0) := by
      have hm : (∫ t in (0 : ℝ)..1, phase (((j : ℝ) - (k : ℝ)) * t)) =
          if j = k then 1 else 0 := by
        simpa only [Int.cast_sub, Int.cast_natCast, sub_eq_zero, Int.ofNat_inj]
          using mode_integral ((j : ℤ) - (k : ℤ))
      unfold term
      rw [intervalIntegral.integral_const_mul]
      exact congrArg ((conj (b k) * b j) * ·) hm
    simp only [hmode]
    rw [Finset.sum_eq_single_of_mem k hk]
    · simp [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    · intro j _ hne
      simp [hne]
  have hre :
      (∫ t in (0 : ℝ)..1, (cross t).re) = (∫ t in (0 : ℝ)..1, cross t).re := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact integral_re (hcross.intervalIntegrable (0 : ℝ) 1).1
  calc
    _ = ∫ t in (0 : ℝ)..1, (cross t).re := by
      apply intervalIntegral.integral_congr
      intro t _
      simpa only [Complex.ofReal_re] using congrArg Complex.re (hexpand t)
    _ = _ := by rw [hre, hint, Complex.ofReal_re]

/-- The coefficient at frequency `m` after multiplying by the length-`h` box. -/
noncomputable def moving (N h : ℕ) (b : ℕ → ℂ) (m : ℕ) : ℂ :=
  ∑ x ∈ ((range N) ×ˢ (range h)).filter (fun x => x.1 + x.2 = m), b x.1

theorem moving_eq_sum (N h : ℕ) (b : ℕ → ℂ) (m : ℕ) :
    moving N h b m = ∑ k ∈ (range N).filter (fun k => m + 1 - h ≤ k ∧ k ≤ m), b k := by
  classical
  unfold moving
  refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x hx
    obtain ⟨⟨hk, hj⟩, heq⟩ := (Finset.mem_filter.mp hx).imp (fun hp => Finset.mem_product.mp hp) id
    have hj' := mem_range.mp hj
    exact Finset.mem_filter.mpr ⟨hk, by omega, by omega⟩
  · intro x hx y hy hxy
    have heqx := (Finset.mem_filter.mp hx).2
    have heqy := (Finset.mem_filter.mp hy).2
    exact Prod.ext hxy (by omega)
  · intro k hk
    obtain ⟨hk', hlo, hhi⟩ := Finset.mem_filter.mp hk
    refine ⟨(k, m - k), ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hk', mem_range.mpr (by omega)⟩, by omega⟩

theorem poly_moving_mul (N h : ℕ) (b : ℕ → ℂ) (t : ℝ) :
    poly (N + h) (moving N h b) t = poly N b t * poly h (fun _ => 1) t := by
  unfold poly
  have hmaps (x : ℕ × ℕ) (hx : x ∈ (range N) ×ˢ (range h)) :
      x.1 + x.2 ∈ range (N + h) := by
    obtain ⟨hk, hj⟩ := Finset.mem_product.mp hx
    simp only [Finset.mem_range] at hk hj
    exact mem_range.mpr (by omega)
  calc
    _ = ∑ m ∈ range (N + h), ∑ x ∈ ((range N) ×ˢ (range h)).filter
        (fun x => x.1 + x.2 = m), b x.1 * phase ((x.1 : ℝ) * t + (x.2 : ℝ) * t) := by
      apply Finset.sum_congr rfl
      intro m _
      rw [moving, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x hx
      have hsum := (Finset.mem_filter.mp hx).2
      have hsumR : (x.1 : ℝ) + x.2 = m := by exact_mod_cast hsum
      rw [← add_mul, hsumR]
    _ = ∑ x ∈ (range N) ×ˢ (range h), b x.1 * phase ((x.1 : ℝ) * t + (x.2 : ℝ) * t) :=
      Finset.sum_fiberwise_of_maps_to hmaps _
    _ = _ := by
      rw [Finset.sum_product, Finset.sum_mul_sum]
      simp only [one_mul, phase_add, mul_assoc]

private theorem box_lower {h : ℕ} {t : ℝ} (ht : 6 * (h : ℝ) * |t| ≤ 1) :
    (h : ℝ) / 2 ≤ ‖poly h (fun _ => 1) t‖ := by
  apply le_trans _ (Complex.re_le_norm _)
  unfold poly
  simp only [one_mul, Complex.re_sum, phase, Complex.exp_ofReal_mul_I_re]
  calc
    _ = ∑ _ ∈ range h, (1 / 2 : ℝ) := by rw [Finset.sum_const, card_range, nsmul_eq_mul]; ring
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j hj
      have hjh : (j : ℝ) ≤ h := by exact_mod_cast (mem_range.mp hj).le
      have hfac := mul_le_mul_of_nonneg_right hjh (abs_nonneg t)
      have hangle : |2 * Real.pi * ((j : ℝ) * t)| ≤ Real.pi / 3 := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi), abs_mul,
          abs_of_nonneg (Nat.cast_nonneg j : 0 ≤ (j : ℝ))]
        calc
          _ ≤ (2 * Real.pi) * ((h : ℝ) * |t|) := mul_le_mul_of_nonneg_left hfac (by positivity)
          _ ≤ _ := by
            have h' : (h : ℝ) * |t| ≤ 1 / 6 := by linarith only [ht]
            have h'' := mul_le_mul_of_nonneg_left h' (show 0 ≤ 2 * Real.pi by positivity)
            linarith only [h'']
      rw [← Real.cos_pi_div_three, ← Real.cos_abs (2 * Real.pi * ((j : ℝ) * t))]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hangle

set_option maxHeartbeats 600000 in
/-- A finite version of the low-frequency window estimate, using exact Parseval on one period. -/
theorem low_frequency_le (N h : ℕ) (b : ℕ → ℂ) (δ : ℝ)
    (hpos : 0 < h) (hδ : 0 ≤ δ) (hwidth : 6 * (h : ℝ) * δ ≤ 1) :
    (h : ℝ)^2 / 4 * (∫ t in (-δ)..δ, ‖poly N b t‖^2) ≤
      ∑ m ∈ range (N + h), ‖moving N h b m‖^2 := by
  have hδsmall : δ ≤ 1 / 2 := by
    have hh : (1 : ℝ) ≤ h := by exact_mod_cast hpos
    have hmul := mul_le_mul_of_nonneg_right hh hδ
    nlinarith only [hmul, hwidth]
  have hre : -δ ≤ δ := by linarith
  have hline (t : ℝ) (ht : t ∈ Set.Icc (-δ) δ) :
      (h : ℝ)^2 / 4 * ‖poly N b t‖^2 ≤ ‖poly (N + h) (moving N h b) t‖^2 := by
    have ht' : |t| ≤ δ := abs_le.mpr ht
    have hb := box_lower ((mul_le_mul_of_nonneg_left ht'
      (by positivity : 0 ≤ 6 * (h : ℝ))).trans hwidth)
    rw [poly_moving_mul, norm_mul, mul_pow]
    have hb' := pow_le_pow_left₀ (by positivity : 0 ≤ (h : ℝ) / 2) hb 2
    rw [show (h : ℝ)^2 / 4 = ((h : ℝ) / 2)^2 by ring, mul_comm]
    exact mul_le_mul_of_nonneg_left hb' (by positivity)
  let F (t : ℝ) := ‖poly (N + h) (moving N h b) t‖^2
  have hF : Continuous F := (poly_cont _ _).norm.pow 2
  have hpolyper : Function.Periodic (poly (N + h) (moving N h b)) 1 := by
    intro t
    unfold poly
    apply Finset.sum_congr rfl
    intro m _
    have hm : phase (m : ℝ) = 1 := by
      simpa only [Int.cast_natCast] using phase_int (m : ℤ)
    rw [mul_add, phase_add, mul_one, hm, mul_one]
  have hper : Function.Periodic F 1 := by
    intro t
    dsimp only [F]
    rw [hpolyper t]
  calc
    _ = ∫ t in (-δ)..δ, (h : ℝ)^2 / 4 * ‖poly N b t‖^2 :=
      (intervalIntegral.integral_const_mul _ (fun t : ℝ => ‖poly N b t‖^2)).symm
    _ ≤ ∫ t in (-δ)..δ, F t :=
      intervalIntegral.integral_mono_on hre
        ((continuous_const.mul ((poly_cont _ _).norm.pow 2)).intervalIntegrable _ _)
        (hF.intervalIntegrable _ _) hline
    _ ≤ ∫ t in (-(1/2):ℝ)..(-(1/2)+1), F t :=
      intervalIntegral.integral_mono_interval (by linarith) hre (by linarith)
        (Filter.Eventually.of_forall (fun _ => by dsimp [F]; positivity)) (hF.intervalIntegrable _ _)
    _ = ∫ t in (0 : ℝ)..1, F t := by
      simpa only [zero_add] using hper.intervalIntegral_add_eq (-(1/2)) 0
    _ = _ := parseval _ _

end GoldbachWindow

end GoldbachDiscreteWindowEstimate

set_option maxRecDepth 100000 in
section
set_option maxHeartbeats 2000000 in
section

section
open Finset Filter MeasureTheory Complex
open scoped Topology Interval BigOperators Classical
open OAI.Ostmann V7e Viu V86 V11r Vg1 Vct V6i V1e Vx
open ArithmeticFunction Vel V2h V5d ThinBoundary

namespace BeaumontPolylogBoundary
noncomputable section

open V82 Vex Vbt

private theorem largeModulus_Vja (f : ℝ → ℂ) (E q Q X y h δ : ℝ)
    (hE : 0 ≤ E) (hq : 1 ≤ q) (hqQ : q ≤ Q) (hQX : Q ≤ X)
    (hX : 4 ≤ X) (hy : y ∈ Set.Icc X (2*X)) (hh : 0 ≤ h) (hhX : h ≤ X)
    (hδ : 0 < δ) (hδX : δ ≤ X/2)
    (hf : ∀ u : ℝ, 1 ≤ u → ‖f u‖ ≤ E*Real.sqrt u*(1+Real.log q)) :
    ‖V1c f y h δ‖ ≤ 208*E*(Real.sqrt X*Real.log X/δ) := by
  have hXp : 0 < X := by linarith
  have hlog : 1 ≤ Real.log X := V86.V23g X hX
  have hqlog : 1+Real.log q ≤ 2*Real.log X := by
    have hl := Real.log_le_log (by linarith : 0 < q) (hqQ.trans hQX)
    linarith
  have hqlog0 : 0 ≤ 1+Real.log q := by
    have := Real.log_nonneg hq
    linarith
  have hb (u : ℝ) (hu : X/2 ≤ u) (huX : u ≤ 3*X) :
      ‖f u‖ ≤ 52*E*Real.sqrt X*Real.log X := by
    have hu1 : 1 ≤ u := by linarith
    have hsqrt : Real.sqrt u ≤ 2*Real.sqrt X := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      nlinarith [Real.sq_sqrt hXp.le]
    have hp := mul_le_mul hsqrt hqlog hqlog0 (by positivity : 0 ≤ 2*Real.sqrt X)
    have he := mul_le_mul_of_nonneg_left hp hE
    have hn : 0 ≤ E*Real.sqrt X*Real.log X := by positivity
    apply (hf u hu1).trans
    nlinarith only [he, hn]
  have he := Vun f y h δ (52*E*Real.sqrt X*Real.log X) hδ
    (hb (y+h) (by linarith [hy.1]) (by linarith [hy.2]))
    (hb (y+h-δ) (by linarith [hy.1]) (by linarith [hy.2]))
    (hb y (by linarith [hy.1]) (by linarith [hy.2]))
    (hb (y-δ) (by linarith [hy.1]) (by linarith [hy.2]))
  exact he.trans_eq (by ring)

theorem largeModulus_V10t :
    ∃ D : ℝ, 0 < D ∧ ∀ Q : ℕ, 1 ≤ Q → ∀ (X y δ U : ℝ) (h : ℕ),
      4 ≤ X → y ∈ Set.Icc X (2*X) → (h : ℝ) ≤ X → 1 ≤ δ → δ ≤ X/2 → 2 ≤ U →
      (Q : ℝ) ≤ X → ∀ χ : PrimitiveComplexCharacter, χ.modulus ≤ Q →
      ‖V4q χ h y + V3q (fun u => ∑ i ∈ (V1 χ).V14 U,
          Ve u (h : ℝ) ((V1 χ).zeros i)) δ y‖ ≤
        D*(δ*Real.log X + Real.sqrt X*Real.log X/δ +
          (Q : ℝ)^2*X^2*Real.log ((Q : ℝ)*U)/(δ*U)) := by
  obtain ⟨E,hE,hbound⟩ := Vt5
  have hT := Vj5
  refine ⟨20+208*E+V38, by positivity, ?_⟩
  intro Q hQ X y δ U h hX hy hhX hδ hδX hU hQX χ hχ
  have hX2 : 2 ≤ X := by linarith
  have hδp : 0 < δ := by linarith
  have hyδ : δ < y := by linarith [hy.1]
  have hh : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have hq : 1 ≤ (χ.modulus : ℝ) := by exact_mod_cast χ.positive
  have hqQ : (χ.modulus : ℝ) ≤ Q := by exact_mod_cast hχ
  have hQr : 1 ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hlogX : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have hlogU : 0 ≤ Real.log ((Q : ℝ)*U) := Real.log_nonneg (by nlinarith)
  obtain ⟨c,hc⟩ := hbound χ
  have huns := V1co χ h X y δ hX2 hy hhX hδ hδX
  have hrem := largeModulus_Vja (V7p χ c)
    E χ.modulus Q X y h δ hE.le hq hqQ hQX hX hy hh hhX hδp hδX hc
  have hori := V1wr χ X y h δ hX2 hy hh hhX hδ hδX
  have htail := V1t6 Q hQ χ hχ X y h δ U hX2 hy hh hhX hδp hδX hU
  have hid := V172 χ c y h δ U hδp hyδ hh
  have hn := V1gu (V4q χ h y) _ _ _ _ _ hid
  have hs : ‖V4q χ h y + V3q (fun u => ∑ i ∈ (V1 χ).V14 U,
      Ve u (h : ℝ) ((V1 χ).zeros i)) δ y‖ ≤
      18*(δ*Real.log X)+(208*E)*(Real.sqrt X*Real.log X/δ)+
        V38*((Q : ℝ)^2*X^2*Real.log ((Q : ℝ)*U)/(δ*U)) := by linarith
  exact hs.trans (Vwl E (δ*Real.log X) (Real.sqrt X*Real.log X/δ)
    ((Q : ℝ)^2*X^2*Real.log ((Q : ℝ)*U)/(δ*U)) hE
    (by positivity) (by positivity) (by positivity))

end
end BeaumontPolylogBoundary
end

/- Source: BeaumontBilinearWindow.lean -/
section


/-!
Finite geometric and bilinear estimates adapted from the accepted
Conjectures.Goldbach.TypeIiSpacingBound module, main revision 272d7a3.
The short moving-window correlation estimates below are new.
-/

open scoped BigOperators ComplexConjugate

namespace GoldbachBeaumontBilinear

noncomputable def E (x : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

noncomputable def cap (H : ℕ) (x : ℝ) : ℝ :=
  if E x = 1 then (H : ℝ) else min (H : ℝ) (2 / ‖1 - E x‖)

lemma E_add (x y : ℝ) : E (x + y) = E x * E y := by
  unfold E
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma norm_E (x : ℝ) : ‖E x‖ = 1 := by
  unfold E
  rw [Complex.norm_exp]
  simp

lemma E_pow (x : ℝ) (m : ℕ) : E x ^ m = E ((m : ℝ) * x) := by
  induction m with
  | zero => simp [E]
  | succ m ih =>
    rw [pow_succ, ih, ← E_add]
    congr 1
    push_cast
    ring

lemma E_sub_conj (x y : ℝ) : E (x - y) = E x * conj (E y) := by
  simp only [E, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  push_cast
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  ring

lemma E_mul_star (x y : ℝ) : E x * (starRingEnd ℂ) (E y) = E (x - y) :=
  (E_sub_conj x y).symm

lemma cap_nonneg (H : ℕ) (x : ℝ) : 0 ≤ cap H x := by
  unfold cap
  split_ifs
  · positivity
  · exact le_min (Nat.cast_nonneg _) (div_nonneg (by norm_num) (norm_nonneg _))

lemma sum_Ico_pow_eq_shift (M L : ℕ) (z : ℂ) :
    ∑ j ∈ Finset.Ico M (M + L), z ^ j = z ^ M * ∑ j ∈ Finset.range L, z ^ j := by
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun j _ => j - M) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_Ico] at hj
    rw [Finset.mem_range]
    omega
  · intro j₁ hj₁ j₂ hj₂ h
    rw [Finset.mem_Ico] at hj₁ hj₂
    omega
  · intro r hr
    rw [Finset.mem_range] at hr
    refine ⟨M + r, Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by omega⟩, by omega⟩
  · intro j hj
    rw [Finset.mem_Ico] at hj
    rw [← pow_add, Nat.add_sub_of_le hj.1]

lemma norm_sum_range_pow_le (L : ℕ) {z : ℂ} (hz : ‖z‖ = 1) (hz1 : z ≠ 1) :
    ‖∑ j ∈ Finset.range L, z ^ j‖ ≤ 2 / ‖z - 1‖ := by
  rw [geom_sum_eq hz1, norm_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  calc
    ‖z ^ L - 1‖ ≤ ‖z ^ L‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by norm_num [norm_pow, hz]

lemma sum_Ico_E_le_cap (M L H : ℕ) (x : ℝ) (hLH : L ≤ H) :
    ‖∑ m ∈ Finset.Ico M (M + L), E ((m : ℝ) * x)‖ ≤ cap H x := by
  have hrw : ∑ m ∈ Finset.Ico M (M + L), E ((m : ℝ) * x)
      = ∑ m ∈ Finset.Ico M (M + L), (E x) ^ m := by
    apply Finset.sum_congr rfl
    intro m _
    rw [E_pow]
  have htriv : ‖∑ m ∈ Finset.Ico M (M + L), (E x) ^ m‖ ≤ (L : ℝ) := by
    rw [sum_Ico_pow_eq_shift, norm_mul, norm_pow, norm_E, one_pow, one_mul]
    calc ‖∑ j ∈ Finset.range L, (E x) ^ j‖
        ≤ ∑ j ∈ Finset.range L, ‖(E x) ^ j‖ := norm_sum_le _ _
      _ = (L : ℝ) := by simp [norm_pow, norm_E]
  rw [hrw]
  by_cases hx : E x = 1
  · rw [cap, ite_eq_left hx]
    exact htriv.trans (by exact_mod_cast hLH)
  · rw [cap, ite_eq_right hx]
    refine le_min (htriv.trans (by exact_mod_cast hLH)) ?_
    rw [sum_Ico_pow_eq_shift, norm_mul, norm_pow, norm_E, one_pow, one_mul]
    have h := norm_sum_range_pow_le L (norm_E x) hx
    rwa [norm_sub_rev] at h

lemma sum_ite_cutoff (M H c : ℕ) (f : ℕ → ℂ) :
    ∑ m ∈ Finset.Ico M (M + H), (if m ≤ c then f m else 0)
      = ∑ m ∈ Finset.Ico M (min (M + H) (c + 1)), f m := by
  rw [← Finset.sum_filter]
  congr 1
  ext m
  simp only [Finset.mem_filter, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, lt_min h2 (by omega)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨h1, lt_of_lt_of_le h2 (min_le_left _ _)⟩, ?_⟩
    have h4 := lt_of_lt_of_le h2 (min_le_right _ _)
    omega

lemma sum_ite_mul_le (N M H q c : ℕ) (f : ℕ → ℂ)
    (hc : ∀ m, M ≤ m → m < M + H → (m * q ≤ N ↔ m ≤ c)) :
    ∑ m ∈ Finset.Ico M (M + H), (if m * q ≤ N then f m else 0)
      = ∑ m ∈ Finset.Ico M (min (M + H) (c + 1)), f m := by
  have hcong : ∀ m ∈ Finset.Ico M (M + H),
      (if m * q ≤ N then f m else 0) = (if m ≤ c then f m else 0) := by
    intro m hm
    rw [Finset.mem_Ico] at hm
    by_cases h : m * q ≤ N
    · rw [ite_eq_left h, ite_eq_left ((hc m hm.1 hm.2).mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun h2 => h ((hc m hm.1 hm.2).mpr h2))]
  rw [Finset.sum_congr rfl hcong, sum_ite_cutoff]

lemma mul_max_iff (N k l m : ℕ) : (m * k ≤ N ∧ m * l ≤ N) ↔ (m * max k l ≤ N) := by
  constructor
  · rintro ⟨h1, h2⟩
    rcases le_total k l with h | h
    · rw [max_eq_right h]; exact h2
    · rw [max_eq_left h]; exact h1
  · intro h
    exact ⟨le_trans (Nat.mul_le_mul_left m (le_max_left k l)) h,
      le_trans (Nat.mul_le_mul_left m (le_max_right k l)) h⟩

lemma pair_bound (N M H : ℕ) (t : ℝ) (k l : ℕ) :
    ‖∑ m ∈ Finset.Ico M (M + H),
        (if m * k ≤ N then E ((m : ℝ) * (k : ℝ) * t) else 0) *
          (starRingEnd ℂ) (if m * l ≤ N then E ((m : ℝ) * (l : ℝ) * t) else 0)‖
      ≤ cap H (((k : ℝ) - (l : ℝ)) * t) := by
  have hmlt : ∀ m : ℕ, (m : ℝ) * (k : ℝ) * t - (m : ℝ) * (l : ℝ) * t
      = (m : ℝ) * (((k : ℝ) - (l : ℝ)) * t) := by
    intro m
    ring
  have hterm : ∀ m : ℕ,
      (if m * k ≤ N then E ((m : ℝ) * (k : ℝ) * t) else 0) *
          (starRingEnd ℂ) (if m * l ≤ N then E ((m : ℝ) * (l : ℝ) * t) else 0)
      = (if m * k ≤ N ∧ m * l ≤ N then
          E ((m : ℝ) * (((k : ℝ) - (l : ℝ)) * t)) else 0) := by
    intro m
    by_cases hk : m * k ≤ N
    · by_cases hl : m * l ≤ N
      · rw [ite_eq_left hk, ite_eq_left hl, ite_eq_left ⟨hk, hl⟩, E_mul_star, hmlt m]
      · rw [ite_eq_left hk, ite_eq_right hl, ite_eq_right (fun h : m * k ≤ N ∧ m * l ≤ N => hl h.2)]
        simp
    · rw [ite_eq_right hk, ite_eq_right (fun h : m * k ≤ N ∧ m * l ≤ N => hk h.1)]
      simp
  have hsum : ∑ m ∈ Finset.Ico M (M + H),
        (if m * k ≤ N then E ((m : ℝ) * (k : ℝ) * t) else 0) *
          (starRingEnd ℂ) (if m * l ≤ N then E ((m : ℝ) * (l : ℝ) * t) else 0)
      = ∑ m ∈ Finset.Ico M (M + H),
        (if m * k ≤ N ∧ m * l ≤ N then
          E ((m : ℝ) * (((k : ℝ) - (l : ℝ)) * t)) else 0) :=
    Finset.sum_congr rfl (fun m _ => hterm m)
  have hmaxsum : ∑ m ∈ Finset.Ico M (M + H),
        (if m * k ≤ N ∧ m * l ≤ N then
          E ((m : ℝ) * (((k : ℝ) - (l : ℝ)) * t)) else 0)
      = ∑ m ∈ Finset.Ico M (M + H),
        (if m * max k l ≤ N then E ((m : ℝ) * (((k : ℝ) - (l : ℝ)) * t)) else 0) := by
    apply Finset.sum_congr rfl
    intro m _
    by_cases h : m * max k l ≤ N
    · rw [ite_eq_left h, ite_eq_left ((mul_max_iff N k l m).mpr h)]
    · rw [ite_eq_right h, ite_eq_right (fun hc => h ((mul_max_iff N k l m).mp hc))]
  have hcond : ∀ m : ℕ, M ≤ m → m < M + H →
      (m * max k l ≤ N ↔ m ≤ if max k l = 0 then M + H else N / max k l) := by
    intro m hm1 hm2
    by_cases hq : max k l = 0
    · rw [ite_eq_left hq]
      constructor
      · intro _
        omega
      · intro _
        rw [hq, Nat.mul_zero]
        omega
    · rw [ite_eq_right hq]
      exact (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hq)).symm
  rw [hsum, hmaxsum,
    sum_ite_mul_le N M H (max k l) (if max k l = 0 then M + H else N / max k l) _ hcond]
  by_cases hB : M ≤ min (M + H) ((if max k l = 0 then M + H else N / max k l) + 1)
  · have hLB : min (M + H) ((if max k l = 0 then M + H else N / max k l) + 1)
        = M + (min (M + H) ((if max k l = 0 then M + H else N / max k l) + 1) - M) :=
      (Nat.add_sub_of_le hB).symm
    have hLH : min (M + H) ((if max k l = 0 then M + H else N / max k l) + 1) - M ≤ H := by
      have h1 : min (M + H) ((if max k l = 0 then M + H else N / max k l) + 1) ≤ M + H :=
        min_le_left _ _
      omega
    rw [hLB]
    exact sum_Ico_E_le_cap M _ H _ hLH
  · have hempty : Finset.Ico M
        (min (M + H) ((if max k l = 0 then M + H else N / max k l) + 1)) = ∅ := by
      rw [Finset.Ico_eq_empty]
      omega
    rw [hempty, Finset.sum_empty, norm_zero]
    exact cap_nonneg H _

lemma energy_identity {α β : Type*} (s : Finset α) (u : Finset β)
    (b : β → ℂ) (z : α → β → ℂ) :
    ((∑ m ∈ s, ‖∑ n ∈ u, b n * z m n‖ ^ 2 : ℝ) : ℂ) =
      ∑ n ∈ u, ∑ k ∈ u, b n * (starRingEnd ℂ) (b k) *
        ∑ m ∈ s, z m n * (starRingEnd ℂ) (z m k) := by
  classical
  have hpoint (m : α) :
      (‖∑ n ∈ u, b n * z m n‖ ^ 2 : ℂ) =
        ∑ n ∈ u, ∑ k ∈ u,
          b n * (starRingEnd ℂ) (b k) *
            (z m n * (starRingEnd ℂ) (z m k)) := by
    rw [← Complex.mul_conj']
    simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro n hn
    apply Finset.sum_congr rfl
    intro k hk
    ring
  push_cast
  simp_rw [hpoint]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mul_sum]

lemma energy_le_correlations {α β : Type*} (s : Finset α) (u : Finset β)
    (b : β → ℂ) (z : α → β → ℂ) :
    (∑ m ∈ s, ‖∑ n ∈ u, b n * z m n‖ ^ 2) ≤
      ∑ n ∈ u, ∑ k ∈ u, ‖b n‖ * ‖b k‖ *
        ‖∑ m ∈ s, z m n * (starRingEnd ℂ) (z m k)‖ := by
  have h := congrArg Complex.re (energy_identity s u b z)
  simp only [Complex.ofReal_re, Complex.re_sum] at h
  rw [h]
  apply Finset.sum_le_sum
  intro n hn
  apply Finset.sum_le_sum
  intro k hk
  calc
    _ ≤ ‖b n * (starRingEnd ℂ) (b k) *
        ∑ m ∈ s, z m n * (starRingEnd ℂ) (z m k)‖ := Complex.re_le_norm _
    _ = _ := by simp only [norm_mul, Complex.norm_conj]

lemma norm_bilinear_sq_le {α β : Type*} (s : Finset α) (u : Finset β)
    (a : α → ℂ) (b : β → ℂ) (z : α → β → ℂ) :
    ‖∑ m ∈ s, a m * ∑ n ∈ u, b n * z m n‖ ^ 2 ≤
      (∑ m ∈ s, ‖a m‖ ^ 2) *
        (∑ n ∈ u, ∑ k ∈ u, ‖b n‖ * ‖b k‖ *
          ‖∑ m ∈ s, z m n * (starRingEnd ℂ) (z m k)‖) := by
  calc
    _ ≤ (∑ m ∈ s, ‖a m‖ * ‖∑ n ∈ u, b n * z m n‖) ^ 2 := by
      apply pow_le_pow_left₀ (norm_nonneg _)
      simpa only [norm_mul] using
        norm_sum_le s (fun m => a m * ∑ n ∈ u, b n * z m n)
    _ ≤ (∑ m ∈ s, ‖a m‖ ^ 2) *
        ∑ m ∈ s, ‖∑ n ∈ u, b n * z m n‖ ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq s _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (energy_le_correlations s u b z)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem main_aux (N M H : ℕ) (K : Finset ℕ) (a b : ℕ → ℂ) (t : ℝ) :
    ‖∑ m ∈ Finset.Ico M (M + H), a m *
        ∑ k ∈ K, (if m * k ≤ N then b k * E ((m : ℝ) * (k : ℝ) * t) else 0)‖ ^ 2
      ≤ (∑ m ∈ Finset.Ico M (M + H), ‖a m‖ ^ 2) *
        (∑ k ∈ K, ∑ l ∈ K, ‖b k‖ * ‖b l‖ * cap H (((k : ℝ) - (l : ℝ)) * t)) := by
  have hb : ∀ m k : ℕ, (if m * k ≤ N then b k * E ((m : ℝ) * (k : ℝ) * t) else 0)
      = b k * (if m * k ≤ N then E ((m : ℝ) * (k : ℝ) * t) else 0) := by
    intro m k
    by_cases h : m * k ≤ N
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]
  have hL : ∑ m ∈ Finset.Ico M (M + H), a m *
        ∑ k ∈ K, (if m * k ≤ N then b k * E ((m : ℝ) * (k : ℝ) * t) else 0)
      = ∑ m ∈ Finset.Ico M (M + H), a m *
        ∑ k ∈ K, b k * (if m * k ≤ N then E ((m : ℝ) * (k : ℝ) * t) else 0) := by
    apply Finset.sum_congr rfl
    intro m _
    rw [Finset.sum_congr rfl (fun k _ => hb m k)]
  rw [hL]
  have h := norm_bilinear_sq_le (Finset.Ico M (M + H)) K a b
    (fun m n => if m * n ≤ N then E ((m : ℝ) * (n : ℝ) * t) else 0)
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun m _ => sq_nonneg _))
  apply Finset.sum_le_sum
  intro k hk
  apply Finset.sum_le_sum
  intro l hl
  exact mul_le_mul_of_nonneg_left (pair_bound N M H t k l)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))

end GoldbachBeaumontBilinear

namespace GoldbachBeaumontBilinear
noncomputable section
open Finset

lemma cap_mono {H K : ℕ} (hHK : H ≤ K) (x : ℝ) : cap H x ≤ cap K x := by
  unfold cap
  split_ifs
  · exact_mod_cast hHK
  · exact min_le_min_right _ (by exact_mod_cast hHK)

/-- A further hyperbolic cutoff still leaves one integer interval. -/
lemma two_cutoffs_cap (M H c d j : ℕ) (x : ℝ) :
    ‖∑ m ∈ Ico M (M+H),
      (if m ≤ c ∧ m*d ≤ j then E ((m:ℝ)*x) else 0)‖ ≤ cap H x := by
  have hsame :
      (∑ m ∈ Ico M (M+H), (if m ≤ c ∧ m*d ≤ j then E ((m:ℝ)*x) else 0)) =
      ∑ m ∈ Ico M (M+H),
        (if m ≤ min c (if d=0 then M+H else j/d) then E ((m:ℝ)*x) else 0) := by
    apply sum_congr rfl
    intro m hm
    have hmH : m ≤ M+H := (mem_Ico.mp hm).2.le
    have he : (m ≤ c ∧ m*d ≤ j) ↔ m ≤ min c (if d=0 then M+H else j/d) := by
      by_cases hd : d=0
      · simp [hd, hmH]
      · simp only [hd, ↓reduceIte, le_min_iff]
        rw [Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hd)]
    simp only [he]
  rw [hsame, sum_ite_cutoff]
  let U := min (M+H) (min c (if d=0 then M+H else j/d)+1)
  by_cases hMU : M ≤ U
  · have he : U = M+(U-M) := (Nat.add_sub_of_le hMU).symm
    change ‖∑ m ∈ Ico M U, E ((m:ℝ)*x)‖ ≤ cap H x
    rw [he]
    exact sum_Ico_E_le_cap _ _ _ _ (by dsimp [U]; omega)
  · have he : Ico M U = ∅ := by rw [Ico_eq_empty]; omega
    change ‖∑ m ∈ Ico M U, E ((m:ℝ)*x)‖ ≤ cap H x
    rw [he, sum_empty, norm_zero]
    exact cap_nonneg _ _

lemma triangle_layer_count (h v : ℕ) :
    ((range h).filter (fun j => v ≤ j)).card = h-v := by
  have he : (range h).filter (fun j => v ≤ j) = Ico v h := by
    ext j
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [he, Nat.card_Ico]

lemma triangle_layers (h v : ℕ) (z : ℂ) :
    ((h-v : ℕ):ℂ)*z = ∑ j ∈ range h, (if v ≤ j then z else 0) := by
  rw [← sum_filter, sum_const, triangle_layer_count, nsmul_eq_mul]

/-- The triangular overlap weight is a sum of interval cutoffs. -/
theorem triangular_geometric_bound (M H c h d : ℕ) (x : ℝ) :
    ‖∑ m ∈ Ico M (M+H),
      (if m ≤ c then ((h-m*d : ℕ):ℂ)*E ((m:ℝ)*x) else 0)‖ ≤
      (h:ℝ)*cap H x := by
  have he (m : ℕ) :
      (if m ≤ c then ((h-m*d : ℕ):ℂ)*E ((m:ℝ)*x) else 0) =
      ∑ j ∈ range h, (if m ≤ c ∧ m*d ≤ j then E ((m:ℝ)*x) else 0) := by
    by_cases hm : m ≤ c
    · simp only [hm, ↓reduceIte, true_and]
      exact triangle_layers h (m*d) _
    · simp [hm]
  simp_rw [he]
  rw [sum_comm]
  calc
    _ ≤ ∑ j ∈ range h,
        ‖∑ m ∈ Ico M (M+H),
          (if m ≤ c ∧ m*d ≤ j then E ((m:ℝ)*x) else 0)‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ range h, cap H x :=
      sum_le_sum (fun j _ => two_cutoffs_cap M H c d j x)
    _ = _ := by simp

lemma overlap_count (N h a b : ℕ) (ha : a ≤ N) (hb : b ≤ N) :
    ((range (N+h)).filter (fun u => a ≤ u ∧ u < a+h ∧ b ≤ u ∧ u < b+h)).card
      = h-Nat.dist a b := by
  have he : (range (N+h)).filter
      (fun u => a ≤ u ∧ u < a+h ∧ b ≤ u ∧ u < b+h) =
      Ico (max a b) (min (a+h) (b+h)) := by
    ext u
    simp only [mem_filter, mem_range, mem_Ico, max_le_iff, lt_min_iff]
    omega
  rw [he, Nat.card_Ico]
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab, min_eq_left (by omega), Nat.dist_eq_sub_of_le hab]
    omega
  · rw [max_eq_left hba, min_eq_right (by omega), Nat.dist_eq_sub_of_le_right hba]
    omega

/-- Column indexed by a product, restricted to an actual moving box. -/
def windowColumn (N h : ℕ) (α : ℝ) (u m k : ℕ) : ℂ :=
  if m*k ≤ N ∧ m*k ≤ u ∧ u < m*k+h then E (α*(m:ℝ)*(k:ℝ)) else 0

theorem window_column_correlation (N h m k l : ℕ) (α : ℝ) :
    (∑ u ∈ range (N+h),
      windowColumn N h α u m k * conj (windowColumn N h α u m l)) =
      if m*k ≤ N ∧ m*l ≤ N then
        ((h-m*Nat.dist k l : ℕ):ℂ)*E ((m:ℝ)*(α*((k:ℝ)-(l:ℝ))))
      else 0 := by
  by_cases hk : m*k ≤ N
  · by_cases hl : m*l ≤ N
    · rw [ite_eq_left ⟨hk,hl⟩]
      have hp (u : ℕ) :
          windowColumn N h α u m k * conj (windowColumn N h α u m l) =
          if m*k ≤ u ∧ u < m*k+h ∧ m*l ≤ u ∧ u < m*l+h then
            E ((m:ℝ)*(α*((k:ℝ)-(l:ℝ)))) else 0 := by
        dsimp [windowColumn]
        by_cases hkU : m*k ≤ u ∧ u < m*k+h
        · by_cases hlU : m*l ≤ u ∧ u < m*l+h
          · simp only [hk,hl,hkU.1,hkU.2,hlU.1,hlU.2, true_and, ↓reduceIte]
            rw [← E_sub_conj]
            congr 1
            ring
          · have hnot : ¬(m*k ≤ u ∧ u < m*k+h ∧ m*l ≤ u ∧ u < m*l+h) := by
              intro h
              exact hlU ⟨h.2.2.1,h.2.2.2⟩
            simp only [hk,hl,hkU.1,hkU.2,true_and,hlU,↓reduceIte,hnot]
            simp
        · have hnot : ¬(m*k ≤ u ∧ u < m*k+h ∧ m*l ≤ u ∧ u < m*l+h) := by
            intro h
            exact hkU ⟨h.1,h.2.1⟩
          simp [hk,hl,hkU,hnot]
      simp_rw [hp]
      rw [←sum_filter, sum_const, overlap_count N h (m*k) (m*l) hk hl,
        Nat.dist_mul_left, nsmul_eq_mul]
    · rw [ite_eq_right (by tauto)]
      apply sum_eq_zero
      intro u hu
      simp [windowColumn, hl]
  · rw [ite_eq_right (by tauto)]
    apply sum_eq_zero
    intro u hu
    simp [windowColumn, hk]

theorem window_gram_bound (N M H h k l : ℕ) (α : ℝ) :
    ‖∑ m ∈ Ico M (M+H), ∑ u ∈ range (N+h),
      windowColumn N h α u m k * conj (windowColumn N h α u m l)‖ ≤
      (h:ℝ)*cap H (α*((k:ℝ)-(l:ℝ))) := by
  simp_rw [window_column_correlation]
  have he (m : ℕ) (hm : m ∈ Ico M (M+H)) :
      (m*k ≤ N ∧ m*l ≤ N) ↔
      m ≤ if max k l = 0 then M+H else N / max k l := by
    rw [mul_max_iff]
    by_cases hz : max k l = 0
    · simp only [hz, ↓reduceIte, mul_zero, zero_le]
      exact iff_of_true trivial (mem_Ico.mp hm).2.le
    · simp only [hz, ↓reduceIte]
      exact (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hz)).symm
  have hs : (∑ m ∈ Ico M (M+H),
      if m*k ≤ N ∧ m*l ≤ N then
        ((h-m*Nat.dist k l : ℕ):ℂ)*E ((m:ℝ)*(α*((k:ℝ)-(l:ℝ)))) else 0) =
      ∑ m ∈ Ico M (M+H),
        if m ≤ (if max k l = 0 then M+H else N / max k l) then
          ((h-m*Nat.dist k l : ℕ):ℂ)*E ((m:ℝ)*(α*((k:ℝ)-(l:ℝ)))) else 0 :=
    sum_congr rfl (fun m hm => if_congr (he m hm) rfl rfl)
  rw [hs]
  exact triangular_geometric_bound M H _ h (Nat.dist k l) _

theorem window_gram_zero_of_far (N M H h k l : ℕ) (α : ℝ)
    (hfar : h ≤ M*Nat.dist k l) :
    (∑ m ∈ Ico M (M+H), ∑ u ∈ range (N+h),
      windowColumn N h α u m k * conj (windowColumn N h α u m l)) = 0 := by
  simp_rw [window_column_correlation]
  apply sum_eq_zero
  intro m hm
  have hhm : h ≤ m*Nat.dist k l :=
    hfar.trans (Nat.mul_le_mul_right _ (mem_Ico.mp hm).1)
  simp [Nat.sub_eq_zero_of_le hhm]

end
end GoldbachBeaumontBilinear

namespace GoldbachBeaumontBilinear

/-- Scalar saving from a short-side factor and a denominator both lying
between W and h/W. This is the numerical form of the local Type II bound. -/
theorem rational_scale_saving (d ℓ m q h W L : ℝ)
    (hd : 0 ≤ d) (hℓ : 0 ≤ ℓ) (hW : 0 < W) (hW1 : 1 ≤ W)
    (hL : 1 ≤ L) (hWm : W ≤ m) (hWq : W ≤ q)
    (hdm : d*m ≤ h) (hℓm : ℓ ≤ 64*m)
    (hmh : m*W ≤ h) (hqh : q*W ≤ h) :
    (2*(2*d+1)/q+1)*(2*ℓ+4*q*L) ≤ 1024*h*L/W := by
  have hm : 0 < m := hW.trans_le hWm
  have hq : 0 < q := hW.trans_le hWq
  have hh : 0 ≤ h := (mul_nonneg hm.le hW.le).trans hmh
  have hq1 : 1 ≤ q := hW1.trans hWq
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hdW : d*W ≤ h := (mul_le_mul_of_nonneg_left hWm hd).trans hdm
  have hpoly : (4*d+2+q)*(2*ℓ+4*q*L)*W ≤ 1024*h*L*q := by
    calc
      _ ≤ (4*d+3*q)*(128*m+4*q*L)*W := by
        apply mul_le_mul_of_nonneg_right _ hW.le
        exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      _ = 512*(d*m)*W + 16*(d*W)*q*L + 384*(m*W)*q + 12*(q*W)*q*L := by ring
      _ ≤ 512*h*q*L + 16*h*q*L + 384*h*q*L + 12*h*q*L := by
        apply add_le_add
        · apply add_le_add
          · apply add_le_add
            · calc
                _ ≤ 512*h*q := by gcongr
                _ ≤ _ := le_mul_of_one_le_right (by positivity) hL
            · gcongr
          · calc
              _ ≤ 384*h*q := by gcongr
              _ ≤ _ := le_mul_of_one_le_right (by positivity) hL
        · gcongr
      _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hh hL0) hq.le]
  apply (le_div_iff₀ hW).mpr
  apply (mul_le_mul_iff_right₀ hq).mp
  calc
    _ = (4*d+2+q)*(2*ℓ+4*q*L)*W := by field_simp; ring
    _ ≤ _ := by nlinarith only [hpoly]

theorem local_energy_log_budget (d ℓ m q h L N U V E : ℝ)
    (hd : 0 ≤ d) (hℓ : 0 ≤ ℓ) (hh : 0 < h) (hL : 16 ≤ L)
    (hN : 0 ≤ N) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hWm : L^100 ≤ m) (hWq : L^100 ≤ q)
    (hdm : d*m ≤ h) (hℓm : ℓ ≤ 64*m)
    (hmh : m*L^100 ≤ h) (hqh : q*L^100 ≤ h)
    (hUV : U*V ≤ N*L^50)
    (hE : h^2/4*E ≤ U*(h*(2*(2*d+1)/q+1)*(2*ℓ+4*q*L))*V) :
    E ≤ N/L^40 := by
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hsave := rational_scale_saving d ℓ m q h (L^100) L hd hℓ
    (by positivity) (one_le_pow₀ hL1) hL1 hWm hWq hdm hℓm hmh hqh
  have hcoef : 4096*L^51 ≤ L^60 := by
    have hc : (4096:ℝ) ≤ L^9 := by
      exact (show (4096:ℝ) = 16^3 by norm_num).le.trans
        ((pow_le_pow_left₀ (by norm_num) hL 3).trans
          (pow_le_pow_right₀ hL1 (by norm_num)))
    calc
      _ ≤ L^9*L^51 := by gcongr
      _ = _ := by ring
  have hnum : N*L^50*h*(1024*h*L/L^100) ≤ (h^2/4)*(N/L^40) := by
    apply (mul_le_mul_iff_right₀ (show 0 < 4*L^100 by positivity)).mp
    have hpow : L^100 = L^40*L^60 := by ring
    calc
      _ = N*h^2*(4096*L^51) := by field_simp; ring
      _ ≤ N*h^2*L^60 := mul_le_mul_of_nonneg_left hcoef (by positivity)
      _ = _ := by rw [hpow]; field_simp
  have hb : h^2/4*E ≤ (h^2/4)*(N/L^40) := by
    calc
      _ ≤ U*(h*(2*(2*d+1)/q+1)*(2*ℓ+4*q*L))*V := hE
      _ = (U*V)*h*((2*(2*d+1)/q+1)*(2*ℓ+4*q*L)) := by ring
      _ ≤ (U*V)*h*(1024*h*L/L^100) :=
        mul_le_mul_of_nonneg_left hsave (by positivity)
      _ ≤ N*L^50*h*(1024*h*L/L^100) := by gcongr
      _ ≤ _ := hnum
  exact (mul_le_mul_iff_right₀ (show 0 < h^2/4 by positivity)).mp hb

end GoldbachBeaumontBilinear

namespace GoldbachBeaumontBilinear
noncomputable section
open Finset

theorem symmetric_weighted_sum_le {β : Type*} (t : Finset β)
    (f : β → ℝ) (K : β → β → ℝ)
    (hK : ∀ n ∈ t, ∀ k ∈ t, 0 ≤ K n k)
    (hsym : ∀ n ∈ t, ∀ k ∈ t, K n k = K k n) :
    (∑ n ∈ t, ∑ k ∈ t, f n * f k * K n k) ≤
      ∑ n ∈ t, f n ^ 2 * ∑ k ∈ t, K n k := by
  have hfirst : (∑ n ∈ t, ∑ k ∈ t, f n ^ 2 * K n k) =
      ∑ n ∈ t, f n ^ 2 * ∑ k ∈ t, K n k := by
    simp only [Finset.mul_sum]
  have hsecond : (∑ n ∈ t, ∑ k ∈ t, f k ^ 2 * K n k) =
      ∑ n ∈ t, f n ^ 2 * ∑ k ∈ t, K n k := by
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    apply Finset.sum_congr rfl
    intro k hk
    rw [hsym k hk n hn]
  calc
    _ ≤ ∑ n ∈ t, ∑ k ∈ t,
        (f n ^ 2 * K n k + f k ^ 2 * K n k) / 2 := by
      apply Finset.sum_le_sum
      intro n hn
      apply Finset.sum_le_sum
      intro k hk
      nlinarith [mul_nonneg (sq_nonneg (f n - f k)) (hK n hn k hk)]
    _ = ((∑ n ∈ t, ∑ k ∈ t, f n ^ 2 * K n k) +
        (∑ n ∈ t, ∑ k ∈ t, f k ^ 2 * K n k)) / 2 := by
      simp only [add_div, Finset.sum_div, Finset.sum_add_distrib]
    _ = _ := by rw [hfirst, hsecond]; ring

/-- Reversing a correlation conjugates it, hence preserves its norm. -/
theorem correlation_norm_symm {α β : Type*} (s : Finset α)
    (z : α → β → ℂ) (n k : β) :
    ‖∑ m ∈ s, z m n * (starRingEnd ℂ) (z m k)‖ =
      ‖∑ m ∈ s, z m k * (starRingEnd ℂ) (z m n)‖ := by
  have hc : (∑ m ∈ s, z m n * (starRingEnd ℂ) (z m k)) =
      (starRingEnd ℂ) (∑ m ∈ s, z m k * (starRingEnd ℂ) (z m n)) := by
    simp only [map_sum, map_mul, starRingEnd_self_apply]
    apply Finset.sum_congr rfl
    intro m hm
    ring
  rw [hc, Complex.norm_conj]

/-- Cauchy in the shorter multiplicative variable, before summing the
physical window locations. The correlation retains both indices. -/
theorem windows_energy_of_row {ι κ υ : Type*}
    (I : Finset ι) (K : Finset κ) (R : Finset υ)
    (a : ι → ℂ) (b : κ → ℂ) (z : υ → ι → κ → ℂ) (C : ℝ)
    (hrow : ∀ k ∈ K, (∑ l ∈ K,
      ‖∑ m ∈ I, ∑ u ∈ R, z u m k * conj (z u m l)‖) ≤ C) :
    (∑ u ∈ R, ‖∑ m ∈ I, a m * ∑ k ∈ K, b k*z u m k‖^2) ≤
      (∑ m ∈ I, ‖a m‖^2)*C*(∑ k ∈ K, ‖b k‖^2) := by
  classical
  let J := I ×ˢ R
  let Z (v : ι × υ) (k : κ) := z v.2 v.1 k
  let F (k l : κ) := ‖∑ v ∈ J, Z v k * conj (Z v l)‖
  have hrow' (k : κ) (hk : k ∈ K) : (∑ l ∈ K, F k l) ≤ C := by
    simpa only [F, J, Z, sum_product] using hrow k hk
  have hSchur := symmetric_weighted_sum_le K (fun k => ‖b k‖) F
    (fun _ _ _ _ => norm_nonneg _)
    (fun k _ l _ => correlation_norm_symm J Z k l)
  have hE : (∑ v ∈ J, ‖∑ k ∈ K, b k*Z v k‖^2) ≤
      C*(∑ k ∈ K, ‖b k‖^2) := by
    apply (energy_le_correlations J K b Z).trans
    apply hSchur.trans
    rw [mul_sum]
    apply sum_le_sum
    intro k hk
    simpa only [mul_comm] using
      mul_le_mul_of_nonneg_left (hrow' k hk) (sq_nonneg ‖b k‖)
  have hA : 0 ≤ ∑ m ∈ I, ‖a m‖^2 := sum_nonneg fun _ _ => sq_nonneg _
  calc
    _ ≤ ∑ u ∈ R, (∑ m ∈ I, ‖a m‖^2)*
        (∑ m ∈ I, ‖∑ k ∈ K, b k*z u m k‖^2) := by
      apply sum_le_sum
      intro u hu
      calc
        _ ≤ (∑ m ∈ I, ‖a m‖*‖∑ k ∈ K, b k*z u m k‖)^2 := by
          apply pow_le_pow_left₀ (norm_nonneg _)
          simpa only [norm_mul] using
            norm_sum_le I (fun m => a m*∑ k ∈ K, b k*z u m k)
        _ ≤ _ := sum_mul_sq_le_sq_mul_sq I _ _
    _ = (∑ m ∈ I, ‖a m‖^2)*(∑ v ∈ J, ‖∑ k ∈ K, b k*Z v k‖^2) := by
      rw [←mul_sum]
      congr 1
      dsimp only [J, Z]
      rw [sum_product, sum_comm]
    _ ≤ (∑ m ∈ I, ‖a m‖^2)*(C*(∑ k ∈ K, ‖b k‖^2)) :=
      mul_le_mul_of_nonneg_left hE hA
    _ = _ := by ring

def bilinearCoefficient (I K : Finset ℕ) (a b : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ m ∈ I, ∑ k ∈ K, if m*k=n then a m*b k else 0

def movingCoefficient (N h : ℕ) (c : ℕ → ℂ) (u : ℕ) : ℂ :=
  ∑ n ∈ (range (N+1)).filter (fun n => u+1-h ≤ n ∧ n ≤ u), c n

lemma bilinearCoefficient_sum (I K F : Finset ℕ) (a b w : ℕ → ℂ) :
    (∑ n ∈ F, bilinearCoefficient I K a b n * w n) =
      ∑ m ∈ I, ∑ k ∈ K, if m*k ∈ F then a m*b k*w (m*k) else 0 := by
  classical
  calc
    _ = ∑ n ∈ F, ∑ m ∈ I, ∑ k ∈ K,
        if m*k=n then a m*b k*w n else 0 := by
      simp only [bilinearCoefficient, sum_mul, ite_mul, zero_mul]
    _ = ∑ m ∈ I, ∑ k ∈ K, ∑ n ∈ F,
        if m*k=n then a m*b k*w n else 0 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro m hm
      rw [sum_comm]
    _ = _ := by
      apply sum_congr rfl
      intro m hm
      apply sum_congr rfl
      intro k hk
      simp only [sum_ite_eq]

theorem moving_bilinearCoefficient (N h u : ℕ) (I K : Finset ℕ)
    (a b : ℕ → ℂ) (α : ℝ) :
    movingCoefficient N h
      (fun n => bilinearCoefficient I K a b n * E (α*(n:ℝ))) u =
      ∑ m ∈ I, a m*∑ k ∈ K, b k*windowColumn N h α u m k := by
  unfold movingCoefficient
  rw [bilinearCoefficient_sum]
  apply sum_congr rfl
  intro m hm
  rw [mul_sum]
  apply sum_congr rfl
  intro k hk
  have he : (m*k ∈ (range (N+1)).filter (fun n => u+1-h ≤ n ∧ n ≤ u)) ↔
      m*k ≤ N ∧ m*k ≤ u ∧ u < m*k+h := by
    simp only [mem_filter, mem_range]
    omega
  rw [windowColumn]
  simp only [he]
  split_ifs
  · simp only [Nat.cast_mul, mul_assoc]
  · simp

/-- The exact finite moving mean of a hyperbolic bilinear polynomial. -/
theorem moving_bilinear_energy_of_row (N M H h : ℕ) (K : Finset ℕ)
    (a b : ℕ → ℂ) (α C : ℝ)
    (hrow : ∀ k ∈ K, (∑ l ∈ K,
      ‖∑ m ∈ Ico M (M+H), ∑ u ∈ range (N+h),
        windowColumn N h α u m k * conj (windowColumn N h α u m l)‖) ≤ C) :
    (∑ u ∈ range (N+h),
      ‖movingCoefficient N h
        (fun n => bilinearCoefficient (Ico M (M+H)) K a b n * E (α*(n:ℝ))) u‖^2) ≤
      (∑ m ∈ Ico M (M+H), ‖a m‖^2)*C*(∑ k ∈ K, ‖b k‖^2) := by
  simp_rw [moving_bilinearCoefficient]
  exact windows_energy_of_row (Ico M (M+H)) K (range (N+h)) a b
    (windowColumn N h α) C hrow


end
end GoldbachBeaumontBilinear

end

/- Source: BeaumontBilinearRationalBase.lean -/
section

/-! Local Fourier energy of an actual bilinear convolution. The two inputs
are the proved finite moving-window Gram calculation and the accepted
rational reciprocal-distance estimate. -/

open Finset MeasureTheory
open scoped BigOperators Interval ComplexConjugate
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open OAI.Problem337

namespace GoldbachBeaumontBilinear
noncomputable section

lemma E_eq_vaughan (x : ℝ) : E x = VaughanBilinear.phase x := rfl

lemma cap_eq_geometricBound (M : ℕ) (x : ℝ) :
    cap M x = VaughanBilinear.geometricBound M x := rfl

def rationalWindowScale (h M H q : ℕ) : ℝ :=
  (h:ℝ)*(2*((2*(h/M)+1:ℕ):ℝ)/q+1)*
    (2*(H:ℝ)+4*(q:ℝ)*(1+Real.log (2*(q:ℝ))))

theorem window_gram_rational_row (N M H h : ℕ) (hM : 0 < M)
    (K : Finset ℕ) (α : ℝ) (a : ℤ) (q : ℕ) (hq : 0 < q)
    (hcop : IsCoprime a (q:ℤ))
    (happrox : |α-(a:ℝ)/q| ≤ 1/(q:ℝ)^2) (k : ℕ) :
    (∑ l ∈ K, ‖∑ m ∈ Ico M (M+H), ∑ u ∈ range (N+h),
      windowColumn N h α u m k * conj (windowColumn N h α u m l)‖) ≤
      rationalWindowScale h M H q := by
  classical
  let S := K.filter (fun l => Nat.dist k l ≤ h/M)
  let F (l : ℕ) := ‖∑ m ∈ Ico M (M+H), ∑ u ∈ range (N+h),
    windowColumn N h α u m k * conj (windowColumn N h α u m l)‖
  have hsum : (∑ l ∈ S, F l) = ∑ l ∈ K, F l := by
    apply sum_subset (filter_subset _ _)
    intro l hl hls
    have hd : h/M < Nat.dist k l := by
      by_contra! h
      exact hls (mem_filter.mpr ⟨hl,h⟩)
    have hd' : h/M+1 ≤ Nat.dist k l := hd
    have hfar : h ≤ M*Nat.dist k l :=
      (Nat.lt_mul_div_succ h hM).le.trans (Nat.mul_le_mul_left M hd')
    dsimp only [F]
    rw [window_gram_zero_of_far N M H h k l α hfar, norm_zero]
  have hspan (l : ℕ) (hl : l ∈ S) :
      (l:ℤ) ∈ Ico ((k:ℤ)-(h/M:ℕ))
        (((k:ℤ)-(h/M:ℕ))+((2*(h/M)+1:ℕ):ℤ)) := by
    have hd := (mem_filter.mp hl).2
    have hlo := Nat.dist_tri_left k l
    have hhi := Nat.dist_tri_left' k l
    apply mem_Ico.mpr
    constructor <;> omega
  have hcap := VaughanBilinear.sum_geometricBound_difference_le
    α a q hq hcop happrox H S (fun l : ℕ => (l:ℤ))
    ((k:ℤ)-(h/M:ℕ)) (2*(h/M)+1) hspan
    (by intro l hl j hj he; dsimp only at he; exact_mod_cast he) (k:ℤ)
  simp only [Int.cast_sub, Int.cast_natCast, ←cap_eq_geometricBound] at hcap
  change (∑ l ∈ K, F l) ≤ _
  rw [←hsum]
  calc
    _ ≤ ∑ l ∈ S, (h:ℝ)*cap H (α*((k:ℝ)-(l:ℝ))) :=
      sum_le_sum (fun l _ => window_gram_bound N M H h k l α)
    _ = (h:ℝ)*(∑ l ∈ S, cap H (α*((k:ℝ)-(l:ℝ)))) := (mul_sum ..).symm
    _ ≤ (h:ℝ)*((2*((2*(h/M)+1:ℕ):ℝ)/q+1)*
        (2*(H:ℝ)+4*(q:ℝ)*(1+Real.log (2*(q:ℝ))))) :=
      mul_le_mul_of_nonneg_left hcap (Nat.cast_nonneg h)
    _ = _ := by unfold rationalWindowScale; ring

theorem moving_bilinear_rational_energy (N M H h : ℕ) (hM : 0 < M)
    (K : Finset ℕ) (c b : ℕ → ℂ) (α : ℝ) (a : ℤ) (q : ℕ) (hq : 0 < q)
    (hcop : IsCoprime a (q:ℤ))
    (happrox : |α-(a:ℝ)/q| ≤ 1/(q:ℝ)^2) :
    (∑ u ∈ range (N+h),
      ‖movingCoefficient N h
        (fun n => bilinearCoefficient (Ico M (M+H)) K c b n * E (α*(n:ℝ))) u‖^2) ≤
      (∑ m ∈ Ico M (M+H), ‖c m‖^2)*rationalWindowScale h M H q*
        (∑ k ∈ K, ‖b k‖^2) :=
  moving_bilinear_energy_of_row N M H h K c b α _
    (fun k _ => window_gram_rational_row N M H h hM K α a q hq hcop happrox k)

lemma moving_eq_gallagher (N h u : ℕ) (b : ℕ → ℂ) :
    GoldbachWindow.moving (N+1) h b u = movingCoefficient N h b u :=
  GoldbachWindow.moving_eq_sum _ _ _ _

lemma moving_at_last_zero (N h : ℕ) (b : ℕ → ℂ) :
    movingCoefficient N h b (N+h) = 0 := by
  unfold movingCoefficient
  have he : (range (N+1)).filter (fun n => N+h+1-h ≤ n ∧ n ≤ N+h) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro n hn
    have hnN := mem_range.mp hn
    omega
  rw [he,sum_empty]

theorem local_bilinear_rational_energy (N M H h : ℕ) (hM : 0 < M) (hh : 0 < h)
    (K : Finset ℕ) (c b : ℕ → ℂ) (α δ : ℝ) (hδ : 0 ≤ δ)
    (hwidth : 6*(h:ℝ)*δ ≤ 1)
    (a : ℤ) (q : ℕ) (hq : 0 < q) (hcop : IsCoprime a (q:ℤ))
    (happrox : |α-(a:ℝ)/q| ≤ 1/(q:ℝ)^2) :
    (h:ℝ)^2/4 *
      (∫ t in (-δ)..δ, ‖GoldbachWindow.poly (N+1)
        (fun n => bilinearCoefficient (Ico M (M+H)) K c b n * E (α*(n:ℝ))) t‖^2) ≤
      (∑ m ∈ Ico M (M+H), ‖c m‖^2)*rationalWindowScale h M H q*
        (∑ k ∈ K, ‖b k‖^2) := by
  have hg := GoldbachWindow.low_frequency_le (N+1) h
    (fun n => bilinearCoefficient (Ico M (M+H)) K c b n * E (α*(n:ℝ))) δ hh hδ hwidth
  simp_rw [moving_eq_gallagher] at hg
  have he : N+1+h = (N+h)+1 := by omega
  rw [he,sum_range_succ,moving_at_last_zero,norm_zero,zero_pow (by decide),add_zero] at hg
  exact hg.trans (moving_bilinear_rational_energy N M H h hM K c b α a q hq hcop happrox)



end
end GoldbachBeaumontBilinear
end

/- Source: BeaumontHighTypeII.lean -/
section


open Finset MeasureTheory
open scoped BigOperators Interval
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux

namespace GoldbachBeaumontHigh
noncomputable section
open GoldbachBeaumontBilinear

def prefixPoly (N : ℕ) (c : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ n ∈ range (N+1), c n * E (t*(n:ℝ))

lemma prefixPoly_cont (N : ℕ) (c : ℕ → ℂ) : Continuous (prefixPoly N c) := by
  unfold prefixPoly E
  fun_prop

lemma prefixPoly_shift (N : ℕ) (c : ℕ → ℂ) (α t : ℝ) :
    prefixPoly N c (α+t) =
      GoldbachWindow.poly (N+1) (fun n => c n*E (α*(n:ℝ))) t := by
  unfold prefixPoly GoldbachWindow.poly
  apply sum_congr rfl
  intro n hn
  change c n*E ((α+t)*(n:ℝ)) = c n*E (α*(n:ℝ))*E ((n:ℝ)*t)
  rw [show (α+t)*(n:ℝ) = α*(n:ℝ)+(n:ℝ)*t by ring, E_add]
  ring

/-- Passing from the centered Gallagher integral to one entire mesh cell. -/
lemma prefix_cell_le_centered (N : ℕ) (c : ℕ → ℂ) (α δ : ℝ) (hδ : 0 ≤ δ) :
    (∫ t in α..(α+δ), ‖prefixPoly N c t‖^2) ≤
      ∫ t in (-δ)..δ,
        ‖GoldbachWindow.poly (N+1) (fun n => c n*E (α*(n:ℝ))) t‖^2 := by
  have ht := intervalIntegral.integral_comp_add_left
    (fun t => ‖prefixPoly N c t‖^2) (a:=0) (b:=δ) α
  simp only [add_zero] at ht
  rw [←ht]
  simp_rw [prefixPoly_shift]
  apply intervalIntegral.integral_mono_interval (by linarith) hδ le_rfl
    (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
  have hc : Continuous (fun t =>
      ‖GoldbachWindow.poly (N+1) (fun n => c n*E (α*(n:ℝ))) t‖^2) := by
    unfold GoldbachWindow.poly GoldbachFourthMoment.phase
    fun_prop
  exact hc.intervalIntegrable _ _

/-- Uniform local Type II saving with the actual finite convolution coefficients.
The cutoffs in the polynomial may be smaller than the master energy budget N. -/
theorem bilinear_cell_log_saving (K : Finset ℕ) (c b : ℕ → ℂ)
    (Ncut M J h q : ℕ) (α δ g Z : ℝ)
    (hM : 0<M) (hh : 0<h) (hq : 0<q)
    (hδ : 0≤δ) (hwidth : 6*(h:ℝ)*δ≤1)
    (a : ℤ) (hcop : IsCoprime a (q:ℤ))
    (happrox : |α-(a:ℝ)/q|≤1/(q:ℝ)^2)
    (hg : 16≤g) (hZ : 0≤Z)
    (hgm : g^100≤(M:ℝ)) (hgq : g^100≤(q:ℝ))
    (hJ : (J:ℝ)≤64*(M:ℝ))
    (hmg : (M:ℝ)*g^100≤h) (hqg : (q:ℝ)*g^100≤h)
    (hlog : 1+Real.log (2*(q:ℝ))≤g)
    (hcoeff : (∑ m ∈ Ico M (M+J), ‖c m‖^2)*
      (∑ k ∈ K, ‖b k‖^2) ≤ Z*g^50) :
    (∫ t in α..(α+δ), ‖prefixPoly Ncut
      (bilinearCoefficient (Ico M (M+J)) K c b) t‖^2) ≤ Z/g^40 := by
  let U : ℝ := ∑ m ∈ Ico M (M+J), ‖c m‖^2
  let V : ℝ := ∑ k ∈ K, ‖b k‖^2
  let ec : ℝ := ∫ t in (-δ)..δ, ‖GoldbachWindow.poly (Ncut+1)
    (fun n => bilinearCoefficient (Ico M (M+J)) K c b n * E (α*(n:ℝ))) t‖^2
  have hU : 0≤U := sum_nonneg (fun _ _ => sq_nonneg _)
  have hV : 0≤V := sum_nonneg (fun _ _ => sq_nonneg _)
  have he := local_bilinear_rational_energy Ncut M J h hM hh K c b α δ hδ
    hwidth a q hq hcop happrox
  have he' : (h:ℝ)^2/4*ec ≤
      U*((h:ℝ)*(2*(2*(h/M:ℕ)+1)/(q:ℝ)+1)*(2*(J:ℝ)+4*(q:ℝ)*g))*V := by
    apply he.trans
    dsimp only [rationalWindowScale,U,V]
    push_cast
    gcongr
  have hdm : ((h/M:ℕ):ℝ)*(M:ℝ)≤h := by
    exact_mod_cast Nat.div_mul_le_self h M
  have hs := local_energy_log_budget ((h/M:ℕ):ℝ) J M q h g Z U V ec
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by exact_mod_cast hh) hg hZ hU hV
    hgm hgq hdm hJ hmg hqg hcoeff he'
  exact (prefix_cell_le_centered Ncut _ α δ hδ).trans hs

lemma norm_sub_sq_le (z w : ℂ) : ‖z-w‖^2≤2*‖z‖^2+2*‖w‖^2 := by
  have hn := norm_sub_le z w
  have hp := pow_le_pow_left₀ (norm_nonneg _) hn 2
  nlinarith [sq_nonneg (‖z‖-‖w‖)]

lemma prefix_prime_eq (n : ℕ) (t : ℝ) :
    prefixPoly n (fun k => (GoldbachMajorArc.primeWeight k:ℂ)) t =
      GoldbachMajorArc.primeSum n t := by
  unfold prefixPoly GoldbachMajorArc.primeSum
  apply sum_congr rfl
  intro k hk
  change _ * E (t*(k:ℝ)) = _ * E ((k:ℝ)*t)
  rw [mul_comm t (k:ℝ)]

/-- The elementary prime-power correction, uniform in every shorter initial segment. -/
theorem mangoldt_prime_error (N n : ℕ) (hN : 1≤N) (hnN : n≤N) (t : ℝ) :
    ‖prefixPoly n (fun k => (ArithmeticFunction.vonMangoldt k:ℂ)) t -
      GoldbachMajorArc.primeSum n t‖ ≤ 2*Real.sqrt N*Real.log N := by
  by_cases hn0 : n=0
  · subst n
    simp [prefixPoly,GoldbachMajorArc.primeSum,GoldbachMajorArc.primeWeight]
    positivity
  have hn : 1≤n := by omega
  have hnon (k : ℕ) : 0≤ArithmeticFunction.vonMangoldt k-GoldbachMajorArc.primeWeight k := by
    by_cases hk : k.Prime <;>
      simp [GoldbachMajorArc.primeWeight,hk,ArithmeticFunction.vonMangoldt_apply_prime]
  have he : prefixPoly n (fun k => (ArithmeticFunction.vonMangoldt k:ℂ)) t -
      GoldbachMajorArc.primeSum n t =
      ∑ k ∈ range (n+1), ((ArithmeticFunction.vonMangoldt k-
        GoldbachMajorArc.primeWeight k:ℝ):ℂ)*E (t*(k:ℝ)) := by
    rw [←prefix_prime_eq]
    simp only [prefixPoly,←sum_sub_distrib,Complex.ofReal_sub,sub_mul]
  rw [he]
  calc
    _ ≤ ∑ k ∈ range (n+1),
        ‖((ArithmeticFunction.vonMangoldt k-GoldbachMajorArc.primeWeight k:ℝ):ℂ)*E (t*(k:ℝ))‖ :=
      norm_sum_le _ _
    _ = ∑ k ∈ range (n+1),
        (ArithmeticFunction.vonMangoldt k-GoldbachMajorArc.primeWeight k) := by
      simp only [norm_mul,E,Complex.norm_exp_ofReal_mul_I,mul_one,
        Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hnon _)]
    _ = Chebyshev.psi n-Chebyshev.theta n := by
      rw [Nat.range_succ_eq_Icc_zero,←Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le n)]
      simp [Chebyshev.psi,Chebyshev.theta,GoldbachMajorArc.primeWeight,
        sum_filter,sum_sub_distrib]
    _ ≤ 2*Real.sqrt n*Real.log n := Chebyshev.psi_sub_theta_le (by exact_mod_cast hn)
    _ ≤ 2*Real.sqrt N*Real.log N := by
      have hl := Real.log_le_log (show (0:ℝ)<n by exact_mod_cast (by omega : 0<n))
        (show (n:ℝ)≤N by exact_mod_cast hnN)
      have hs := Real.sqrt_le_sqrt (show (n:ℝ)≤N by exact_mod_cast hnN)
      gcongr

/-- Turning the actual Mangoldt initial segment estimate into a prime initial segment estimate. -/
theorem prime_cell_of_mangoldt (N n H : ℕ) (α g : ℝ)
    (hN : 1≤N) (hnN : n≤N) (hH : 0<H) (hg : 16≤g)
    (hlog : Real.log N≤g) (hlarge : 4*g^12≤H)
    (henergy : (∫ t in α..(α+1/(H:ℝ)),
      ‖prefixPoly n (fun k => (ArithmeticFunction.vonMangoldt k:ℂ)) t‖^2)≤(N:ℝ)/g^10) :
    (∫ t in α..(α+1/(H:ℝ)), ‖GoldbachMajorArc.primeSum n t‖^2)≤4*(N:ℝ)/g^10 := by
  have hgr : 0<g := by linarith
  have hHr : 0<(H:ℝ) := by exact_mod_cast hH
  have hNr : 0≤(N:ℝ) := Nat.cast_nonneg N
  have hln : 0≤Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hcorr : (1/(H:ℝ))*(4*(N:ℝ)*(Real.log N)^2) ≤ (N:ℝ)/g^10 := by
    have hlog2 := pow_le_pow_left₀ hln hlog 2
    apply (le_div_iff₀ (show 0<g^10 by positivity)).mpr
    rw [show (1/(H:ℝ))*(4*(N:ℝ)*(Real.log N)^2)*g^10 =
      (4*(N:ℝ)*(Real.log N)^2*g^10)/(H:ℝ) by ring]
    apply (div_le_iff₀ hHr).mpr
    have hm := mul_le_mul_of_nonneg_left hlarge hNr
    calc
      _ = 4*(N:ℝ)*(Real.log N)^2*g^10 := by ring
      _ ≤ 4*(N:ℝ)*g^2*g^10 := by gcongr
      _ = (N:ℝ)*(4*g^12) := by ring
      _ ≤ _ := hm
  have hcont : Continuous (fun t => ‖prefixPoly n
      (fun k => (ArithmeticFunction.vonMangoldt k:ℂ)) t‖^2) := (prefixPoly_cont ..).norm.pow 2
  have hpc : Continuous (fun t => ‖GoldbachMajorArc.primeSum n t‖^2) := by
    unfold GoldbachMajorArc.primeSum GoldbachMajorArc.phase
    fun_prop
  have hpoint (t : ℝ) : ‖GoldbachMajorArc.primeSum n t‖^2≤
      2*‖prefixPoly n (fun k => (ArithmeticFunction.vonMangoldt k:ℂ)) t‖^2+
        2*(4*(N:ℝ)*(Real.log N)^2) := by
    let z := prefixPoly n (fun k => (ArithmeticFunction.vonMangoldt k:ℂ)) t
    have he := mangoldt_prime_error N n hN hnN t
    have he2 := pow_le_pow_left₀ (norm_nonneg _) he 2
    have hs := Real.sq_sqrt hNr
    have hp := norm_sub_sq_le z (z-GoldbachMajorArc.primeSum n t)
    simp only [sub_sub_cancel] at hp
    dsimp only [z] at hp
    nlinarith
  calc
    _ ≤ ∫ t in α..(α+1/(H:ℝ)),
        2*‖prefixPoly n (fun k => (ArithmeticFunction.vonMangoldt k:ℂ)) t‖^2+
          2*(4*(N:ℝ)*(Real.log N)^2) := by
      apply intervalIntegral.integral_mono_on (by linarith [one_div_pos.mpr hHr]) (hpc.intervalIntegrable _ _)
        ((continuous_const.mul hcont |>.add continuous_const).intervalIntegrable _ _)
      exact fun t _ => hpoint t
    _ = 2*(∫ t in α..(α+1/(H:ℝ)),
        ‖prefixPoly n (fun k => (ArithmeticFunction.vonMangoldt k:ℂ)) t‖^2)+
          2*((1/(H:ℝ))*(4*(N:ℝ)*(Real.log N)^2)) := by
      have hc2 : IntervalIntegrable (fun t => 2*‖prefixPoly n
          (fun k => (ArithmeticFunction.vonMangoldt k:ℂ)) t‖^2) volume α (α+1/(H:ℝ)) :=
        (hcont.const_mul 2).intervalIntegrable _ _
      have hcc : IntervalIntegrable (fun _ : ℝ => 2*(4*(N:ℝ)*(Real.log N)^2)) volume
          α (α+1/(H:ℝ)) := intervalIntegrable_const
      rw [intervalIntegral.integral_add hc2 hcc,intervalIntegral.integral_const_mul]
      simp only [intervalIntegral.integral_const,smul_eq_mul]
      ring
    _ ≤ 2*((N:ℝ)/g^10)+2*((N:ℝ)/g^10) := by gcongr
    _ = _ := by ring


/-- The actual central prime band inherits the high-denominator cell saving. -/
theorem band_cell_of_mangoldt (N L D H : ℕ) (α g : ℝ)
    (hN : 1≤N) (hupper : L+D+1≤N) (hH : 0<H) (hg : 16≤g)
    (hlog : Real.log N≤g) (hlarge : 4*g^12≤H)
    (henergy : ∀ n≤N, (∫ t in α..(α+1/(H:ℝ)),
      ‖prefixPoly n (fun k => (ArithmeticFunction.vonMangoldt k:ℂ)) t‖^2)≤(N:ℝ)/g^10) :
    (∫ t in α..(α+1/(H:ℝ)), ‖BulkCircle.S L D t‖^2)≤(N:ℝ)/g^3 := by
  have hg0 : 0<g := by linarith
  have hg1 : 1≤g := by linarith
  have hHr : 0<(H:ℝ) := by exact_mod_cast hH
  have hL : L≤N := by omega
  have htop := prime_cell_of_mangoldt N (L+D+1) H α g hN hupper hH hg hlog hlarge
    (henergy (L+D+1) hupper)
  have hbottom := prime_cell_of_mangoldt N L H α g hN hL hH hg hlog hlarge
    (henergy L hL)
  have hp (n : ℕ) : Continuous (fun t => ‖GoldbachMajorArc.primeSum n t‖^2) := by
    unfold GoldbachMajorArc.primeSum GoldbachMajorArc.phase
    fun_prop
  have hs : Continuous (fun t => ‖BulkCircle.S L D t‖^2) := by
    unfold BulkCircle.S GoldbachMajorArc.primeSum GoldbachMajorArc.phase
    fun_prop
  have he : (∫ t in α..(α+1/(H:ℝ)), ‖BulkCircle.S L D t‖^2)≤16*(N:ℝ)/g^10 := by
    calc
      _ ≤ ∫ t in α..(α+1/(H:ℝ)),
          2*‖GoldbachMajorArc.primeSum (L+D+1) t‖^2+
            2*‖GoldbachMajorArc.primeSum L t‖^2 := by
        apply intervalIntegral.integral_mono_on (by linarith [one_div_pos.mpr hHr])
          (hs.intervalIntegrable _ _) (((hp _).const_mul 2 |>.add ((hp _).const_mul 2)).intervalIntegrable _ _)
        intro t ht
        exact norm_sub_sq_le _ _
      _ = 2*(∫ t in α..(α+1/(H:ℝ)), ‖GoldbachMajorArc.primeSum (L+D+1) t‖^2)+
          2*(∫ t in α..(α+1/(H:ℝ)), ‖GoldbachMajorArc.primeSum L t‖^2) := by
        rw [intervalIntegral.integral_add
          (((hp (L+D+1)).const_mul 2).intervalIntegrable _ _)
          (((hp L).const_mul 2).intervalIntegrable _ _)]
        simp only [intervalIntegral.integral_const_mul]
      _ ≤ 2*(4*(N:ℝ)/g^10)+2*(4*(N:ℝ)/g^10) := by gcongr
      _ = _ := by ring
  have hbig : (16:ℝ)≤g^7 :=
    hg.trans (le_self_pow₀ hg1 (by decide : 7≠0))
  apply he.trans
  have hr : (16:ℝ)/g^7≤1 := (div_le_one (by positivity)).2 hbig
  calc
    _ = ((16:ℝ)/g^7)*((N:ℝ)/g^3) := by field_simp <;> ring
    _ ≤ 1*((N:ℝ)/g^3) := mul_le_mul_of_nonneg_right hr (by positivity)
    _ = _ := one_mul _

lemma masked_cell_le (W : Set ℝ) (hW : MeasurableSet W) (S : ℝ → ℂ)
    (hS : Continuous S) (a b : ℝ) (hab : a≤b) :
    (∫ t in a..b, W.indicator (fun u => ‖S u‖^2) t)≤
      ∫ t in a..b, ‖S t‖^2 := by
  have hi := (hS.norm.pow 2).intervalIntegrable (μ:=volume) a b
  apply intervalIntegral.integral_mono_on hab
    (show IntervalIntegrable (W.indicator (fun u => ‖S u‖^2)) volume a b from
      ⟨hi.1.indicator hW,hi.2.indicator hW⟩) hi
  intro t ht
  by_cases hw : t∈W <;> simp [hw]

/-- Dirichlet approximation of an arbitrary mesh endpoint in the unit interval. -/
theorem endpoint_approximant (R : ℕ) (hR : 0<R) (α : ℝ)
    (hα : α∈Set.Icc (0:ℝ) 1) :
    ∃ q a : ℕ, 0<q ∧ q≤R ∧ a≤q ∧ a.Coprime q ∧
      |α-(a:ℝ)/q|≤1/((q:ℝ)*(R:ℝ)) := by
  obtain ⟨s,hs,hd⟩ := Real.exists_rat_abs_sub_le_and_den_le α hR
  have hdpos : (0:ℝ)<s.den := Nat.cast_pos.mpr s.pos
  have hRp : (0:ℝ)<R := Nat.cast_pos.mpr hR
  rw [Rat.cast_def,mul_comm ((R:ℝ)+1) (s.den:ℝ)] at hs
  have hclose : |α*s.den-s.num|<1 := by
    have h := mul_le_mul_of_nonneg_right hs hdpos.le
    rw [←abs_of_pos hdpos,←abs_mul,abs_of_pos hdpos] at h
    rw [sub_mul,div_mul_cancel₀ _ hdpos.ne'] at h
    refine h.trans_lt ?_
    rw [div_mul_eq_mul_div,one_mul,div_lt_one (by positivity)]
    nlinarith
  obtain ⟨hl,hu⟩ := abs_lt.mp hclose
  have hα0 : 0≤α*s.den := mul_nonneg hα.1 hdpos.le
  have hα1 : α*(s.den:ℝ)≤(s.den:ℝ) := by simpa using mul_le_mul_of_nonneg_right hα.2 hdpos.le
  have hnlo : (-1:ℤ)<s.num := by exact_mod_cast (show (-1:ℝ)<s.num by linarith)
  have hnhi : s.num<(s.den:ℤ)+1 := by exact_mod_cast (show (s.num:ℝ)<s.den+1 by linarith)
  have hcast : (s.num.natAbs:ℤ)=s.num := by
    rw [Int.natCast_natAbs,abs_of_nonneg (by omega)]
  have hcast' : (s.num.natAbs:ℝ)=s.num := by
    calc (s.num.natAbs:ℝ) = ((s.num.natAbs:ℤ):ℝ) := by simp
         _ = _ := congrArg (fun z : ℤ => (z:ℝ)) hcast
  have hle : s.num.natAbs≤ s.den := by
    exact_mod_cast (show (s.num.natAbs:ℤ)≤ s.den by omega)
  rw [←hcast'] at hs
  refine ⟨s.den,s.num.natAbs,s.pos,hd,hle,s.reduced,hs.trans ?_⟩
  apply one_div_le_one_div_of_le (by positivity)
  gcongr
  linarith

end
end GoldbachBeaumontHigh




end


/- Source: BeaumontSampling.lean -/
section

/-!
Sampling proof adapted, without its unrelated rational-window counting portion, from
CGandGameEngineLearner/goldbach-proofs, ThreeQuartersExceptionalDirichletWindows.lean
SHA256 62fd39f29df66b19ea3a98261ba8cd116652d68f13dc8488699abd2008fb55bb.
The original retains the source notice for Clrs17's accepted Parseval proof:
https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/138
commit 5ab2bcbb94ec2a8224686cc2cf35f1736f882a64. Apache-2.0.
-/

section
open scoped BigOperators ComplexConjugate

private noncomputable def parsevalPhase (t : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

namespace GoldbachBeaumontSampling

private theorem continuous_parseval :
    let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (w : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (w k:ℂ)*E ((k:ℝ)*t)); ∀ n w, intervalIntegral (fun t => ‖S n w t‖^2) (0:ℝ) 1 MeasureTheory.volume = Finset.sum (Finset.range (n+1)) (fun k => (w k)^2) := by
  dsimp only
  intro n w
  let T := Finset.range (n + 1)
  let S : ℝ → ℂ := fun t => ∑ k ∈ T, (w k : ℂ) * parsevalPhase ((k : ℝ) * t)
  let z : ℝ → ℂ := fun t => ∑ k ∈ T, ∑ j ∈ T,
    ((w k : ℂ) * (w j : ℂ)) * parsevalPhase (((j : ℝ) - (k : ℝ)) * t)
  change intervalIntegral (fun t => ‖S t‖ ^ 2) (0 : ℝ) 1 MeasureTheory.volume = _
  have hphase_mul : ∀ x y : ℝ, parsevalPhase (x + y) = parsevalPhase x * parsevalPhase y := by
    intro x y
    unfold parsevalPhase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hphase_cont : Continuous parsevalPhase := by
    unfold parsevalPhase
    fun_prop
  have hphase_exp : ∀ m : ℤ, Complex.exp (2 * (Real.pi : ℂ) * (m : ℂ) * Complex.I) = 1 := by
    intro m
    have h : 2 * (Real.pi : ℂ) * (m : ℂ) * Complex.I =
        (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
    rw [h, Complex.exp_int_mul_two_pi_mul_I]
  have hphase_one : ∀ m : ℤ, parsevalPhase (m : ℝ) = 1 := by
    intro m
    unfold parsevalPhase
    have h : (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) =
        2 * (Real.pi : ℂ) * (m : ℂ) * Complex.I := by
      push_cast
      ring
    rw [h, hphase_exp m]
  have hphase_conj : ∀ x : ℝ, conj (parsevalPhase x) = parsevalPhase (-x) := by
    intro x
    unfold parsevalPhase
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  have horth : ∀ m : ℤ, intervalIntegral (fun t : ℝ => parsevalPhase ((m : ℝ) * t))
      (0 : ℝ) 1 MeasureTheory.volume = if m = 0 then 1 else 0 := by
    intro m
    have hrewrite : intervalIntegral (fun t : ℝ => parsevalPhase ((m : ℝ) * t))
        (0 : ℝ) 1 MeasureTheory.volume =
        ∫ t in (0 : ℝ)..1, Complex.exp ((((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) * (t : ℂ)) := by
      refine intervalIntegral.integral_congr (fun t _ => ?_)
      unfold parsevalPhase
      congr 1
      push_cast
      ring
    rw [hrewrite]
    by_cases hm : m = 0
    · subst hm
      simp
    · have hmr : (m : ℝ) ≠ 0 := by
        intro hzero
        exact hm (by exact_mod_cast hzero)
      have h1 : (2 * Real.pi * (m : ℝ)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hmr
      have hc : (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) ≠ 0 := by
        have h2 : ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) ≠ 0 := by
          simpa [Complex.ofReal_eq_zero] using h1
        exact mul_ne_zero h2 Complex.I_ne_zero
      have hval : Complex.exp ((((2 * Real.pi * (m : ℝ) : ℝ) : ℂ)) * Complex.I) = 1 := by
        have hone := hphase_one m
        simpa only [parsevalPhase] using hone
      rw [integral_exp_mul_complex hc]
      simp [hphase_exp m, hm]
  have hint_single : ∀ (c : ℂ) (a : ℝ),
      IntervalIntegrable (fun t : ℝ => c * parsevalPhase (a * t)) MeasureTheory.volume (0 : ℝ) 1 := by
    intro c a
    exact (continuous_const.mul (hphase_cont.comp (by fun_prop))).intervalIntegrable (0 : ℝ) 1
  have hpoint : ∀ t : ℝ, (Complex.normSq (S t) : ℂ) = z t := by
    intro t
    rw [Complex.normSq_eq_conj_mul_self]
    dsimp only [S, z]
    rw [map_sum, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    apply Finset.sum_congr rfl
    intro j hj
    simp only [map_mul, Complex.conj_ofReal, hphase_conj]
    have hmul : parsevalPhase (-((k : ℝ) * t)) * parsevalPhase ((j : ℝ) * t) =
        parsevalPhase (((j : ℝ) - (k : ℝ)) * t) := by
      rw [← hphase_mul]
      congr 1
      ring
    calc
      ((w k : ℂ) * parsevalPhase (-((k : ℝ) * t))) *
          ((w j : ℂ) * parsevalPhase ((j : ℝ) * t)) =
          ((w k : ℂ) * (w j : ℂ)) *
            (parsevalPhase (-((k : ℝ) * t)) * parsevalPhase ((j : ℝ) * t)) := by ring
      _ = ((w k : ℂ) * (w j : ℂ)) * parsevalPhase (((j : ℝ) - (k : ℝ)) * t) := by
        rw [hmul]
  have hint_z : IntervalIntegrable z MeasureTheory.volume (0 : ℝ) 1 := by
    dsimp only [z]
    exact (continuous_finsetSum _ (fun k _ => continuous_finsetSum _
      (fun j _ => continuous_const.mul (hphase_cont.comp (by fun_prop))))).intervalIntegrable (0 : ℝ) 1
  have hmain : intervalIntegral z (0 : ℝ) 1 MeasureTheory.volume =
      ((∑ k ∈ T, (w k) ^ 2 : ℝ) : ℂ) := by
    dsimp only [z]
    have houter (k : ℕ) (hk : k ∈ T) : IntervalIntegrable (fun t : ℝ => ∑ j ∈ T,
        ((w k : ℂ) * (w j : ℂ)) * parsevalPhase (((j : ℝ) - (k : ℝ)) * t))
        MeasureTheory.volume (0 : ℝ) 1 := by
      exact (continuous_finsetSum _ (fun j _ => continuous_const.mul
        (hphase_cont.comp (by fun_prop)))).intervalIntegrable (0 : ℝ) 1
    rw [intervalIntegral.integral_finsetSum houter]
    have hstep : ∀ k ∈ T, intervalIntegral (fun t : ℝ => ∑ j ∈ T,
        ((w k : ℂ) * (w j : ℂ)) * parsevalPhase (((j : ℝ) - (k : ℝ)) * t))
        (0 : ℝ) 1 MeasureTheory.volume = ∑ j ∈ T,
        ((w k : ℂ) * (w j : ℂ)) * (if ((j : ℤ) - (k : ℤ)) = 0 then 1 else 0) := by
      intro k hk
      rw [intervalIntegral.integral_finsetSum (fun j _ =>
        hint_single ((w k : ℂ) * (w j : ℂ)) (((j : ℝ) - (k : ℝ))))]
      apply Finset.sum_congr rfl
      intro j hj
      rw [intervalIntegral.integral_const_mul]
      congr 1
      have hm : ((j : ℝ) - (k : ℝ)) = (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) := by
        push_cast
        ring
      simp_rw [hm]
      rw [horth]
    calc
      (∑ k ∈ T, intervalIntegral (fun t : ℝ => ∑ j ∈ T,
          ((w k : ℂ) * (w j : ℂ)) * parsevalPhase (((j : ℝ) - (k : ℝ)) * t))
          (0 : ℝ) 1 MeasureTheory.volume) =
          ∑ k ∈ T, ∑ j ∈ T, ((w k : ℂ) * (w j : ℂ)) *
            (if ((j : ℤ) - (k : ℤ)) = 0 then 1 else 0) := Finset.sum_congr rfl hstep
      _ = ((∑ k ∈ T, (w k) ^ 2 : ℝ) : ℂ) := by
        push_cast
        simp only [sub_eq_zero, Int.ofNat_inj]
        apply Finset.sum_congr rfl
        intro k hk
        simp [hk, pow_two]
  have hre : intervalIntegral (fun t => (z t).re) (0 : ℝ) 1 MeasureTheory.volume =
      (intervalIntegral z (0 : ℝ) 1 MeasureTheory.volume).re := by
    rw [intervalIntegral.intervalIntegral_eq_integral_uIoc,
      intervalIntegral.intervalIntegral_eq_integral_uIoc]
    simp only [show (0 : ℝ) ≤ 1 by norm_num, ite_true, one_smul]
    exact integral_re hint_z.def'
  calc
    intervalIntegral (fun t => ‖S t‖ ^ 2) (0 : ℝ) 1 MeasureTheory.volume =
        intervalIntegral (fun t => (z t).re) (0 : ℝ) 1 MeasureTheory.volume := by
      apply intervalIntegral.integral_congr
      intro t ht
      have hp := congrArg Complex.re (hpoint t)
      simpa only [Complex.ofReal_re, Complex.normSq_eq_norm_sq] using hp
    _ = (intervalIntegral z (0 : ℝ) 1 MeasureTheory.volume).re := hre
    _ = ∑ k ∈ T, (w k) ^ 2 := by rw [hmain]; exact Complex.ofReal_re _

end GoldbachBeaumontSampling
end

section
open Set Finset MeasureTheory Filter intervalIntegral
noncomputable section
namespace GoldbachBeaumontSampling

private theorem variation_on_cell {F D : ℝ → ℝ} (dF : ∀ x, HasDerivAt F (D x) x) (cD : Continuous D)
    {l r x y : ℝ} (hx : x ∈ Icc l r) (hy : y ∈ Icc l r) :
    F x ≤ F y + ∫ u in l..r, |D u| := by
  have step {a b : ℝ} (ha : l≤a) (hab : a≤b) (hb : b≤r) :
      |F b-F a| ≤ ∫ u in l..r, |D u| := by
    rw [← integral_eq_sub_of_hasDerivAt (fun t _ => dF t) (cD.intervalIntegrable ..)]
    exact (abs_integral_le_integral_abs hab).trans (integral_mono_interval ha hab hb
      (Filter.Eventually.of_forall (fun _ => abs_nonneg _)) (cD.abs.intervalIntegrable ..))
  rcases le_total y x with h|h
  · linarith [(le_abs_self (F x-F y)).trans (step hy.1 h hx.2)]
  · linarith [(neg_le_abs (F y-F x)).trans (step hx.1 h hy.2)]

private theorem scaled_cell {F D : ℝ → ℝ} (dF : ∀ x, HasDerivAt F (D x) x) (cD : Continuous D)
    {l r x : ℝ} (hx : x ∈ Icc l r) :
    (r-l)*F x ≤ (∫ u in l..r, F u) + (r-l)*(∫ u in l..r, |D u|) := by
  let V := ∫ u in l..r, |D u|
  have hF : Continuous F := continuous_iff_continuousAt.mpr (fun t => (dF t).continuousAt)
  have h := integral_mono_on (μ:=volume) (hx.1.trans hx.2) (f:=fun _ : ℝ => F x) (g:=fun y => F y+V)
    (continuous_const.intervalIntegrable ..) ((hF.add continuous_const).intervalIntegrable ..)
    (fun _ hy => variation_on_cell dF cD hx hy)
  rw [intervalIntegral.integral_const,intervalIntegral.integral_add (hF.intervalIntegrable ..) (continuous_const.intervalIntegrable ..),intervalIntegral.integral_const] at h
  exact h

/-- Sample anywhere in each of the n equal closed cells; the variation budget
is charged just once across the whole interval. -/
theorem sample_mesh {F D : ℝ → ℝ} (dF : ∀ x, HasDerivAt F (D x) x) (cD : Continuous D)
    {n : ℕ} (hn : 0<n) (t : ℕ→ℝ)
    (h : ∀ j<n, t j ∈ Icc ((j:ℝ)/n) (((j:ℝ)+1)/n)) :
    (∑ j ∈ range n,F (t j)) ≤ (n:ℝ)*(∫ x in (0:ℝ)..1,F x) + ∫ x in (0:ℝ)..1, |D x| := by
  have hn0 : (0:ℝ)<n := by exact_mod_cast hn
  let b := fun j : ℕ => (j:ℝ)/n
  have width (j : ℕ) : b (j+1)-b j = 1/(n:ℝ) := by dsimp [b];push_cast;ring
  have hF : Continuous F := continuous_iff_continuousAt.mpr (fun t => (dF t).continuousAt)
  have cell (j : ℕ) (hj : j∈range n) :
      F (t j) ≤ (n:ℝ)*(∫ x in (b j)..(b (j+1)), F x) + ∫ x in (b j)..(b (j+1)), |D x| := by
    have mem : t j ∈ Icc (b j) (b (j+1)) := by simpa [b] using h j (mem_range.mp hj)
    have z := scaled_cell dF cD mem
    rw [width] at z
    have zz := mul_le_mul_of_nonneg_left z hn0.le
    field_simp at zz
    linarith
  calc
    _ ≤ ∑ j ∈ range n, ((n:ℝ)*(∫ x in (b j)..(b (j+1)), F x) + ∫ x in (b j)..(b (j+1)), |D x|) :=
      sum_le_sum cell
    _ = _ := by
      rw [sum_add_distrib,←mul_sum,sum_integral_adjacent_intervals (fun _ _ => hF.intervalIntegrable ..),
        sum_integral_adjacent_intervals (fun _ _ => cD.abs.intervalIntegrable ..)]
      simp [b,hn0.ne']

end GoldbachBeaumontSampling
end
end

section
open Set Finset MeasureTheory intervalIntegral Complex
noncomputable section
namespace GoldbachBeaumontSampling

private def c : ℂ := (2*Real.pi:ℝ)*I
def wave (k : ℕ) (t : ℝ) : ℂ := Complex.exp (c * k * (t : ℂ))
def series (n : ℕ) (w : ℕ→ℝ) (t : ℝ) : ℂ := ∑ k ∈ range (n+1), (w k : ℂ)*wave k t

theorem wave_eq (k : ℕ) (t : ℝ) :
    wave k t = Complex.exp ((((2*Real.pi*((k:ℝ)*t):ℝ):ℂ))*I) := by
  unfold wave c
  apply congrArg Complex.exp
  push_cast
  ring

theorem energy (n : ℕ) (w : ℕ→ℝ) :
    (∫ t in (0:ℝ)..1, ‖series n w t‖^2) = ∑ k ∈ range (n+1), (w k)^2 := by
  simpa only [series,wave_eq] using continuous_parseval n w

private theorem wave_deriv (k : ℕ) (t : ℝ) :
    HasDerivAt (wave k) (wave k t * (c*k)) t := by
  let C := c*(k:ℂ)
  have hd := (Complex.hasDerivAt_exp (C*(t:ℂ))).comp (t:ℂ) ((hasDerivAt_id (t:ℂ)).const_mul C)
  change HasDerivAt (fun x : ℝ => Complex.exp (C*(x:ℂ))) (Complex.exp (C*(t:ℂ))*C) t
  simpa [C] using! hd.comp_ofReal

theorem series_deriv (n : ℕ) (w : ℕ→ℝ) (t : ℝ) :
    HasDerivAt (series n w) (c * series n (fun k => k*w k) t) t := by
  have h := HasDerivAt.fun_sum (u:=range (n+1)) (fun k _ => (wave_deriv k t).const_mul (w k:ℂ))
  apply h.congr_deriv
  unfold series
  rw [Finset.mul_sum]
  refine sum_congr rfl fun k _ => ?_
  push_cast
  ring

theorem series_cont (n : ℕ) (w : ℕ→ℝ) : Continuous (series n w) :=
  continuous_iff_continuousAt.mpr (fun t => (series_deriv n w t).continuousAt)

private theorem energy_deriv_abs (n : ℕ) (w : ℕ→ℝ) (hn : 0<n) :
    (∫ t in (0:ℝ)..1, |2 * inner ℝ (series n w t) (c*series n (fun k => k*w k) t)|) ≤
      (4*Real.pi)*(n:ℝ)*(∑ k ∈ range (n+1),(w k)^2) := by
  let F := series n w
  let G := series n (fun k => k*w k)
  have cF : Continuous F := series_cont ..
  have cG : Continuous G := series_cont ..
  have hn0 : (0:ℝ)<n := by exact_mod_cast hn
  have hc : ‖c‖ = 2*Real.pi := by simp [c]
  have major (t : ℝ) : |2 * inner ℝ (F t) (c*G t)| ≤
      (2*Real.pi)*((n:ℝ)*‖F t‖^2+(1/(n:ℝ))*‖G t‖^2) := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have hv := abs_real_inner_le_norm (F t) (c*G t)
    rw [norm_mul,hc] at hv
    have key : 2*‖F t‖*‖G t‖ ≤ (n:ℝ)*‖F t‖^2+(1/(n:ℝ))*‖G t‖^2 := by
      apply (mul_le_mul_iff_right₀ hn0).mp
      field_simp
      nlinarith [sq_nonneg ((n:ℝ)*‖F t‖-‖G t‖)]
    nlinarith only [hv,mul_le_mul_of_nonneg_left key (show (0:ℝ)≤Real.pi by positivity)]
  have ci : Continuous (fun t => |2 * inner ℝ (F t) (c*G t)|) := by fun_prop
  have cj : Continuous (fun t => (2*Real.pi)*((n:ℝ)*‖F t‖^2+(1/(n:ℝ))*‖G t‖^2)) := by fun_prop
  have ii := intervalIntegral.integral_mono (μ:=volume) (by norm_num : (0:ℝ)≤1)
    (ci.intervalIntegrable ..) (cj.intervalIntegrable ..) major
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add (by exact (continuous_const.mul (cF.norm.pow 2)).intervalIntegrable ..)
    (by exact (continuous_const.mul (cG.norm.pow 2)).intervalIntegrable ..),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at ii
  dsimp only [F,G] at ii
  rw [energy,energy] at ii
  have edge : (∑ k ∈ range (n+1), ((k:ℝ)*w k)^2) ≤ (n:ℝ)^2 * ∑ k ∈ range (n+1),(w k)^2 := by
    rw [Finset.mul_sum]
    refine sum_le_sum fun k hk => ?_
    have hk' : (k:ℝ) ≤ n := by exact_mod_cast (show k≤n by have := mem_range.mp hk;omega)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hk' 2) (sq_nonneg _)
  apply ii.trans
  have e := mul_le_mul_of_nonneg_left edge (show 0≤1/(n:ℝ) by positivity)
  have simpN : 1/(n:ℝ)*((n:ℝ)^2*(∑ k ∈ range (n+1),(w k)^2)) = n*(∑ k ∈ range (n+1),(w k)^2) := by field_simp
  rw [simpN] at e
  nlinarith only [mul_le_mul_of_nonneg_left e Real.pi_pos.le]

/-- A frequency polynomial may be sampled at an arbitrary point in every mesh
cell. The sample locations may depend on the coefficients. -/
theorem sample_series {n : ℕ} (hn : 0<n) (w : ℕ→ℝ) (t : ℕ→ℝ)
    (h : ∀ j<n,t j ∈ Icc ((j:ℝ)/n) (((j:ℝ)+1)/n)) :
    (∑ j ∈ range n, ‖series n w (t j)‖^2) ≤
      (1+4*Real.pi)*(n:ℝ)*(∑ k ∈ range (n+1),(w k)^2) := by
  have cF := series_cont n w
  have cG := series_cont n (fun k => k*w k)
  have ht := sample_mesh (fun x => (series_deriv n w x).norm_sq)
    (by fun_prop) hn t h
  rw [energy] at ht
  linarith only [ht,energy_deriv_abs n w hn]

end GoldbachBeaumontSampling
end
end

end

/- Source: BeaumontLocalBessel.lean -/
section

/-!
Local Fourier energy by weighted duality.  The mesh sampling estimate is the
accepted Sobolev argument in ThreeQuartersExceptionalDirichletWindows.  It is
applied to the *short frequency interval*, so its scale is the target window
length, rather than the length of the prime polynomial.
-/

open Finset MeasureTheory Set Complex
open scoped BigOperators

namespace GoldbachBeaumontLocalBessel

noncomputable section

def poly (N : ℕ) (a : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ k ∈ range (N+1), a k * GoldbachBeaumontSampling.wave k t

theorem poly_cont (N : ℕ) (a : ℕ → ℂ) : Continuous (poly N a) := by
  unfold poly GoldbachBeaumontSampling.wave
  fun_prop

theorem poly_decompose (N : ℕ) (a : ℕ → ℂ) (t : ℝ) :
    poly N a t = GoldbachBeaumontSampling.series N (fun k => (a k).re) t +
      Complex.I * GoldbachBeaumontSampling.series N (fun k => (a k).im) t := by
  unfold poly GoldbachBeaumontSampling.series
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [← Complex.re_add_im (a k)]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero,
    Complex.add_im, Complex.mul_im, zero_add, mul_one]
  ring

theorem poly_norm_sq_le (N : ℕ) (a : ℕ → ℂ) (t : ℝ) :
    ‖poly N a t‖ ^ 2 ≤
      2 * (‖GoldbachBeaumontSampling.series N (fun k => (a k).re) t‖ ^ 2 +
        ‖GoldbachBeaumontSampling.series N (fun k => (a k).im) t‖ ^ 2) := by
  rw [poly_decompose]
  have h := norm_add_le (GoldbachBeaumontSampling.series N (fun k => (a k).re) t)
    (Complex.I * GoldbachBeaumontSampling.series N (fun k => (a k).im) t)
  rw [norm_mul, Complex.norm_I, one_mul] at h
  have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖GoldbachBeaumontSampling.series N (fun k => (a k).re) t‖ -
    ‖GoldbachBeaumontSampling.series N (fun k => (a k).im) t‖)]

theorem sample_poly {N : ℕ} (hN : 0 < N) (a : ℕ → ℂ) (t : ℕ → ℝ)
    (ht : ∀ j < N, t j ∈ Icc ((j : ℝ)/N) (((j : ℝ)+1)/N)) :
    (∑ j ∈ range N, ‖poly N a (t j)‖ ^ 2) ≤
      2 * (1+4*Real.pi) * (N : ℝ) * ∑ k ∈ range (N+1), ‖a k‖ ^ 2 := by
  have hr := GoldbachBeaumontSampling.sample_series hN (fun k => (a k).re) t ht
  have hi := GoldbachBeaumontSampling.sample_series hN (fun k => (a k).im) t ht
  have hsum := Finset.sum_le_sum (s := range N) (fun j _ => poly_norm_sq_le N a (t j))
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  have hnorm : (∑ k ∈ range (N+1), (a k).re ^ 2) +
      (∑ k ∈ range (N+1), (a k).im ^ 2) =
      ∑ k ∈ range (N+1), ‖a k‖ ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simpa only [Complex.normSq_apply, pow_two] using (Complex.sq_norm (a k)).symm
  calc
    _ ≤ 2 * ((∑ j ∈ range N,
        ‖GoldbachBeaumontSampling.series N (fun k => (a k).re) (t j)‖ ^ 2) +
      (∑ j ∈ range N,
        ‖GoldbachBeaumontSampling.series N (fun k => (a k).im) (t j)‖ ^ 2)) := hsum
    _ ≤ 2 * ((1+4*Real.pi) * (N : ℝ) *
      (∑ k ∈ range (N+1), (a k).re ^ 2) +
      (1+4*Real.pi) * (N : ℝ) *
      (∑ k ∈ range (N+1), (a k).im ^ 2)) :=
      mul_le_mul_of_nonneg_left (add_le_add hr hi) (by norm_num)
    _ = _ := by rw [← mul_add, hnorm]; ring

/-- A nonnegative weight with mass at most E in every mesh cell acts on a
degree-N polynomial with norm at most an explicit constant times N E. -/
theorem weighted_poly_energy {N : ℕ} (hN : 0 < N) (a : ℕ → ℂ)
    (w : ℝ → ℝ) (E : ℝ) (hw : ∀ t, 0 ≤ w t) (hE : 0 ≤ E)
    (hwi : ∀ l r : ℝ, IntervalIntegrable w volume l r)
    (hloc : ∀ j < N, (∫ t in ((j : ℝ)/N)..(((j : ℝ)+1)/N), w t) ≤ E) :
    (∫ t in (0 : ℝ)..1, w t * ‖poly N a t‖ ^ 2) ≤
      E * (2 * (1+4*Real.pi) * (N : ℝ) * ∑ k ∈ range (N+1), ‖a k‖ ^ 2) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hp := (poly_cont N a).norm.pow 2
  have hmax (j : ℕ) : ∃ t ∈ Icc ((j : ℝ)/N) (((j : ℝ)+1)/N),
      ∀ u ∈ Icc ((j : ℝ)/N) (((j : ℝ)+1)/N),
        ‖poly N a u‖ ^ 2 ≤ ‖poly N a t‖ ^ 2 := by
    have hab : (j : ℝ)/N ≤ ((j : ℝ)+1)/N :=
      div_le_div_of_nonneg_right (by linarith) hNr.le
    obtain ⟨t, ht, hm⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr hab) hp.continuousOn
    exact ⟨t, ht, isMaxOn_iff.mp hm⟩
  choose t ht hbest using hmax
  have hi (l r : ℝ) : IntervalIntegrable (fun u => w u * ‖poly N a u‖ ^ 2)
      volume l r := (hwi l r).mul_continuousOn hp.continuousOn
  have hcell (j : ℕ) (hj : j ∈ range N) :
      (∫ u in ((j : ℝ)/N)..(((j : ℝ)+1)/N), w u * ‖poly N a u‖ ^ 2) ≤
      E * ‖poly N a (t j)‖ ^ 2 := by
    calc
      _ ≤ ∫ u in ((j : ℝ)/N)..(((j : ℝ)+1)/N), w u * ‖poly N a (t j)‖ ^ 2 := by
        apply intervalIntegral.integral_mono_on
          (div_le_div_of_nonneg_right (by linarith) hNr.le)
          (hi _ _) ((hwi _ _).mul_const _)
        intro u hu
        exact mul_le_mul_of_nonneg_left (hbest j u hu) (hw u)
      _ = (∫ u in ((j : ℝ)/N)..(((j : ℝ)+1)/N), w u) *
          ‖poly N a (t j)‖ ^ 2 := intervalIntegral.integral_mul_const _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (hloc j (mem_range.mp hj)) (sq_nonneg _)
  have hsplit : (∫ u in (0 : ℝ)..1, w u * ‖poly N a u‖ ^ 2) =
      ∑ j ∈ range N, ∫ u in ((j : ℝ)/N)..(((j : ℝ)+1)/N),
        w u * ‖poly N a u‖ ^ 2 := by
    have h := intervalIntegral.sum_integral_adjacent_intervals
      (a := fun j : ℕ => (j : ℝ)/N) (n := N) (fun _ _ => hi _ _)
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_div,
      div_self hNr.ne'] using h.symm
  rw [hsplit]
  refine (Finset.sum_le_sum hcell).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sample_poly hN a t (fun j _ => ht j)) hE

def coeff (f : ℝ → ℂ) (k : ℕ) : ℂ :=
  ∫ t in (0 : ℝ)..1, f t * (starRingEnd ℂ) (GoldbachBeaumontSampling.wave k t)

theorem coefficient_duality (N : ℕ) (f : ℝ → ℂ)
    (hf : IntervalIntegrable f volume 0 1) :
    (∫ t in (0 : ℝ)..1, f t * (starRingEnd ℂ) (poly N (coeff f) t)) =
      ((∑ k ∈ range (N+1), ‖coeff f k‖ ^ 2 : ℝ) : ℂ) := by
  have hw (k : ℕ) : Continuous (GoldbachBeaumontSampling.wave k) := by
    unfold GoldbachBeaumontSampling.wave
    fun_prop
  have hint (k : ℕ) : IntervalIntegrable
      (fun t => f t * (starRingEnd ℂ) (GoldbachBeaumontSampling.wave k t)) volume 0 1 :=
    hf.mul_continuousOn (Complex.continuous_conj.comp (hw k)).continuousOn
  have hpoint (t : ℝ) : f t * (starRingEnd ℂ) (poly N (coeff f) t) =
      ∑ k ∈ range (N+1), (starRingEnd ℂ) (coeff f k) *
        (f t * (starRingEnd ℂ) (GoldbachBeaumontSampling.wave k t)) := by
    simp only [poly, map_sum, map_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    ring
  simp_rw [hpoint]
  rw [intervalIntegral.integral_finsetSum
    (fun k _ => (hint k).const_mul ((starRingEnd ℂ) (coeff f k))), Complex.ofReal_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [intervalIntegral.integral_const_mul]
  change (starRingEnd ℂ) (coeff f k) * coeff f k = _
  rw [mul_comm, Complex.mul_conj']
  norm_cast

/-- The short-window Bessel estimate. It is valid for any integrable complex
function.  Only its absolute mass in cells of width 1/N is needed. -/
theorem local_bessel {N : ℕ} (hN : 0 < N) (f : ℝ → ℂ)
    (hf : ∀ l r : ℝ, IntervalIntegrable f volume l r)
    (E : ℝ) (hE : 0 < E)
    (hloc : ∀ j < N,
      (∫ t in ((j : ℝ)/N)..(((j : ℝ)+1)/N), ‖f t‖) ≤ E) :
    (∑ k ∈ range (N+1), ‖coeff f k‖ ^ 2) ≤
      (2 * (1+4*Real.pi) * (N : ℝ) * E) * (∫ t in (0 : ℝ)..1, ‖f t‖) := by
  let A : ℝ := ∑ k ∈ range (N+1), ‖coeff f k‖ ^ 2
  let D : ℝ := 2 * (1+4*Real.pi) * (N : ℝ) * E
  let T := poly N (coeff f)
  have hA : 0 ≤ A := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hD : 0 < D := by dsimp [D]; positivity
  have hTc : Continuous T := poly_cont ..
  have hw (l r : ℝ) : IntervalIntegrable (fun t => ‖f t‖) volume l r := (hf l r).norm
  have hwT : IntervalIntegrable (fun t => ‖f t‖ * ‖T t‖) volume 0 1 :=
    (hw 0 1).mul_continuousOn hTc.norm.continuousOn
  have hwT2 : IntervalIntegrable (fun t => ‖f t‖ * ‖T t‖ ^ 2) volume 0 1 :=
    (hw 0 1).mul_continuousOn (hTc.norm.pow 2).continuousOn
  have hfirst : A ≤ ∫ t in (0 : ℝ)..1, ‖f t‖ * ‖T t‖ := by
    have hd := coefficient_duality N f (hf 0 1)
    have he : ‖((A : ℝ) : ℂ)‖ = A := by simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hA]
    calc
      A = ‖((A : ℝ) : ℂ)‖ := he.symm
      _ = ‖∫ t in (0 : ℝ)..1, f t * (starRingEnd ℂ) (T t)‖ := by rw [hd]
      _ ≤ ∫ t in (0 : ℝ)..1, ‖f t * (starRingEnd ℂ) (T t)‖ :=
        intervalIntegral.norm_integral_le_integral_norm (by norm_num)
      _ = _ := by simp only [norm_mul, Complex.norm_conj]
  have hweighted : (∫ t in (0 : ℝ)..1, ‖f t‖ * ‖T t‖ ^ 2) ≤ D * A := by
    have h := weighted_poly_energy hN (coeff f) (fun t => ‖f t‖) E
      (fun _ => norm_nonneg _) hE.le hw hloc
    exact h.trans_eq (by dsimp [D,A]; ring)
  have hpoint (t : ℝ) : 2*D*(‖f t‖*‖T t‖) ≤
      D^2*‖f t‖ + ‖f t‖*‖T t‖^2 := by
    have h := mul_nonneg (norm_nonneg (f t)) (sq_nonneg (D-‖T t‖))
    nlinarith only [h]
  have hyoung := intervalIntegral.integral_mono (μ := volume)
    (by norm_num : (0 : ℝ) ≤ 1) (hwT.const_mul (2*D))
    (((hw 0 1).const_mul (D^2)).add hwT2) hpoint
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((hw 0 1).const_mul (D^2)) hwT2,
    intervalIntegral.integral_const_mul] at hyoung
  have h2 := mul_le_mul_of_nonneg_left hfirst (by positivity : 0 ≤ 2*D)
  have hfinal : D * A ≤ D * (D * (∫ t in (0 : ℝ)..1, ‖f t‖)) := by
    nlinarith only [h2, hyoung, hweighted]
  exact (mul_le_mul_iff_right₀ hD).mp hfinal

end
end GoldbachBeaumontLocalBessel


end

/- Source: BeaumontMaskedBessel.lean -/
section

open Finset MeasureTheory Set Complex
open scoped BigOperators

namespace GoldbachBeaumontLocalBessel
noncomputable section

theorem wave_norm (n : ℕ) (t : ℝ) : ‖GoldbachBeaumontSampling.wave n t‖ = 1 := by
  rw [GoldbachBeaumontSampling.wave_eq, Complex.norm_exp]
  simp

theorem wave_add (m n : ℕ) (t : ℝ) :
    GoldbachBeaumontSampling.wave (m+n) t =
      GoldbachBeaumontSampling.wave m t * GoldbachBeaumontSampling.wave n t := by
  unfold GoldbachBeaumontSampling.wave
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem conj_wave (n : ℕ) (t : ℝ) :
    (starRingEnd ℂ) (GoldbachBeaumontSampling.wave n t) =
      Complex.exp (((2*Real.pi*(-(n:ℝ)*t):ℝ):ℂ)*Complex.I) := by
  rw [GoldbachBeaumontSampling.wave_eq, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

def maskedCoeff (W : Set ℝ) (P : ℝ → ℂ) (n : ℕ) : ℂ :=
  ∫ t in (0 : ℝ)..1, W.indicator
    (fun u => P u * (starRingEnd ℂ) (GoldbachBeaumontSampling.wave n u)) t

def shiftedMask (W : Set ℝ) (P : ℝ → ℂ) (y : ℕ) (t : ℝ) : ℂ :=
  W.indicator P t * (starRingEnd ℂ) (GoldbachBeaumontSampling.wave y t)

theorem shiftedMask_norm (W : Set ℝ) (P : ℝ → ℂ) (y : ℕ) (t : ℝ) :
    ‖shiftedMask W P y t‖ = W.indicator (fun u => ‖P u‖) t := by
  simp only [shiftedMask, norm_mul, Complex.norm_conj, wave_norm, mul_one]
  by_cases ht : t ∈ W <;> simp [ht]

theorem coeff_shiftedMask (W : Set ℝ) (P : ℝ → ℂ) (y k : ℕ) :
    coeff (shiftedMask W P y) k = maskedCoeff W P (y+k) := by
  unfold coeff maskedCoeff
  apply intervalIntegral.integral_congr
  intro t _
  by_cases ht : t ∈ W
  · simp only [shiftedMask, Set.indicator_of_mem ht, wave_add, map_mul]
    ring
  · simp [shiftedMask, ht]

theorem shiftedMask_integrable (W : Set ℝ) (hW : MeasurableSet W)
    (P : ℝ → ℂ) (hP : Continuous P) (y : ℕ) (a b : ℝ) :
    IntervalIntegrable (shiftedMask W P y) volume a b := by
  have hi := hP.intervalIntegrable (μ := volume) a b
  have hm : IntervalIntegrable (W.indicator P) volume a b :=
    ⟨hi.1.indicator hW, hi.2.indicator hW⟩
  apply hm.mul_continuousOn
  apply Continuous.continuousOn
  unfold GoldbachBeaumontSampling.wave
  fun_prop

/-- A frequency window of length N is controlled by minor-arc energy on mesh
cells of length 1/N. The carrier phase y does not affect either norm. -/
theorem masked_window_bessel (N y : ℕ) (hN : 0 < N) (W : Set ℝ)
    (hW : MeasurableSet W) (P : ℝ → ℂ) (hP : Continuous P) (E : ℝ) (hE : 0 < E)
    (hloc : ∀ j < N,
      (∫ t in ((j : ℝ)/N)..(((j : ℝ)+1)/N), W.indicator (fun u => ‖P u‖) t) ≤ E) :
    (∑ n ∈ Finset.Icc y (y+N), ‖maskedCoeff W P n‖ ^ 2) ≤
      (2 * (1+4*Real.pi) * (N : ℝ) * E) *
        (∫ t in (0 : ℝ)..1, W.indicator (fun u => ‖P u‖) t) := by
  have h := local_bessel hN (shiftedMask W P y)
    (shiftedMask_integrable W hW P hP y) E hE (by
      simpa only [shiftedMask_norm] using hloc)
  simp only [shiftedMask_norm, coeff_shiftedMask] at h
  have hsum : (∑ n ∈ Finset.Icc y (y+N), ‖maskedCoeff W P n‖ ^ 2) =
      ∑ k ∈ Finset.range (N+1), ‖maskedCoeff W P (y+k)‖ ^ 2 := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    rw [show y + N + 1 - y = N + 1 by omega]
  rw [hsum]
  exact h

theorem masked_square_window_bessel (N y : ℕ) (hN : 0 < N) (W : Set ℝ)
    (hW : MeasurableSet W) (S : ℝ → ℂ) (hS : Continuous S) (E : ℝ) (hE : 0 < E)
    (hloc : ∀ j < N,
      (∫ t in ((j : ℝ)/N)..(((j : ℝ)+1)/N), W.indicator (fun u => ‖S u‖ ^ 2) t) ≤ E) :
    (∑ n ∈ Finset.Icc y (y+N), ‖maskedCoeff W (fun t => (S t)^2) n‖ ^ 2) ≤
      (2 * (1+4*Real.pi) * (N : ℝ) * E) *
        (∫ t in (0 : ℝ)..1, W.indicator (fun u => ‖S u‖ ^ 2) t) := by
  let P : ℝ → ℂ := fun t => (S t)^2
  have hnorm : (fun u => ‖P u‖) = (fun u => ‖S u‖^2) := by
    funext u
    exact norm_pow (S u) 2
  have hlocal : ∀ j < N,
      (∫ t in ((j : ℝ)/N)..(((j : ℝ)+1)/N), W.indicator (fun u => ‖P u‖) t) ≤ E := by
    rw [hnorm]
    exact hloc
  have h := masked_window_bessel N y hN W hW P (hS.pow 2) E hE hlocal
  rw [hnorm] at h
  exact h

end
end GoldbachBeaumontLocalBessel


end


/- Source: BeaumontHeathBrown.lean -/
section

/-!
Finite Heath--Brown identity and coefficient bounds adapted from
CGandGameEngineLearner/goldbach-proofs, ShortProgressionsMeanTheta.lean,
SHA256 15330d5abe787aaf6554ebf45c92afb4b1754d44e171332573907a7ea24013e7. The original proof attributes the finite identity to
D. Koukoulopoulos, Primes in short arithmetic progressions, arXiv:1405.6592.
The harmonic convolution proof retains its upstream Apache-2.0 notices below.
-/
section

open Finset ArithmeticFunction
open scoped ArithmeticFunction

namespace GoldbachBeaumontDivisor
private abbrev tau (k : ℕ) : ArithmeticFunction ℕ := ArithmeticFunction.zeta ^ k

/-- Every divisor of ab has a factorization into a divisor of a times one of b.
Counting all pairs only increases the sum. -/
private theorem divisor_product_cover (f : ℕ → ℕ) (a b : ℕ) :
    (∑ d ∈ (a*b).divisors, f d) ≤ ∑ u ∈ a.divisors, ∑ v ∈ b.divisors, f (u*v) := by
  classical
  let S := a.divisors ×ˢ b.divisors
  have hcov : (a*b).divisors ⊆ S.image (fun p : ℕ × ℕ => p.1*p.2) := by
    intro d hd
    obtain ⟨hd,hab⟩ := Nat.mem_divisors.mp hd
    obtain ⟨u,v,hu,hv,he⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    apply mem_image.mpr
    exact ⟨(u,v), mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hu,left_ne_zero_of_mul hab⟩,
      Nat.mem_divisors.mpr ⟨hv,right_ne_zero_of_mul hab⟩⟩, he.symm⟩
  calc _ ≤ ∑ d ∈ S.image (fun p : ℕ × ℕ => p.1*p.2), f d := sum_le_sum_of_subset hcov
       _ ≤ ∑ p ∈ S, f (p.1*p.2) := sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
       _ = _ := Finset.sum_product ..

private theorem tau_submul (k a b : ℕ) : tau k (a*b) ≤ tau k a * tau k b := by
  induction k generalizing a b with
  | zero =>
    by_cases ha : a = 1 <;> by_cases hb : b = 1 <;>
      simp [tau, ha, hb]
  | succ k ih =>
    simp only [tau, pow_succ, ArithmeticFunction.mul_zeta_apply]
    refine (divisor_product_cover _ a b).trans ?_
    rw [sum_mul_sum]
    exact sum_le_sum fun u _ => sum_le_sum fun v _ => ih u v

/-- The usual pointwise coefficient majorant τ_k(n)τ_m(n) ≤ τ_{km}(n),
including repeated prime factors. -/
theorem divisor_tuple_mul_le (k m n : ℕ) : tau k n * tau m n ≤ tau (k*m) n := by
  induction k generalizing n with
  | zero =>
    by_cases hn : n = 1
    · subst n
      have h : (tau m).IsMultiplicative := isMultiplicative_zeta.pow
      simp [h.map_one, tau]
    · simp [tau, hn]
  | succ k ih =>
    rw [Nat.succ_mul, tau, pow_succ, ArithmeticFunction.mul_apply, Finset.sum_mul]
    change _ ≤ (ArithmeticFunction.zeta^(k*m+m)) n
    rw [pow_add, ArithmeticFunction.mul_apply]
    refine sum_le_sum fun d hd => ?_
    obtain ⟨hprod,hn⟩ := Nat.mem_divisorsAntidiagonal.mp hd
    have hpos : d.2 ≠ 0 := by rintro h; simp [h] at hprod; omega
    simp only [ArithmeticFunction.zeta_apply_ne hpos, mul_one]
    calc
      _ ≤ tau k d.1 * (tau m d.1 * tau m d.2) := by
        apply Nat.mul_le_mul_left
        simpa only [hprod] using tau_submul m d.1 d.2
      _ = (tau k d.1 * tau m d.1) * tau m d.2 := (Nat.mul_assoc ..).symm
      _ ≤ _ := Nat.mul_le_mul_right _ (ih d.1)

/-- Finite convolution and harmonic-sum bounds adapted from OpenAI's
openai/math, OAI.NumberTheory.EgyptianFractions.DivisorTupleBounds (Apache-2.0),
revision 3344da59991ed94f9ba711217b29c1d760badfa6, via BinaryShiftShortMixedEnergy
in goldbach-proofs, 78cbbee038c13a0f164cbbd96639a17feccb3d87. -/
private lemma sum_divisorsAntidiagonal_le_rectangle (N : ℕ)
    (F : ℕ × ℕ → ℝ) (hF : ∀ x, 0 ≤ F x) :
    (∑ n ∈ Icc 1 N, ∑ x ∈ n.divisorsAntidiagonal, F x) ≤
      ∑ x ∈ Icc 1 N ×ˢ Icc 1 N, F x := by
  have hdisj : Set.PairwiseDisjoint (Icc 1 N : Finset ℕ)
      Nat.divisorsAntidiagonal := by
    intro n hn m hm hnm
    apply disjoint_left.mpr
    intro x hxn hxm
    exact hnm ((Nat.mem_divisorsAntidiagonal.mp hxn).1.symm.trans
      (Nat.mem_divisorsAntidiagonal.mp hxm).1)
  rw [← sum_biUnion hdisj]
  apply sum_le_sum_of_subset_of_nonneg
  · intro x hx
    obtain ⟨n, hn, hxn⟩ := mem_biUnion.mp hx
    obtain ⟨hprod, hn0⟩ := Nat.mem_divisorsAntidiagonal.mp hxn
    have ha : 0 < x.1 := by
      by_contra h
      have : x.1 = 0 := by omega
      simp [this] at hprod
      omega
    have hb : 0 < x.2 := by
      by_contra h
      have : x.2 = 0 := by omega
      simp [this] at hprod
      omega
    have haN : x.1 ≤ N := (Nat.le_of_dvd (by omega : 0 < n)
      ⟨x.2, hprod.symm⟩).trans (mem_Icc.mp hn).2
    have hbN : x.2 ≤ N := (Nat.le_of_dvd (by omega : 0 < n)
      ⟨x.1, by simpa [Nat.mul_comm] using hprod.symm⟩).trans (mem_Icc.mp hn).2
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨ha, haN⟩, mem_Icc.mpr ⟨hb, hbN⟩⟩
  · intro x hx hxnot
    exact hF x

/-- The harmonic norm on an initial interval is submultiplicative for
Dirichlet convolution of nonnegative arithmetic functions. -/
theorem harmonic_convolution_le (f g : ArithmeticFunction ℕ) (N : ℕ) :
    (∑ n ∈ Icc 1 N, ((f * g) n : ℝ) / n) ≤
      (∑ a ∈ Icc 1 N, (f a : ℝ) / a) *
      (∑ b ∈ Icc 1 N, (g b : ℝ) / b) := by
  calc
    _ = ∑ n ∈ Icc 1 N, ∑ x ∈ n.divisorsAntidiagonal,
        ((f x.1 : ℝ) / x.1) * ((g x.2 : ℝ) / x.2) := by
      apply sum_congr rfl
      intro n hn
      rw [ArithmeticFunction.mul_apply, Nat.cast_sum, sum_div]
      apply sum_congr rfl
      intro x hx
      have hp := (Nat.mem_divisorsAntidiagonal.mp hx).1
      rw [Nat.cast_mul, ← hp, Nat.cast_mul]
      ring
    _ ≤ ∑ x ∈ Icc 1 N ×ˢ Icc 1 N,
        ((f x.1 : ℝ) / x.1) * ((g x.2 : ℝ) / x.2) :=
      sum_divisorsAntidiagonal_le_rectangle N _ (by intro x; positivity)
    _ = _ := by rw [sum_product, sum_mul_sum]

lemma zeta_harmonic_sum (N : ℕ) :
    (∑ n ∈ Icc 1 N, (ArithmeticFunction.zeta n : ℝ) / n) =
      (harmonic N : ℝ) := by
  rw [harmonic_eq_sum_Icc, Rat.cast_sum]
  apply sum_congr rfl
  intro n hn
  have hn0 : n ≠ 0 := by have := (mem_Icc.mp hn).1; omega
  simp [ArithmeticFunction.zeta_apply_ne hn0]

/-- The harmonic sum over ordered `k`-factor tuples has at most the expected
`k` logarithmic factors. -/
theorem divisorTuple_harmonic_le (k N : ℕ) :
    (∑ n ∈ Icc 1 N, (tau k n : ℝ) / n) ≤
      (harmonic N : ℝ) ^ k := by
  induction k with
  | zero =>
    simp only [tau, pow_zero, ArithmeticFunction.one_apply]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_div, zero_div]
    by_cases hN : 1 ≤ N
    · simp [hN]
    · have : N = 0 := by omega
      simp [this]
  | succ k ih =>
    have h := harmonic_convolution_le (ArithmeticFunction.zeta ^ k)
      ArithmeticFunction.zeta N
    rw [zeta_harmonic_sum] at h
    calc
      _ ≤ (∑ n ∈ Icc 1 N, (tau k n : ℝ) / n) *
          (harmonic N : ℝ) := by simpa [tau, pow_succ] using h
      _ ≤ (harmonic N : ℝ) ^ k * (harmonic N : ℝ) :=
        mul_le_mul_of_nonneg_right ih (by rw [harmonic, Rat.cast_sum]; positivity)
      _ = _ := (pow_succ _ _).symm

/-- Weighted coefficient energy for the critical-line normalization in
Koukoulopoulos Lemma 3.2, for the entire range of real r ≥ 0. -/
theorem critical_divisor_energy (N m : ℕ) (r : ℝ) (hr : 0 ≤ r) (a : ℕ → ℂ)
    (ha : ∀ n ∈ Icc 1 N, ‖a n‖ ≤ ((ArithmeticFunction.zeta ^ m) n : ℝ) * (Real.log n)^r) :
    (∑ n ∈ Icc 1 N, ‖a n‖^2/(n:ℝ)) ≤
      ((Real.log N)^r)^2 * (1+Real.log N)^(m*m) := by
  have hn (n : ℕ) (h : n ∈ Icc 1 N) : 0 < (n:ℝ) := by exact_mod_cast (mem_Icc.mp h).1
  have hlog (n : ℕ) (h : n ∈ Icc 1 N) : 0 ≤ Real.log n :=
    Real.log_nonneg (by exact_mod_cast (mem_Icc.mp h).1)
  have hH : (0:ℝ) ≤ (harmonic N : ℝ) := by rw [harmonic, Rat.cast_sum]; positivity
  calc
    _ ≤ ∑ n ∈ Icc 1 N, ((Real.log N)^r)^2 * (((tau (m*m)) n : ℝ) / n) := by
      apply sum_le_sum
      intro n h
      have hh := pow_le_pow_left₀ (norm_nonneg _) (ha n h) 2
      rw [mul_pow] at hh
      have ht : ((tau m n : ℝ))^2 ≤ (tau (m*m) n : ℝ) := by
        exact_mod_cast (by simpa only [pow_two] using divisor_tuple_mul_le m m n :
          (tau m n)^2 ≤ tau (m*m) n)
      have hl := Real.rpow_le_rpow (hlog n h)
        (Real.log_le_log (hn n h) (by exact_mod_cast (mem_Icc.mp h).2 : (n:ℝ) ≤ N)) hr
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (hn n h).le
      refine hh.trans ?_
      rw [mul_comm (((Real.log N)^r)^2) _]
      exact mul_le_mul ht (pow_le_pow_left₀ (Real.rpow_nonneg (hlog n h) _) hl 2)
        (sq_nonneg _) (Nat.cast_nonneg _)
    _ = _ := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left ((divisorTuple_harmonic_le (m*m) N).trans
      (pow_le_pow_left₀ hH (harmonic_le_one_add_log N) _)) (sq_nonneg _)

end GoldbachBeaumontDivisor

end
section

/-!
# Finite Heath--Brown identity

The coefficient identity at the start of §4 of D. Koukoulopoulos,
*Primes in short arithmetic progressions* (arXiv:1405.6592), before any dyadic
or smooth splitting. A term indexed by `j` below has `2 * (j + 1)` factors.

The truncation convention agrees with `truncateArithmetic` in the local
`goldbach-short-progressions/lean/Conjectures/Goldbach/B13BilateralVaughanReduction.lean`.
-/

open Finset ArithmeticFunction
open scoped BigOperators ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace GoldbachBeaumontHeathBrown

noncomputable section


/-- Truncate the coefficients of an arithmetic function to `n ≤ H`. -/
def truncate (f : (ArithmeticFunction ℝ)) (H : ℕ) : (ArithmeticFunction ℝ) := ⟨fun n => if n ≤ H then f n else 0, by simp⟩

@[simp]
theorem truncate_apply (f : (ArithmeticFunction ℝ)) (H n : ℕ) : truncate f H n = if n ≤ H then f n else 0 :=
  rfl

private theorem convolution_vanishes_below {f g : (ArithmeticFunction ℝ)} {a b : ℕ}
    (hf : ∀ n < a, f n = 0) (hg : ∀ n < b, g n = 0) :
    ∀ n < a * b, (f * g) n = 0 := by
  intro n hn
  rw [ArithmeticFunction.mul_apply]
  apply Finset.sum_eq_zero
  intro p hp
  have hp' := (Nat.mem_divisorsAntidiagonal.mp hp).1
  by_cases ha : p.1 < a
  · rw [hf _ ha, zero_mul]
  · have hb : p.2 < b := by
      by_contra! h
      exact (not_le_of_gt hn) (hp' ▸ Nat.mul_le_mul (Nat.le_of_not_gt ha) h)
    rw [hg _ hb, mul_zero]

private theorem power_vanishes_below {f : (ArithmeticFunction ℝ)} {a : ℕ} (hf : ∀ n < a, f n = 0) (k : ℕ) :
    ∀ n < a ^ k, (f ^ k) n = 0 := by
  induction k with
  | zero =>
      intro n hn
      have hn' : n = 0 := by simpa using hn
      simp [hn']
  | succ k ih => simpa only [pow_succ] using convolution_vanishes_below ih hf

/-- The truncated (μ : ArithmeticFunction ℝ)öbius series inverts zeta below the first discarded index.
After taking `k` convolution powers the cutoff becomes `(H + 1)^k`. -/
theorem heathBrown_remainder_vanishes (H k n : ℕ) (hn : n < (H + 1) ^ k) :
    (Λ * (1 - truncate (μ : ArithmeticFunction ℝ) H * (ζ : ArithmeticFunction ℝ)) ^ k) n = 0 := by
  have hinv : (μ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ) = 1 := ArithmeticFunction.coe_moebius_mul_coe_zeta
  have heq : 1 - truncate (μ : ArithmeticFunction ℝ) H * (ζ : ArithmeticFunction ℝ) = ((μ : ArithmeticFunction ℝ) - truncate (μ : ArithmeticFunction ℝ) H) * (ζ : ArithmeticFunction ℝ) := by
    rw [sub_mul, hinv]
  have hcut : ∀ m < H + 1, ((μ : ArithmeticFunction ℝ) - truncate (μ : ArithmeticFunction ℝ) H) m = 0 := by
    intro m hm
    change (μ : ArithmeticFunction ℝ) m - truncate (μ : ArithmeticFunction ℝ) H m = 0
    simp [Nat.le_of_lt_succ hm]
  have hbase (f : (ArithmeticFunction ℝ)) : ∀ m < 1, f m = 0 := by
    intro m hm
    have hm' : m = 0 := by omega
    simp [hm']
  have herror : ∀ m < H + 1, (1 - truncate (μ : ArithmeticFunction ℝ) H * (ζ : ArithmeticFunction ℝ) : (ArithmeticFunction ℝ)) m = 0 := by
    rw [heq]
    simpa only [mul_one] using convolution_vanishes_below hcut (hbase (ζ : ArithmeticFunction ℝ))
  exact convolution_vanishes_below (hbase Λ) (power_vanishes_below herror k)
    n (by simpa using hn)

/-- The convolution product for the `(j+1)`-st term. -/
def block (H j : ℕ) : (ArithmeticFunction ℝ) := ArithmeticFunction.log * (ζ : ArithmeticFunction ℝ) ^ j * (truncate (μ : ArithmeticFunction ℝ) H) ^ (j + 1)

private theorem alternating_expansion (F : (ArithmeticFunction ℝ)) (k : ℕ) :
    1 - (1 - F) ^ k =
      ∑ j ∈ Finset.range k, ((-1 : (ArithmeticFunction ℝ)) ^ j * (k.choose (j + 1) : (ArithmeticFunction ℝ))) * F ^ (j + 1) := by
  rw [sub_eq_add_neg 1 F, add_comm 1 (-F), add_pow, Finset.sum_range_succ']
  simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one]
  rw [show 1 - ((∑ j ∈ Finset.range k, (-F) ^ (j + 1) * (k.choose (j + 1) : (ArithmeticFunction ℝ))) + 1) =
      -(∑ j ∈ Finset.range k, (-F) ^ (j + 1) * (k.choose (j + 1) : (ArithmeticFunction ℝ))) by abel,
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [neg_pow F (j + 1), pow_succ (-1 : (ArithmeticFunction ℝ)) j]
  ring

private theorem eval_sum {ι : Type*} (S : Finset ι) (f : ι → (ArithmeticFunction ℝ)) (n : ℕ) :
    (∑ i ∈ S, f i) n = ∑ i ∈ S, f i n := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih => simp [Finset.sum_insert hi, ih]

private theorem coefficient_apply (k j : ℕ) (f : (ArithmeticFunction ℝ)) (n : ℕ) :
    (((-1 : (ArithmeticFunction ℝ)) ^ j * (k.choose (j + 1) : (ArithmeticFunction ℝ))) * f) n =
      ((-1 : ℝ) ^ j * (k.choose (j + 1) : ℝ)) * f n := by
  have hcast (z : ℤ) (f : (ArithmeticFunction ℝ)) : ((z : (ArithmeticFunction ℝ)) * f) n = (z : ℝ) * f n := by
    rw [← zsmul_eq_mul, ← zsmul_eq_mul]
    rfl
  calc
    _ = (((( (-1 : ℤ) ^ j * (k.choose (j + 1) : ℤ)) : ℤ) : (ArithmeticFunction ℝ)) * f) n := by
      push_cast
      rfl
    _ = _ := by
      rw [hcast]
      push_cast
      rfl

/-- Heath--Brown's finite identity, valid at every `n < (H + 1)^k`, including
`n ≤ H^k` for `k > 0`. The untruncated factors are `log` and `j` copies of zeta. -/
theorem heathBrown_apply (H k n : ℕ) (hn : n < (H + 1) ^ k) :
    Λ n = ∑ j ∈ Finset.range k,
      ((-1 : ℝ) ^ j * (k.choose (j + 1) : ℝ)) * block H j n := by
  let F : (ArithmeticFunction ℝ) := truncate (μ : ArithmeticFunction ℝ) H * (ζ : ArithmeticFunction ℝ)
  have hzero : (Λ * (1 - F) ^ k) n = 0 := heathBrown_remainder_vanishes H k n hn
  have hfinite : Λ n = (Λ * (1 - (1 - F) ^ k)) n := by
    rw [mul_sub, mul_one]
    change Λ n = Λ n - (Λ * (1 - F) ^ k) n
    rw [hzero, sub_zero]
  rw [hfinite, alternating_expansion, Finset.mul_sum, eval_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [show Λ * (((-1 : (ArithmeticFunction ℝ)) ^ j * (k.choose (j + 1) : (ArithmeticFunction ℝ))) * F ^ (j + 1)) =
      ((-1 : (ArithmeticFunction ℝ)) ^ j * (k.choose (j + 1) : (ArithmeticFunction ℝ))) * (Λ * F ^ (j + 1)) by ring,
    coefficient_apply]
  have hblock : Λ * F ^ (j + 1) = block H j := by
    calc
      _ = (Λ * (ζ : ArithmeticFunction ℝ)) * (ζ : ArithmeticFunction ℝ) ^ j * (truncate (μ : ArithmeticFunction ℝ) H) ^ (j + 1) := by
        dsimp only [F]
        rw [mul_pow, pow_succ' (ζ : ArithmeticFunction ℝ)]
        ring
      _ = _ := by rw [ArithmeticFunction.vonMangoldt_mul_zeta]; rfl
  rw [hblock]

/-- The zero-based factor list before inserting smooth or dyadic cutoffs. -/
def factor (H j i : ℕ) : (ArithmeticFunction ℝ) := if i = 0 then ArithmeticFunction.log else if i < j + 1 then (ζ : ArithmeticFunction ℝ) else truncate (μ : ArithmeticFunction ℝ) H

/-- Exactly `j+1` non-(μ : ArithmeticFunction ℝ)öbius factors followed by `j+1` truncated (μ : ArithmeticFunction ℝ)öbius factors. -/
theorem block_eq_prod (H j : ℕ) :
    block H j = ∏ i ∈ Finset.range (2 * (j + 1)), factor H j i := by
  rw [two_mul, Finset.prod_range_add, Finset.prod_range_succ' (factor H j)]
  have hfirst : (∏ i ∈ Finset.range j, factor H j (i + 1)) = (ζ : ArithmeticFunction ℝ) ^ j := by
    calc
      _ = ∏ _i ∈ Finset.range j, (ζ : ArithmeticFunction ℝ) := by
        apply Finset.prod_congr rfl
        intro i hi
        have hil : i + 1 < j + 1 := Nat.succ_lt_succ (Finset.mem_range.mp hi)
        simp [factor, hil]
      _ = _ := by simp
  have hsecond : (∏ i ∈ Finset.range (j + 1), factor H j (j + 1 + i)) =
      (truncate (μ : ArithmeticFunction ℝ) H) ^ (j + 1) := by
    calc
      _ = ∏ _i ∈ Finset.range (j + 1), truncate (μ : ArithmeticFunction ℝ) H := by
        apply Finset.prod_congr rfl
        intro i _
        simp [factor, show ¬ (j + 1 + i < j + 1) by omega]
      _ = _ := by simp
  rw [hfirst, hsecond]
  simp [block, factor, mul_comm]

/-- Apply the coefficient formula to any finite collection of terms with a complex
weight. In particular the weight may be a Dirichlet character. -/
theorem heathBrown_weighted_sum (H k : ℕ) (S : Finset ℕ) (w : ℕ → ℂ)
    (hS : ∀ n ∈ S, n < (H + 1) ^ k) :
    (∑ n ∈ S, (Λ n : ℂ) * w n) =
      ∑ j ∈ Finset.range k, ((-1 : ℂ) ^ j * (k.choose (j + 1) : ℂ)) *
        ∑ n ∈ S, (block H j n : ℂ) * w n := by
  calc
    _ = ∑ n ∈ S, ∑ j ∈ Finset.range k,
        ((-1 : ℂ) ^ j * (k.choose (j + 1) : ℂ)) * (block H j n : ℂ) * w n := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [heathBrown_apply H k n (hS n hn)]
      push_cast
      rw [Finset.sum_mul]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _

/-- The cutoff in the paper is the floor of the real `k`-th root of the
coefficient range. -/
def rangeCutoff (X : ℝ) (k : ℕ) : ℕ := ⌊X ^ (1 / (k : ℝ))⌋₊

theorem lt_rangeCutoff_power {X : ℝ} (hX : 0 ≤ X) {k n : ℕ} (hk : 0 < k) (hn : (n : ℝ) ≤ X) :
    n < (rangeCutoff X k + 1) ^ k := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hroot : (X ^ (1 / (k : ℝ))) ^ k = X := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX, one_div_mul_cancel hk', Real.rpow_one]
  have hf : X ^ (1 / (k : ℝ)) < (rangeCutoff X k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hlt := pow_lt_pow_left₀ hf (Real.rpow_nonneg hX _) hk.ne'
  rw [hroot] at hlt
  exact_mod_cast hn.trans_lt hlt

/-- Coefficient form with the precise real root cutoff on the window `n ≤ X`. -/
theorem heathBrown_on_real_range {X : ℝ} (hX : 0 ≤ X) {k n : ℕ} (hk : 0 < k) (hn : (n : ℝ) ≤ X) :
    Λ n = ∑ j ∈ Finset.range k,
      ((-1 : ℝ) ^ j * (k.choose (j + 1) : ℝ)) *
        (∏ i ∈ Finset.range (2 * (j + 1)), factor (rangeCutoff X k) j i) n := by
  simp_rw [← block_eq_prod]
  exact heathBrown_apply _ _ _ (lt_rangeCutoff_power hX hk hn)

/-- A real interval `(y, z]` as a finite set of nonnegative integers. -/
def shortWindow (y z : ℝ) : Finset ℕ :=
  (Finset.range (⌊z⌋₊ + 1)).filter (fun n => y < (n : ℝ) ∧ (n : ℝ) ≤ z)

@[simp]
theorem mem_shortWindow {y z : ℝ} {n : ℕ} :
    n ∈ shortWindow y z ↔ y < (n : ℝ) ∧ (n : ℝ) ≤ z := by
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro h
    have hz : 0 ≤ z := (Nat.cast_nonneg n).trans h.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_floor_iff hz).2 h.2)), h⟩

/-- The character-twisted finite short-interval identity, with `X = 4*x`
in the application. The upper interval endpoint `z` must satisfy `z ≤ X`. -/
theorem heathBrown_short_window {X y z : ℝ} (hX : 0 ≤ X) (hz : z ≤ X)
    {k q : ℕ} (hk : 0 < k) (χ : DirichletCharacter ℂ q) :
    (∑ n ∈ shortWindow y z, (Λ n : ℂ) * χ (n : ZMod q)) =
      ∑ j ∈ Finset.range k, ((-1 : ℂ) ^ j * (k.choose (j + 1) : ℂ)) *
        ∑ n ∈ shortWindow y z,
          ((∏ i ∈ Finset.range (2 * (j + 1)), factor (rangeCutoff X k) j i) n : ℂ) *
            χ (n : ZMod q) := by
  simp_rw [← block_eq_prod]
  apply heathBrown_weighted_sum
  intro n hn
  exact lt_rangeCutoff_power hX hk ((mem_shortWindow.mp hn).2.trans hz)

private theorem convolution_pointwise_congr {X n : ℕ} {a b c d : (ArithmeticFunction ℝ)}
    (ha : ∀ m ≤ X, a m = c m) (hb : ∀ m ≤ X, b m = d m) (hn : n ≤ X) :
    (a * b) n = (c * d) n := by
  simp only [ArithmeticFunction.mul_apply]
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨hp', hn0⟩ := Nat.mem_divisorsAntidiagonal.mp hp
  have h1 : p.1 ∣ n := ⟨p.2, hp'.symm⟩
  have h2 : p.2 ∣ n := ⟨p.1, by simpa only [mul_comm] using hp'.symm⟩
  rw [ha _ ((Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) h1).trans hn),
    hb _ ((Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) h2).trans hn)]

private theorem product_pointwise_congr {ι : Type*} (S : Finset ι) {X : ℕ} {a b : ι → (ArithmeticFunction ℝ)}
    (h : ∀ i ∈ S, ∀ n ≤ X, a i n = b i n) :
    ∀ n ≤ X, (∏ i ∈ S, a i) n = (∏ i ∈ S, b i) n := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
      intro n hn
      simp only [Finset.prod_insert hi]
      exact convolution_pointwise_congr (h i (Finset.mem_insert_self i S))
        (ih fun t ht => h t (Finset.mem_insert_of_mem ht)) hn

/-- Finite localization of a convolution block. Only a partition on coefficients
up to `X` is required. This identity does not assert that a smooth dyadic
partition exists or bound the number of resulting boxes. -/
theorem block_apply_eq_sum_boxes {ι : Type*} (H j X n : ℕ) (hn : n ≤ X)
    (boxes : ℕ → Finset ι) (piece : ℕ → ι → (ArithmeticFunction ℝ))
    (hpiece : ∀ i ∈ Finset.range (2 * (j + 1)), ∀ m ≤ X,
      factor H j i m = (∑ b ∈ boxes i, piece i b) m) :
    let S := Finset.range (2 * (j + 1))
    block H j n = ∑ b ∈ S.pi boxes, (∏ i ∈ S.attach, piece i.1 (b i.1 i.2)) n := by
  dsimp only
  rw [block_eq_prod, product_pointwise_congr _ hpiece n hn, Finset.prod_sum, eval_sum]

end
end GoldbachBeaumontHeathBrown

end
section

namespace GoldbachBeaumontCoefficient

open scoped BigOperators

abbrev AF := ArithmeticFunction ℂ

private theorem convolution_support {f g : AF} {A B : ℕ}
    (hf : ∀ n > A, f n = 0) (hg : ∀ n > B, g n = 0) :
    ∀ n > A*B, (f*g) n = 0 := by
  intro n hn
  rw [ArithmeticFunction.mul_apply]
  refine Finset.sum_eq_zero fun p hp => ?_
  by_cases ha : A < p.1
  · rw [hf _ ha, zero_mul]
  by_cases hb : B < p.2
  · rw [hg _ hb, mul_zero]
  exact (not_lt_of_ge ((Nat.mem_divisorsAntidiagonal.mp hp).1 ▸
    Nat.mul_le_mul (le_of_not_gt ha) (le_of_not_gt hb))) hn |>.elim

theorem convolution_product_support {ι : Type*} (s : Finset ι) (N : ι → ℕ) (f : ι → AF)
    (hN : ∀ i ∈ s, ∀ n > N i, f i n = 0) :
    ∀ n > ∏ i ∈ s, N i, (∏ i ∈ s, f i) n = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro n hn
    rw [Finset.prod_empty] at hn ⊢
    exact ArithmeticFunction.one_apply_ne (Nat.ne_of_gt hn)
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact convolution_support (hN i (Finset.mem_insert_self _ _))
      (ih (fun j hj => hN j (Finset.mem_insert_of_mem hj)))

private theorem convolution_coeff {f g : AF} {a b d e : ℕ}
    (hf : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ ((ArithmeticFunction.zeta^a) n : ℝ) * (Real.log n)^d)
    (hg : ∀ n : ℕ, 1 ≤ n → ‖g n‖ ≤ ((ArithmeticFunction.zeta^b) n : ℝ) * (Real.log n)^e)
    (n : ℕ) : ‖(f*g) n‖ ≤ ((ArithmeticFunction.zeta^(a+b)) n : ℝ) * (Real.log n)^(d+e) := by
  simp only [pow_add ArithmeticFunction.zeta, ArithmeticFunction.mul_apply, Nat.cast_sum, Nat.cast_mul]
  calc
    ‖∑ p ∈ n.divisorsAntidiagonal, f p.1 * g p.2‖ ≤
        ∑ p ∈ n.divisorsAntidiagonal, ‖f p.1 * g p.2‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ n.divisorsAntidiagonal, (((ArithmeticFunction.zeta^a) p.1 : ℝ) *
        ((ArithmeticFunction.zeta^b) p.2 : ℝ)) * (Real.log n)^(d+e) := by
      refine Finset.sum_le_sum fun p hp => ?_
      obtain ⟨hm, hn⟩ := Nat.mem_divisorsAntidiagonal.mp hp
      have hp₁ : 0 < p.1 := Nat.pos_of_ne_zero (fun hp' => hn (by rw [← hm, hp', zero_mul]))
      have hp₂ : 0 < p.2 := Nat.pos_of_ne_zero (fun hp' => hn (by rw [← hm, hp', mul_zero]))
      have h₁ : 1 ≤ (p.1 : ℝ) := by exact_mod_cast hp₁
      have h₂ : 1 ≤ (p.2 : ℝ) := by exact_mod_cast hp₂
      have hm₁ : p.1 ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) ⟨p.2, hm.symm⟩
      have hm₂ : p.2 ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) ⟨p.1, by rw [← hm, mul_comm]⟩
      have hl₁ : Real.log (p.1 : ℝ) ≤ Real.log n := Real.log_le_log (by linarith) (by exact_mod_cast hm₁)
      have hl₂ : Real.log (p.2 : ℝ) ≤ Real.log n := Real.log_le_log (by linarith) (by exact_mod_cast hm₂)
      have hleft := (hf p.1 hp₁).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.log_nonneg h₁) hl₁ d) (Nat.cast_nonneg _))
      have hright := (hg p.2 hp₂).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.log_nonneg h₂) hl₂ e) (Nat.cast_nonneg _))
      rw [norm_mul, pow_add]
      exact (mul_le_mul hleft hright (norm_nonneg _) (by positivity)).trans_eq (by ring)
    _ = _ := by rw [Finset.sum_mul]

/-- The product of finitely many bounded/logarithmic coefficient sequences has
the expected divisor budget and the sum of their logarithmic exponents. -/
theorem convolution_product_coeff {ι : Type*} (s : Finset ι) (f : ι → AF) (d : ι → ℕ)
    (hf : ∀ i ∈ s, ∀ n : ℕ, 1 ≤ n → ‖f i n‖ ≤ (Real.log n)^d i) (n : ℕ) :
    ‖(∏ i ∈ s, f i) n‖ ≤ ((ArithmeticFunction.zeta^s.card) n : ℝ) *
      (Real.log n)^(∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty =>
    by_cases hn : n = 1 <;> simp [hn]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Finset.sum_insert hi, add_comm s.card]
    apply convolution_coeff _ (fun n _ => ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)) n)
    intro m hm
    simpa [ArithmeticFunction.zeta_apply_ne (Nat.ne_of_gt hm)] using
      hf i (Finset.mem_insert_self _ _) m hm

end GoldbachBeaumontCoefficient
end

namespace GoldbachBeaumontDivisor
open Finset
open scoped BigOperators

/-- Unweighted coefficient energy for an arbitrary bounded/logarithmic
Dirichlet-convolution block. -/
theorem divisor_energy (N m : ℕ) (r : ℝ) (hr : 0 ≤ r) (a : ℕ → ℂ)
    (ha : ∀ n ∈ Icc 1 N, ‖a n‖ ≤ ((ArithmeticFunction.zeta ^ m) n : ℝ) * (Real.log n)^r) :
    (∑ n ∈ Icc 1 N, ‖a n‖^2) ≤
      (N : ℝ) * (((Real.log N)^r)^2 * (1+Real.log N)^(m*m)) := by
  have hpoint (n : ℕ) (hn : n ∈ Icc 1 N) :
      ‖a n‖^2 ≤ (N : ℝ) * (‖a n‖^2/(n:ℝ)) := by
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (mem_Icc.mp hn).1
    calc
      _ = (n : ℝ) * (‖a n‖^2/(n:ℝ)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by exact_mod_cast (mem_Icc.mp hn).2 : (n : ℝ) ≤ N) (by positivity)
  calc
    _ ≤ ∑ n ∈ Icc 1 N, (N : ℝ) * (‖a n‖^2/(n:ℝ)) := sum_le_sum hpoint
    _ = (N : ℝ) * ∑ n ∈ Icc 1 N, ‖a n‖^2/(n:ℝ) := (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (critical_divisor_energy N m r hr a ha) (Nat.cast_nonneg _)
end GoldbachBeaumontDivisor






namespace GoldbachBeaumontGrouping
open Finset
open scoped BigOperators

/-- Greedy crossing of a product threshold. This is the finite combinatorial
step that creates a Type II block from factors each at most A. -/
theorem exists_subset_prod_between {ι : Type*} (s : Finset ι) (v : ι → ℝ)
    {A : ℝ} (hA : 1 ≤ A) (hv : ∀ i ∈ s, 0 ≤ v i ∧ v i ≤ A)
    (hprod : A ≤ ∏ i ∈ s, v i) :
    ∃ t ⊆ s, A ≤ ∏ i ∈ t, v i ∧ (∏ i ∈ t, v i) ≤ A^2 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have hAeq : A = 1 := le_antisymm (by simpa using hprod) hA
      exact ⟨∅, by simp, by simp [hAeq], by simp [hAeq]⟩
  | insert i s hi ih =>
      by_cases hs : A ≤ ∏ j ∈ s, v j
      · obtain ⟨t, hts, htlo, hthi⟩ := ih
          (fun j hj => hv j (mem_insert_of_mem hj)) hs
        exact ⟨t, hts.trans (subset_insert _ _), htlo, hthi⟩
      · refine ⟨insert i s, subset_rfl, hprod, ?_⟩
        rw [prod_insert hi, pow_two]
        exact mul_le_mul (hv i (mem_insert_self _ _)).2 (le_of_not_ge hs)
          (prod_nonneg (fun j hj => (hv j (mem_insert_of_mem hj)).1))
          (zero_le_one.trans hA)

/-- Either there is a factor grouping in [A,B], or the entire small-factor
product is below A and at most two factors remain. The parameters are abstract;
for the application A is a power of log X and B is sqrt X divided by that power. -/
theorem typeII_or_two_large {ι : Type*} (s : Finset ι) (v : ι → ℝ)
    {A B X : ℝ} (hA : 1 ≤ A) (hAB : A^2 ≤ B)
    (hv : ∀ i ∈ s, 1 ≤ v i) (hprod : (∏ i ∈ s, v i) ≤ X)
    (hcube : X < B^3) :
    (∃ t ⊆ s, A ≤ ∏ i ∈ t, v i ∧ (∏ i ∈ t, v i) ≤ B) ∨
      ((∏ i ∈ s.filter (fun i => v i < A), v i) < A ∧
        (s.filter (fun i => B < v i)).card ≤ 2 ∧
        ∀ i ∈ s, v i < A ∨ B < v i) := by
  classical
  by_cases hmid : ∃ t ⊆ s, A ≤ ∏ i ∈ t, v i ∧ (∏ i ∈ t, v i) ≤ B
  · exact Or.inl hmid
  right
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hB0 : 0 ≤ B := (sq_nonneg A).trans hAB
  have hgap (i : ι) (hi : i ∈ s) : v i < A ∨ B < v i := by
    by_cases hlo : v i < A
    · exact Or.inl hlo
    · right
      by_contra! hhi
      apply hmid
      exact ⟨{i}, singleton_subset_iff.mpr hi, by simpa using (le_of_not_gt hlo),
        by simpa using hhi⟩
  have hsmall : (∏ i ∈ s.filter (fun i => v i < A), v i) < A := by
    by_contra! h
    obtain ⟨t, hts, htlo, hthi⟩ := exists_subset_prod_between
      (s.filter (fun i => v i < A)) v hA (fun i hi =>
        ⟨zero_le_one.trans (hv i (mem_filter.mp hi).1), (mem_filter.mp hi).2.le⟩) h
    exact hmid ⟨t, hts.trans (filter_subset _ _), htlo, hthi.trans hAB⟩
  have hlarge : (s.filter (fun i => B < v i)).card ≤ 2 := by
    by_contra! h
    obtain ⟨t, hts, htcard⟩ := exists_subset_card_eq (by omega :
      3 ≤ (s.filter (fun i => B < v i)).card)
    have hts' : t ⊆ s := hts.trans (filter_subset _ _)
    have hp : B^3 ≤ ∏ i ∈ t, v i := by
      have h := prod_le_prod₀ (s := t) (f := fun _ => B) (g := v)
        (fun _ _ => hB0) (fun i hi => (mem_filter.mp (hts hi)).2.le)
      simpa [htcard] using h
    have hup : (∏ i ∈ t, v i) ≤ ∏ i ∈ s, v i :=
      prod_le_prod_of_subset_of_one_le₀ hts'
        (fun i hi => zero_le_one.trans (hv i (hts' hi))) (fun i hi _ => hv i hi)
    exact (not_le_of_gt hcube) (hp.trans (hup.trans hprod))
  exact ⟨hsmall, hlarge, hgap⟩

/-- A factor constrained by the short Möbius cutoff cannot be one of the
remaining large factors. -/
theorem large_factor_is_smooth {ι : Type*} (s : Finset ι) (v : ι → ℝ)
    (smooth : ι → Prop) {B : ℝ}
    (hcut : ∀ i ∈ s, ¬ smooth i → v i ≤ B) {i : ι}
    (hi : i ∈ s.filter (fun i => B < v i)) : smooth i := by
  classical
  by_contra h
  exact (not_le_of_gt (mem_filter.mp hi).2) (hcut i (mem_filter.mp hi).1 h)

end GoldbachBeaumontGrouping

end

/- Source: BeaumontSharpBoxes.lean -/
section

/-! Sharp dyadic boxes for the finite Heath--Brown identity. Every factor uses
[2^b,2^(b+1)); the Möbius factors retain their exact truncation cutoff. -/

namespace GoldbachBeaumontSharpBoxes
open Finset ArithmeticFunction GoldbachBeaumontHeathBrown
open scoped BigOperators Classical ArithmeticFunction.Moebius
noncomputable section

abbrev AF := ArithmeticFunction ℝ

def indices (X : ℕ) : Finset ℕ := range (Nat.log 2 X + 1)

def piece (f : AF) (b : ℕ) : AF :=
  ⟨fun n => if 2^b ≤ n ∧ n < 2^(b+1) then f n else 0, by
    have hp : 0 < (2 : ℕ)^b := pow_pos (by decide) _
    simp [show ¬ (2 : ℕ)^b ≤ 0 by omega]⟩

@[simp] theorem piece_apply (f : AF) (b n : ℕ) :
    piece f b n = if 2^b ≤ n ∧ n < 2^(b+1) then f n else 0 := rfl

private theorem eval_sum {ι : Type*} (s : Finset ι) (f : ι → AF) (n : ℕ) :
    (∑ i ∈ s, f i) n = ∑ i ∈ s, f i n := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [sum_insert hi, ih]

/-- Exact sharp partition including n=1 and all dyadic endpoints. -/
theorem piece_partition (X : ℕ) (f : AF) {n : ℕ} (hn : n ≤ X) :
    f n = (∑ b ∈ indices X, piece f b) n := by
  by_cases hn0 : n = 0
  · subst n
    simp
  have hj : Nat.log 2 n ∈ indices X := mem_range.mpr
    (Nat.lt_succ_of_le (Nat.log_mono_right hn))
  rw [eval_sum, sum_eq_single (Nat.log 2 n)]
  · simp [Nat.pow_log_le_self 2 hn0, Nat.lt_pow_succ_log_self (by decide : 1 < 2) n]
  · intro b hb hbj
    have hnot : ¬ (2^b ≤ n ∧ n < 2^(b+1)) := by
      intro hh
      exact hbj (Nat.log_eq_of_pow_le_of_lt_pow hh.1 hh.2).symm
    simp [hnot]
  · exact fun h => (h hj).elim

theorem piece_partition_supported (X : ℕ) (f : AF)
    (hf : ∀ n > X, f n = 0) : f = ∑ b ∈ indices X, piece f b := by
  ext n
  by_cases hn : n ≤ X
  · exact piece_partition X f hn
  · rw [eval_sum]
    simp [hf n (lt_of_not_ge hn)]

theorem piece_support {f : AF} {b n : ℕ} (h : piece f b n ≠ 0) :
    2^b ≤ n ∧ n < 2^(b+1) := by
  by_contra hh
  simp [hh] at h

def isMobius (j i : ℕ) : Bool := decide (j+1 ≤ i)
def slots (j : ℕ) : Finset ℕ := range (2*(j+1))
abbrev Choice (j : ℕ) := ∀ i ∈ slots j, ℕ

def choices (X H j : ℕ) : Finset (Choice j) :=
  (slots j).pi (fun i => indices (if isMobius j i then H else X))
def boxFactor (H j i b : ℕ) : AF := piece (factor H j i) b
def boxProduct (H j : ℕ) (b : Choice j) : AF :=
  ∏ i ∈ (slots j).attach, boxFactor H j i.1 (b i.1 i.2)

theorem factor_partition (X H j i : ℕ) {n : ℕ} (hn : n ≤ X) :
    factor H j i n =
      (∑ b ∈ indices (if isMobius j i then H else X), boxFactor H j i b) n := by
  by_cases hi : j+1 ≤ i
  · have hi0 : i ≠ 0 := by omega
    have hs : ∀ m > H, factor H j i m = 0 := by
      intro m hm
      simp [factor, hi0, not_lt.mpr hi, not_le.mpr hm]
    simpa [isMobius, hi, boxFactor] using
      congrArg (fun f : AF => f n) (piece_partition_supported H (factor H j i) hs)
  · simpa [isMobius, hi, boxFactor] using piece_partition X (factor H j i) hn

theorem block_partition (X H j : ℕ) {n : ℕ} (hn : n ≤ X) :
    block H j n = ∑ b ∈ choices X H j, boxProduct H j b n := by
  exact block_apply_eq_sum_boxes H j X n hn
    (fun i => indices (if isMobius j i then H else X)) (boxFactor H j)
    (fun i _ m hm => factor_partition X H j i hm)

theorem card_choices_le (X H j : ℕ) (hH : H ≤ X) :
    (choices X H j).card ≤ (Nat.log 2 X+1)^(2*(j+1)) := by
  unfold choices
  rw [card_pi]
  have hcap (i : ℕ) : (if isMobius j i then H else X) ≤ X := by
    split
    · exact hH
    · exact le_rfl
  calc
    _ ≤ ∏ i ∈ slots j, (Nat.log 2 X+1) := prod_le_prod fun i _ => by
      simp only [indices, card_range]
      exact Nat.add_le_add_right (Nat.log_mono_right (hcap i)) 1
    _ = _ := by simp [slots]

/-- The exact finite identity after sharp boxing; the complex weight is
arbitrary, so it includes additive characters and moving-window masks. -/
theorem heathBrown_weighted_sum_boxed (X H k : ℕ) (S : Finset ℕ) (w : ℕ → ℂ)
    (hS : ∀ n ∈ S, n ≤ X) (hX : X < (H+1)^k) :
    (∑ n ∈ S, (vonMangoldt n : ℂ)*w n) =
      ∑ j ∈ range k, ((-1 : ℂ)^j * (k.choose (j+1) : ℂ)) *
        ∑ b ∈ choices X H j, ∑ n ∈ S, (boxProduct H j b n : ℂ)*w n := by
  rw [heathBrown_weighted_sum H k S w (fun n hn => (hS n hn).trans_lt hX)]
  apply sum_congr rfl
  intro j hj
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro n hn
  rw [block_partition X H j (hS n hn)]
  push_cast
  rw [sum_mul]

/-- Each sharp box scale is at most its own coefficient cutoff. -/
theorem choice_lower_le {X H j : ℕ} {b : Choice j}
    (hb : b ∈ choices X H j) {i : ℕ} (hi : i ∈ slots j)
    (hcap : (if isMobius j i then H else X) ≠ 0) :
    2^(b i hi) ≤ (if isMobius j i then H else X) := by
  have hbi := mem_pi.mp hb i hi
  have hlo : b i hi ≤ Nat.log 2 (if isMobius j i then H else X) :=
    Nat.le_of_lt_succ (mem_range.mp hbi)
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) hlo).trans
    (Nat.pow_log_le_self 2 hcap)

private theorem convolution_coefficient_support {f g : ArithmeticFunction ℝ}
    {a b c d : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hf : ∀ k : ℕ, f k ≠ 0 → a ≤ (k : ℝ) ∧ (k : ℝ) ≤ b)
    (hg : ∀ k : ℕ, g k ≠ 0 → c ≤ (k : ℝ) ∧ (k : ℝ) ≤ d)
    {n : ℕ} (hn : (f * g) n ≠ 0) : a * c ≤ n ∧ (n : ℝ) ≤ b * d := by
  obtain ⟨p, hp, hv⟩ : ∃ p ∈ n.divisorsAntidiagonal, f p.1 * g p.2 ≠ 0 := by
    by_contra! h
    exact hn (by rw [ArithmeticFunction.mul_apply]; exact Finset.sum_eq_zero h)
  have hf' := hf p.1 (left_ne_zero_of_mul hv)
  have hg' := hg p.2 (right_ne_zero_of_mul hv)
  have heq : (p.1 : ℝ) * (p.2 : ℝ) = (n : ℝ) := by
    exact_mod_cast (Nat.mem_divisorsAntidiagonal.mp hp).1
  rw [← heq]
  exact ⟨mul_le_mul hf'.1 hg'.1 hc (Nat.cast_nonneg p.1),
    mul_le_mul hf'.2 hg'.2 (Nat.cast_nonneg p.2) (ha.trans (hf'.1.trans hf'.2))⟩

/-- A nonzero coefficient of a box is supported between the products of the
individual lower and upper endpoints. -/
theorem product_coefficient_support {ι : Type*} (I : Finset ι)
    (f : ι → ArithmeticFunction ℝ) (a b : ι → ℝ)
    (hpos : ∀ i ∈ I, 0 ≤ a i)
    (hf : ∀ i ∈ I, ∀ k : ℕ, f i k ≠ 0 → a i ≤ (k : ℝ) ∧ (k : ℝ) ≤ b i)
    {n : ℕ} (hn : (∏ i ∈ I, f i) n ≠ 0) :
    (∏ i ∈ I, a i) ≤ n ∧ (n : ℝ) ≤ ∏ i ∈ I, b i := by
  classical
  induction I using Finset.induction_on generalizing n with
  | empty =>
      have hn' : n = 1 := by
        by_contra h
        exact hn (by simp [h])
      simp [hn']
  | insert i I hi ih =>
      have he : ∀ t ∈ I, t ∈ insert i I := fun _ => Finset.mem_insert_of_mem
      simp only [Finset.prod_insert hi] at hn ⊢
      exact convolution_coefficient_support (hpos i (Finset.mem_insert_self i I))
        (Finset.prod_nonneg (fun t ht => hpos t (he t ht))) (hf i (Finset.mem_insert_self i I))
        (fun k hk => ih (fun t ht => hpos t (he t ht)) (fun t ht => hf t (he t ht)) hk) hn


/-- Exact support bounds for any subproduct of the sharp dyadic factors. -/
theorem subproduct_support {j H : ℕ} (b : Choice j) (t : Finset {i // i ∈ slots j})
    {n : ℕ} (hn : (∏ i ∈ t, boxFactor H j i.1 (b i.1 i.2)) n ≠ 0) :
    (∏ i ∈ t, ((2 : ℝ)^(b i.1 i.2))) ≤ n ∧
      (n : ℝ) ≤ ∏ i ∈ t, ((2 : ℝ)^(b i.1 i.2 + 1)) := by
  apply product_coefficient_support t _ _ _ (fun _ _ => by positivity) _ hn
  intro i hi k hk
  have h := piece_support (f := factor H j i.1) hk
  constructor
  · exact_mod_cast h.1
  · exact_mod_cast h.2.le

/-- A contributing box has product of upper dyadic lengths at most 2^(number of slots)
times the coefficient cap. This is the constant lost by grouping upper lengths. -/
theorem contributing_upper_product {j H : ℕ} (b : Choice j) {n : ℕ}
    (hn : boxProduct H j b n ≠ 0) :
    (∏ i ∈ (slots j).attach, ((2 : ℝ)^(b i.1 i.2 + 1))) ≤
      (2 : ℝ)^(2*(j+1)) * n := by
  have hs := subproduct_support b (slots j).attach hn
  simp_rw [pow_succ]
  rw [prod_mul_distrib, prod_const]
  rw [mul_comm]
  have hcard : ((slots j).attach).card = 2*(j+1) := by simp [slots]
  rw [hcard]
  exact mul_le_mul_of_nonneg_left hs.1 (by positivity)

/-- The sharp/logarithmic factors use exactly the indicated interval, with
no smooth weight. -/
theorem boxFactor_log (H j b n : ℕ) :
    boxFactor H j 0 b n =
      if 2^b ≤ n ∧ n < 2^(b+1) then Real.log n else 0 := by
  simp [boxFactor, factor, ArithmeticFunction.log_apply]

theorem boxFactor_zeta (H j i b n : ℕ) (hi : i ≠ 0) (hij : i < j+1)
    (hn : n ≠ 0) :
    boxFactor H j i b n = if 2^b ≤ n ∧ n < 2^(b+1) then 1 else 0 := by
  simp [boxFactor, factor, hi, hij, ArithmeticFunction.zeta_apply_ne hn]


/-- Real arithmetic coefficients as a complex arithmetic function. -/
def complexCoeffs (f : AF) : ArithmeticFunction ℂ :=
  ⟨fun n => (f n : ℂ), by simp⟩
@[simp] theorem complexCoeffs_apply (f : AF) (n : ℕ) :
    complexCoeffs f n = (f n : ℂ) := rfl

theorem complexCoeffs_prod {ι : Type*} (s : Finset ι) (f : ι → AF) :
    complexCoeffs (∏ i ∈ s, f i) = ∏ i ∈ s, complexCoeffs (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      ext n
      by_cases h : n = 1 <;> simp [h]
  | insert i s hi ih =>
      simp only [prod_insert hi, ← ih]
      ext n
      simp [ArithmeticFunction.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]

def logDegree (i : ℕ) : ℕ := if i = 0 then 1 else 0

theorem factor_coeff_bound (H j i b n : ℕ) (hn : 1 ≤ n) :
    ‖complexCoeffs (boxFactor H j i b) n‖ ≤ (Real.log n)^logDegree i := by
  rw [complexCoeffs_apply, Complex.norm_real, Real.norm_eq_abs, boxFactor, piece_apply]
  have hL := Real.log_nonneg (show 1 ≤ (n : ℝ) by exact_mod_cast hn)
  split
  · unfold factor logDegree
    split_ifs
    · simp [ArithmeticFunction.log_apply, abs_of_nonneg hL]
    · simp [ArithmeticFunction.zeta_apply_ne (Nat.ne_of_gt hn)]
    · rw [truncate_apply]
      split
      · simpa using (show |((μ n : ℤ) : ℝ)| ≤ 1 by exact_mod_cast (@abs_moebius_le_one n))
      · simp
  · simp only [abs_zero]
    exact pow_nonneg hL _

theorem subproduct_coeff_bound {j H : ℕ} (b : Choice j)
    (t : Finset {i // i ∈ slots j}) (n : ℕ) :
    ‖((∏ i ∈ t, boxFactor H j i.1 (b i.1 i.2)) n : ℂ)‖ ≤
      ((ArithmeticFunction.zeta^t.card) n : ℝ) *
        (Real.log n)^(∑ i ∈ t, logDegree i.1) := by
  change ‖complexCoeffs (∏ i ∈ t, boxFactor H j i.1 (b i.1 i.2)) n‖ ≤ _
  rw [complexCoeffs_prod]
  exact GoldbachBeaumontCoefficient.convolution_product_coeff t _ _
    (fun i _ n hn => factor_coeff_bound H j i.1 (b i.1 i.2) n hn) n

theorem subproduct_log_degree {j : ℕ} (t : Finset {i // i ∈ slots j})
    (ht : t ⊆ (slots j).attach) : (∑ i ∈ t, logDegree i.1) ≤ 1 := by
  have h := sum_le_sum_of_subset ht (f := fun i => logDegree i.1)
  have hwhole : (∑ i ∈ (slots j).attach, logDegree i.1) ≤ 1 := by
    rw [sum_attach]
    simp [logDegree, sum_ite_eq', slots]
  exact h.trans hwhole

/-- Exact L2 coefficient budget for any of the two grouped HB factors. -/
theorem subproduct_energy {j H : ℕ} (b : Choice j)
    (t : Finset {i // i ∈ slots j}) (M : ℕ) :
    (∑ n ∈ Icc 1 M, ‖((∏ i ∈ t, boxFactor H j i.1 (b i.1 i.2)) n : ℂ)‖^2) ≤
      (M : ℝ) * (((Real.log M)^(∑ i ∈ t, logDegree i.1))^2 *
        (1+Real.log M)^(t.card*t.card)) := by
  have h := GoldbachBeaumontDivisor.divisor_energy M t.card
    ((∑ i ∈ t, logDegree i.1 : ℕ) : ℝ) (Nat.cast_nonneg _)
    (fun n => ((∏ i ∈ t, boxFactor H j i.1 (b i.1 i.2)) n : ℂ)) (by
      intro n hn
      rw [Real.rpow_natCast]
      exact subproduct_coeff_bound b t n)
  simpa only [Real.rpow_natCast] using h

/-- A convenient uniform HB3 budget. It deliberately allows the full six-factor
moment exponent for either grouped coefficient sequence. -/
theorem subproduct_energy_log38 {j H : ℕ} (hj : j < 3) (b : Choice j)
    (t : Finset {i // i ∈ slots j}) (ht : t ⊆ (slots j).attach)
    {M : ℕ} (hM : 1 ≤ M) :
    (∑ n ∈ Icc 1 M, ‖((∏ i ∈ t, boxFactor H j i.1 (b i.1 i.2)) n : ℂ)‖^2) ≤
      (M : ℝ) * (1+Real.log M)^38 := by
  have he := subproduct_energy (H := H) b t M
  have hlog : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM)
  have hL : 1 ≤ 1+Real.log (M : ℝ) := by linarith
  have hr := subproduct_log_degree t ht
  have hc : t.card ≤ 6 := by
    apply (card_le_card ht).trans
    rw [card_attach, slots, card_range]
    omega
  have hp : (Real.log (M : ℝ))^(∑ i ∈ t, logDegree i.1) ≤ 1+Real.log M := by
    calc
      _ ≤ (1+Real.log (M : ℝ))^(∑ i ∈ t, logDegree i.1) :=
        pow_le_pow_left₀ hlog (by linarith) _
      _ ≤ (1+Real.log (M : ℝ))^1 := pow_le_pow_right₀ hL hr
      _ = _ := pow_one _
  have hpow : (1+Real.log (M : ℝ))^(t.card*t.card) ≤ (1+Real.log M)^36 :=
    pow_le_pow_right₀ hL (by nlinarith)
  apply he.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg M)
  calc
    _ ≤ (1+Real.log (M : ℝ))^2 * (1+Real.log M)^36 :=
      mul_le_mul (pow_le_pow_left₀ (pow_nonneg hlog _) hp 2) hpow
        (by positivity) (by positivity)
    _ = _ := by rw [← pow_add]

/-- The two coefficient sequences multiply by genuine Dirichlet convolution. -/
theorem split_box_product {j H : ℕ} (b : Choice j)
    (t : Finset {i // i ∈ slots j}) (ht : t ⊆ (slots j).attach) :
    boxProduct H j b =
      (∏ i ∈ t, boxFactor H j i.1 (b i.1 i.2)) *
      (∏ i ∈ (slots j).attach \ t, boxFactor H j i.1 (b i.1 i.2)) := by
  symm
  rw [mul_comm]
  exact prod_sdiff ht


def upper (j : ℕ) (b : Choice j) (i : {i // i ∈ slots j}) : ℝ :=
  2^(b i.1 i.2 + 1)

/-- The grouping dichotomy for an actual nonzero HB3 box, with its actual sharp
upper lengths. All analytic choices of A and B occur outside this finite result. -/
theorem box_grouping {j H : ℕ} (hj : j < 3) (b : Choice j) {n : ℕ}
    (hn : boxProduct H j b n ≠ 0) {A B X : ℝ}
    (hA : 1 ≤ A) (hAB : A^2 ≤ B) (hnX : (n : ℝ) ≤ X) (hXB : 64*X < B^3) :
    (∃ t ⊆ (slots j).attach,
      A ≤ ∏ i ∈ t, upper j b i ∧ (∏ i ∈ t, upper j b i) ≤ B) ∨
      ((∏ i ∈ (slots j).attach.filter (fun i => upper j b i < A), upper j b i) < A ∧
        ((slots j).attach.filter (fun i => B < upper j b i)).card ≤ 2 ∧
        ∀ i ∈ (slots j).attach, upper j b i < A ∨ B < upper j b i) := by
  have hprod : (∏ i ∈ (slots j).attach, upper j b i) ≤ 64*X := by
    have hs := contributing_upper_product b hn
    have hp : (2 : ℝ)^(2*(j+1)) ≤ 64 := by
      have he : 2*(j+1) ≤ 6 := by omega
      have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) he
      norm_num at h ⊢
      exact h
    exact hs.trans (mul_le_mul hp hnX (Nat.cast_nonneg _) (by norm_num))
  exact GoldbachBeaumontGrouping.typeII_or_two_large (slots j).attach (upper j b)
    hA hAB (fun i _ => one_le_pow₀ (by norm_num)) hprod hXB

/-- Under the Möbius cutoff, every large factor of the residual branch is
one of the log/zeta factors. -/
theorem large_box_factor_is_smooth {X H j : ℕ} {b : Choice j}
    (hb : b ∈ choices X H j) (hH : H ≠ 0) {B : ℝ} (hB : 2*(H : ℝ) ≤ B)
    {i : {i // i ∈ slots j}} (hi : B < upper j b i) : i.1 < j+1 := by
  by_contra! hmu
  have hlow := choice_lower_le hb i.2 (by simpa [isMobius, hmu] using hH)
  have hlow' : ((2 : ℝ)^(b i.1 i.2)) ≤ H := by
    exact_mod_cast (by simpa [isMobius, hmu] using hlow : (2 : ℕ)^(b i.1 i.2) ≤ H)
  have hup : upper j b i ≤ 2*(H : ℝ) := by
    dsimp only [upper]
    rw [pow_succ, mul_comm]
    exact mul_le_mul_of_nonneg_left hlow' (by norm_num)
  exact (not_le_of_gt hi) (hup.trans hB)


end
end GoldbachBeaumontSharpBoxes







end

/- Source: BeaumontBoxBilinear.lean -/
section

open Finset ArithmeticFunction
open scoped BigOperators

namespace GoldbachBeaumontSharpBoxes
noncomputable section

/-- Dirichlet convolution agrees exactly with the finite bilinear coefficient
when its two factors have the indicated finite supports. -/
theorem convolution_eq_bilinear (f g : ArithmeticFunction ℂ) (I K : Finset ℕ)
    (hf : ∀ n ∉ I, f n = 0) (hg : ∀ n ∉ K, g n = 0) (n : ℕ) :
    (f*g) n = GoldbachBeaumontBilinear.bilinearCoefficient I K f g n := by
  classical
  unfold GoldbachBeaumontBilinear.bilinearCoefficient
  by_cases hn : n = 0
  · subst n
    rw [ArithmeticFunction.map_zero]
    symm
    apply sum_eq_zero
    intro m hm
    apply sum_eq_zero
    intro k hk
    by_cases hmk : m*k = 0
    · rcases Nat.mul_eq_zero.mp hmk with hm0 | hk0
      · simp [hm0]
      · simp [hk0]
    · simp [hmk]
  rw [ArithmeticFunction.mul_apply,
    ← sum_product' I K (fun m k => if m*k=n then f m*g k else 0)]
  have heq : n.divisorsAntidiagonal ∩ (I ×ˢ K) =
      (I ×ˢ K).filter (fun p => p.1*p.2 = n) := by
    ext p
    simp only [mem_inter, Nat.mem_divisorsAntidiagonal, mem_filter]
    simp [hn, and_comm]
  calc
    _ = ∑ p ∈ n.divisorsAntidiagonal ∩ (I ×ˢ K), f p.1*g p.2 := by
      symm
      apply sum_subset inter_subset_left
      intro p hp hnot
      have hpair : p ∉ I ×ˢ K := fun h => hnot (mem_inter.mpr ⟨hp,h⟩)
      by_cases hm : p.1 ∈ I
      · have hk : p.2 ∉ K := fun h => hpair (mem_product.mpr ⟨hm,h⟩)
        rw [hg p.2 hk, mul_zero]
      · rw [hf p.1 hm, zero_mul]
    _ = _ := by rw [heq, sum_filter]

def lowerNat {j : ℕ} (b : Choice j) (t : Finset {i // i ∈ slots j}) : ℕ :=
  ∏ i ∈ t, 2^(b i.1 i.2)
def upperNat {j : ℕ} (b : Choice j) (t : Finset {i // i ∈ slots j}) : ℕ :=
  ∏ i ∈ t, 2^(b i.1 i.2+1)
def rowLength {j : ℕ} (b : Choice j) (t : Finset {i // i ∈ slots j}) : ℕ :=
  upperNat b t + 1 - lowerNat b t

def groupedCoeff (H j : ℕ) (b : Choice j) (t : Finset {i // i ∈ slots j}) (n : ℕ) : ℂ :=
  ((∏ i ∈ t, boxFactor H j i.1 (b i.1 i.2)) n : ℂ)

theorem lowerNat_pos {j : ℕ} (b : Choice j) (t : Finset {i // i ∈ slots j}) :
    0 < lowerNat b t := prod_pos (fun _ _ => pow_pos (by decide) _)

theorem upperNat_eq {j : ℕ} (b : Choice j) (t : Finset {i // i ∈ slots j}) :
    upperNat b t = 2^t.card * lowerNat b t := by
  unfold lowerNat upperNat
  simp_rw [pow_succ]
  rw [prod_mul_distrib, prod_const, mul_comm]

theorem lowerNat_le_upperNat {j : ℕ} (b : Choice j) (t : Finset {i // i ∈ slots j}) :
    lowerNat b t ≤ upperNat b t := by
  rw [upperNat_eq]
  exact Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)

theorem row_endpoint {j : ℕ} (b : Choice j) (t : Finset {i // i ∈ slots j}) :
    lowerNat b t + rowLength b t = upperNat b t + 1 := by
  have h := lowerNat_le_upperNat b t
  unfold rowLength
  omega

theorem row_width_le {j : ℕ} (hj : j < 3) (b : Choice j)
    (t : Finset {i // i ∈ slots j}) (ht : t ⊆ (slots j).attach) :
    rowLength b t ≤ 64*lowerNat b t := by
  have hp := lowerNat_pos b t
  have hc : t.card ≤ 6 := by
    apply (card_le_card ht).trans
    rw [card_attach, slots, card_range]
    omega
  have hpow : 2^t.card ≤ (64 : ℕ) := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) hc
    norm_num at h ⊢
    exact h
  have hu : upperNat b t ≤ 64*lowerNat b t := by
    rw [upperNat_eq]
    exact Nat.mul_le_mul_right _ hpow
  unfold rowLength
  omega

theorem groupedCoeff_support {j H : ℕ} (b : Choice j)
    (t : Finset {i // i ∈ slots j}) {n : ℕ}
    (hn : groupedCoeff H j b t n ≠ 0) :
    n ∈ Ico (lowerNat b t) (lowerNat b t + rowLength b t) := by
  have hn' : (∏ i ∈ t, boxFactor H j i.1 (b i.1 i.2)) n ≠ 0 := by
    intro h
    exact hn (by simp [groupedCoeff,h])
  have hs := subproduct_support b t hn'
  have hL : lowerNat b t ≤ n := by
    unfold lowerNat
    exact_mod_cast hs.1
  have hU : n ≤ upperNat b t := by
    unfold upperNat
    exact_mod_cast hs.2
  rw [row_endpoint]
  exact mem_Ico.mpr ⟨hL, Nat.lt_succ_of_le hU⟩

/-- The exact coefficient identity needed by the actual short-window Type II
estimate. The first row interval has length at most 64 times its start. -/
theorem boxProduct_eq_bilinear {j H : ℕ} (b : Choice j)
    (t : Finset {i // i ∈ slots j}) (ht : t ⊆ (slots j).attach) (n : ℕ) :
    (boxProduct H j b n : ℂ) =
      GoldbachBeaumontBilinear.bilinearCoefficient
        (Ico (lowerNat b t) (lowerNat b t + rowLength b t))
        (Ico (lowerNat b ((slots j).attach \ t))
          (lowerNat b ((slots j).attach \ t) + rowLength b ((slots j).attach \ t)))
        (groupedCoeff H j b t) (groupedCoeff H j b ((slots j).attach \ t)) n := by
  let f : ArithmeticFunction ℂ := complexCoeffs (∏ i ∈ t, boxFactor H j i.1 (b i.1 i.2))
  let g : ArithmeticFunction ℂ := complexCoeffs
    (∏ i ∈ (slots j).attach \ t, boxFactor H j i.1 (b i.1 i.2))
  have hf : ∀ m ∉ Ico (lowerNat b t) (lowerNat b t + rowLength b t), f m = 0 := by
    intro m hm
    by_contra h
    exact hm (groupedCoeff_support b t h)
  have hg : ∀ m ∉ Ico (lowerNat b ((slots j).attach \ t))
      (lowerNat b ((slots j).attach \ t) + rowLength b ((slots j).attach \ t)), g m = 0 := by
    intro m hm
    by_contra h
    exact hm (groupedCoeff_support b ((slots j).attach \ t) h)
  have he : (boxProduct H j b n : ℂ) = (f*g) n := by
    rw [split_box_product b t ht]
    simp [f,g,ArithmeticFunction.mul_apply,Complex.ofReal_sum,Complex.ofReal_mul]
  rw [he]
  exact convolution_eq_bilinear f g _ _ hf hg n

/-- The coefficient L2 on the exact row is bounded by the already verified
full initial-interval coefficient energy. -/
theorem row_energy_le {j H : ℕ} (b : Choice j)
    (t : Finset {i // i ∈ slots j}) :
    (∑ n ∈ Ico (lowerNat b t) (lowerNat b t + rowLength b t),
      ‖groupedCoeff H j b t n‖^2) ≤
      (upperNat b t : ℝ) *
        (((Real.log (upperNat b t))^(∑ i ∈ t, logDegree i.1))^2 *
          (1+Real.log (upperNat b t))^(t.card*t.card)) := by
  have hsub : Ico (lowerNat b t) (lowerNat b t + rowLength b t) ⊆
      Icc 1 (upperNat b t) := by
    intro n hn
    rw [row_endpoint] at hn
    have hp := lowerNat_pos b t
    have h := mem_Ico.mp hn
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans
    (subproduct_energy (H := H) b t (upperNat b t))

/-- The logarithmic coefficient degree is charged once across both grouped
factors, since only the original slot zero contains a logarithm. -/
theorem complementary_degrees {j : ℕ}
    (t : Finset {i // i ∈ slots j}) (ht : t ⊆ (slots j).attach) :
    (∑ i ∈ t, logDegree i.1) + (∑ i ∈ (slots j).attach \ t, logDegree i.1) ≤ 1 := by
  have he := sum_sdiff ht (f := fun i => logDegree i.1)
  have hh : (∑ i ∈ (slots j).attach, logDegree i.1) ≤ 1 := by
    rw [sum_attach]
    simp [logDegree, sum_ite_eq', slots]
  omega

theorem complementary_card_le_six {j : ℕ} (hj : j < 3)
    (t : Finset {i // i ∈ slots j}) (ht : t ⊆ (slots j).attach) :
    t.card + ((slots j).attach \ t).card ≤ 6 := by
  have he := card_sdiff_add_card_eq_card ht
  have hh : ((slots j).attach).card ≤ 6 := by
    rw [card_attach, slots, card_range]
    omega
  omega

/-- Even permitting an empty grouped side, the combined divisor/logarithm
moment exponent of the two coefficients is at most 38. -/
theorem paired_coefficient_exponent_le38 {j : ℕ} (hj : j < 3)
    (t : Finset {i // i ∈ slots j}) (ht : t ⊆ (slots j).attach) :
    2*(∑ i ∈ t, logDegree i.1) + t.card*t.card +
      2*(∑ i ∈ (slots j).attach \ t, logDegree i.1) +
      ((slots j).attach \ t).card*((slots j).attach \ t).card ≤ 38 := by
  have hd := complementary_degrees t ht
  have hc := complementary_card_le_six hj t ht
  have hsq := Nat.mul_le_mul hc hc
  nlinarith


end
end GoldbachBeaumontSharpBoxes





end

/- Source: BeaumontBoxAssembly.lean -/
section

open Finset ArithmeticFunction
open scoped BigOperators

namespace GoldbachBeaumontSharpBoxes
noncomputable section

/-- A common logarithmic cap for one actual grouped row. -/
theorem row_energy_common {j H : ℕ} (b : Choice j)
    (t : Finset {i // i ∈ slots j}) {W : ℕ} (hW : upperNat b t ≤ W) :
    (∑ n ∈ Ico (lowerNat b t) (lowerNat b t+rowLength b t),
      ‖groupedCoeff H j b t n‖^2) ≤
      (upperNat b t : ℝ) * (1+Real.log W)^(
        2*(∑ i ∈ t, logDegree i.1) + t.card*t.card) := by
  have hU : 0 < upperNat b t := (lowerNat_pos b t).trans_le (lowerNat_le_upperNat b t)
  have hUr : (0 : ℝ) < upperNat b t := by exact_mod_cast hU
  have hlogU : 0 ≤ Real.log (upperNat b t : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hU)
  have hlog : Real.log (upperNat b t : ℝ) ≤ Real.log (W : ℝ) :=
    Real.log_le_log hUr (by exact_mod_cast hW)
  have hlogW : 0 ≤ Real.log (W : ℝ) := hlogU.trans hlog
  have hp := pow_le_pow_left₀ hlogU (show Real.log (upperNat b t : ℝ) ≤ 1+Real.log W by linarith)
    (∑ i ∈ t, logDegree i.1)
  have hp2 := pow_le_pow_left₀ (pow_nonneg hlogU _) hp 2
  have hq := pow_le_pow_left₀ (by linarith : 0 ≤ 1+Real.log (upperNat b t : ℝ))
    (show 1+Real.log (upperNat b t : ℝ) ≤ 1+Real.log (W : ℝ) by linarith) (t.card*t.card)
  apply (row_energy_le (H := H) b t).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  calc
    _ ≤ ((1+Real.log W)^(∑ i ∈ t, logDegree i.1))^2 *
        (1+Real.log W)^(t.card*t.card) :=
      mul_le_mul hp2 hq (by positivity) (by positivity)
    _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; omega

/-- The paired L2 bound needed by the actual Type II theorem. -/
theorem paired_row_energy {j H : ℕ} (hj : j < 3) (b : Choice j)
    (t : Finset {i // i ∈ slots j}) (ht : t ⊆ (slots j).attach) {W : ℕ}
    (htW : upperNat b t ≤ W) (hcW : upperNat b ((slots j).attach \ t) ≤ W) :
    (∑ n ∈ Ico (lowerNat b t) (lowerNat b t+rowLength b t),
      ‖groupedCoeff H j b t n‖^2) *
      (∑ n ∈ Ico (lowerNat b ((slots j).attach \ t))
        (lowerNat b ((slots j).attach \ t)+rowLength b ((slots j).attach \ t)),
        ‖groupedCoeff H j b ((slots j).attach \ t) n‖^2) ≤
      (upperNat b t : ℝ) * upperNat b ((slots j).attach \ t) * (1+Real.log W)^38 := by
  have htE := row_energy_common (H := H) b t htW
  have hcE := row_energy_common (H := H) b ((slots j).attach \ t) hcW
  have hW : 1 ≤ W := (lowerNat_pos b t).trans_le
    ((lowerNat_le_upperNat b t).trans htW)
  have hL : 1 ≤ 1+Real.log (W : ℝ) := by
    have := Real.log_nonneg (show 1 ≤ (W : ℝ) by exact_mod_cast hW)
    linarith
  have hbase : 0 ≤ (upperNat b t : ℝ) * upperNat b ((slots j).attach \ t) := by positivity
  calc
    _ ≤ ((upperNat b t : ℝ) * (1+Real.log W)^(
        2*(∑ i ∈ t, logDegree i.1) + t.card*t.card)) *
      ((upperNat b ((slots j).attach \ t) : ℝ) * (1+Real.log W)^(
        2*(∑ i ∈ (slots j).attach \ t, logDegree i.1) +
          ((slots j).attach \ t).card*((slots j).attach \ t).card)) :=
        mul_le_mul htE hcE (sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)
    _ = ((upperNat b t : ℝ) * upperNat b ((slots j).attach \ t)) *
      (1+Real.log W)^((2*(∑ i ∈ t, logDegree i.1) + t.card*t.card) +
        (2*(∑ i ∈ (slots j).attach \ t, logDegree i.1) +
          ((slots j).attach \ t).card*((slots j).attach \ t).card)) := by
      rw [pow_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hL (by
        have h := paired_coefficient_exponent_le38 hj t ht
        omega)) hbase

/-- Weighted convolution expansion on arbitrary finite supports. -/
theorem weighted_convolution_sum (f g : ArithmeticFunction ℂ) (I K F : Finset ℕ)
    (w : ℕ → ℂ) (hf : ∀ n ∉ I, f n = 0) (hg : ∀ n ∉ K, g n = 0) :
    (∑ n ∈ F, (f*g) n*w n) =
      ∑ m ∈ I, ∑ k ∈ K, if m*k ∈ F then f m*g k*w (m*k) else 0 := by
  simp_rw [convolution_eq_bilinear f g I K hf hg]
  exact GoldbachBeaumontBilinear.bilinearCoefficient_sum I K F f g w

/-- Expanding the remaining two smooth factors after fixing the small product. -/
theorem triple_convolution_sum (f g h : ArithmeticFunction ℂ) (I J K F : Finset ℕ)
    (w : ℕ → ℂ) (hf : ∀ n ∉ I, f n = 0) (hg : ∀ n ∉ J, g n = 0)
    (hh : ∀ n ∉ K, h n = 0) :
    (∑ n ∈ F, (f*(g*h)) n*w n) =
      ∑ s ∈ I, ∑ m ∈ J, ∑ k ∈ K,
        if s*(m*k) ∈ F then f s*g m*h k*w (s*(m*k)) else 0 := by
  classical
  let B := (J ×ˢ K).image (fun p : ℕ × ℕ => p.1*p.2)
  have hmem (m : ℕ) (hm : m ∈ J) (k : ℕ) (hk : k ∈ K) : m*k ∈ B :=
    mem_image.mpr ⟨(m,k), mem_product.mpr ⟨hm,hk⟩, rfl⟩
  have hgh : ∀ n ∉ B, (g*h) n = 0 := by
    intro n hn
    rw [convolution_eq_bilinear g h J K hg hh]
    unfold GoldbachBeaumontBilinear.bilinearCoefficient
    apply sum_eq_zero
    intro m hm
    apply sum_eq_zero
    intro k hk
    have hne : m*k ≠ n := by
      intro he
      exact hn (he ▸ hmem m hm k hk)
    simp [hne]
  rw [weighted_convolution_sum f (g*h) I B F w hf hgh]
  apply sum_congr rfl
  intro s hs
  calc
    _ = f s * ∑ v ∈ B, (g*h) v*(if s*v ∈ F then w (s*v) else 0) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro v hv
      split_ifs <;> ring
    _ = f s * ∑ m ∈ J, ∑ k ∈ K,
        if m*k ∈ B then g m*h k*(if s*(m*k) ∈ F then w (s*(m*k)) else 0) else 0 := by
      rw [weighted_convolution_sum g h J K B _ hg hh]
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro m hm
      rw [mul_sum]
      apply sum_congr rfl
      intro k hk
      rw [if_pos (hmem m hm k hk)]
      split_ifs <;> ring

/-- Fixing a positive small product scales the exact integer cutoff endpoints. -/
theorem scaled_product_window (s L N v : ℕ) (hs : 0 < s) :
    s*v ∈ Ioc L N ↔ v ∈ Ioc (L/s) (N/s) := by
  simp only [mem_Ioc]
  rw [Nat.div_lt_iff_lt_mul hs, Nat.le_div_iff_mul_le hs]
  simp only [mul_comm]

/-- The phase has the same frequency after fixing the small product. -/
theorem scaled_phase (s v : ℕ) (α : ℝ) :
    GoldbachBeaumontBilinear.E (α*(s*v : ℕ)) =
      GoldbachBeaumontBilinear.E (((s : ℝ)*α)*(v : ℝ)) := by
  congr 1
  push_cast
  ring

def activeChoices (X H j : ℕ) (F : Finset ℕ) : Finset (Choice j) :=
  (choices X H j).filter (fun b => ∃ n ∈ F, boxProduct H j b n ≠ 0)

theorem card_activeChoices_le (X H j : ℕ) (F : Finset ℕ) (hH : H ≤ X) :
    (activeChoices X H j F).card ≤ (Nat.log 2 X+1)^(2*(j+1)) :=
  (card_le_card (filter_subset _ _)).trans (card_choices_le X H j hH)

/-- The exact boxed HB identity with all identically-zero boxes discarded in
one fixed coefficient band F. The retained family is independent of frequency. -/
theorem heathBrown_weighted_sum_active (X H k : ℕ) (F : Finset ℕ) (w : ℕ → ℂ)
    (hF : ∀ n ∈ F, n ≤ X) (hX : X < (H+1)^k) :
    (∑ n ∈ F, (vonMangoldt n : ℂ)*w n) =
      ∑ j ∈ range k, ((-1 : ℂ)^j * (k.choose (j+1) : ℂ)) *
        ∑ b ∈ activeChoices X H j F, ∑ n ∈ F, (boxProduct H j b n : ℂ)*w n := by
  rw [heathBrown_weighted_sum_boxed X H k F w hF hX]
  apply sum_congr rfl
  intro j hj
  congr 1
  symm
  apply sum_subset (filter_subset _ _)
  intro b hb hba
  apply sum_eq_zero
  intro n hn
  have hz : boxProduct H j b n = 0 := by
    by_contra h
    exact hba (mem_filter.mpr ⟨hb,n,hn,h⟩)
  simp [hz]

theorem paired_upper_eq {j : ℕ} (b : Choice j)
    (t : Finset {i // i ∈ slots j}) (ht : t ⊆ (slots j).attach) :
    upperNat b t * upperNat b ((slots j).attach \ t) = upperNat b (slots j).attach := by
  unfold upperNat
  rw [mul_comm]
  exact prod_sdiff ht

theorem paired_upper_le {j H : ℕ} (hj : j < 3) (b : Choice j)
    (t : Finset {i // i ∈ slots j}) (ht : t ⊆ (slots j).attach)
    {n X : ℕ} (hn : boxProduct H j b n ≠ 0) (hnX : n ≤ X) :
    upperNat b t * upperNat b ((slots j).attach \ t) ≤ 64*X := by
  rw [paired_upper_eq b t ht]
  have hs := contributing_upper_product b hn
  have hp : (2 : ℝ)^(2*(j+1)) ≤ 64 := by
    have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 2*(j+1) ≤ 6)
    norm_num at h ⊢
    exact h
  have hnX' : (n : ℝ) ≤ X := by exact_mod_cast hnX
  have hbound := hs.trans (mul_le_mul hp hnX' (Nat.cast_nonneg _) (by norm_num))
  unfold upperNat
  exact_mod_cast hbound

/-- A complete finite coefficient-energy budget for an actual contributing HB3
box. This is uniform in the selected Type II grouping. -/
theorem contributing_paired_energy {j H : ℕ} (hj : j < 3) (b : Choice j)
    (t : Finset {i // i ∈ slots j}) (ht : t ⊆ (slots j).attach)
    {n X : ℕ} (hn : boxProduct H j b n ≠ 0) (hnX : n ≤ X) :
    (∑ m ∈ Ico (lowerNat b t) (lowerNat b t+rowLength b t),
      ‖groupedCoeff H j b t m‖^2) *
      (∑ m ∈ Ico (lowerNat b ((slots j).attach \ t))
        (lowerNat b ((slots j).attach \ t)+rowLength b ((slots j).attach \ t)),
        ‖groupedCoeff H j b ((slots j).attach \ t) m‖^2) ≤
      64*(X : ℝ) * (1+Real.log (64*(X : ℝ)))^38 := by
  have hp := paired_upper_le hj b t ht hn hnX
  have htpos : 0 < upperNat b t := (lowerNat_pos b t).trans_le (lowerNat_le_upperNat b t)
  have hcpos : 0 < upperNat b ((slots j).attach \ t) :=
    (lowerNat_pos b _).trans_le (lowerNat_le_upperNat b _)
  have htW : upperNat b t ≤ 64*X := (Nat.le_mul_of_pos_right _ hcpos).trans hp
  have hcW : upperNat b ((slots j).attach \ t) ≤ 64*X :=
    (Nat.le_mul_of_pos_left _ htpos).trans hp
  have he := paired_row_energy (H := H) hj b t ht htW hcW
  have hp' : (upperNat b t : ℝ) * upperNat b ((slots j).attach \ t) ≤ 64*(X : ℝ) := by
    exact_mod_cast hp
  apply he.trans
  push_cast
  exact mul_le_mul_of_nonneg_right hp' (by positivity)


end
end GoldbachBeaumontSharpBoxes





end

/- Source: BeaumontResidualBoxes.lean -/
section

open Finset ArithmeticFunction
open scoped BigOperators

namespace GoldbachBeaumontSharpBoxes
noncomputable section

def groupAF (H j : ℕ) (b : Choice j) (t : Finset {i // i ∈ slots j}) : ArithmeticFunction ℂ :=
  complexCoeffs (∏ i ∈ t, boxFactor H j i.1 (b i.1 i.2))
def groupInterval {j : ℕ} (b : Choice j) (t : Finset {i // i ∈ slots j}) : Finset ℕ :=
  Ico (lowerNat b t) (lowerNat b t+rowLength b t)
def slotAF (H j : ℕ) (b : Choice j) (i : {i // i ∈ slots j}) : ArithmeticFunction ℂ :=
  complexCoeffs (boxFactor H j i.1 (b i.1 i.2))
def slotInterval {j : ℕ} (b : Choice j) (i : {i // i ∈ slots j}) : Finset ℕ :=
  Ico (2^(b i.1 i.2)) (2^(b i.1 i.2+1))

theorem groupAF_support {H j : ℕ} (b : Choice j) (t : Finset {i // i ∈ slots j}) :
    ∀ n ∉ groupInterval b t, groupAF H j b t n = 0 := by
  intro n hn
  by_contra h
  exact hn (groupedCoeff_support b t h)

theorem slotAF_support {H j : ℕ} (b : Choice j) (i : {i // i ∈ slots j}) :
    ∀ n ∉ slotInterval b i, slotAF H j b i n = 0 := by
  intro n hn
  have hz : boxFactor H j i.1 (b i.1 i.2) n = 0 := by
    by_contra h
    exact hn (mem_Ico.mpr (piece_support h))
  simp [slotAF,hz]

theorem mem_groupInterval_pos {j : ℕ} (b : Choice j) (t : Finset {i // i ∈ slots j})
    {n : ℕ} (hn : n ∈ groupInterval b t) : 0 < n :=
  (lowerNat_pos b t).trans_le (mem_Ico.mp hn).1

theorem complexCoeffs_mul (f g : AF) :
    complexCoeffs (f*g) = complexCoeffs f * complexCoeffs g := by
  ext n
  simp [ArithmeticFunction.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]

theorem complex_box_split {H j : ℕ} (b : Choice j) (t : Finset {i // i ∈ slots j})
    (ht : t ⊆ (slots j).attach) :
    complexCoeffs (boxProduct H j b) =
      groupAF H j b t * groupAF H j b ((slots j).attach \ t) := by
  rw [split_box_product b t ht, complexCoeffs_mul]
  rfl

/-- If no large factor remains, the entire contribution is already supported
on the grouped small-product interval. -/
theorem residual_zero_sum {H j : ℕ} (b : Choice j) (t : Finset {i // i ∈ slots j})
    (ht : t ⊆ (slots j).attach) (hlarge : (slots j).attach \ t = ∅)
    (F : Finset ℕ) (w : ℕ → ℂ) :
    (∑ n ∈ F, (boxProduct H j b n : ℂ)*w n) =
      ∑ s ∈ groupInterval b t, if s ∈ F then groupedCoeff H j b t s*w s else 0 := by
  have he : groupAF H j b ((slots j).attach \ t) = 1 := by
    ext n
    by_cases hn : n = 1 <;> simp [groupAF,hlarge,hn]
  change (∑ n ∈ F, complexCoeffs (boxProduct H j b) n*w n) = _
  rw [complex_box_split b t ht, he]
  have h := weighted_convolution_sum (groupAF H j b t) (1 : ArithmeticFunction ℂ)
    (groupInterval b t) {1} F w (groupAF_support b t) (by
      intro n hn
      exact ArithmeticFunction.one_apply_ne (by simpa using hn))
  simpa [groupAF,groupedCoeff] using h

/-- Actual one-large-factor residual identity. -/
theorem residual_one_sum {H j : ℕ} (b : Choice j) (t : Finset {i // i ∈ slots j})
    (ht : t ⊆ (slots j).attach) (i : {i // i ∈ slots j})
    (hlarge : (slots j).attach \ t = {i}) (F : Finset ℕ) (w : ℕ → ℂ) :
    (∑ n ∈ F, (boxProduct H j b n : ℂ)*w n) =
      ∑ s ∈ groupInterval b t, ∑ m ∈ slotInterval b i,
        if s*m ∈ F then groupedCoeff H j b t s * slotAF H j b i m * w (s*m) else 0 := by
  have he : groupAF H j b ((slots j).attach \ t) = slotAF H j b i := by
    simp [groupAF,hlarge,slotAF]
  change (∑ n ∈ F, complexCoeffs (boxProduct H j b) n*w n) = _
  rw [complex_box_split b t ht, he]
  exact weighted_convolution_sum _ _ _ _ F w (groupAF_support b t) (slotAF_support b i)

/-- Actual two-large-factor residual identity. The remaining small factors have
already been grouped into their exact product coefficient at s. -/
theorem residual_two_sum {H j : ℕ} (b : Choice j) (t : Finset {i // i ∈ slots j})
    (ht : t ⊆ (slots j).attach) (i k : {i // i ∈ slots j}) (hik : i ≠ k)
    (hlarge : (slots j).attach \ t = {i,k}) (F : Finset ℕ) (w : ℕ → ℂ) :
    (∑ n ∈ F, (boxProduct H j b n : ℂ)*w n) =
      ∑ s ∈ groupInterval b t, ∑ m ∈ slotInterval b i, ∑ r ∈ slotInterval b k,
        if s*(m*r) ∈ F then
          groupedCoeff H j b t s * slotAF H j b i m * slotAF H j b k r * w (s*(m*r))
        else 0 := by
  have he : groupAF H j b ((slots j).attach \ t) = slotAF H j b i * slotAF H j b k := by
    have hnot : i ∉ ({k} : Finset {i // i ∈ slots j}) := by simpa using hik
    simp only [groupAF, hlarge, prod_insert hnot, prod_singleton]
    rw [complexCoeffs_mul]
    rfl
  change (∑ n ∈ F, complexCoeffs (boxProduct H j b) n*w n) = _
  rw [complex_box_split b t ht, he]
  exact triple_convolution_sum _ _ _ _ _ _ F w
    (groupAF_support b t) (slotAF_support b i) (slotAF_support b k)

def slotLinear (H j : ℕ) (b : Choice j) (i : {i // i ∈ slots j})
    (L N : ℕ) (α : ℝ) : ℂ :=
  ∑ m ∈ slotInterval b i, if m ∈ Ioc L N then
    slotAF H j b i m * GoldbachBeaumontBilinear.E (α*(m : ℝ)) else 0

def slotRectangle (H j : ℕ) (b : Choice j) (i k : {i // i ∈ slots j})
    (L N : ℕ) (α : ℝ) : ℂ :=
  ∑ m ∈ slotInterval b i, ∑ r ∈ slotInterval b k,
    if m*r ∈ Ioc L N then slotAF H j b i m * slotAF H j b k r *
      GoldbachBeaumontBilinear.E (α*(m*r : ℕ)) else 0

/-- The residual branch with one smooth factor, exact integer scaled endpoints
and the actual scaled additive frequency. -/
theorem residual_one_phase {H j : ℕ} (b : Choice j) (t : Finset {i // i ∈ slots j})
    (ht : t ⊆ (slots j).attach) (i : {i // i ∈ slots j})
    (hlarge : (slots j).attach \ t = {i}) (L N : ℕ) (α : ℝ) :
    (∑ n ∈ Ioc L N, (boxProduct H j b n : ℂ)*GoldbachBeaumontBilinear.E (α*(n : ℝ))) =
      ∑ s ∈ groupInterval b t, groupedCoeff H j b t s *
        slotLinear H j b i (L/s) (N/s) ((s : ℝ)*α) := by
  rw [residual_one_sum b t ht i hlarge]
  apply sum_congr rfl
  intro s hs
  have hs0 := mem_groupInterval_pos b t hs
  unfold slotLinear
  rw [mul_sum]
  apply sum_congr rfl
  intro m hm
  simp only [scaled_product_window s L N m hs0, scaled_phase s m α]
  split_ifs <;> ring

/-- The residual branch with two smooth factors is an outer sum over positive
small products s of exact rectangles at cutoffs floor(L/s), floor(N/s). -/
theorem residual_two_phase {H j : ℕ} (b : Choice j) (t : Finset {i // i ∈ slots j})
    (ht : t ⊆ (slots j).attach) (i k : {i // i ∈ slots j}) (hik : i ≠ k)
    (hlarge : (slots j).attach \ t = {i,k}) (L N : ℕ) (α : ℝ) :
    (∑ n ∈ Ioc L N, (boxProduct H j b n : ℂ)*GoldbachBeaumontBilinear.E (α*(n : ℝ))) =
      ∑ s ∈ groupInterval b t, groupedCoeff H j b t s *
        slotRectangle H j b i k (L/s) (N/s) ((s : ℝ)*α) := by
  rw [residual_two_sum b t ht i k hik hlarge]
  apply sum_congr rfl
  intro s hs
  have hs0 := mem_groupInterval_pos b t hs
  unfold slotRectangle
  rw [mul_sum]
  apply sum_congr rfl
  intro m hm
  rw [mul_sum]
  apply sum_congr rfl
  intro r hr
  simp only [scaled_product_window s L N (m*r) hs0, scaled_phase s (m*r) α]
  split_ifs <;> ring

/-- On a smooth slot the sharp box coefficient is exactly 1 or log, without
any additional cutoff weight. -/
theorem smooth_slot_value {H j : ℕ} (b : Choice j) (i : {i // i ∈ slots j})
    (hi : i.1 < j+1) {n : ℕ} (hn : n ∈ slotInterval b i) :
    slotAF H j b i n = if i.1=0 then (Real.log n : ℂ) else 1 := by
  have hpow : 0 < (2 : ℕ)^(b i.1 i.2) := pow_pos (by decide) _
  have hn0 : n ≠ 0 := Nat.ne_of_gt (hpow.trans_le (mem_Ico.mp hn).1)
  have hn' := mem_Ico.mp hn
  unfold slotAF
  rw [complexCoeffs_apply, boxFactor, piece_apply, if_pos hn']
  by_cases hi0 : i.1=0
  · simp only [GoldbachBeaumontHeathBrown.factor, hi0, if_pos rfl, ite_true, ArithmeticFunction.log_apply]
  · simp [GoldbachBeaumontHeathBrown.factor, hi0, hi, ArithmeticFunction.zeta_apply_ne hn0]

end
end GoldbachBeaumontSharpBoxes



end

/- Source: BeaumontHBEnergy.lean -/
section

open Finset MeasureTheory ArithmeticFunction
open scoped BigOperators

namespace GoldbachBeaumontSharpBoxes
noncomputable section

def coefficientPolynomial (F : Finset ℕ) (c : ℕ → ℂ) (θ : ℝ) : ℂ :=
  ∑ n ∈ F, c n * GoldbachBeaumontBilinear.E (θ*(n : ℝ))

theorem coefficientPolynomial_cont (F : Finset ℕ) (c : ℕ → ℂ) :
    Continuous (coefficientPolynomial F c) := by
  unfold coefficientPolynomial GoldbachBeaumontBilinear.E
  fun_prop

def boxPrefix (H j : ℕ) (b : Choice j) (C : ℕ) (θ : ℝ) : ℂ :=
  coefficientPolynomial (Ioc 0 C) (fun n => (boxProduct H j b n : ℂ)) θ

def mangoldtPrefix (C : ℕ) (θ : ℝ) : ℂ :=
  coefficientPolynomial (Ioc 0 C) (fun n => (vonMangoldt n : ℂ)) θ

theorem norm_finset_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∑ i ∈ s, f i‖^2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖f i‖^2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s f) 2
  have hc := sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => ‖f i‖)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hc
  exact h.trans hc

theorem integral_finset_sum_sq {ι : Type*} (s : Finset ι) (P : ι → ℝ → ℂ)
    (hP : ∀ i, Continuous (P i)) (a b : ℝ) (hab : a ≤ b) :
    (∫ θ in a..b, ‖∑ i ∈ s, P i θ‖^2) ≤
      (s.card : ℝ) * ∑ i ∈ s, ∫ θ in a..b, ‖P i θ‖^2 := by
  have hsum : Continuous (fun θ => ∑ i ∈ s, P i θ) :=
    continuous_finsetSum _ (fun i _ => hP i)
  have hsq : Continuous (fun θ => ∑ i ∈ s, ‖P i θ‖^2) :=
    continuous_finsetSum _ (fun i _ => (hP i).norm.pow 2)
  have h := intervalIntegral.integral_mono (μ := volume) hab
    ((hsum.norm.pow 2).intervalIntegrable a b)
    ((continuous_const.mul hsq).intervalIntegrable a b)
    (fun θ => norm_finset_sum_sq s (fun i => P i θ))
  change (∫ θ in a..b, ‖∑ i ∈ s, P i θ‖^2) ≤
    ∫ θ in a..b, (s.card : ℝ)*(∑ i ∈ s, ‖P i θ‖^2) at h
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (s := s) (f := fun i θ => ‖P i θ‖^2)
      (fun i _ => ((hP i).norm.pow 2).intervalIntegrable a b)] at h
  exact h

/-- Exact HB3 cell-energy assembly. All analytic input is the actual cell
energy of each active fixed-band box; there is no proxy coefficient sequence. -/
theorem mangoldt_prefix_energy (N H C : ℕ) (hCN : C ≤ N) (hHN : H ≤ N)
    (hcut : N < (H+1)^3) (g a b : ℝ) (hg : 16 ≤ g) (hab : a ≤ b)
    (hlog : ((Nat.log 2 N+1 : ℕ) : ℝ) ≤ 2*g)
    (hbox : ∀ j < 3, ∀ z ∈ activeChoices N H j (Ioc 0 C),
      (∫ θ in a..b, ‖boxPrefix H j z C θ‖^2) ≤ (N : ℝ)/g^30) :
    (∫ θ in a..b, ‖mangoldtPrefix C θ‖^2) ≤ (N : ℝ)/g^10 := by
  let B : ℝ := (2*g)^6
  let E : ℝ := (N : ℝ)/g^30
  let J := fun j => activeChoices N H j (Ioc 0 C)
  let S := fun (j : ℕ) (θ : ℝ) => ∑ z ∈ J j, boxPrefix H j z C θ
  let c := fun j : ℕ => (-1 : ℂ)^j * ((3 : ℕ).choose (j+1) : ℂ)
  have hg0 : 0 < g := by linarith
  have hB : 0 ≤ B := by positivity
  have hE : 0 ≤ E := by positivity
  have hP (j : ℕ) (z : Choice j) : Continuous (boxPrefix H j z C) :=
    coefficientPolynomial_cont _ _
  have hS (j : ℕ) : Continuous (S j) :=
    continuous_finsetSum _ (fun z _ => hP j z)
  have hcard (j : ℕ) (hj : j < 3) : ((J j).card : ℝ) ≤ B := by
    have hn := card_activeChoices_le N H j (Ioc 0 C) hHN
    have hr : ((J j).card : ℝ) ≤ (((Nat.log 2 N+1 : ℕ) : ℝ))^(2*(j+1)) := by
      exact_mod_cast hn
    have hbase : 1 ≤ ((Nat.log 2 N+1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (Nat.log 2 N)
    exact hr.trans ((pow_le_pow_right₀ hbase (by omega : 2*(j+1) ≤ 6)).trans
      (pow_le_pow_left₀ (by positivity) hlog 6))
  have hSE (j : ℕ) (hj : j < 3) :
      (∫ θ in a..b, ‖S j θ‖^2) ≤ B^2*E := by
    have hs := integral_finset_sum_sq (J j) (fun z => boxPrefix H j z C) (hP j) a b hab
    have hsums : (∑ z ∈ J j, ∫ θ in a..b, ‖boxPrefix H j z C θ‖^2) ≤ ((J j).card : ℝ)*E := by
      calc
        _ ≤ ∑ _z ∈ J j, E := sum_le_sum (fun z hz => hbox j hj z hz)
        _ = _ := by simp
    calc
      _ ≤ ((J j).card : ℝ) * ∑ z ∈ J j, ∫ θ in a..b, ‖boxPrefix H j z C θ‖^2 := hs
      _ ≤ ((J j).card : ℝ) * (((J j).card : ℝ)*E) :=
        mul_le_mul_of_nonneg_left hsums (Nat.cast_nonneg _)
      _ = ((J j).card : ℝ)^2*E := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (hcard j hj) 2) hE
  have hc (j : ℕ) (hj : j ∈ range 3) : ‖c j‖^2 ≤ 9 := by
    have hj' := mem_range.mp hj
    interval_cases j <;> norm_num [c]
  have hsum (θ : ℝ) : mangoldtPrefix C θ = ∑ j ∈ range 3, c j*S j θ := by
    exact heathBrown_weighted_sum_active N H 3 (Ioc 0 C)
      (fun n => GoldbachBeaumontBilinear.E (θ*(n : ℝ)))
      (fun n hn => (mem_Ioc.mp hn).2.trans hCN) hcut
  have hweighted (j : ℕ) (hj : j ∈ range 3) :
      (∫ θ in a..b, ‖c j*S j θ‖^2) ≤ 9*(B^2*E) := by
    have he : (fun θ => ‖c j*S j θ‖^2) = (fun θ => ‖c j‖^2 * ‖S j θ‖^2) := by
      funext θ
      rw [norm_mul, mul_pow]
    rw [he, intervalIntegral.integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (hSE j (mem_range.mp hj)) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (hc j hj) (by positivity))
  have htotal : (∫ θ in a..b, ‖mangoldtPrefix C θ‖^2) ≤ 81*B^2*E := by
    simp_rw [hsum]
    have h := integral_finset_sum_sq (range 3) (fun j θ => c j*S j θ)
      (fun j => continuous_const.mul (hS j)) a b hab
    have hs := sum_le_sum hweighted
    have hm := mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 3)
    simp only [card_range, Nat.cast_ofNat] at h
    simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_ofNat] at hm
    exact h.trans (hm.trans_eq (by ring))
  have hbig : (331776 : ℝ) ≤ g^8 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 16) hg 8
    norm_num at h
    linarith
  have hratio : (331776 : ℝ)/g^8 ≤ 1 := (div_le_one (pow_pos hg0 _)).2 hbig
  apply htotal.trans
  calc
    _ = ((331776 : ℝ)/g^8)*((N : ℝ)/g^10) := by
      dsimp only [B,E]
      field_simp [hg0.ne']
      ring
    _ ≤ 1*((N : ℝ)/g^10) := mul_le_mul_of_nonneg_right hratio (by positivity)
    _ = _ := one_mul _

end
end GoldbachBeaumontSharpBoxes

end

/- Source: BeaumontTypeIIBoxes.lean -/
section

open Finset MeasureTheory ArithmeticFunction
open scoped BigOperators

namespace GoldbachBeaumontHigh
noncomputable section
open GoldbachBeaumontBilinear GoldbachBeaumontSharpBoxes

lemma prefixPoly_eq_coefficientPolynomial (C : ℕ) (c : ℕ → ℂ) (hc : c 0=0) (t : ℝ) :
    prefixPoly C c t = coefficientPolynomial (Ioc 0 C) c t := by
  unfold prefixPoly coefficientPolynomial
  rw [Nat.range_succ_eq_Icc_zero,←Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le C)]
  simp [hc]

lemma boxPrefix_eq_prefixPoly {HC j : ℕ} (b : Choice j) (C : ℕ) (t : ℝ) :
    boxPrefix HC j b C t = prefixPoly C (fun n => (boxProduct HC j b n:ℂ)) t := by
  symm
  exact prefixPoly_eq_coefficientPolynomial C _ (by simp) t

lemma mangoldtPrefix_eq_prefixPoly (C : ℕ) (t : ℝ) :
    mangoldtPrefix C t = prefixPoly C (fun n => (vonMangoldt n:ℂ)) t := by
  symm
  exact prefixPoly_eq_coefficientPolynomial C _ (by simp) t

lemma cast_upperNat {j : ℕ} (b : Choice j) (t : Finset {i // i∈slots j}) :
    (upperNat b t:ℝ)=∏ i∈t, upper j b i := by
  simp [upperNat,upper]

/-- A selected actual HB3 grouping gives the required local saving. -/
theorem typeII_box_cell {N HC j C h q : ℕ} (hj : j<3) (b : Choice j)
    (hb : b∈activeChoices N HC j (Ioc 0 C)) (hCN : C≤N)
    (t : Finset {i // i∈slots j}) (ht : t⊆(slots j).attach)
    (α δ g : ℝ) (hg : 128≤g) (hh : 0<h) (hq : 0<q)
    (hδ : 0≤δ) (hwidth : 6*(h:ℝ)*δ≤1)
    (a : ℤ) (hcop : IsCoprime a (q:ℤ))
    (happrox : |α-(a:ℝ)/q|≤1/(q:ℝ)^2)
    (hlo : g^101≤∏ i∈t, upper j b i)
    (hhi : (∏ i∈t, upper j b i)*g^100≤(h:ℝ))
    (hqlo : g^100≤(q:ℝ)) (hqhi : (q:ℝ)*g^100≤(h:ℝ))
    (hlogq : 1+Real.log (2*(q:ℝ))≤g)
    (hlogN : 1+Real.log (64*(N:ℝ))≤g) :
    (∫ θ in α..(α+δ), ‖boxPrefix HC j b C θ‖^2)≤(N:ℝ)/g^30 := by
  have hg0 : 0<g := by linarith
  have hg1 : 1≤g := by linarith
  obtain ⟨n,hn,hnz⟩ := (mem_filter.mp hb).2
  have hnN := (mem_Ioc.mp hn).2.trans hCN
  have hpair := contributing_paired_energy hj b t ht hnz hnN
  let M := lowerNat b t
  let J := rowLength b t
  let K := Ico (lowerNat b ((slots j).attach \ t))
    (lowerNat b ((slots j).attach \ t)+rowLength b ((slots j).attach \ t))
  have hM : 0<M := lowerNat_pos b t
  have hJ : (J:ℝ)≤64*(M:ℝ) := by exact_mod_cast row_width_le hj b t ht
  have hU : (upperNat b t:ℝ)≤65*(M:ℝ) := by
    have he := row_endpoint b t
    have hlen := row_width_le hj b t ht
    have : upperNat b t≤65*M := by dsimp [M]; omega
    exact_mod_cast this
  have hlow : g^101≤(upperNat b t:ℝ) := by simpa only [cast_upperNat] using hlo
  have hMlow : g^100≤(M:ℝ) := by
    have h65 : (65:ℝ)*g^100≤g^101 := by
      calc
        _ ≤ g*g^100 := mul_le_mul_of_nonneg_right (by linarith : (65:ℝ)≤g) (by positivity)
        _ = _ := by ring
    nlinarith [h65.trans (hlow.trans hU)]
  have hMhi : (M:ℝ)*g^100≤(h:ℝ) := by
    have hu : (M:ℝ)≤(upperNat b t:ℝ) := by exact_mod_cast lowerNat_le_upperNat b t
    have hu' : (upperNat b t:ℝ)*g^100≤(h:ℝ) := by
      simpa only [cast_upperNat] using hhi
    exact (mul_le_mul_of_nonneg_right hu (by positivity)).trans hu'
  have hcoeff :
      (∑ m∈Ico M (M+J), ‖groupedCoeff HC j b t m‖^2)*
      (∑ k∈K, ‖groupedCoeff HC j b ((slots j).attach \ t) k‖^2)≤(N:ℝ)*g^50 := by
    have hlog0 : 0≤1+Real.log (64*(N:ℝ)) := by
      have hN : 1≤N := (mem_Ioc.mp hn).1.trans_le hnN
      have hl := Real.log_nonneg (show (1:ℝ)≤64*(N:ℝ) by exact_mod_cast (by omega : 1≤64*N))
      linarith
    have hc : (64:ℝ)≤g^12 :=
      (show (64:ℝ)≤g by linarith).trans (le_self_pow₀ hg1 (by decide : 12≠0))
    calc
      _ ≤ 64*(N:ℝ)*(1+Real.log (64*(N:ℝ)))^38 := hpair
      _ ≤ 64*(N:ℝ)*g^38 := by gcongr
      _ ≤ g^12*(N:ℝ)*g^38 := by gcongr
      _ = _ := by ring
  have he := bilinear_cell_log_saving K (groupedCoeff HC j b t)
    (groupedCoeff HC j b ((slots j).attach \ t)) C M J h q α δ g N
    hM hh hq hδ hwidth a hcop happrox (by linarith) (Nat.cast_nonneg _)
    hMlow hqlo hJ hMhi hqhi hlogq hcoeff
  have hid (θ : ℝ) : boxPrefix HC j b C θ =
      prefixPoly C (bilinearCoefficient (Ico M (M+J)) K
        (groupedCoeff HC j b t) (groupedCoeff HC j b ((slots j).attach \ t))) θ := by
    rw [boxPrefix_eq_prefixPoly]
    congr 1
    funext n
    exact boxProduct_eq_bilinear b t ht n
  simp_rw [hid]
  exact he.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
    (pow_le_pow_right₀ hg1 (by decide : 30≤40)))

end
end GoldbachBeaumontHigh

end

/- Source: SmoothTransference.lean -/
section

open Finset
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux

namespace GoldbachBeaumontSmooth
noncomputable section

/-- Distinct reduced rational centres have the usual reciprocal-product separation. -/
theorem rational_gap_mul (a b : ℚ) (hne : a ≠ b) :
    1 ≤ (a.den : ℝ) * b.den * |(a : ℝ) - b| := by
  have hcross : a.num * (b.den : ℤ) - b.num * a.den ≠ 0 := by
    intro h
    apply hne
    exact Rat.eq_iff_mul_eq_mul.mpr (sub_eq_zero.mp h)
  have hi := Int.one_le_abs hcross
  have hr : (1 : ℝ) ≤ |(a.num : ℝ) * b.den - b.num * a.den| := by exact_mod_cast hi
  have ha : (0 : ℝ) < a.den := by exact_mod_cast a.pos
  have hb : (0 : ℝ) < b.den := by exact_mod_cast b.pos
  have heq : (a.num : ℝ) * b.den - b.num * a.den =
      (a.den : ℝ) * b.den * ((a : ℝ) - b) := by
    rw [Rat.cast_def a, Rat.cast_def b]
    field_simp
    <;> ring
  rw [heq, abs_mul, abs_of_pos (mul_pos ha hb)] at hr
  exact hr

/-- Changing the approximant resolves an off-centre rational resonance. -/
theorem exists_transferred_approx (α : ℝ) (a : ℚ)
    (hβ : 0 < |α - (a : ℝ)|)
    (hclose : (a.den : ℝ) ^ 2 * |α - (a : ℝ)| ≤ 1) :
    ∃ b : ℚ,
      |α - (b : ℝ)| ≤ 1 / (b.den : ℝ) ^ 2 ∧
      3 / (4 * ((a.den : ℝ) * |α - (a : ℝ)|)) ≤ b.den ∧
      (b.den : ℝ) ≤ 5 / ((a.den : ℝ) * |α - (a : ℝ)|) := by
  let δ : ℝ := (a.den : ℝ) * |α - (a : ℝ)|
  have hq : (0 : ℝ) < a.den := by exact_mod_cast a.pos
  have hq1 : (1 : ℝ) ≤ a.den := by exact_mod_cast a.pos
  have hδ : 0 < δ := mul_pos hq hβ
  have hqδ : (a.den : ℝ) * δ ≤ 1 := by dsimp [δ]; nlinarith only [hclose]
  have hδ1 : δ ≤ 1 := by nlinarith only [hqδ, hq1, hδ]
  let K : ℕ := ⌈4 / δ⌉₊
  have hKlo : 4 / δ ≤ (K : ℝ) := Nat.le_ceil _
  have hKhi : (K : ℝ) < 4 / δ + 1 := Nat.ceil_lt_add_one (by positivity)
  have hKpos : 0 < K := by
    have h := (div_pos (by norm_num : (0 : ℝ) < 4) hδ).trans_le hKlo
    exact_mod_cast h
  have hδK : 4 ≤ δ * K := by
    have h := (div_le_iff₀ hδ).mp hKlo
    nlinarith only [h]
  have hqK : 4 * (a.den : ℝ) ≤ K := by
    have h1 := mul_le_mul_of_nonneg_left hqδ (by norm_num : (0 : ℝ) ≤ 4)
    nlinarith only [hδK, h1, hδ]
  obtain ⟨b, hb, hbK⟩ := Real.exists_rat_abs_sub_le_and_den_le α hKpos
  have hr : (0 : ℝ) < b.den := by exact_mod_cast b.pos
  have hKnon : (0 : ℝ) ≤ K := by positivity
  have hbscaled : ((K : ℝ) + 1) * b.den * |α - (b : ℝ)| ≤ 1 := by
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < ((K : ℝ) + 1) * b.den)).mp hb
    nlinarith only [h]
  have hne : a ≠ b := by
    intro hab
    subst b
    dsimp [δ] at hδK
    nlinarith only [hδK, hbscaled, mul_nonneg hq.le (abs_nonneg (α - (a : ℝ)))]
  have hgap := rational_gap_mul a b hne
  have htri : |(a : ℝ) - b| ≤ |α - (a : ℝ)| + |α - (b : ℝ)| := by
    have h := abs_sub_le (a : ℝ) α (b : ℝ)
    simpa only [abs_sub_comm (a : ℝ) α] using h
  have htriscale := mul_le_mul_of_nonneg_left htri (by positivity : 0 ≤ (a.den : ℝ) * b.den)
  have herror : 4 * (a.den : ℝ) * b.den * |α - (b : ℝ)| ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right (show 4 * (a.den : ℝ) ≤ (K : ℝ) + 1 by linarith)
      (mul_nonneg hr.le (abs_nonneg (α - (b : ℝ))))
    nlinarith only [h, hbscaled]
  have hδr : 3 ≤ 4 * δ * b.den := by
    dsimp [δ]
    nlinarith only [hgap, htriscale, herror]
  refine ⟨b, ?_, ?_, ?_⟩
  · apply hb.trans
    apply one_div_le_one_div_of_le (sq_pos_of_pos hr)
    have hbr : (b.den : ℝ) ≤ K := by exact_mod_cast hbK
    nlinarith
  · exact (div_le_iff₀ (by positivity : 0 < 4 * δ)).mpr (by nlinarith only [hδr])
  · have hbr : (b.den : ℝ) ≤ K := by exact_mod_cast hbK
    apply (le_div_iff₀ hδ).mpr
    have hKhi' : (K : ℝ) * δ < 4 + δ := by
      have h := mul_lt_mul_of_pos_right hKhi hδ
      have heq : (4 / δ + 1) * δ = 4 + δ := by field_simp <;> ring
      rw [heq] at h
      exact h
    nlinarith [mul_le_mul_of_nonneg_right hbr hδ.le]


open OAI.Problem337

/-- The cap sum supplied by the accepted Vaughan development, with a common log. -/
theorem hyperbolic_caps_common (α : ℝ) (a : ℚ) (N : ℝ) (M : ℕ)
    (hN : 1 ≤ N) (hM : (M : ℝ) ≤ N) (haN : (a.den : ℝ) ≤ 5 * N)
    (ha : |α - (a : ℝ)| ≤ 1 / (a.den : ℝ) ^ 2) :
    (∑ m ∈ Finset.Icc 1 (M : ℤ),
      RationalPhaseSpacing.truncatedInv (N / (m : ℝ))
        (RationalPhaseSpacing.intDistance (α * m))) ≤
      8 * ((M : ℝ) + a.den + N / a.den) * (1 + Real.log (10 * N)) := by
  have hq : (0 : ℝ) < a.den := by exact_mod_cast a.pos
  have hq1 : (1 : ℝ) ≤ a.den := by exact_mod_cast a.pos
  have hap : |α - (a.num : ℝ) / a.den| ≤ 1 / (a.den : ℝ) ^ 2 := by
    simpa only [Rat.cast_def] using ha
  have h := RationalPhaseSpacing.sum_truncatedInv_hyperbolic_le
    α a.num a.den a.pos (Rat.isCoprime_num_den a) hap N (by linarith) M
  have hlq : 1 + Real.log (2 * (a.den : ℝ)) ≤ 1 + Real.log (10 * N) := by
    have hh := Real.log_le_log (by positivity : 0 < 2 * (a.den : ℝ)) (by linarith : 2 * (a.den : ℝ) ≤ 10 * N)
    linarith
  have hlm : 1 + Real.log ((M : ℝ) + 1) ≤ 1 + Real.log (10 * N) := by
    gcongr
    linarith
  have hl0 : 0 ≤ 1 + Real.log (10 * N) := by
    have := Real.log_nonneg (show 1 ≤ 10 * N by linarith)
    linarith
  calc
    _ ≤ 8 * ((M : ℝ) + a.den) * (1 + Real.log (2 * (a.den : ℝ))) +
        (4 * N / (a.den : ℝ)) * (1 + Real.log ((M : ℝ) + 1)) := h
    _ ≤ 8 * ((M : ℝ) + a.den) * (1 + Real.log (10 * N)) +
        (4 * N / (a.den : ℝ)) * (1 + Real.log (10 * N)) := by gcongr
    _ ≤ _ := by
      have hnq := div_nonneg (show 0 ≤ N by linarith) hq.le
      simp only [mul_div_assoc]
      nlinarith [mul_nonneg hnq hl0]

/-- Scalar peak after Dirichlet transference, including the exact rational centre. -/
def rationalPeak (N q β : ℝ) : ℝ :=
  N / (q * (1 + N * |β|))



theorem rationalPeak_nonneg {N q β : ℝ} (hN : 0 ≤ N) (hq : 0 ≤ q) :
    0 ≤ rationalPeak N q β := by
  unfold rationalPeak
  positivity

/-- Diophantine transference gives a decaying peak, rather than a flat N/q bound. -/
theorem hyperbolic_caps_decay (α : ℝ) (a : ℚ) (N R : ℝ) (M : ℕ)
    (hN : 1 ≤ N) (hM : (M : ℝ) ≤ N) (hR : 1 ≤ R) (hRN : R ≤ N)
    (hqR : (a.den : ℝ) ≤ R)
    (happrox : |α - (a : ℝ)| ≤ 1 / ((a.den : ℝ) * R)) :
    (∑ m ∈ Finset.Icc 1 (M : ℤ),
      RationalPhaseSpacing.truncatedInv (N / (m : ℝ))
        (RationalPhaseSpacing.intDistance (α * m))) ≤
      80 * (1 + Real.log (10 * N)) *
        ((M : ℝ) + R + N / R + rationalPeak N a.den (α - (a : ℝ))) := by
  let q : ℝ := a.den
  let β : ℝ := |α - (a : ℝ)|
  let p : ℝ := rationalPeak N q (α - (a : ℝ))
  let L : ℝ := 1 + Real.log (10 * N)
  have hN0 : 0 < N := by linarith
  have hR0 : 0 < R := by linarith
  have hq : 0 < q := by dsimp [q]; exact_mod_cast a.pos
  have hq1 : 1 ≤ q := by dsimp [q]; exact_mod_cast a.pos
  have hβ : 0 ≤ β := abs_nonneg _
  have hp : 0 ≤ p := rationalPeak_nonneg hN0.le hq.le
  have hL : 0 ≤ L := by
    have := Real.log_nonneg (show 1 ≤ 10 * N by linarith)
    dsimp [L]; linarith
  have hδ : q * β ≤ 1 / R := by
    have hh := mul_le_mul_of_nonneg_left happrox hq.le
    have heq : q * (1 / (q * R)) = 1 / R := by field_simp <;> ring
    change q * β ≤ q * (1 / (q * R)) at hh
    rw [heq] at hh
    exact hh
  have hclose : q ^ 2 * β ≤ 1 := by
    have hqr : q / R ≤ 1 := (div_le_one hR0).mpr hqR
    have hh := mul_le_mul_of_nonneg_left hδ hq.le
    simp only [div_eq_mul_inv, one_mul] at hqr hh
    nlinarith only [hqr, hh]
  have ha : |α - (a : ℝ)| ≤ 1 / (a.den : ℝ) ^ 2 :=
    (le_div_iff₀ (sq_pos_of_pos hq)).mpr (by nlinarith only [hclose])
  have hpdef : p * (q * (1 + N * β)) = N := by
    dsimp [p, rationalPeak, β]
    exact div_mul_cancel₀ _ (by positivity)
  have hNR : 0 ≤ N / R := div_nonneg hN0.le hR0.le
  by_cases hnear : N * β ≤ 1
  · have hNq : N / q ≤ 2 * p := by
      apply (div_le_iff₀ hq).mpr
      have hh := mul_le_mul_of_nonneg_left hnear (mul_nonneg hp hq.le)
      nlinarith only [hpdef, hh]
    have hh := hyperbolic_caps_common α a N M hN hM (by linarith) ha
    have hcost : (M : ℝ) + q + N / q ≤
        10 * ((M : ℝ) + R + N / R + p) := by
      have hM0 : (0 : ℝ) ≤ M := by positivity
      nlinarith only [hqR, hNq, hM0, hR0, hNR, hp]
    have hmult := mul_le_mul_of_nonneg_right hcost hL
    dsimp [q, L, p] at *
    nlinarith only [hh, hmult]
  · have hfar : 1 < N * β := lt_of_not_ge hnear
    have hβpos : 0 < β := by nlinarith only [hfar, hN0]
    obtain ⟨b, hb, hbmin, hbmax⟩ := exists_transferred_approx α a hβpos hclose
    have hb0 : (0 : ℝ) < b.den := by exact_mod_cast b.pos
    have hqb : 0 < q * β := mul_pos hq hβpos
    have hNδ : 1 ≤ N * (q * β) := by
      have hh := mul_le_mul_of_nonneg_right hq1 (mul_nonneg hN0.le hβ)
      nlinarith only [hfar, hh]
    have hbinN : (b.den : ℝ) ≤ 5 * N := by
      apply hbmax.trans
      exact (div_le_iff₀ hqb).mpr (by nlinarith only [hNδ])
    have hbpeak : (b.den : ℝ) ≤ 10 * p := by
      apply hbmax.trans
      apply (div_le_iff₀ hqb).mpr
      have hh := mul_le_mul_of_nonneg_left (le_of_lt hfar) (mul_nonneg hp hq.le)
      have hn : N * 1 ≤ N * (2 * p * q * β) := by nlinarith only [hpdef, hh]
      have hh' := (mul_le_mul_iff_right₀ hN0).mp hn
      nlinarith only [hh']
    have hbprod : 3 ≤ 4 * (q * β) * b.den := by
      have hh := (div_le_iff₀ (by positivity : 0 < 4 * (q * β))).mp hbmin
      nlinarith only [hh]
    have hNb : N / (b.den : ℝ) ≤ 2 * N / R := by
      have hrδ : R * (q * β) ≤ 1 := by
        simpa only [mul_comm R] using (le_div_iff₀ hR0).mp hδ
      have hh := mul_le_mul_of_nonneg_left hbprod hR0.le
      have hh' := mul_le_mul_of_nonneg_right hrδ hb0.le
      have hRb : R ≤ 2 * (b.den : ℝ) := by nlinarith only [hh, hh']
      apply (div_le_div_iff₀ hb0 hR0).mpr
      nlinarith only [mul_le_mul_of_nonneg_left hRb hN0.le]
    have hh := hyperbolic_caps_common α b N M hN hM hbinN hb
    have hcost : (M : ℝ) + b.den + N / b.den ≤
        10 * ((M : ℝ) + R + N / R + p) := by
      have hM0 : (0 : ℝ) ≤ M := by positivity
      rw [mul_div_assoc] at hNb
      nlinarith only [hbpeak, hNb, hM0, hR0, hNR, hp]
    have hmult := mul_le_mul_of_nonneg_right hcost hL
    dsimp [q, L, p] at *
    nlinarith only [hh, hmult]



end
end GoldbachBeaumontSmooth
end

/- Source: SmoothPeakIntegral.lean -/
section

open MeasureTheory

namespace GoldbachBeaumontSmooth
noncomputable section

/-- The translated Cauchy kernel has uniformly bounded mass on every finite interval. -/
theorem cauchy_kernel_integral {A : ℝ} (hA : 0 < A) (c u v : ℝ) :
    (∫ x in u..v, A ^ 2 / (1 + (A * (x - c)) ^ 2)) ≤ Real.pi * A := by
  have hden (x : ℝ) : (1 + (A * (x - c)) ^ 2) ≠ 0 := by positivity
  have hc : Continuous (fun x : ℝ => A ^ 2 / (1 + (A * (x - c)) ^ 2)) := by
    fun_prop
  have hd (x : ℝ) : HasDerivAt (fun x : ℝ => A * Real.arctan (A * (x - c)))
      (A ^ 2 / (1 + (A * (x - c)) ^ 2)) x := by
    convert ((((hasDerivAt_id x).sub_const c).const_mul A).arctan.const_mul A) using 1 <;>
      simp only [id_eq, mul_one, sub_zero] <;> ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hc.intervalIntegrable u v)]
  have hu := Real.neg_pi_div_two_lt_arctan (A * (u - c))
  have hv := Real.arctan_lt_pi_div_two (A * (v - c))
  nlinarith [mul_lt_mul_of_pos_left hu hA, mul_lt_mul_of_pos_left hv hA]

/-- A rational resonance has mass proportional to N/q². -/
theorem rational_peak_integral {N q : ℝ} (hN : 0 < N) (hq : 0 < q)
    (c u v : ℝ) (huv : u ≤ v) :
    (∫ x in u..v, (N / (q * (1 + N * |x - c|))) ^ 2) ≤ Real.pi * N / q ^ 2 := by
  have hden (x : ℝ) : q * (1 + N * |x - c|) ≠ 0 := by positivity
  have hc : Continuous (fun x : ℝ => (N / (q * (1 + N * |x - c|))) ^ 2) := by fun_prop
  have hd (x : ℝ) : (1 + (N * (x - c)) ^ 2) ≠ 0 := by positivity
  have hc' : Continuous (fun x : ℝ => (q ^ 2)⁻¹ * (N ^ 2 / (1 + (N * (x - c)) ^ 2))) := by fun_prop
  have hp (x : ℝ) : (N / (q * (1 + N * |x - c|))) ^ 2 ≤
      (q ^ 2)⁻¹ * (N ^ 2 / (1 + (N * (x - c)) ^ 2)) := by
    have habs := sq_abs (x - c)
    have hdenle : 1 + (N * (x - c)) ^ 2 ≤ (1 + N * |x - c|) ^ 2 := by
      rw [mul_pow, ← habs]
      nlinarith [mul_nonneg hN.le (abs_nonneg (x - c))]
    have hdiv := div_le_div_of_nonneg_left (sq_nonneg N)
      (show 0 < 1 + (N * (x - c)) ^ 2 by positivity) hdenle
    have hm := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ (q ^ 2)⁻¹)
    convert hm using 1 <;> field_simp <;> ring
  calc
    _ ≤ ∫ x in u..v, (q ^ 2)⁻¹ * (N ^ 2 / (1 + (N * (x - c)) ^ 2)) :=
      intervalIntegral.integral_mono_on huv (hc.intervalIntegrable u v)
        (hc'.intervalIntegrable u v) (fun x _ => hp x)
    _ = (q ^ 2)⁻¹ * (∫ x in u..v, N ^ 2 / (1 + (N * (x - c)) ^ 2)) := by
      rw [intervalIntegral.integral_const_mul]
    _ ≤ (q ^ 2)⁻¹ * (Real.pi * N) :=
      mul_le_mul_of_nonneg_left (cauchy_kernel_integral hN c u v) (by positivity)
    _ = _ := by ring


theorem center_scaled_bounds {q R u v t : ℝ} (hq : 0 < q) (hR : 0 < R)
    {a : ℤ} (ht : t ∈ Set.Icc u v) (he : |t - (a : ℝ) / q| ≤ 1 / (q * R)) :
    q * u - 1 / R ≤ a ∧ (a : ℝ) ≤ q * v + 1 / R := by
  have habs : |q * t - (a : ℝ)| ≤ 1 / R := by
    calc
      _ = q * |t - (a : ℝ) / q| := by
        have heq : q * t - (a : ℝ) = q * (t - (a : ℝ) / q) := by field_simp <;> ring
        rw [heq, abs_mul, abs_of_pos hq]
      _ ≤ q * (1 / (q * R)) := mul_le_mul_of_nonneg_left he hq.le
      _ = 1 / R := by field_simp <;> ring
  have htlo := mul_le_mul_of_nonneg_left ht.1 hq.le
  have hthi := mul_le_mul_of_nonneg_left ht.2 hq.le
  have ha := abs_le.mp habs
  constructor <;> linarith

/-- A cell of width v-u meets at most q(v-u)+3 denominator-q rational neighborhoods. -/
theorem active_centers_card {q R u v : ℝ} (hq : 0 < q) (hR : 1 ≤ R)
    (S : Finset ℤ)
    (hS : ∀ a ∈ S, ∃ t ∈ Set.Icc u v, |t - (a : ℝ) / q| ≤ 1 / (q * R))
    (huv : u ≤ v) : (S.card : ℝ) ≤ q * (v - u) + 3 := by
  classical
  by_cases hne : S.Nonempty
  · let lo := S.min' hne
    let hi := S.max' hne
    have hlo : lo ∈ S := S.min'_mem hne
    have hhi : hi ∈ S := S.max'_mem hne
    have hle : lo ≤ hi := Finset.min'_le S hi hhi
    have hsub : S ⊆ Finset.Icc lo hi := by
      intro a ha
      exact Finset.mem_Icc.mpr ⟨Finset.min'_le S a ha, Finset.le_max' S a ha⟩
    have hc := Finset.card_le_card hsub
    rw [Int.card_Icc] at hc
    have hc' : (S.card : ℤ) ≤ ((hi + 1 - lo).toNat : ℤ) := by exact_mod_cast hc
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ hi + 1 - lo)] at hc'
    have hnat : (S.card : ℤ) + lo ≤ hi + 1 := by omega
    have hreal : (S.card : ℝ) + lo ≤ hi + 1 := by exact_mod_cast hnat
    obtain ⟨t, ht, he⟩ := hS lo hlo
    obtain ⟨s, hs, hf⟩ := hS hi hhi
    have hl := (center_scaled_bounds hq (by linarith : 0 < R) ht he).1
    have hh := (center_scaled_bounds hq (by linarith : 0 < R) hs hf).2
    have hRinv : 1 / R ≤ 1 := (div_le_one (by linarith : 0 < R)).mpr hR
    linarith
  · have hempty := Finset.not_nonempty_iff_eq_empty.mp hne
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    have := mul_nonneg hq.le (sub_nonneg.mpr huv)
    linarith



theorem reciprocal_denominator_sums {P R : ℕ} (hP : 0 < P) (hPR : P ≤ R) :
    (∑ q ∈ Finset.Ioc P R, (q : ℝ)⁻¹) ≤ 1 + Real.log R ∧
      (∑ q ∈ Finset.Ioc P R, ((q : ℝ) ^ 2)⁻¹) ≤ (P : ℝ)⁻¹ := by
  constructor
  · calc
      _ ≤ ∑ q ∈ Finset.Icc 1 R, (q : ℝ)⁻¹ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro q hq
          have hq' := Finset.mem_Ioc.mp hq
          exact Finset.mem_Icc.mpr ⟨by omega, hq'.2⟩
        · intro q _ _; positivity
      _ ≤ _ := by
        simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
          using harmonic_le_one_add_log R
  · exact (sum_Ioc_inv_sq_le_sub (Nat.ne_of_gt hP) hPR).trans
      (sub_le_self _ (by positivity))

/-- The total resonance mass meeting a cell gains either its width or 1/P. -/
theorem active_peaks_integral {N u v : ℝ} (hN : 0 < N) (huv : u ≤ v)
    {P R : ℕ} (hP : 0 < P) (hPR : P ≤ R)
    (S : ℕ → Finset ℤ)
    (hS : ∀ q ∈ Finset.Ioc P R, ∀ a ∈ S q,
      ∃ t ∈ Set.Icc u v, |t - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * R)) :
    (∫ t in u..v, ∑ q ∈ Finset.Ioc P R, ∑ a ∈ S q,
      (N / ((q : ℝ) * (1 + N * |t - (a : ℝ) / q|))) ^ 2) ≤
      Real.pi * N * ((v - u) * (1 + Real.log R) + 3 / (P : ℝ)) := by
  have hR : (1 : ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R by omega)
  have hq (q : ℕ) (hq' : q ∈ Finset.Ioc P R) : (0 : ℝ) < q := by
    have := (Finset.mem_Ioc.mp hq').1
    exact_mod_cast (show 0 < q by omega)
  have hc (q : ℕ) (hq' : q ∈ Finset.Ioc P R) (a : ℤ) :
      Continuous (fun t : ℝ => (N / ((q : ℝ) * (1 + N * |t - (a : ℝ) / q|))) ^ 2) := by
    have hden (t : ℝ) : (q : ℝ) * (1 + N * |t - (a : ℝ) / q|) ≠ 0 := by
      have := hq q hq'; positivity
    fun_prop
  rw [intervalIntegral.integral_finsetSum
    (fun q hq' => (continuous_finsetSum (S q) (fun a _ => hc q hq' a)).intervalIntegrable u v)]
  have hmass (q : ℕ) (hq' : q ∈ Finset.Ioc P R) :
      (∫ t in u..v, ∑ a ∈ S q,
        (N / ((q : ℝ) * (1 + N * |t - (a : ℝ) / q|))) ^ 2) ≤
      Real.pi * N * ((v - u) / q + 3 / (q : ℝ) ^ 2) := by
    rw [intervalIntegral.integral_finsetSum (fun a _ => (hc q hq' a).intervalIntegrable u v)]
    have hcard := active_centers_card (hq q hq') hR (S q) (hS q hq') huv
    calc
      _ ≤ ∑ a ∈ S q, Real.pi * N / (q : ℝ) ^ 2 :=
        Finset.sum_le_sum (fun a _ => rational_peak_integral hN (hq q hq') ((a : ℝ) / q) u v huv)
      _ = (S q).card * (Real.pi * N / (q : ℝ) ^ 2) := by simp
      _ ≤ ((q : ℝ) * (v - u) + 3) * (Real.pi * N / (q : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by field_simp <;> ring
  calc
    _ ≤ ∑ q ∈ Finset.Ioc P R, Real.pi * N * ((v - u) / q + 3 / (q : ℝ) ^ 2) :=
      Finset.sum_le_sum hmass
    _ = Real.pi * N * ((v - u) * (∑ q ∈ Finset.Ioc P R, (q : ℝ)⁻¹) +
        3 * (∑ q ∈ Finset.Ioc P R, ((q : ℝ) ^ 2)⁻¹)) := by
      simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_add_distrib, mul_add]
    _ ≤ _ := by
      obtain ⟨h1, h2⟩ := reciprocal_denominator_sums hP hPR
      have hh1 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr huv)
      have hh2 := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 3)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [div_eq_mul_inv] using add_le_add hh1 hh2



end
end GoldbachBeaumontSmooth
end

/- Source: SmoothBilinear.lean -/
section

open Finset
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open OAI.Problem337

namespace GoldbachBeaumontSmooth
noncomputable section

def hyperbolicCaps (N : ℝ) (M : ℕ) (α : ℝ) : ℝ :=
  ∑ m ∈ Ioc 0 M, RationalPhaseSpacing.truncatedInv (N / m)
    (RationalPhaseSpacing.intDistance (α * m))

theorem hyperbolicCaps_eq_int (N : ℝ) (M : ℕ) (α : ℝ) :
    hyperbolicCaps N M α = ∑ m ∈ Icc 1 (M : ℤ),
      RationalPhaseSpacing.truncatedInv (N / (m : ℝ))
        (RationalPhaseSpacing.intDistance (α * m)) := by
  unfold hyperbolicCaps
  apply Finset.sum_nbij' (fun d : ℕ => (d : ℤ)) Int.toNat
  · intro d hd
    obtain ⟨hd0, hdA⟩ := Finset.mem_Ioc.mp hd
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hd0, by exact_mod_cast hdA⟩
  · intro d hd
    obtain ⟨hd1, hdA⟩ := Finset.mem_Icc.mp hd
    apply Finset.mem_Ioc.mpr
    omega
  · intro d _; exact Int.toNat_natCast d
  · intro d hd
    exact Int.toNat_of_nonneg (by have := (Finset.mem_Icc.mp hd).1; omega)
  · intro d _; simp

theorem hyperbolicCaps_nonneg {N : ℝ} (hN : 0 ≤ N) (M : ℕ) (α : ℝ) :
    0 ≤ hyperbolicCaps N M α := by
  apply Finset.sum_nonneg
  intro m _
  exact RationalPhaseSpacing.truncatedInv_nonneg (by positivity)
    (RationalPhaseSpacing.intDistance_nonneg _)

theorem norm_phase_Ioc_mul_le_caps (α : ℝ) (N d A B : ℕ)
    (hAB : A ≤ B) (hB : B ≤ N / d) :
    ‖∑ k ∈ Ioc A B, RealPhase.phase (α * (d * k : ℕ))‖ ≤
      2 * RationalPhaseSpacing.truncatedInv ((N : ℝ) / d)
        (RationalPhaseSpacing.intDistance (α * d)) := by
  have heq : (∑ k ∈ Ioc A B, RealPhase.phase (α * (d * k : ℕ))) =
      (∑ k ∈ Ioc 0 B, RealPhase.phase (α * (d * k : ℕ))) -
      ∑ k ∈ Ioc 0 A, RealPhase.phase (α * (d * k : ℕ)) := by
    apply eq_sub_iff_add_eq.mpr
    simpa only [add_comm] using sum_Ioc_consecutive
      (fun k => RealPhase.phase (α * (d * k : ℕ))) (Nat.zero_le A) hAB
  rw [heq]
  have h1 := VaughanHyperbolic.norm_phase_Ioc_mul_le_variable α N d B hB
  have h2 := VaughanHyperbolic.norm_phase_Ioc_mul_le_variable α N d A (hAB.trans hB)
  exact (norm_sub_le _ _).trans (by linarith)

theorem norm_log_phase_Ioc_mul_le_caps (α : ℝ) (N d A B : ℕ)
    (hN : 1 ≤ N) (hAB : A ≤ B) (hB : B ≤ N / d) :
    ‖∑ k ∈ Ioc A B, (Real.log k : ℂ) * RealPhase.phase (α * (d * k : ℕ))‖ ≤
      4 * Real.log N * RationalPhaseSpacing.truncatedInv ((N : ℝ) / d)
        (RationalPhaseSpacing.intDistance (α * d)) := by
  let C := RationalPhaseSpacing.truncatedInv ((N : ℝ) / d)
    (RationalPhaseSpacing.intDistance (α * d))
  have hC : 0 ≤ C := RationalPhaseSpacing.truncatedInv_nonneg (by positivity)
    (RationalPhaseSpacing.intDistance_nonneg _)
  have hprefix (k : ℕ) (hk : k ≤ N / d) :
      ‖∑ j ∈ Ioc 0 k, (Real.log j : ℂ) * RealPhase.phase (α * (d * j : ℕ))‖ ≤
      2 * Real.log N * C := by
    by_cases hk0 : k = 0
    · simp only [hk0, Ioc_self, sum_empty, norm_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hN))) hC
    have hkpos : (0 : ℝ) < k := by exact_mod_cast (Nat.pos_of_ne_zero hk0)
    have hlog : Real.log k ≤ Real.log N := Real.log_le_log hkpos
      (by exact_mod_cast hk.trans (Nat.div_le_self N d))
    have hh := Vaughan.log_weighted_sum_norm_le
      (fun j => RealPhase.phase (α * (d * j : ℕ))) k C
      (fun j hj => VaughanHyperbolic.norm_phase_Ioc_mul_le_variable α N d j (hj.trans hk))
    exact hh.trans (by nlinarith [mul_le_mul_of_nonneg_left hlog hC])
  have heq : (∑ k ∈ Ioc A B, (Real.log k : ℂ) * RealPhase.phase (α * (d * k : ℕ))) =
      (∑ k ∈ Ioc 0 B, (Real.log k : ℂ) * RealPhase.phase (α * (d * k : ℕ))) -
      ∑ k ∈ Ioc 0 A, (Real.log k : ℂ) * RealPhase.phase (α * (d * k : ℕ)) := by
    apply eq_sub_iff_add_eq.mpr
    simpa only [add_comm] using sum_Ioc_consecutive
      (fun k => (Real.log k : ℂ) * RealPhase.phase (α * (d * k : ℕ))) (Nat.zero_le A) hAB
  rw [heq]
  exact (norm_sub_le _ _).trans (by have h1 := hprefix B hB; have h2 := hprefix A (hAB.trans hB); linarith)

/-- Uniformly bounded outer coefficients and two arbitrary hyperbolic endpoints. -/
theorem norm_smooth_bilinear_le_caps (α : ℝ) (N M : ℕ) (c : ℕ → ℂ)
    (A B : ℕ → ℕ) {W : ℝ} (hW : 0 ≤ W)
    (hc : ∀ m ∈ Ioc 0 M, ‖c m‖ ≤ W)
    (hAB : ∀ m ∈ Ioc 0 M, A m ≤ B m)
    (hB : ∀ m ∈ Ioc 0 M, B m ≤ N / m) :
    ‖∑ m ∈ Ioc 0 M, c m * ∑ k ∈ Ioc (A m) (B m),
      RealPhase.phase (α * (m * k : ℕ))‖ ≤ 2 * W * hyperbolicCaps N M α := by
  calc
    _ ≤ ∑ m ∈ Ioc 0 M, ‖c m * ∑ k ∈ Ioc (A m) (B m),
        RealPhase.phase (α * (m * k : ℕ))‖ := norm_sum_le _ _
    _ ≤ ∑ m ∈ Ioc 0 M, 2 * W * RationalPhaseSpacing.truncatedInv ((N : ℝ) / m)
        (RationalPhaseSpacing.intDistance (α * m)) := by
      apply sum_le_sum
      intro m hm
      rw [norm_mul]
      have hh := mul_le_mul (hc m hm) (norm_phase_Ioc_mul_le_caps α N m (A m) (B m)
        (hAB m hm) (hB m hm)) (norm_nonneg _) hW
      nlinarith only [hh]
    _ = _ := by rw [hyperbolicCaps, mul_sum]

/-- The same smooth factor can carry the logarithm occurring in Heath-Brown's identity. -/
theorem norm_log_smooth_bilinear_le_caps (α : ℝ) (N M : ℕ) (c : ℕ → ℂ)
    (A B : ℕ → ℕ) {W : ℝ} (hW : 0 ≤ W) (hN : 1 ≤ N)
    (hc : ∀ m ∈ Ioc 0 M, ‖c m‖ ≤ W)
    (hAB : ∀ m ∈ Ioc 0 M, A m ≤ B m)
    (hB : ∀ m ∈ Ioc 0 M, B m ≤ N / m) :
    ‖∑ m ∈ Ioc 0 M, c m * ∑ k ∈ Ioc (A m) (B m),
      (Real.log k : ℂ) * RealPhase.phase (α * (m * k : ℕ))‖ ≤
      4 * W * Real.log N * hyperbolicCaps N M α := by
  calc
    _ ≤ ∑ m ∈ Ioc 0 M, ‖c m * ∑ k ∈ Ioc (A m) (B m),
        (Real.log k : ℂ) * RealPhase.phase (α * (m * k : ℕ))‖ := norm_sum_le _ _
    _ ≤ ∑ m ∈ Ioc 0 M, 4 * W * Real.log N * RationalPhaseSpacing.truncatedInv ((N : ℝ) / m)
        (RationalPhaseSpacing.intDistance (α * m)) := by
      apply sum_le_sum
      intro m hm
      rw [norm_mul]
      have hh := mul_le_mul (hc m hm) (norm_log_phase_Ioc_mul_le_caps α N m (A m) (B m)
        hN (hAB m hm) (hB m hm)) (norm_nonneg _) hW
      nlinarith only [hh]
    _ = _ := by rw [hyperbolicCaps, mul_sum]

end
end GoldbachBeaumontSmooth
end

/- Source: SmoothLocalEnergy.lean -/
section

open Finset MeasureTheory
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux

namespace GoldbachBeaumontSmooth
noncomputable section

/-- Only the finitely many rational neighborhoods meeting the cell are retained. -/
def activeCenters (q R : ℕ) (u v : ℝ) : Finset ℤ := by
  classical
  exact (Icc ⌊(q : ℝ) * u - 1 / (R : ℝ)⌋ ⌈(q : ℝ) * v + 1 / (R : ℝ)⌉).filter
    (fun a => ∃ t ∈ Set.Icc u v, |t - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * R))

theorem mem_activeCenters {q R : ℕ} (hq : 0 < q) (hR : 0 < R)
    {u v t : ℝ} {a : ℤ} (ht : t ∈ Set.Icc u v)
    (ha : |t - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * R)) :
    a ∈ activeCenters q R u v := by
  classical
  have hh := center_scaled_bounds (by exact_mod_cast hq : (0 : ℝ) < q)
    (by exact_mod_cast hR : (0 : ℝ) < R) ht ha
  rw [activeCenters, mem_filter]
  refine ⟨mem_Icc.mpr ⟨?_, ?_⟩, t, ht, ha⟩
  · have h := (Int.floor_le ((q : ℝ) * u - 1 / (R : ℝ))).trans hh.1
    exact_mod_cast h
  · have h := hh.2.trans (Int.le_ceil ((q : ℝ) * v + 1 / (R : ℝ)))
    exact_mod_cast h

theorem activeCenters_spec (q R : ℕ) (u v : ℝ) (a : ℤ)
    (ha : a ∈ activeCenters q R u v) :
    ∃ t ∈ Set.Icc u v, |t - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * R) := by
  classical
  exact (mem_filter.mp ha).2

set_option maxHeartbeats 400000 in
/-- A smooth bilinear sum has small local energy away from low-denominator wide arcs. -/
theorem masked_smooth_local_energy (F : ℝ → ℂ) (hFcont : Continuous F)
    (T : Set ℝ) (hT : MeasurableSet T) {u v : ℝ} (huv : u ≤ v)
    (N : ℝ) (M P R : ℕ) {W : ℝ} (hW : 0 ≤ W)
    (hN : 1 ≤ N) (hM : (M : ℝ) ≤ N) (hP : 0 < P) (hPR : P ≤ R)
    (hRN : (R : ℝ) ≤ N)
    (hF : ∀ t ∈ Set.Icc u v, ‖F t‖ ≤ W * hyperbolicCaps N M t)
    (hcover : ∀ t ∈ Set.Icc u v, t ∈ T → ∃ a : ℚ,
      a.den ≤ R ∧ |t - (a : ℝ)| ≤ 1 / ((a.den : ℝ) * R) ∧
        (P < a.den ∨ rationalPeak N a.den (t - (a : ℝ)) ≤ 4 * R)) :
    let K := 80 * W * (1 + Real.log (10 * N))
    let E := (M : ℝ) + 5 * R + N / R
    (∫ t in u..v, T.indicator (fun t => ‖F t‖ ^ 2) t) ≤
      2 * K ^ 2 * (E ^ 2 * (v - u) +
        Real.pi * N * ((v - u) * (1 + Real.log R) + 3 / (P : ℝ))) := by
  classical
  let K := 80 * W * (1 + Real.log (10 * N))
  let E := (M : ℝ) + 5 * R + N / R
  let G (t : ℝ) := ∑ q ∈ Ioc P R, ∑ a ∈ activeCenters q R u v,
    (N / ((q : ℝ) * (1 + N * |t - (a : ℝ) / q|))) ^ 2
  have hN0 : 0 < N := by linarith
  have hRpos : 0 < R := hP.trans_le hPR
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hRpos
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hRpos
  have hL : 0 ≤ 1 + Real.log (10 * N) := by
    have := Real.log_nonneg (show 1 ≤ 10 * N by linarith)
    linarith
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hG0 (t : ℝ) : 0 ≤ G t := by
    apply sum_nonneg; intro q _
    apply sum_nonneg; intro a _
    exact sq_nonneg _
  have hGc : Continuous G := by
    apply continuous_finsetSum
    intro q hq
    have hq0 : (0 : ℝ) < q := by
      have := (mem_Ioc.mp hq).1
      exact_mod_cast (show 0 < q by omega)
    apply continuous_finsetSum
    intro a _
    have hden (t : ℝ) : (q : ℝ) * (1 + N * |t - (a : ℝ) / q|) ≠ 0 := by positivity
    fun_prop
  have hpoint (t : ℝ) (ht : t ∈ Set.Icc u v) :
      T.indicator (fun t => ‖F t‖ ^ 2) t ≤ 2 * K ^ 2 * (E ^ 2 + G t) := by
    by_cases htT : t ∈ T
    · rw [Set.indicator_of_mem htT]
      obtain ⟨a, haR, ha, halow⟩ := hcover t ht htT
      have hanum : a.num ∈ activeCenters a.den R u v :=
        mem_activeCenters a.pos hRpos ht (by simpa only [Rat.cast_def] using ha)
      let p := if P < a.den then rationalPeak N a.den (t - (a : ℝ)) else 0
      have hp : 0 ≤ p := by
        dsimp [p]; split_ifs
        · exact rationalPeak_nonneg hN0.le (by positivity)
        · exact le_rfl
      have hpG : p ^ 2 ≤ G t := by
        by_cases haP : P < a.den
        · have hq : a.den ∈ Ioc P R := mem_Ioc.mpr ⟨haP, haR⟩
          have h1 := single_le_sum
            (fun b (_ : b ∈ activeCenters a.den R u v) => sq_nonneg
              (N / ((a.den : ℝ) * (1 + N * |t - (b : ℝ) / a.den|)))) hanum
          have h2 := single_le_sum (fun q (_ : q ∈ Ioc P R) =>
            sum_nonneg (fun b (_ : b ∈ activeCenters q R u v) => sq_nonneg
              (N / ((q : ℝ) * (1 + N * |t - (b : ℝ) / q|))))) hq
          dsimp [p, rationalPeak]
          simp only [if_pos haP]
          simpa only [Rat.cast_def] using h1.trans h2
        · simp only [p, if_neg haP, zero_pow (by decide : 2 ≠ 0)]
          exact hG0 t
      have hcap := hyperbolic_caps_decay t a N R M hN hM hR1 hRN
        (by exact_mod_cast haR) ha
      rw [← hyperbolicCaps_eq_int] at hcap
      have hbound : ‖F t‖ ≤ K * (E + p) := by
        have hh := (hF t ht).trans (mul_le_mul_of_nonneg_left hcap hW)
        have he : rationalPeak N a.den (t - (a : ℝ)) ≤ 4 * R + p := by
          by_cases haP : P < a.den
          · simp only [p, if_pos haP]
            linarith
          · have hh := halow.resolve_left haP
            simpa only [p, if_neg haP, add_zero] using hh
        have heK := mul_le_mul_of_nonneg_left he hK
        dsimp [K, E] at *
        nlinarith only [hh, heK]
      have hs : ‖F t‖ ^ 2 ≤ (K * (E + p)) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hK (add_nonneg hE hp))).mpr hbound
      have hsum : (E + p) ^ 2 ≤ 2 * (E ^ 2 + p ^ 2) := by nlinarith [sq_nonneg (E - p)]
      have hsumK := mul_le_mul_of_nonneg_left hsum (sq_nonneg K)
      have hpGK := mul_le_mul_of_nonneg_left hpG (sq_nonneg K)
      nlinarith only [hs, hsumK, hpGK]
    · rw [Set.indicator_of_notMem htT]
      positivity
  have hFI : IntervalIntegrable (fun t => ‖F t‖ ^ 2) volume u v :=
    (hFcont.norm.pow 2).intervalIntegrable u v
  have hTI : IntervalIntegrable (T.indicator (fun t => ‖F t‖ ^ 2)) volume u v :=
    ⟨hFI.1.indicator hT, hFI.2.indicator hT⟩
  have hBI : IntervalIntegrable (fun t => 2 * K ^ 2 * (E ^ 2 + G t)) volume u v :=
    (continuous_const.mul (continuous_const.add hGc)).intervalIntegrable u v
  have hmass := active_peaks_integral hN0 huv hP hPR
    (fun q => activeCenters q R u v) (fun q _ a ha => activeCenters_spec q R u v a ha)
  calc
    _ ≤ ∫ t in u..v, 2 * K ^ 2 * (E ^ 2 + G t) :=
      intervalIntegral.integral_mono_on huv hTI hBI hpoint
    _ = 2 * K ^ 2 * (E ^ 2 * (v - u) + ∫ t in u..v, G t) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add intervalIntegrable_const (hGc.intervalIntegrable u v),
        intervalIntegral.integral_const]
      simp only [smul_eq_mul]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      change E ^ 2 * (v - u) + (∫ t in u..v, G t) ≤ E ^ 2 * (v - u) +
        Real.pi * N * ((v - u) * (1 + Real.log R) + 3 / (P : ℝ))
      have hm : (∫ t in u..v, G t) ≤
          Real.pi * N * ((v - u) * (1 + Real.log R) + 3 / (P : ℝ)) := hmass
      linarith only [hm]


/-- A rational centre outside its wide neighborhood contributes only to the error scale. -/
theorem rationalPeak_le_of_separation {N R : ℝ} (hN : 0 ≤ N) (hR : 0 < R)
    (a : ℚ) (t : ℝ) (hsep : 1 / (4 * (a.den : ℝ) * R) ≤ |t - (a : ℝ)|) :
    rationalPeak N a.den (t - (a : ℝ)) ≤ 4 * R := by
  have hq : (0 : ℝ) < a.den := by exact_mod_cast a.pos
  unfold rationalPeak
  apply (div_le_iff₀ (by positivity : 0 < (a.den : ℝ) * (1 + N * |t - (a : ℝ)|))).mpr
  have hh := (div_le_iff₀ (by positivity : 0 < 4 * (a.den : ℝ) * R)).mp hsep
  have hn := mul_le_mul_of_nonneg_left hh hN
  nlinarith only [hn, mul_pos hq hR]

/-- Pointwise Dirichlet approximation plus low-centre separation supplies the local cover. -/
theorem dirichlet_cover_of_separation {N : ℝ} (hN : 0 ≤ N) {P R : ℕ}
    (hR : 0 < R) (t : ℝ)
    (hsep : ∀ a : ℚ, a.den ≤ P → 1 / (4 * (a.den : ℝ) * R) ≤ |t - (a : ℝ)|) :
    ∃ a : ℚ, a.den ≤ R ∧ |t - (a : ℝ)| ≤ 1 / ((a.den : ℝ) * R) ∧
      (P < a.den ∨ rationalPeak N a.den (t - (a : ℝ)) ≤ 4 * R) := by
  obtain ⟨a, ha, haR⟩ := Real.exists_rat_abs_sub_le_and_den_le t hR
  have hq : (0 : ℝ) < a.den := by exact_mod_cast a.pos
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  refine ⟨a, haR, ha.trans ?_, ?_⟩
  · apply one_div_le_one_div_of_le (by positivity : 0 < (a.den : ℝ) * R)
    nlinarith only [hq]
  · by_cases hp : P < a.den
    · exact Or.inl hp
    · exact Or.inr (rationalPeak_le_of_separation hN hR0 a t
        (hsep a (le_of_not_gt hp)))

/-- The cell form used after a single rational approximation at the mesh endpoint. -/
theorem smooth_cell_energy_of_separation (F : ℝ → ℂ) (hFcont : Continuous F)
    {u v : ℝ} (huv : u ≤ v) (N : ℝ) (M P R : ℕ) {W : ℝ} (hW : 0 ≤ W)
    (hN : 1 ≤ N) (hM : (M : ℝ) ≤ N) (hP : 0 < P) (hPR : P ≤ R)
    (hRN : (R : ℝ) ≤ N)
    (hF : ∀ t ∈ Set.Icc u v, ‖F t‖ ≤ W * hyperbolicCaps N M t)
    (hsep : ∀ t ∈ Set.Icc u v, ∀ a : ℚ, a.den ≤ P →
      1 / (4 * (a.den : ℝ) * R) ≤ |t - (a : ℝ)|) :
    let K := 80 * W * (1 + Real.log (10 * N))
    let E := (M : ℝ) + 5 * R + N / R
    (∫ t in u..v, ‖F t‖ ^ 2) ≤
      2 * K ^ 2 * (E ^ 2 * (v - u) +
        Real.pi * N * ((v - u) * (1 + Real.log R) + 3 / (P : ℝ))) := by
  have hh := masked_smooth_local_energy F hFcont Set.univ MeasurableSet.univ huv
    N M P R hW hN hM hP hPR hRN hF
    (fun t ht _ => dirichlet_cover_of_separation (by linarith) (hP.trans_le hPR) t (hsep t ht))
  simpa only [Set.indicator_univ] using hh



end
end GoldbachBeaumontSmooth
end

/- Source: SmoothEndpointSeparation.lean -/
section

open Finset

namespace GoldbachBeaumontSmooth
noncomputable section

/-- Multiplication by a small integer cannot turn a high-denominator centre into
one with denominator r when s*r is smaller than the original denominator. -/
theorem scaled_rational_gap (s : ℕ) (hs : 0 < s) (a b : ℚ)
    (hden : s * b.den < a.den) :
    1 ≤ (a.den : ℝ) * b.den * |(s : ℝ) * (a : ℝ) - (b : ℝ)| := by
  have hcross : (s : ℤ) * a.num * b.den - b.num * a.den ≠ 0 := by
    intro hz
    have hd : (a.den : ℤ) ∣ a.num * ((s * b.den : ℕ) : ℤ) := by
      refine ⟨b.num, ?_⟩
      push_cast
      nlinarith only [hz]
    have hd' := (Rat.isCoprime_num_den a).symm.dvd_of_dvd_mul_left hd
    have hdn : a.den ∣ s * b.den := by exact_mod_cast hd'
    have hle := Nat.le_of_dvd (Nat.mul_pos hs b.pos) hdn
    omega
  have hi := Int.one_le_abs hcross
  have hr : (1 : ℝ) ≤ |(s : ℝ) * a.num * b.den - b.num * a.den| := by exact_mod_cast hi
  have ha0 : (0 : ℝ) < a.den := by exact_mod_cast a.pos
  have hb0 : (0 : ℝ) < b.den := by exact_mod_cast b.pos
  have he : (s : ℝ) * a.num * b.den - b.num * a.den =
      (a.den : ℝ) * b.den * ((s : ℝ) * (a : ℝ) - (b : ℝ)) := by
    rw [Rat.cast_def a, Rat.cast_def b]
    field_simp <;> ring
  rw [he, abs_mul, abs_of_pos (mul_pos ha0 hb0)] at hr
  exact hr

/-- A high-denominator endpoint approximation keeps an entire scaled mesh cell
away from every sufficiently small denominator. -/
theorem scaled_cell_separation (s : ℕ) (hs : 0 < s) (a b : ℚ)
    {α θ R H : ℝ} (hR : 0 < R) (hH : 0 < H)
    (hqR : (a.den : ℝ) ≤ R) (hden : s * b.den < a.den)
    (hrR : 2 * (s : ℝ) * b.den ≤ R)
    (hrH : 4 * (s : ℝ) * b.den * R ≤ H)
    (happrox : |α - (a : ℝ)| ≤ 1 / ((a.den : ℝ) * R))
    (hcell : |θ - (s : ℝ) * α| ≤ (s : ℝ) / H) :
    1 / (4 * (b.den : ℝ) * R) ≤ |θ - (b : ℝ)| := by
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hq : (0 : ℝ) < a.den := by exact_mod_cast a.pos
  have hr : (0 : ℝ) < b.den := by exact_mod_cast b.pos
  have hg := scaled_rational_gap s hs a b hden
  have happ : (a.den : ℝ) * R * |α - (a : ℝ)| ≤ 1 := by
    have h := (le_div_iff₀ (mul_pos hq hR)).mp happrox
    nlinarith only [h]
  have hperr : 4 * (a.den : ℝ) * b.den * s * |α - (a : ℝ)| ≤ 2 := by
    have h := mul_le_mul_of_nonneg_right hrR
      (mul_nonneg (show (0 : ℝ) ≤ 2 * a.den by positivity) (abs_nonneg (α - (a : ℝ))))
    nlinarith only [h, happ]
  have hcoeff : 4 * (s : ℝ) * b.den * a.den ≤ H := by
    exact (mul_le_mul_of_nonneg_left hqR (by positivity)).trans hrH
  have hshift : 4 * (a.den : ℝ) * b.den * |θ - (s : ℝ) * α| ≤ 1 := by
    have h := (le_div_iff₀ hH).mp hcell
    have hh := mul_le_mul_of_nonneg_right hcoeff (abs_nonneg (θ - (s : ℝ) * α))
    have hmul : (s : ℝ) * (4 * (a.den : ℝ) * b.den * |θ - (s : ℝ) * α|) ≤ (s : ℝ) * 1 := by
      nlinarith only [h, hh]
    exact (mul_le_mul_iff_right₀ hsR).mp hmul
  have htri : |(s : ℝ) * (a : ℝ) - (b : ℝ)| ≤
      (s : ℝ) * |α - (a : ℝ)| + |θ - (s : ℝ) * α| + |θ - (b : ℝ)| := by
    have h1 := abs_sub_le ((s : ℝ) * (a : ℝ)) ((s : ℝ) * α) (b : ℝ)
    have h2 := abs_sub_le ((s : ℝ) * α) θ (b : ℝ)
    have he : |(s : ℝ) * (a : ℝ) - (s : ℝ) * α| = (s : ℝ) * |α - (a : ℝ)| := by
      rw [← mul_sub, abs_mul, abs_of_pos hsR, abs_sub_comm]
    rw [he] at h1
    rw [abs_sub_comm ((s : ℝ) * α) θ] at h2
    linarith only [h1, h2]
  have ht := mul_le_mul_of_nonneg_left htri (mul_nonneg hq.le hr.le)
  have hlast : 1 ≤ 4 * (a.den : ℝ) * b.den * |θ - (b : ℝ)| := by
    nlinarith only [hg, ht, hperr, hshift]
  have hlastR := mul_le_mul_of_nonneg_right hqR
    (show 0 ≤ 4 * (b.den : ℝ) * |θ - (b : ℝ)| by positivity)
  apply (div_le_iff₀ (by positivity : 0 < 4 * (b.den : ℝ) * R)).mpr
  nlinarith only [hlast, hlastR]

/-- The public form uses a single cutoff P and works for every scaled low centre. -/
theorem scaled_mesh_low_centres (s P : ℕ) (hs : 0 < s) (a : ℚ)
    {α θ R H : ℝ} (hR : 0 < R) (hH : 0 < H)
    (hPq : P < a.den) (hqR : (a.den : ℝ) ≤ R)
    (hPR : 2 * (P : ℝ) ≤ R) (hPH : 4 * (P : ℝ) * R ≤ H)
    (happrox : |α - (a : ℝ)| ≤ 1 / ((a.den : ℝ) * R))
    (hcell : |θ - (s : ℝ) * α| ≤ (s : ℝ) / H)
    (b : ℚ) (hb : s * b.den ≤ P) :
    1 / (4 * (b.den : ℝ) * R) ≤ |θ - (b : ℝ)| := by
  have hbR : (s : ℝ) * b.den ≤ P := by exact_mod_cast hb
  apply scaled_cell_separation s hs a b hR hH hqR (hb.trans_lt hPq) ?_ ?_ happrox hcell
  · linarith
  · have h := mul_le_mul_of_nonneg_right hbR hR.le
    nlinarith only [h, hPH]


end
end GoldbachBeaumontSmooth
end

/- Source: SmoothRectangle.lean -/
section

open Finset
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open OAI.Problem337

namespace GoldbachBeaumontSmooth
noncomputable section

def smoothWeight (b : Bool) (n : ℕ) : ℂ := if b then (Real.log n : ℂ) else 1

def boxWeight (b : Bool) (A B n : ℕ) : ℂ :=
  if A < n ∧ n ≤ B then smoothWeight b n else 0

def rectangleKernel (N L A B C D : ℕ) (e f : Bool) (α : ℝ) (m k : ℕ) : ℂ :=
  boxWeight e A B m * boxWeight f C D k *
    (if L < m*k ∧ m*k ≤ N then RealPhase.phase (α * (m*k : ℕ)) else 0)

def smoothRectangle (N L A B C D : ℕ) (e f : Bool) (α : ℝ) : ℂ :=
  ∑ m ∈ Ioc 0 N, ∑ k ∈ Ioc 0 N, rectangleKernel N L A B C D e f α m k

theorem smoothWeight_bound {N n : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N) (b : Bool) :
    ‖smoothWeight b n‖ ≤ 1 + Real.log N := by
  have hlN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hn.trans hnN)
  cases b
  · simpa [smoothWeight] using (show (1 : ℝ) ≤ 1 + Real.log N by linarith)
  · have hln : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
    have hl := Real.log_le_log (by exact_mod_cast (show 0 < n by omega))
      (by exact_mod_cast hnN : (n : ℝ) ≤ N)
    change ‖((Real.log (n : ℝ) : ℝ) : ℂ)‖ ≤ 1 + Real.log N
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hln]
    linarith

theorem boxWeight_bound {N n : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N)
    (b : Bool) (A B : ℕ) : ‖boxWeight b A B n‖ ≤ 1 + Real.log N := by
  unfold boxWeight
  split_ifs
  · exact smoothWeight_bound hn hnN b
  · simp only [norm_zero]
    have := Real.log_nonneg (show (1 : ℝ) ≤ N by exact_mod_cast hn.trans hnN)
    linarith

theorem norm_smoothWeight_Ioc_le_caps (α : ℝ) (N d A B : ℕ)
    (hN : 1 ≤ N) (hAB : A ≤ B) (hB : B ≤ N / d) (b : Bool) :
    ‖∑ k ∈ Ioc A B, smoothWeight b k * RealPhase.phase (α * (d*k : ℕ))‖ ≤
      4 * (1 + Real.log N) * RationalPhaseSpacing.truncatedInv ((N : ℝ) / d)
        (RationalPhaseSpacing.intDistance (α * d)) := by
  have hcap : 0 ≤ RationalPhaseSpacing.truncatedInv ((N : ℝ) / d)
      (RationalPhaseSpacing.intDistance (α * d)) :=
    RationalPhaseSpacing.truncatedInv_nonneg (by positivity)
      (RationalPhaseSpacing.intDistance_nonneg _)
  have hl : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  cases b
  · simp only [smoothWeight, Bool.false_eq_true, ↓reduceIte, one_mul]
    exact (norm_phase_Ioc_mul_le_caps α N d A B hAB hB).trans
      (by nlinarith [mul_nonneg hl hcap])
  · simp only [smoothWeight, ↓reduceIte]
    exact (norm_log_phase_Ioc_mul_le_caps α N d A B hN hAB hB).trans
      (by nlinarith)

theorem Ioc_min_left_eq (a b : ℕ) : Ioc (min a b) b = Ioc a b := by
  ext k
  simp only [mem_Ioc]
  omega

/-- The product cutoff leaves exactly one finite interval in the smooth factor. -/
theorem smooth_inner_interval (N L C D m : ℕ) (hm : 0 < m) (w : ℕ → ℂ) :
    (∑ k ∈ Ioc 0 N, if C < k ∧ k ≤ D ∧ L < m*k ∧ m*k ≤ N then w k else 0) =
      ∑ k ∈ Ioc (min (max C (L / m)) (min D (N / m))) (min D (N / m)), w k := by
  rw [Ioc_min_left_eq, ← sum_filter]
  congr 1
  ext k
  have hlow : L / m < k ↔ L < m*k := by
    rw [Nat.div_lt_iff_lt_mul hm, Nat.mul_comm k m]
  have hupp : k ≤ N / m ↔ m*k ≤ N := by
    rw [Nat.le_div_iff_mul_le hm, Nat.mul_comm k m]
  simp only [mem_filter, mem_Ioc, max_lt_iff, le_min_iff, hlow, hupp]
  have hdiv := Nat.div_le_self N m
  constructor
  · intro h
    exact ⟨⟨h.2.1, h.2.2.2.1⟩, h.2.2.1, h.2.2.2.2⟩
  · rintro ⟨⟨hC,hL⟩,hD,hN⟩
    have hkN : k ≤ N := (hupp.mpr hN).trans hdiv
    exact ⟨⟨by omega,hkN⟩,hC,hD,hL,hN⟩

theorem rectangle_inner (N L A B C D : ℕ) (e f : Bool) (α : ℝ)
    {m : ℕ} (hm : 0 < m) :
    (∑ k ∈ Ioc 0 N, rectangleKernel N L A B C D e f α m k) =
      boxWeight e A B m *
        ∑ k ∈ Ioc (min (max C (L/m)) (min D (N/m))) (min D (N/m)),
          smoothWeight f k * RealPhase.phase (α * (m*k : ℕ)) := by
  rw [← smooth_inner_interval N L C D m hm
    (fun k => smoothWeight f k * RealPhase.phase (α * (m*k : ℕ))), mul_sum]
  apply sum_congr rfl
  intro k _
  unfold rectangleKernel boxWeight
  by_cases h1 : A < m ∧ m ≤ B <;> by_cases h2 : C < k ∧ k ≤ D <;>
    by_cases h3 : L < m*k ∧ m*k ≤ N <;> simp [h1,h2,h3, and_assoc, mul_assoc]

/-- Hyperbolic splitting makes at least one variable at most sqrt N. -/
theorem hyperbola_split (N : ℕ) (F : ℕ → ℕ → ℂ)
    (hF : ∀ m k, N < m*k → F m k = 0) :
    (∑ m ∈ Ioc 0 N, ∑ k ∈ Ioc 0 N, F m k) =
      (∑ m ∈ Ioc 0 (Nat.sqrt N), ∑ k ∈ Ioc 0 N, F m k) +
      ∑ k ∈ Ioc 0 (Nat.sqrt N), ∑ m ∈ Ioc (Nat.sqrt N) N, F m k := by
  have hMN := Nat.sqrt_le_self N
  have hsplit := sum_Ioc_consecutive (fun m => ∑ k ∈ Ioc 0 N, F m k)
    (Nat.zero_le (Nat.sqrt N)) hMN
  rw [← hsplit]
  congr 1
  rw [sum_comm]
  symm
  apply sum_subset (Ioc_subset_Ioc_right hMN)
  intro k hk hnot
  apply sum_eq_zero
  intro m hm
  have hk' := mem_Ioc.mp hk
  have hm' := mem_Ioc.mp hm
  have hkl : Nat.sqrt N < k := by
    simp only [mem_Ioc, hk'.1, true_and, not_le] at hnot
    exact hnot
  have hprod := Nat.mul_le_mul (Nat.succ_le_of_lt hm'.1) (Nat.succ_le_of_lt hkl)
  exact hF m k ((Nat.lt_succ_sqrt N).trans_le hprod)

theorem rectangle_swap (N L A B C D : ℕ) (e f : Bool) (α : ℝ) (m k : ℕ) :
    rectangleKernel N L A B C D e f α m k =
      rectangleKernel N L C D A B f e α k m := by
  unfold rectangleKernel
  rw [Nat.mul_comm m k, mul_comm (boxWeight e A B m) (boxWeight f C D k)]

theorem rectangle_restrict_first (N L A B C D M k : ℕ) (e f : Bool) (α : ℝ)
    (hMN : M ≤ N) :
    (∑ m ∈ Ioc M N, rectangleKernel N L A B C D e f α m k) =
      ∑ m ∈ Ioc 0 N, rectangleKernel N L (max A M) B C D e f α m k := by
  have hsub : Ioc M N ⊆ Ioc 0 N := Ioc_subset_Ioc_left (Nat.zero_le M)
  calc
    _ = ∑ m ∈ Ioc M N, rectangleKernel N L (max A M) B C D e f α m k := by
      apply sum_congr rfl
      intro m hm
      have hmM := (mem_Ioc.mp hm).1
      simp only [rectangleKernel,boxWeight,max_lt_iff,hmM,and_true]
    _ = _ := by
      apply sum_subset hsub
      intro m hm hnot
      have hmM : m ≤ M := by
        have hmN := (mem_Ioc.mp hm).2
        simp only [mem_Ioc,hmN,and_true,not_lt] at hnot
        exact hnot
      have hbad : ¬ max A M < m := by omega
      simp [rectangleKernel,boxWeight,hbad]

theorem norm_short_rectangle_le (N L A B C D M : ℕ) (e f : Bool) (α : ℝ)
    (hN : 1 ≤ N) (hMN : M ≤ N) :
    ‖∑ m ∈ Ioc 0 M, ∑ k ∈ Ioc 0 N, rectangleKernel N L A B C D e f α m k‖ ≤
      4 * (1 + Real.log N) ^ 2 * hyperbolicCaps N M α := by
  have hlog : 0 ≤ 1 + Real.log N := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ N by exact_mod_cast hN)
    linarith
  calc
    _ ≤ ∑ m ∈ Ioc 0 M, ‖∑ k ∈ Ioc 0 N, rectangleKernel N L A B C D e f α m k‖ := norm_sum_le _ _
    _ ≤ ∑ m ∈ Ioc 0 M, 4 * (1 + Real.log N)^2 *
        RationalPhaseSpacing.truncatedInv ((N : ℝ) / m)
          (RationalPhaseSpacing.intDistance (α * m)) := by
      apply sum_le_sum
      intro m hm
      have hm' := mem_Ioc.mp hm
      rw [rectangle_inner N L A B C D e f α hm'.1, norm_mul]
      have hc := boxWeight_bound (Nat.succ_le_of_lt hm'.1) (hm'.2.trans hMN) e A B
      have hh := norm_smoothWeight_Ioc_le_caps α N m
        (min (max C (L/m)) (min D (N/m))) (min D (N/m)) hN (min_le_right _ _)
        (min_le_right _ _) f
      have hp := mul_le_mul hc hh (norm_nonneg _) hlog
      nlinarith only [hp]
    _ = _ := by rw [hyperbolicCaps,mul_sum]

/-- Complete smooth d2 estimate, including either or both logarithmic factors. -/
theorem norm_smoothRectangle_le_caps (N L A B C D : ℕ) (e f : Bool) (α : ℝ)
    (hN : 1 ≤ N) :
    ‖smoothRectangle N L A B C D e f α‖ ≤
      8 * (1 + Real.log N) ^ 2 * hyperbolicCaps N (Nat.sqrt N) α := by
  unfold smoothRectangle
  rw [hyperbola_split N _ (by
    intro m k hmk
    have hh : ¬m*k ≤ N := not_le.mpr hmk
    simp [rectangleKernel,hh])]
  have hright : (∑ k ∈ Ioc 0 (Nat.sqrt N), ∑ m ∈ Ioc (Nat.sqrt N) N,
      rectangleKernel N L A B C D e f α m k) =
      ∑ k ∈ Ioc 0 (Nat.sqrt N), ∑ m ∈ Ioc 0 N,
        rectangleKernel N L C D (max A (Nat.sqrt N)) B f e α k m := by
    apply sum_congr rfl
    intro k _
    rw [rectangle_restrict_first N L A B C D (Nat.sqrt N) k e f α (Nat.sqrt_le_self N)]
    apply sum_congr rfl
    intro m _
    exact rectangle_swap N L (max A (Nat.sqrt N)) B C D e f α m k
  rw [hright]
  have h1 := norm_short_rectangle_le N L A B C D (Nat.sqrt N) e f α hN (Nat.sqrt_le_self N)
  have h2 := norm_short_rectangle_le N L C D (max A (Nat.sqrt N)) B (Nat.sqrt N) f e α hN (Nat.sqrt_le_self N)
  exact (norm_add_le _ _).trans (by linarith)

theorem continuous_smoothRectangle (N L A B C D : ℕ) (e f : Bool) :
    Continuous (smoothRectangle N L A B C D e f) := by
  unfold smoothRectangle
  apply continuous_finsetSum
  intro m _
  apply continuous_finsetSum
  intro k _
  unfold rectangleKernel
  split_ifs
  · unfold RealPhase.phase
    fun_prop
  · fun_prop


/-- The analytic rectangle agrees with the original finite sharp rectangle,
even when its displayed dyadic endpoints extend beyond the product cutoff. -/
theorem smoothRectangle_eq_Ioc (N L A B C D : ℕ) (e f : Bool) (α : ℝ) :
    smoothRectangle N L A B C D e f α =
      ∑ m ∈ Ioc A B, ∑ k ∈ Ioc C D, if L < m * k ∧ m * k ≤ N then
        smoothWeight e m * smoothWeight f k * RealPhase.phase (α*(m*k : ℕ)) else 0 := by
  classical
  unfold smoothRectangle
  rw [← sum_product', ← sum_product']
  let S := (Ioc 0 N) ×ˢ (Ioc 0 N)
  let T := (Ioc A B) ×ˢ (Ioc C D)
  calc
    _ = ∑ p ∈ S ∩ T, rectangleKernel N L A B C D e f α p.1 p.2 := by
      symm
      apply sum_subset inter_subset_left
      intro p hp hnot
      have hn : p ∉ T := fun ht => hnot (mem_inter.mpr ⟨hp,ht⟩)
      by_cases hm : A < p.1 ∧ p.1 ≤ B
      · have hk : ¬ (C < p.2 ∧ p.2 ≤ D) := by
          intro hk; exact hn (mem_product.mpr ⟨mem_Ioc.mpr hm,mem_Ioc.mpr hk⟩)
        simp [rectangleKernel,boxWeight,hk]
      · simp [rectangleKernel,boxWeight,hm]
    _ = ∑ p ∈ T, rectangleKernel N L A B C D e f α p.1 p.2 := by
      apply sum_subset inter_subset_right
      intro p hp hnot
      obtain ⟨hm,hk⟩ := mem_product.mp hp
      have hm0 : 0 < p.1 := by have := (mem_Ioc.mp hm).1; omega
      have hk0 : 0 < p.2 := by have := (mem_Ioc.mp hk).1; omega
      by_cases hprod : L < p.1 * p.2 ∧ p.1 * p.2 ≤ N
      · have hmN : p.1 ≤ N := (Nat.le_mul_of_pos_right p.1 hk0).trans hprod.2
        have hkN : p.2 ≤ N := (Nat.le_mul_of_pos_left p.2 hm0).trans hprod.2
        exact False.elim (hnot (mem_inter.mpr ⟨mem_product.mpr
          ⟨mem_Ioc.mpr ⟨hm0,hmN⟩,mem_Ioc.mpr ⟨hk0,hkN⟩⟩,hp⟩))
      · simp [rectangleKernel,hprod]
    _ = _ := by
      apply sum_congr rfl
      intro p hp
      obtain ⟨hm,hk⟩ := mem_product.mp hp
      have hm' := mem_Ioc.mp hm
      have hk' := mem_Ioc.mp hk
      simp only [rectangleKernel,boxWeight,if_pos hm',if_pos hk']
      split_ifs <;> simp

/-- A missing smooth factor is represented by the unit coefficient at one. -/
theorem smoothRectangle_one_factor (N L A B : ℕ) (e : Bool) (α : ℝ) :
    smoothRectangle N L A B 0 1 e false α =
      ∑ m ∈ Ioc A B, if m ∈ Ioc L N then
        smoothWeight e m * RealPhase.phase (α*(m : ℝ)) else 0 := by
  rw [smoothRectangle_eq_Ioc]
  simp [show Ioc (0:ℕ) 1 = {1} by decide, smoothWeight, mem_Ioc]

theorem smoothRectangle_zero_factors (N L : ℕ) (α : ℝ) :
    smoothRectangle N L 0 1 0 1 false false α =
      if 1 ∈ Ioc L N then RealPhase.phase α else 0 := by
  rw [smoothRectangle_one_factor]
  simp [show Ioc (0:ℕ) 1 = {1} by decide, smoothWeight]

theorem positive_Ico_eq_Ioc {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    Ico a b = Ioc (a-1) (b-1) := by
  ext m
  simp only [mem_Ico,mem_Ioc]
  omega


end
end GoldbachBeaumontSmooth
end

/- Source: SmoothRectangleEnergy.lean -/
section

open Finset MeasureTheory
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open OAI.Problem337

namespace GoldbachBeaumontSmooth
noncomputable section

theorem hyperbolicCaps_mono {N Z : ℝ} (hN : 0 ≤ N) (hNZ : N ≤ Z)
    {M K : ℕ} (hMK : M ≤ K) (α : ℝ) : hyperbolicCaps N M α ≤ hyperbolicCaps Z K α := by
  unfold hyperbolicCaps
  calc
    _ ≤ ∑ m ∈ Ioc 0 M, RationalPhaseSpacing.truncatedInv (Z / m)
        (RationalPhaseSpacing.intDistance (α * m)) := by
      apply sum_le_sum
      intro m _
      apply RationalPhaseSpacing.truncatedInv_mono_cap
      exact div_le_div_of_nonneg_right hNZ (Nat.cast_nonneg _)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right hMK)
      (fun m _ _ => RationalPhaseSpacing.truncatedInv_nonneg
        (div_nonneg (hN.trans hNZ) (Nat.cast_nonneg _))
        (RationalPhaseSpacing.intDistance_nonneg _))

/-- Every shorter initial segment is estimated using the same master scale. -/
theorem norm_smoothRectangle_le_master (N Z L A B C D : ℕ) (e f : Bool) (α : ℝ)
    (hZ : 1 ≤ Z) (hNZ : N ≤ Z) :
    ‖smoothRectangle N L A B C D e f α‖ ≤
      8 * (1 + Real.log Z) ^ 2 * hyperbolicCaps Z (Nat.sqrt Z) α := by
  have hcapZ : 0 ≤ hyperbolicCaps Z (Nat.sqrt Z) α := hyperbolicCaps_nonneg (Nat.cast_nonneg _) _ _
  by_cases hN : N = 0
  · subst N
    simp only [smoothRectangle,Ioc_self,sum_empty,norm_zero]
    positivity
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN
  have hlogN : 0 ≤ 1 + Real.log N := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ N by exact_mod_cast hN1)
    linarith
  have hlogZ : 0 ≤ 1 + Real.log Z := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ Z by exact_mod_cast hZ)
    linarith
  have hlog : 1 + Real.log N ≤ 1 + Real.log Z := by
    have := Real.log_le_log (show (0 : ℝ) < N by exact_mod_cast Nat.pos_of_ne_zero hN)
      (show (N : ℝ) ≤ Z by exact_mod_cast hNZ)
    linarith
  have hpow : 8 * (1 + Real.log N)^2 ≤ 8 * (1 + Real.log Z)^2 := by gcongr
  have hcaps := hyperbolicCaps_mono (Nat.cast_nonneg N)
    (by exact_mod_cast hNZ : (N : ℝ) ≤ Z) (Nat.sqrt_le_sqrt hNZ) α
  exact (norm_smoothRectangle_le_caps N L A B C D e f α hN1).trans
    (mul_le_mul hpow hcaps (hyperbolicCaps_nonneg (Nat.cast_nonneg _) _ _) (by positivity))

/-- The actual d2 rectangle on a scaled cell, including uniform shorter prefixes. -/
theorem smoothRectangle_scaled_cell_energy (N Z L A B C D : ℕ) (e f : Bool)
    (s P Q R : ℕ) (hs : 0 < s) (hZ : 1 ≤ Z) (hNZ : N ≤ Z)
    (hP : 0 < P) (hPR : P ≤ R) (hRZ : R ≤ Z) (hsP : s * P ≤ Q)
    (a : ℚ) {α H : ℝ} (hH : 0 < H) (hQq : Q < a.den)
    (hqR : a.den ≤ R) (hQR : 2 * (Q : ℝ) ≤ R) (hQH : 4 * (Q : ℝ) * R ≤ H)
    (happrox : |α - (a : ℝ)| ≤ 1 / ((a.den : ℝ) * R)) :
    let K := 640 * (1 + Real.log Z)^2 * (1 + Real.log (10 * (Z : ℝ)))
    let E := (Nat.sqrt Z : ℝ) + 5 * R + (Z : ℝ) / R
    (∫ t in α..α + 1/H, ‖smoothRectangle N L A B C D e f ((s : ℝ)*t)‖^2) ≤
      (s : ℝ)⁻¹ * (2 * K^2 * (E^2 * ((s : ℝ)/H) +
        Real.pi * Z * (((s : ℝ)/H) * (1 + Real.log R) + 3/(P : ℝ)))) := by
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hRpos : 0 < R := hP.trans_le hPR
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hRpos
  have huv : (s : ℝ)*α ≤ (s : ℝ)*(α+1/H) := by
    apply mul_le_mul_of_nonneg_left _ hsR.le
    have := one_div_pos.mpr hH
    linarith
  have hsep : ∀ θ ∈ Set.Icc ((s : ℝ)*α) ((s : ℝ)*(α+1/H)),
      ∀ b : ℚ, b.den ≤ P → 1/(4*(b.den : ℝ)*R) ≤ |θ-(b : ℝ)| := by
    intro θ hθ b hb
    have hcell : |θ-(s : ℝ)*α| ≤ (s : ℝ)/H := by
      rw [abs_of_nonneg (sub_nonneg.mpr hθ.1)]
      have hu := hθ.2
      simp only [mul_add, mul_one_div] at hu
      linarith
    apply scaled_mesh_low_centres s Q hs a hR0 hH hQq
      (by exact_mod_cast hqR) hQR hQH happrox hcell b
    exact (Nat.mul_le_mul_left s hb).trans hsP
  have hh := smooth_cell_energy_of_separation (smoothRectangle N L A B C D e f)
    (continuous_smoothRectangle N L A B C D e f) huv Z (Nat.sqrt Z) P R
    (by positivity : 0 ≤ 8 * (1 + Real.log Z)^2)
    (by exact_mod_cast hZ) (by exact_mod_cast Nat.sqrt_le_self Z) hP hPR
    (by exact_mod_cast hRZ)
    (fun θ _ => norm_smoothRectangle_le_master N Z L A B C D e f θ hZ hNZ) hsep
  have hw : (s : ℝ)*(α+1/H)-(s : ℝ)*α = (s : ℝ)/H := by ring
  dsimp only at hh ⊢
  rw [hw] at hh
  rw [intervalIntegral.integral_comp_mul_left
    (fun θ => ‖smoothRectangle N L A B C D e f θ‖^2) (ne_of_gt hsR),smul_eq_mul]
  have hmul := mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hsR.le)
  convert hmul using 1 <;> ring


end
end GoldbachBeaumontSmooth
end

/- Source: SmoothScalarBudget.lean -/
section

open Finset MeasureTheory

namespace GoldbachBeaumontSmooth
noncomputable section

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
/-- The deliberately generous logarithmic margins leave room for every small
HB3 coefficient and every sharp-box summation. -/
theorem scaled_rectangle_scalar_budget {g H N Z s P R M : ℝ}
    (hg : 1000000 ≤ g) (hH : g^5000 ≤ H) (hNlo : H^2 ≤ N) (hNhi : N ≤ 12*H^2)
    (hZ : 0 ≤ Z) (hZN : Z ≤ N) (hs : 1 ≤ s) (hsg : s ≤ g^101)
    (hP : g^899 ≤ P) (hRlo : H/(2*g^2000) ≤ R) (hRhi : R ≤ H)
    (hM : 0 ≤ M) (hMhi : M ≤ 4*H)
    (hlZ0 : 0 ≤ 1+Real.log Z) (hlZ : 1+Real.log Z ≤ g)
    (hl10Z0 : 0 ≤ 1+Real.log (10*Z)) (hl10Z : 1+Real.log (10*Z) ≤ g)
    (hlR0 : 0 ≤ 1+Real.log R) (hlR : 1+Real.log R ≤ g) :
    let K := 640*(1+Real.log Z)^2*(1+Real.log (10*Z))
    let E := M+5*R+Z/R
    s⁻¹*(2*K^2*(E^2*(s/H)+Real.pi*Z*((s/H)*(1+Real.log R)+3/P))) ≤ N/g^600 := by
  let K := 640*(1+Real.log Z)^2*(1+Real.log (10*Z))
  let E := M+5*R+Z/R
  have hg1 : 1 ≤ g := by linarith
  have hgp : 0 < g := by linarith
  have hHp : 0 < H := (pow_pos hgp 5000).trans_le hH
  have hNp : 0 < N := (sq_pos_of_pos hHp).trans_le hNlo
  have hsp : 0 < s := by linarith
  have hPp : 0 < P := (pow_pos hgp 899).trans_le hP
  have hRp : 0 < R := (div_pos hHp (by positivity : 0 < 2*g^2000)).trans_le hRlo
  have hg2000 : 1 ≤ g^2000 := one_le_pow₀ hg1
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  have hE0 : 0 ≤ E := by dsimp [E]; positivity
  have hK : K ≤ 640*g^3 := by
    have hh : (1+Real.log Z)^2*(1+Real.log (10*Z)) ≤ g^2*g := by gcongr
    dsimp [K]
    nlinarith only [hh]
  have hZR : Z/R ≤ 24*H*g^2000 := by
    have hh := (div_le_iff₀ (by positivity : 0 < 2*g^2000)).mp hRlo
    have hh' := mul_le_mul_of_nonneg_left hh (show 0 ≤ 12*H by positivity)
    apply (div_le_iff₀ hRp).mpr
    nlinarith only [hZN,hNhi,hh']
  have hE : E ≤ 33*H*g^2000 := by
    have hh := mul_le_mul_of_nonneg_left hg2000 hHp.le
    dsimp [E]
    nlinarith only [hMhi,hRhi,hZR,hh]
  have hHN : H*g^5000 ≤ N :=
    (by nlinarith only [mul_le_mul_of_nonneg_left hH hHp.le] : H*g^5000 ≤ H^2).trans hNlo
  have hmain : H*g^4101 ≤ N/g^899 := by
    apply (le_div_iff₀ (pow_pos hgp 899)).mpr
    convert hHN using 1 <;> ring
  have henergy : E^2*(s/H) ≤ 1089*N/g^899 := by
    have hh : E^2*s ≤ (33*H*g^2000)^2*g^101 :=
      mul_le_mul (pow_le_pow_left₀ hE0 hE 2) hsg (by linarith) (by positivity)
    have hdiv := div_le_div_of_nonneg_right hh hHp.le
    have heq : (33*H*g^2000)^2*g^101/H = 1089*H*g^4101 := by field_simp; ring
    have hh' := mul_le_mul_of_nonneg_left hmain (by norm_num : (0:ℝ)≤1089)
    rw [heq] at hdiv
    simpa only [mul_div_assoc] using hdiv.trans (by nlinarith only [hh'])
  have hshort : (s/H)*(1+Real.log R) ≤ 1/g^899 := by
    have hp : g^1001 ≤ H := (pow_le_pow_right₀ hg1 (by norm_num : 1001≤5000)).trans hH
    have hh : (s/H)*(1+Real.log R) ≤ (g^101/H)*g :=
      mul_le_mul (div_le_div_of_nonneg_right hsg hHp.le) hlR hlR0 (by positivity)
    apply hh.trans
    rw [show (g^101/H)*g = g^102/H by ring]
    apply (div_le_div_iff₀ hHp (pow_pos hgp 899)).mpr
    convert hp using 1 <;> ring
  have htail : 3/P ≤ 3/g^899 :=
    div_le_div_of_nonneg_left (by norm_num) (pow_pos hgp 899) hP
  have harc : Real.pi*Z*((s/H)*(1+Real.log R)+3/P) ≤ 16*N/g^899 := by
    have hb : (s/H)*(1+Real.log R)+3/P ≤ 4/g^899 := by
      convert add_le_add hshort htail using 1 <;> ring
    have hπN : Real.pi*Z ≤ 4*N := by
      have hh := mul_le_mul_of_nonneg_right Real.pi_lt_four.le hZ
      nlinarith only [hh,hZN]
    have hh := mul_le_mul hπN hb (by positivity) (by positivity)
    convert hh using 1 <;> ring
  have hbracket : E^2*(s/H)+Real.pi*Z*((s/H)*(1+Real.log R)+3/P) ≤ 1105*N/g^899 := by
    convert add_le_add henergy harc using 1 <;> ring
  have hKsq : 2*K^2 ≤ 819200*g^6 := by
    have hh := pow_le_pow_left₀ hK0 hK 2
    nlinarith only [hh]
  have hinvs : s⁻¹ ≤ 1 := by
    simpa only [one_div,inv_one] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) hs
  have hb0 : 0 ≤ E^2*(s/H)+Real.pi*Z*((s/H)*(1+Real.log R)+3/P) := by positivity
  have hprod := mul_le_mul hKsq hbracket hb0 (by positivity)
  have hsmall : (905216000:ℝ) ≤ g^293 := by
    have hh : (905216000:ℝ) ≤ g^2 := by nlinarith [sq_nonneg (g-1000000)]
    exact hh.trans (pow_le_pow_right₀ hg1 (by norm_num : 2≤293))
  have hfinal : (819200*g^6)*(1105*N/g^899) ≤ N/g^600 := by
    rw [show (819200*g^6)*(1105*N/g^899) = (905216000*N*g^6)/g^899 by ring]
    apply (div_le_div_iff₀ (pow_pos hgp 899) (pow_pos hgp 600)).mpr
    have hh := mul_le_mul_of_nonneg_right hsmall (show 0 ≤ N*g^606 by positivity)
    convert hh using 1 <;> ring
  calc
    _ ≤ 1*(2*K^2*(E^2*(s/H)+Real.pi*Z*((s/H)*(1+Real.log R)+3/P))) :=
      mul_le_mul_of_nonneg_right hinvs (by positivity)
    _ ≤ (819200*g^6)*(1105*N/g^899) := by simpa only [one_mul] using hprod
    _ ≤ _ := hfinal


end
end GoldbachBeaumontSmooth
end

/- Source: SmoothFiniteCombination.lean -/
section

open Finset MeasureTheory

namespace GoldbachBeaumontSmooth
noncomputable section

/-- Finite coefficient Cauchy, followed by the actual cell integral. -/
theorem finite_combination_energy {ι : Type*} (S : Finset ι) (c : ι → ℂ)
    (F : ι → ℝ → ℂ) (hF : ∀ i ∈ S, Continuous (F i)) {u v B : ℝ}
    (huv : u ≤ v) (hB : 0 ≤ B)
    (hE : ∀ i ∈ S, (∫ t in u..v, ‖F i t‖^2) ≤ B) :
    (∫ t in u..v, ‖∑ i ∈ S, c i*F i t‖^2) ≤
      (S.card : ℝ) * (∑ i ∈ S, ‖c i‖^2) * B := by
  have hp (t : ℝ) : ‖∑ i ∈ S, c i*F i t‖^2 ≤
      (S.card : ℝ) * (∑ i ∈ S, ‖c i‖^2 * ‖F i t‖^2) := by
    have hn := norm_sum_le S (fun i => c i*F i t)
    have hs := (sq_le_sq₀ (norm_nonneg _) (sum_nonneg (fun _ _ => norm_nonneg _))).mpr hn
    have hc := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun i => ‖c i*F i t‖)
    simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,norm_mul,mul_pow] at hc
    simp only [norm_mul] at hs
    exact hs.trans hc
  have hleft : Continuous (fun t => ‖∑ i ∈ S, c i*F i t‖^2) :=
    (continuous_finsetSum S (fun i hi => continuous_const.mul (hF i hi))).norm.pow 2
  have hright : Continuous (fun t => (S.card : ℝ) * (∑ i ∈ S, ‖c i‖^2 * ‖F i t‖^2)) :=
    continuous_const.mul (continuous_finsetSum S (fun i hi => continuous_const.mul ((hF i hi).norm.pow 2)))
  have hEach (i : ι) (hi : i ∈ S) :
      IntervalIntegrable (fun t => ‖c i‖^2 * ‖F i t‖^2) volume u v :=
    (continuous_const.mul ((hF i hi).norm.pow 2)).intervalIntegrable u v
  calc
    _ ≤ ∫ t in u..v, (S.card : ℝ) * (∑ i ∈ S, ‖c i‖^2 * ‖F i t‖^2) :=
      intervalIntegral.integral_mono_on huv (hleft.intervalIntegrable u v)
        (hright.intervalIntegrable u v) (fun t _ => hp t)
    _ = (S.card : ℝ) * ∑ i ∈ S, ‖c i‖^2 * (∫ t in u..v, ‖F i t‖^2) := by
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_finsetSum hEach]
      congr 1
      apply sum_congr rfl
      intro i _
      rw [intervalIntegral.integral_const_mul]
    _ ≤ (S.card : ℝ) * ∑ i ∈ S, ‖c i‖^2 * B := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hE i hi) (sq_nonneg _))
    _ = _ := by rw [← sum_mul]; ring

set_option maxRecDepth 100000 in
/-- The entire small-product coefficient sum still saves 360 logarithmic powers. -/
theorem small_product_combination_saving {ι : Type*} (S : Finset ι) (c : ι → ℂ)
    (F : ι → ℝ → ℂ) (hF : ∀ i ∈ S, Continuous (F i)) {u v N g : ℝ}
    (huv : u ≤ v) (hN : 0 ≤ N) (hg : 1 ≤ g)
    (hcard : (S.card : ℝ) ≤ g^101) (hc : (∑ i ∈ S, ‖c i‖^2) ≤ g^139)
    (hE : ∀ i ∈ S, (∫ t in u..v, ‖F i t‖^2) ≤ N/g^600) :
    (∫ t in u..v, ‖∑ i ∈ S, c i*F i t‖^2) ≤ N/g^360 := by
  have hgp : 0 < g := by linarith
  have hNZ : 0 ≤ N/g^600 := by positivity
  have hh := finite_combination_energy S c F hF huv hNZ hE
  have hprod : (S.card : ℝ)*(∑ i ∈ S,‖c i‖^2) ≤ g^240 := by
    have h := mul_le_mul hcard hc (sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)
    convert h using 1 <;> ring
  calc
    _ ≤ (S.card : ℝ)*(∑ i ∈ S,‖c i‖^2)*(N/g^600) := hh
    _ ≤ g^240*(N/g^600) := mul_le_mul_of_nonneg_right hprod hNZ
    _ = _ := by field_simp <;> ring


end
end GoldbachBeaumontSmooth
end

/- Source: SmoothResidualWarm.lean -/
section

/-! Concrete residual API aliases. The underlying identities are the actual
sharp-box convolution identities checked in the finite HB development. -/
namespace GoldbachBeaumontResidualSmooth
export GoldbachBeaumontSharpBoxes (groupAF groupInterval slotAF slotInterval
  groupAF_support slotAF_support mem_groupInterval_pos complexCoeffs_mul
  complex_box_split residual_zero_sum residual_one_sum residual_two_sum
  slotLinear slotRectangle residual_one_phase residual_two_phase smooth_slot_value
  scaled_product_window scaled_phase)
end GoldbachBeaumontResidualSmooth
end

/- Source: SmoothRectangleSaving.lean -/
section

open Finset MeasureTheory

namespace GoldbachBeaumontSmooth
noncomputable section

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
/-- Per-small-product energy with the concrete logarithmic cutoffs used by the proof. -/
theorem rectangle_scaled_saving (C N L A B D F g H R s : ℕ) (e f : Bool)
    (hg : 1000000 ≤ g) (hN : 1 ≤ N) (hCN : C ≤ N)
    (hH : (g : ℝ)^5000 ≤ H) (hNlo : (H : ℝ)^2 ≤ N) (hNhi : (N : ℝ) ≤ 12*(H : ℝ)^2)
    (hRlo : (H : ℝ)/(2*(g : ℝ)^2000) ≤ R) (hRhi : (R : ℝ) ≤ H) (hRN : R ≤ N)
    (hQR : 2*(g : ℝ)^1000 ≤ R) (hQH : 4*(g : ℝ)^1000*R ≤ H)
    (hlog : 1+Real.log (64*(N : ℝ)) ≤ g)
    (hs : 0 < s) (hsg : s ≤ g^101) (a : ℚ)
    (hQq : g^1000 < a.den) (hqR : a.den ≤ R)
    {α : ℝ} (happrox : |α - (a : ℝ)| ≤ 1/((a.den : ℝ)*R)) :
    (∫ t in α..α+1/(H : ℝ), ‖smoothRectangle C L A B D F e f ((s : ℝ)*t)‖^2) ≤
      (N : ℝ)/(g : ℝ)^600 := by
  have hgR : (1000000 : ℝ) ≤ g := by exact_mod_cast hg
  have hg1 : 1 ≤ g := (by decide : 1 ≤ 1000000).trans hg
  have hg0 : 0 < g := (by decide : 0 < 1000000).trans_le hg
  have hgp : (0 : ℝ) < g := by exact_mod_cast hg0
  have hHp : (0 : ℝ) < H := (pow_pos hgp 5000).trans_le hH
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N from hN)
  have hRp : (0 : ℝ) < R := by exact_mod_cast a.pos.trans_le hqR
  have hPR : g^899 ≤ R :=
    ((Nat.pow_le_pow_right hg1 (by norm_num : 899≤1000)).trans hQq.le).trans hqR
  have hsP : s*g^899 ≤ g^1000 := by
    calc
      _ ≤ g^101*g^899 := Nat.mul_le_mul_right _ hsg
      _ = _ := by rw [← pow_add]
  have hlogcap (z : ℝ) (hz : 1≤z) (hzN : z≤64*(N : ℝ)) :
      0≤1+Real.log z ∧ 1+Real.log z≤g := by
    have h0 := Real.log_nonneg hz
    have hh := Real.log_le_log (by linarith : 0<z) hzN
    constructor <;> linarith
  have hnR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hrnR : (R : ℝ) ≤ N := by exact_mod_cast hRN
  have hlogN := hlogcap N hnR (by linarith only [hnR])
  have hlog10N := hlogcap (10*(N : ℝ)) (by linarith only [hnR])
    (by linarith only [hnR])
  have hlogR := hlogcap R (by exact_mod_cast (show 1 ≤ R from a.pos.trans_le hqR))
    (by linarith only [hnR, hrnR])
  have hsqrt : (Nat.sqrt N : ℝ) ≤ 4*H := by
    have hh : (Nat.sqrt N : ℝ)^2 ≤ N := by exact_mod_cast Nat.sqrt_le' N
    apply (sq_le_sq₀ (Nat.cast_nonneg _) (by positivity : 0 ≤ 4*(H : ℝ))).mp
    nlinarith only [hh,hNhi,sq_nonneg (H : ℝ)]
  have hcell := smoothRectangle_scaled_cell_energy C N L A B D F e f s (g^899) (g^1000) R
    hs hN hCN (pow_pos hg0 _) hPR hRN hsP a hHp hQq hqR
    (by simpa only [Nat.cast_pow] using hQR) (by simpa only [Nat.cast_pow] using hQH) happrox
  have hbudget := scaled_rectangle_scalar_budget hgR hH hNlo hNhi (Nat.cast_nonneg N) le_rfl
    (show (1 : ℝ) ≤ s by exact_mod_cast (show 1 ≤ s from hs)) (show (s : ℝ) ≤ (g : ℝ)^101 by exact_mod_cast hsg)
    (show (g : ℝ)^899 ≤ (g^899 : ℕ) by norm_cast) hRlo hRhi (Nat.cast_nonneg (Nat.sqrt N)) hsqrt
    hlogN.1 hlogN.2 hlog10N.1 hlog10N.2 hlogR.1 hlogR.2
  exact hcell.trans hbudget


end
end GoldbachBeaumontSmooth
end

/- Source: SmoothResidualNormalization.lean -/
section

open Finset MeasureTheory
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open OAI.Problem337
open GoldbachBeaumontSharpBoxes GoldbachBeaumontSmooth

namespace GoldbachBeaumontResidualSmooth
noncomputable section

theorem E_eq_smooth_phase (x : ℝ) : GoldbachBeaumontBilinear.E x = RealPhase.phase x := by
  unfold GoldbachBeaumontBilinear.E RealPhase.phase
  congr 1
  ring

theorem slotInterval_eq {j : ℕ} (b : Choice j) (i : {i // i ∈ slots j}) :
    slotInterval b i = Ioc (2^(b i.1 i.2)-1) (2^(b i.1 i.2+1)-1) :=
  positive_Ico_eq_Ioc (pow_pos (by decide) _) (pow_pos (by decide) _)

theorem slotRectangle_eq_smooth {HC j : ℕ} (b : Choice j)
    (i k : {i // i ∈ slots j}) (hi : i.1 < j+1) (hk : k.1 < j+1)
    (L N : ℕ) (α : ℝ) :
    slotRectangle HC j b i k L N α =
      smoothRectangle N L (2^(b i.1 i.2)-1) (2^(b i.1 i.2+1)-1)
        (2^(b k.1 k.2)-1) (2^(b k.1 k.2+1)-1) (decide (i.1=0)) (decide (k.1=0)) α := by
  rw [smoothRectangle_eq_Ioc]
  unfold slotRectangle
  rw [slotInterval_eq b i,slotInterval_eq b k]
  apply sum_congr rfl
  intro m hm
  apply sum_congr rfl
  intro r hr
  have hm' : m ∈ slotInterval b i := by rwa [slotInterval_eq]
  have hr' : r ∈ slotInterval b k := by rwa [slotInterval_eq]
  rw [smooth_slot_value b i hi hm',smooth_slot_value b k hk hr',E_eq_smooth_phase]
  simp only [mem_Ioc,smoothWeight,decide_eq_true_eq]

theorem slotLinear_eq_smooth {HC j : ℕ} (b : Choice j)
    (i : {i // i ∈ slots j}) (hi : i.1 < j+1) (L N : ℕ) (α : ℝ) :
    slotLinear HC j b i L N α =
      smoothRectangle N L (2^(b i.1 i.2)-1) (2^(b i.1 i.2+1)-1)
        0 1 (decide (i.1=0)) false α := by
  rw [smoothRectangle_one_factor]
  unfold slotLinear
  rw [slotInterval_eq b i]
  apply sum_congr rfl
  intro m hm
  have hm' : m ∈ slotInterval b i := by rwa [slotInterval_eq]
  rw [smooth_slot_value b i hi hm',E_eq_smooth_phase]
  simp only [smoothWeight,decide_eq_true_eq]

/-- Empty smooth remainder, padded by the unit coefficient at one twice. -/
theorem residual_zero_rectangle {HC j : ℕ} (b : Choice j)
    (t : Finset {i // i ∈ slots j}) (ht : t ⊆ (slots j).attach)
    (hlarge : (slots j).attach \ t = ∅) (C : ℕ) (α : ℝ) :
    (∑ n ∈ Ioc 0 C, (boxProduct HC j b n : ℂ)*GoldbachBeaumontBilinear.E (α*(n : ℝ))) =
      ∑ s ∈ groupInterval b t, groupedCoeff HC j b t s *
        smoothRectangle (C/s) 0 0 1 0 1 false false ((s : ℝ)*α) := by
  rw [residual_zero_sum b t ht hlarge]
  apply sum_congr rfl
  intro s hs
  have hs0 := mem_groupInterval_pos b t hs
  have hdiv : 1 ≤ C/s ↔ s ≤ C := by
    constructor
    · intro h
      have hh := (Nat.le_div_iff_mul_le hs0).mp h
      simpa only [one_mul] using hh
    · intro h
      apply (Nat.le_div_iff_mul_le hs0).mpr
      simpa only [one_mul] using h
  rw [smoothRectangle_zero_factors,E_eq_smooth_phase]
  simp only [mem_Ioc,hs0,true_and,Nat.zero_lt_one,hdiv]
  split_ifs <;> simp [mul_comm α (s : ℝ)]

/-- Exact one-factor and two-factor normalizations use the same finite rectangle API. -/
theorem residual_one_rectangle {HC j : ℕ} (b : Choice j)
    (t : Finset {i // i ∈ slots j}) (ht : t ⊆ (slots j).attach)
    (i : {i // i ∈ slots j}) (hi : i.1 < j+1)
    (hlarge : (slots j).attach \ t = {i}) (C : ℕ) (α : ℝ) :
    (∑ n ∈ Ioc 0 C, (boxProduct HC j b n : ℂ)*GoldbachBeaumontBilinear.E (α*(n : ℝ))) =
      ∑ s ∈ groupInterval b t, groupedCoeff HC j b t s *
        smoothRectangle (C/s) 0 (2^(b i.1 i.2)-1) (2^(b i.1 i.2+1)-1)
          0 1 (decide (i.1=0)) false ((s : ℝ)*α) := by
  rw [residual_one_phase b t ht i hlarge]
  apply sum_congr rfl
  intro s hs
  rw [slotLinear_eq_smooth b i hi,Nat.zero_div]

theorem residual_two_rectangle {HC j : ℕ} (b : Choice j)
    (t : Finset {i // i ∈ slots j}) (ht : t ⊆ (slots j).attach)
    (i k : {i // i ∈ slots j}) (hik : i ≠ k) (hi : i.1 < j+1) (hk : k.1 < j+1)
    (hlarge : (slots j).attach \ t = {i,k}) (C : ℕ) (α : ℝ) :
    (∑ n ∈ Ioc 0 C, (boxProduct HC j b n : ℂ)*GoldbachBeaumontBilinear.E (α*(n : ℝ))) =
      ∑ s ∈ groupInterval b t, groupedCoeff HC j b t s *
        smoothRectangle (C/s) 0 (2^(b i.1 i.2)-1) (2^(b i.1 i.2+1)-1)
          (2^(b k.1 k.2)-1) (2^(b k.1 k.2+1)-1)
          (decide (i.1=0)) (decide (k.1=0)) ((s : ℝ)*α) := by
  rw [residual_two_phase b t ht i k hik hlarge]
  apply sum_congr rfl
  intro s hs
  rw [slotRectangle_eq_smooth b i k hi hk,Nat.zero_div]



end
end GoldbachBeaumontResidualSmooth
end

/- Source: SmoothResidualEnergy.lean -/
section

open Finset MeasureTheory
open GoldbachBeaumontSharpBoxes GoldbachBeaumontSmooth

namespace GoldbachBeaumontResidualSmooth
noncomputable section

/-- Zero, one and two remaining smooth slots all have one common exact form. -/
theorem residual_rectangle_shape {HC j : ℕ} (b : Choice j)
    (t : Finset {i // i ∈ slots j}) (ht : t ⊆ (slots j).attach)
    (hcard : ((slots j).attach \ t).card ≤ 2)
    (hsmooth : ∀ i ∈ (slots j).attach \ t, i.1 < j+1) (C : ℕ) :
    ∃ A B D F : ℕ, ∃ e f : Bool, ∀ θ : ℝ,
      (∑ n ∈ Ioc 0 C, (boxProduct HC j b n : ℂ)*GoldbachBeaumontBilinear.E (θ*(n : ℝ))) =
        ∑ s ∈ groupInterval b t, groupedCoeff HC j b t s *
          smoothRectangle (C/s) 0 A B D F e f ((s : ℝ)*θ) := by
  classical
  let S := (slots j).attach \ t
  by_cases hzero : S = ∅
  · exact ⟨0,1,0,1,false,false,fun θ => residual_zero_rectangle b t ht hzero C θ⟩
  by_cases hone : S.card = 1
  · obtain ⟨i,hi⟩ := card_eq_one.mp hone
    have hs : i.1 < j+1 := hsmooth i (by change i∈S; rw [hi]; simp)
    exact ⟨2^(b i.1 i.2)-1,2^(b i.1 i.2+1)-1,0,1,decide (i.1=0),false,
      fun θ => residual_one_rectangle b t ht i hs hi C θ⟩
  · have htwo : S.card = 2 := by
      have hz : S.card ≠ 0 := fun h => hzero (card_eq_zero.mp h)
      change S.card ≤ 2 at hcard
      omega
    obtain ⟨i,k,hik,hikS⟩ := card_eq_two.mp htwo
    have hi : i.1 < j+1 := hsmooth i (by change i∈S; rw [hikS]; simp)
    have hk : k.1 < j+1 := hsmooth k (by change k∈S; rw [hikS]; simp)
    exact ⟨2^(b i.1 i.2)-1,2^(b i.1 i.2+1)-1,
      2^(b k.1 k.2)-1,2^(b k.1 k.2+1)-1,decide (i.1=0),decide (k.1=0),
      fun θ => residual_two_rectangle b t ht i k hik hi hk hikS C θ⟩

set_option maxRecDepth 100000 in
/-- The exact small-product interval has the required cardinality and divisor-moment budget. -/
theorem small_group_budget {HC j N g : ℕ} (hj : j<3) (b : Choice j)
    (t : Finset {i // i ∈ slots j}) (ht : t ⊆ (slots j).attach)
    (hU : upperNat b t ≤ g^101) (hUN : upperNat b t ≤ N)
    (hlog : 1+Real.log (64*(N : ℝ)) ≤ g) :
    ((groupInterval b t).card : ℝ) ≤ (g : ℝ)^101 ∧
      (∀ s ∈ groupInterval b t, 0<s ∧ s≤g^101) ∧
      (∑ s ∈ groupInterval b t, ‖groupedCoeff HC j b t s‖^2) ≤ (g : ℝ)^139 := by
  have hlow := lowerNat_pos b t
  have hup : 0<upperNat b t := hlow.trans_le (lowerNat_le_upperNat b t)
  have hcard : (groupInterval b t).card ≤ upperNat b t := by
    unfold groupInterval
    rw [row_endpoint,Nat.card_Ico]
    omega
  have hmem : ∀ s ∈ groupInterval b t, 0<s ∧ s≤upperNat b t := by
    intro s hs
    change s∈Ico (lowerNat b t) (lowerNat b t+rowLength b t) at hs
    rw [row_endpoint] at hs
    have hh := mem_Ico.mp hs
    omega
  have hsub : groupInterval b t ⊆ Icc 1 (upperNat b t) := by
    intro s hs
    have hh := hmem s hs
    exact mem_Icc.mpr ⟨by omega,hh.2⟩
  have hUreal : (upperNat b t : ℝ) ≤ (g : ℝ)^101 := by exact_mod_cast hU
  have henergy : (∑ s ∈ groupInterval b t, ‖groupedCoeff HC j b t s‖^2) ≤
      (upperNat b t : ℝ)*(1+Real.log (upperNat b t))^38 := by
    apply (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans
    simpa only [groupedCoeff] using subproduct_energy_log38 (H:=HC) hj b t ht (Nat.succ_le_of_lt hup)
  have hlogU0 : 0≤1+Real.log (upperNat b t : ℝ) := by
    have hh := Real.log_nonneg (show (1 : ℝ)≤upperNat b t by exact_mod_cast hup)
    linarith
  have hlogU : 1+Real.log (upperNat b t : ℝ) ≤ g := by
    have hpos : (0 : ℝ)<upperNat b t := by exact_mod_cast hup
    have hUNr : (upperNat b t : ℝ)≤N := by exact_mod_cast hUN
    have hh := Real.log_le_log hpos (show (upperNat b t : ℝ)≤64*(N : ℝ) by nlinarith)
    linarith
  refine ⟨by exact_mod_cast hcard.trans hU, fun s hs => ⟨(hmem s hs).1,(hmem s hs).2.trans hU⟩, ?_⟩
  have hh := mul_le_mul hUreal (pow_le_pow_left₀ hlogU0 hlogU 38)
    (pow_nonneg hlogU0 _) (by positivity)
  apply henergy.trans
  convert hh using 1 <;> ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
/-- Actual unconditional residual HB3-box energy on a high-denominator cell.
The displayed polynomial is definitionally the project's `boxPrefix`. -/
theorem residual_box_cell {HC j C N g H R : ℕ} (hj : j<3) (hCN : C≤N)
    (b : Choice j) (t : Finset {i // i ∈ slots j}) (ht : t ⊆ (slots j).attach)
    (hU : upperNat b t ≤ g^101) (hUN : upperNat b t ≤ N)
    (hcard : ((slots j).attach \ t).card ≤ 2)
    (hsmooth : ∀ i ∈ (slots j).attach \ t, i.1<j+1)
    (hg : 1000000≤g) (hN : 1≤N)
    (hH : (g : ℝ)^5000 ≤ H) (hNlo : (H : ℝ)^2≤N) (hNhi : (N : ℝ)≤12*(H : ℝ)^2)
    (hRlo : (H : ℝ)/(2*(g : ℝ)^2000)≤R) (hRhi : (R : ℝ)≤H) (hRN : R≤N)
    (hQR : 2*(g : ℝ)^1000≤R) (hQH : 4*(g : ℝ)^1000*R≤H)
    (hlog : 1+Real.log (64*(N : ℝ))≤g)
    (a : ℚ) (hQq : g^1000<a.den) (hqR : a.den≤R) {α : ℝ}
    (happrox : |α-(a : ℝ)|≤1/((a.den : ℝ)*R)) :
    (∫ θ in α..α+1/(H : ℝ),
      ‖∑ n ∈ Ioc 0 C, (boxProduct HC j b n : ℂ)*GoldbachBeaumontBilinear.E (θ*(n : ℝ))‖^2) ≤
      (N : ℝ)/(g : ℝ)^30 := by
  obtain ⟨A,B,D,F,e,f,hshape⟩ := residual_rectangle_shape (HC:=HC) b t ht hcard hsmooth C
  obtain ⟨hcardS,hmem,hcoeff⟩ := small_group_budget (HC:=HC) hj b t ht hU hUN hlog
  have hgp : (0 : ℝ)<g := by exact_mod_cast ((by decide : 0 < 1000000).trans_le hg)
  have hg1 : (1 : ℝ)≤g := by exact_mod_cast ((by decide : 1 ≤ 1000000).trans hg)
  have hHp : (0 : ℝ)<H := (pow_pos hgp 5000).trans_le hH
  have huv : α≤α+1/(H : ℝ) := le_add_of_nonneg_right (one_div_nonneg.mpr hHp.le)
  have hEach : ∀ s ∈ groupInterval b t,
      (∫ θ in α..α+1/(H : ℝ), ‖smoothRectangle (C/s) 0 A B D F e f ((s : ℝ)*θ)‖^2) ≤
        (N : ℝ)/(g : ℝ)^600 := by
    intro s hs
    exact rectangle_scaled_saving (C/s) N 0 A B D F g H R s e f
      hg hN ((Nat.div_le_self C s).trans hCN) hH hNlo hNhi hRlo hRhi hRN hQR hQH hlog
      (hmem s hs).1 (hmem s hs).2 a hQq hqR happrox
  have hFcont (s : ℕ) : Continuous (fun θ => smoothRectangle (C/s) 0 A B D F e f ((s : ℝ)*θ)) :=
    (continuous_smoothRectangle (C/s) 0 A B D F e f).comp (continuous_const.mul continuous_id)
  have hh := small_product_combination_saving (groupInterval b t) (groupedCoeff HC j b t)
    (fun s θ => smoothRectangle (C/s) 0 A B D F e f ((s : ℝ)*θ)) (fun s _ => hFcont s)
    huv (Nat.cast_nonneg N) hg1 hcardS hcoeff hEach
  calc
    _ = ∫ θ in α..α+1/(H : ℝ), ‖∑ s ∈ groupInterval b t, groupedCoeff HC j b t s *
        smoothRectangle (C/s) 0 A B D F e f ((s : ℝ)*θ)‖^2 := by
      apply intervalIntegral.integral_congr
      intro θ _
      dsimp only
      rw [hshape θ]
    _ ≤ (N : ℝ)/(g : ℝ)^360 := hh
    _ ≤ _ := div_le_div_of_nonneg_left (Nat.cast_nonneg N) (pow_pos hgp 30)
      (pow_le_pow_right₀ hg1 (by norm_num : 30≤360))


end
end GoldbachBeaumontResidualSmooth
end


end
end

/-! ### Part 1: Major-arc floor, coefficient cancellation, and short-window B(Y) count -/

namespace Task5f859b37
noncomputable section

open Finset Filter MeasureTheory Complex
open scoped BigOperators Topology Interval Classical

section Part1

open GoldbachWeightedException GoldbachSignedPairs
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux

theorem coefficients_cancel [GoldbachMajorCutoff] {X m : ℕ}
    (hm : GoldbachPolynomialMinor205.representations m = 0) :
    majorCoefficient X m + minorCoefficient X m = 0 := by
  have hpairs (i j : ℕ) (he : i + j = m) : primeWeight X i * primeWeight X j = 0 := by
    have hn : ¬ (i.Prime ∧ j.Prime) := by
      intro h
      have hf : i ∈ (Finset.range (m + 1)).filter (fun p => p.Prime ∧ (m - p).Prime) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h.1, ?_⟩
        rw [show m - i = j by omega]
        exact h.2
      exact (Nat.ne_of_gt (Finset.card_pos.mpr ⟨i, hf⟩)) hm
    by_cases hi : i.Prime
    · have hj : ¬ j.Prime := fun h => hn ⟨hi, h⟩
      simp [primeWeight, GoldbachMovingWindows.primeLog, hj]
    · simp [primeWeight, GoldbachMovingWindows.primeLog, hi]
  have hz : (∫ t in (0 : ℝ)..1, integrand X m t) = 0 :=
    WindowBessel.ExceptionalCoefficients.zero_from_pairs (primeWeight X) m (4 * X) hpairs
  have hcont : Continuous (integrand X m) := by
    unfold integrand primeSeries GoldbachPolynomialMinor205.series GoldbachPolynomialMinor205.wave
    fun_prop
  rw [major_eq_indicator]
  exact (WindowBessel.ExceptionalCoefficients.indicator_integral_split
    (GoldbachEstermann.measurable_block_arcs (cutoff X) (4 * X))
    (hcont.intervalIntegrable 0 1)).trans hz

private theorem divisor_Icc_card_le {C q y L : ℕ} (hC : 0 < C) (hq : 0 < q) :
    (((Finset.Icc y (y + L)).filter (fun m => q ∣ C * m)).card : ℝ) ≤
      (C : ℝ) * L / q + 2 := by
  let S := (Finset.Icc y (y + L)).filter (fun m => q ∣ C * m)
  let d0 : ℕ := C * y / q
  let d (m : ℕ) : ℕ := C * m / q - d0
  have hmap : (S : Set ℕ).MapsTo d (Finset.range (C * L / q + 2)) := by
    intro m hm
    have hmem := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
    have hqR : 0 < q := hq
    have hlo : C * y ≤ C * m := Nat.mul_le_mul_left C hmem.1
    have hhi : C * m ≤ C * y + C * L := by
      have := Nat.mul_le_mul_left C hmem.2
      linarith
    have hdiv0 : C * y / q ≤ C * m / q := Nat.div_le_div_right hlo
    have hdiv1 : C * m / q ≤ (C * y + C * L) / q := Nat.div_le_div_right hhi
    have hdiv2 : (C * y + C * L) / q ≤ C * y / q + C * L / q + 1 := by
      have h1 := Nat.div_add_mod (C * y) q
      have h2 := Nat.div_add_mod (C * L) q
      have hm1 := Nat.mod_lt (C * y) hqR
      have hm2 := Nat.mod_lt (C * L) hqR
      have hsum : C * y + C * L < q * (C * y / q + C * L / q + 2) := by nlinarith
      have := Nat.div_lt_of_lt_mul hsum
      omega
    exact Finset.mem_range.mpr (by dsimp [d, d0]; omega)
  have hinj : Set.InjOn d S := by
    intro m hm n hn he
    have hm1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
    have hn1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    have hd0m : d0 ≤ C * m / q := Nat.div_le_div_right (Nat.mul_le_mul_left C hm1)
    have hd0n : d0 ≤ C * n / q := Nat.div_le_div_right (Nat.mul_le_mul_left C hn1)
    have heq : C * m / q = C * n / q := by dsimp [d] at he; omega
    have hmul := congrArg (fun u : ℕ => u * q) heq
    rw [Nat.div_mul_cancel (Finset.mem_filter.mp hm).2,
        Nat.div_mul_cancel (Finset.mem_filter.mp hn).2] at hmul
    exact Nat.eq_of_mul_eq_mul_left hC hmul
  have hcard := Finset.card_le_card_of_injOn d hmap hinj
  rw [Finset.card_range] at hcard
  have hR : (0 : ℝ) < q := by exact_mod_cast hq
  have hdiv : ((C * L / q : ℕ) : ℝ) ≤ (C : ℝ) * L / q :=
    (le_div_iff₀ hR).mpr (by exact_mod_cast Nat.div_mul_le_self (C * L) q)
  exact (show (S.card : ℝ) ≤ ((C * L / q : ℕ) : ℝ) + 2 by exact_mod_cast hcard).trans
    (add_le_add hdiv le_rfl)

theorem large_classModulus_Icc_card_le {ι : Type*} (S : Finset ι) (r : ι → ℕ)
    {C y L : ℕ} (hC : 0 < C) {T : ℝ} (hT : 0 < T) :
    (((Finset.Icc y (y + L)).filter (fun m => T < (classModulus S r C m : ℝ))).card : ℝ) ≤
      (2 : ℝ) ^ S.card * ((C : ℝ) * L / T + 2) := by
  let Z := (Finset.Icc y (y + L)).filter (fun m => T < (classModulus S r C m : ℝ))
  let W := S.powerset
  let key := divisorClass S r C
  have hmap : (Z : Set ℕ).MapsTo key W := fun _ _ =>
    Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  have hBound (A : Finset ι) (hA : A ∈ W) :
      ((Z.filter (fun m => key m = A)).card : ℝ) ≤ (C : ℝ) * L / T + 2 := by
    let q := A.lcm r
    by_cases hq : T < (q : ℝ)
    · have hq0 : 0 < q := by exact_mod_cast hT.trans hq
      have hsub : Z.filter (fun m => key m = A) ⊆
          (Finset.Icc y (y + L)).filter (fun m => q ∣ C * m) := by
        intro m hm
        obtain ⟨hmZ, hEq⟩ := Finset.mem_filter.mp hm
        have hmem := (Finset.mem_filter.mp hmZ).1
        have hd : (key m).lcm r ∣ C * m :=
          Finset.lcm_dvd fun _ hi => (Finset.mem_filter.mp hi).2
        rw [hEq] at hd
        exact Finset.mem_filter.mpr ⟨hmem, hd⟩
      have hcard : ((Z.filter (fun m => key m = A)).card : ℝ) ≤
          (((Finset.Icc y (y + L)).filter (fun m => q ∣ C * m)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      exact hcard.trans ((divisor_Icc_card_le hC hq0).trans
        (add_le_add (div_le_div_of_nonneg_left (by positivity) hT hq.le) le_rfl))
    · have hEmpty : Z.filter (fun m => key m = A) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro m hm
        obtain ⟨hmZ, hEq⟩ := Finset.mem_filter.mp hm
        have hM : T < (((key m).lcm r : ℕ) : ℝ) := (Finset.mem_filter.mp hmZ).2
        rw [hEq] at hM
        exact hq hM
      rw [hEmpty, Finset.card_empty, Nat.cast_zero]
      positivity
  change (Z.card : ℝ) ≤ _
  calc
    _ = ∑ _m ∈ Z, (1 : ℝ) := by simp [nsmul_eq_mul]
    _ = ∑ A ∈ W, ∑ _m ∈ Z.filter (fun m => key m = A), (1 : ℝ) :=
      (Finset.sum_fiberwise_of_maps_to hmap _).symm
    _ = ∑ A ∈ W, ((Z.filter (fun m => key m = A)).card : ℝ) := by simp [nsmul_eq_mul]
    _ ≤ ∑ _A ∈ W, ((C : ℝ) * L / T + 2) := Finset.sum_le_sum hBound
    _ = _ := by simp [W, nsmul_eq_mul, Finset.card_powerset]; ring

theorem short_major_floor_and_bad_count :
    ∃ (C : GoldbachMajorCutoff) (L_gap : ℝ) (H_div : ℕ) (D c : ℝ),
      0 < H_div ∧ 0 < D ∧ 0 < c ∧ ∀ᶠ Y : ℕ in atTop,
        (∀ y : ℕ,
          (((Finset.Icc y (y + Nat.sqrt Y)).filter (fun m =>
            (Y : ℝ) ^ (81 / 400 : ℝ) <
              (classModulus (@cappedGlobalModes C Y L_gap) globalLevel H_div m : ℝ))).card : ℝ) ≤
            D * (Y : ℝ) ^ (119 / 400 : ℝ)) ∧
        (∀ m ∈ GoldbachCenterWindows.centralWindow Y, Even m →
          (classModulus (@cappedGlobalModes C Y L_gap) globalLevel H_div m : ℝ) ≤
            (Y : ℝ) ^ (81 / 400 : ℝ) →
          c * (Y : ℝ) ≤ (@GoldbachWeightedException.majorCoefficient C Y m).re) := by
  obtain ⟨C, L_gap, H_div, M_cap, c, hH, hc, hMaj⟩ := DigitBoxGenuineMajor.major_floor
  refine ⟨C, L_gap, H_div, (2 : ℝ) ^ M_cap * ((H_div : ℝ) + 2), c, hH, by positivity, hc, ?_⟩
  filter_upwards [hMaj, eventually_ge_atTop (1 : ℕ)] with Y hY hY1
  refine ⟨?_, hY.2⟩
  intro y
  have hYp : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY1
  have hY1R : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY1
  have hT : (0 : ℝ) < (Y : ℝ) ^ (81 / 400 : ℝ) := Real.rpow_pos_of_pos hYp _
  have hbound := large_classModulus_Icc_card_le (@cappedGlobalModes C Y L_gap) globalLevel
    (C := H_div) (y := y) (L := Nat.sqrt Y) hH hT
  have h2pow : (2 : ℝ) ^ (@cappedGlobalModes C Y L_gap).card ≤ (2 : ℝ) ^ M_cap :=
    pow_le_pow_right₀ (by norm_num) hY.1
  have hsqrt : (Nat.sqrt Y : ℝ) ≤ (Y : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' Y)
  have hdiv : (H_div : ℝ) * (Nat.sqrt Y : ℝ) / (Y : ℝ) ^ (81 / 400 : ℝ) ≤
      (H_div : ℝ) * (Y : ℝ) ^ (119 / 400 : ℝ) := by
    calc
      _ ≤ (H_div : ℝ) * (Y : ℝ) ^ (1 / 2 : ℝ) / (Y : ℝ) ^ (81 / 400 : ℝ) := by gcongr
      _ = (H_div : ℝ) * ((Y : ℝ) ^ (1 / 2 : ℝ) / (Y : ℝ) ^ (81 / 400 : ℝ)) := by ring
      _ = (H_div : ℝ) * (Y : ℝ) ^ ((1 / 2 : ℝ) - 81 / 400) := by rw [← Real.rpow_sub hYp]
      _ = (H_div : ℝ) * (Y : ℝ) ^ (119 / 400 : ℝ) := by norm_num
  have hone : (1 : ℝ) ≤ (Y : ℝ) ^ (119 / 400 : ℝ) := Real.one_le_rpow hY1R (by norm_num)
  calc
    _ ≤ (2 : ℝ) ^ (@cappedGlobalModes C Y L_gap).card *
          ((H_div : ℝ) * (Nat.sqrt Y : ℝ) / (Y : ℝ) ^ (81 / 400 : ℝ) + 2) := hbound
    _ ≤ (2 : ℝ) ^ M_cap * ((H_div : ℝ) * (Y : ℝ) ^ (119 / 400 : ℝ) + 2 * (Y : ℝ) ^ (119 / 400 : ℝ)) := by
      apply mul_le_mul h2pow (by linarith) (by positivity) (by positivity)
    _ = (2 : ℝ) ^ M_cap * ((H_div : ℝ) + 2) * (Y : ℝ) ^ (119 / 400 : ℝ) := by ring

end Part1

/-! ### Part 2 & Part 3: Power-saving parameters, minor-arc split, and high-cell energy -/

section Parts2And3

open GoldbachWeightedException GoldbachBeaumontHigh GoldbachBeaumontSharpBoxes
open GoldbachBeaumontLocalBessel GoldbachSmoothWindow
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux

noncomputable def powScale (Y : ℕ) : ℕ := ⌊(Y : ℝ) ^ (1 / 2000000 : ℝ)⌋₊
def boxScale (Y : ℕ) : ℕ := 3 * Y
def winLen (Y : ℕ) : ℕ := Nat.sqrt Y
def physWin (Y : ℕ) : ℕ := winLen Y / 24
noncomputable def mobCut (Y : ℕ) : ℕ := ⌊(boxScale Y : ℝ) ^ (1 / 3 : ℝ)⌋₊
noncomputable def lowQ (Y : ℕ) : ℕ := powScale Y ^ 1000
noncomputable def appR (Y : ℕ) : ℕ := winLen Y / powScale Y ^ 2000
noncomputable def lowFac (Y : ℕ) : ℕ := powScale Y ^ 101
noncomputable def upFac (Y : ℕ) : ℕ := physWin Y / powScale Y ^ 100
noncomputable def lowRad (Y : ℕ) : ℝ := 2 / (appR Y : ℝ)
noncomputable def shiftH (Y : ℕ) : ℕ := appR Y / 12

def lowArc (Y q a : ℕ) : Set ℝ :=
  Set.Icc ((a : ℝ) / q - lowRad Y) ((a : ℝ) / q + lowRad Y)

def U_low (Y : ℕ) : Set ℝ :=
  ⋃ q ∈ Finset.Icc 1 (lowQ Y),
    ⋃ a ∈ (Finset.range (q + 1)).filter (fun a => a.Coprime q), lowArc Y q a

def W_low [GoldbachMajorCutoff] (Y : ℕ) : Set ℝ :=
  (GoldbachNarrowMajor.arcs (4 * Y) (cutoff Y))ᶜ ∩ U_low Y

def W_high [GoldbachMajorCutoff] (Y : ℕ) : Set ℝ :=
  (GoldbachNarrowMajor.arcs (4 * Y) (cutoff Y))ᶜ ∩ (U_low Y)ᶜ

theorem U_low_measurable (Y : ℕ) : MeasurableSet (U_low Y) :=
  MeasurableSet.biUnion (Finset.countable_toSet (Finset.Icc 1 (lowQ Y))) fun q _ =>
    MeasurableSet.biUnion (Finset.countable_toSet ((Finset.range (q + 1)).filter (fun a => a.Coprime q)))
      fun _ _ => measurableSet_Icc

theorem W_low_measurable [GoldbachMajorCutoff] (Y : ℕ) : MeasurableSet (W_low Y) :=
  (GoldbachEstermann.measurable_block_arcs (cutoff Y) (4 * Y)).compl.inter (U_low_measurable Y)

theorem W_high_measurable [GoldbachMajorCutoff] (Y : ℕ) : MeasurableSet (W_high Y) :=
  (GoldbachEstermann.measurable_block_arcs (cutoff Y) (4 * Y)).compl.inter
    (U_low_measurable Y).compl

theorem minorCoefficient_split [GoldbachMajorCutoff] (Y m : ℕ) :
    minorCoefficient Y m =
      maskedCoeff (W_low Y) (fun t => (primeSeries Y t) ^ 2) m +
      maskedCoeff (W_high Y) (fun t => (primeSeries Y t) ^ 2) m := by
  let f : ℝ → ℂ := fun t => (primeSeries Y t) ^ 2 *
    (starRingEnd ℂ) (GoldbachBeaumontSampling.wave m t)
  have hf_eq : integrand Y m = f := by
    funext t
    unfold integrand f GoldbachPolynomialMinor205.wave
    rw [GoldbachBeaumontLocalBessel.conj_wave]
  have hfc : Continuous f := by
    rw [← hf_eq]
    unfold integrand primeSeries GoldbachPolynomialMinor205.series GoldbachPolynomialMinor205.wave
    fun_prop
  have hfi : IntervalIntegrable f volume 0 1 := hfc.intervalIntegrable 0 1
  have hlow_i : IntervalIntegrable ((W_low Y).indicator f) volume 0 1 :=
    ⟨hfi.1.indicator (W_low_measurable Y), hfi.2.indicator (W_low_measurable Y)⟩
  have hhigh_i : IntervalIntegrable ((W_high Y).indicator f) volume 0 1 :=
    ⟨hfi.1.indicator (W_high_measurable Y), hfi.2.indicator (W_high_measurable Y)⟩
  have hdisj : Disjoint (W_low Y) (W_high Y) :=
    Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2
  have hunion : (GoldbachNarrowMajor.arcs (4 * Y) (cutoff Y))ᶜ = W_low Y ∪ W_high Y := by
    ext t
    simp only [W_low, W_high, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
    tauto
  unfold minorCoefficient maskedCoeff
  change (∫ t in (0 : ℝ)..1, (GoldbachNarrowMajor.arcs (4 * Y) (cutoff Y))ᶜ.indicator (integrand Y m) t) =
    (∫ t in (0 : ℝ)..1, (W_low Y).indicator f t) + (∫ t in (0 : ℝ)..1, (W_high Y).indicator f t)
  rw [hf_eq, hunion]
  simp_rw [Set.indicator_union_of_disjoint hdisj]
  exact intervalIntegral.integral_add hlow_i hhigh_i

private lemma tendsto_powScale : Tendsto (fun Y : ℕ => (powScale Y : ℝ)) atTop atTop := by
  have h1 : Tendsto (fun Y : ℕ => (Y : ℝ) ^ (1 / 2000000 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2000000)).comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun Y : ℕ => (Y : ℝ) ^ (1 / 2000000 : ℝ) + (-1 : ℝ)) atTop atTop :=
    h1.atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono' atTop ?_ h2
  filter_upwards with Y
  have hlt := Nat.lt_floor_add_one ((Y : ℝ) ^ (1 / 2000000 : ℝ))
  change (Y : ℝ) ^ (1 / 2000000 : ℝ) + (-1 : ℝ) ≤ (powScale Y : ℝ)
  unfold powScale
  linarith

private lemma eventually_powScale_bounds :
    ∀ᶠ Y : ℕ in atTop,
      (1 / 2 : ℝ) * (Y : ℝ) ^ (1 / 2000000 : ℝ) ≤ (powScale Y : ℝ) ∧
      (powScale Y : ℝ) ≤ (Y : ℝ) ^ (1 / 2000000 : ℝ) ∧
      1000000 ≤ powScale Y := by
  have h1 : Tendsto (fun Y : ℕ => (Y : ℝ) ^ (1 / 2000000 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2000000)).comp tendsto_natCast_atTop_atTop
  filter_upwards [h1.eventually_ge_atTop (2000000 : ℝ),
      tendsto_powScale.eventually_ge_atTop (1000000 : ℝ)] with Y hY hg
  have hle : (powScale Y : ℝ) ≤ (Y : ℝ) ^ (1 / 2000000 : ℝ) :=
    Nat.floor_le (by positivity)
  have hlt : (Y : ℝ) ^ (1 / 2000000 : ℝ) < (powScale Y : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  refine ⟨by linarith, hle, by exact_mod_cast hg⟩

private lemma eventually_pow_le_rpow {c a b : ℝ} (hc : 0 < c) (hab : a < b) :
    ∀ᶠ Y : ℕ in atTop, c * (Y : ℝ) ^ a ≤ (Y : ℝ) ^ b := by
  have hlim : Tendsto (fun Y : ℕ => (Y : ℝ) ^ (b - a)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hab)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually_ge_atTop c, eventually_ge_atTop (1 : ℕ)] with Y hY hY1
  have hYp : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY1
  calc
    c * (Y : ℝ) ^ a ≤ (Y : ℝ) ^ (b - a) * (Y : ℝ) ^ a :=
      mul_le_mul_of_nonneg_right hY (by positivity)
    _ = (Y : ℝ) ^ ((b - a) + a) := (Real.rpow_add hYp _ _).symm
    _ = (Y : ℝ) ^ b := by ring_nf

private lemma eventually_log_le_rpow {c a : ℝ} (hc : 0 < c) (ha : 0 < a) :
    ∀ᶠ Y : ℕ in atTop, c * Real.log (Y : ℝ) ≤ (Y : ℝ) ^ a := by
  have ho := ((isLittleO_log_rpow_atTop ha).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).bound (inv_pos.mpr hc)
  filter_upwards [ho, eventually_ge_atTop (2 : ℕ)] with Y hY hY2
  have hY1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (by omega : 1 ≤ Y)
  have hlog : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg hY1
  simp only [Function.comp_apply, Real.norm_of_nonneg hlog,
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ Y) a)] at hY
  have := mul_le_mul_of_nonneg_left hY hc.le
  rwa [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at this

private lemma mobCut_bounds {Y : ℕ} (hY : 1 ≤ Y) :
    1 ≤ mobCut Y ∧ mobCut Y ≤ boxScale Y ∧ boxScale Y < (mobCut Y + 1) ^ 3 := by
  have hN : (1 : ℝ) ≤ (boxScale Y : ℝ) := by unfold boxScale; exact_mod_cast (by omega : 1 ≤ 3 * Y)
  have hN0 : (0 : ℝ) ≤ (boxScale Y : ℝ) := by linarith
  have h1 : (1 : ℝ) ≤ (boxScale Y : ℝ) ^ (1 / 3 : ℝ) := Real.one_le_rpow hN (by norm_num)
  have h2 : (boxScale Y : ℝ) ^ (1 / 3 : ℝ) ≤ (boxScale Y : ℝ) :=
    Real.rpow_le_self_of_one_le hN (by norm_num)
  have hlt : (boxScale Y : ℝ) ^ (1 / 3 : ℝ) < (mobCut Y : ℝ) + 1 := Nat.lt_floor_add_one _
  have hcube : (boxScale Y : ℝ) < ((mobCut Y : ℝ) + 1) ^ 3 := by
    have hp := pow_lt_pow_left₀ hlt (by positivity) (by decide : 3 ≠ 0)
    have he : ((boxScale Y : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = (boxScale Y : ℝ) := by
      rw [← Real.rpow_mul_natCast hN0]
      norm_num
    rwa [he] at hp
  refine ⟨Nat.le_floor h1, ?_, ?_⟩
  · exact_mod_cast (Nat.floor_le (by positivity)).trans h2
  · exact_mod_cast hcube

set_option maxRecDepth 100000 in
private lemma eventually_beaumont_pow_geom :
    ∀ᶠ Y : ℕ in atTop,
      0 < physWin Y ∧
      0 < winLen Y ∧
      1000000 ≤ powScale Y ∧
      lowFac Y ^ 2 ≤ upFac Y ∧
      64 * boxScale Y < upFac Y ^ 3 ∧
      2 * mobCut Y ≤ upFac Y ∧
      4 * lowQ Y * appR Y ≤ winLen Y ∧
      2 * lowQ Y ≤ appR Y ∧
      (appR Y : ℝ) * (powScale Y : ℝ) ^ 100 ≤ (physWin Y : ℝ) ∧
      4 * powScale Y ^ 12 ≤ winLen Y ∧
      6 * (physWin Y : ℝ) / (winLen Y : ℝ) ≤ 1 ∧
      powScale Y ^ 5000 ≤ winLen Y ∧
      winLen Y ^ 2 ≤ boxScale Y ∧
      boxScale Y ≤ 12 * winLen Y ^ 2 ∧
      (winLen Y : ℝ) / (2 * (powScale Y : ℝ) ^ 2000) ≤ (appR Y : ℝ) ∧
      appR Y ≤ winLen Y ∧
      1 + Real.log (64 * (boxScale Y : ℝ)) ≤ (powScale Y : ℝ) ∧
      ((Nat.log 2 (boxScale Y) + 1 : ℕ) : ℝ) ≤ 2 * (powScale Y : ℝ) := by
  filter_upwards [eventually_powScale_bounds,
      eventually_pow_le_rpow (c := 100) (a := (1 / 200 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num),
      eventually_pow_le_rpow (c := 1000) (a := (1 / 3 : ℝ)) (b := (49 / 100 : ℝ)) (by norm_num) (by norm_num),
      eventually_pow_le_rpow (c := 1000) (a := (1 / 2000 : ℝ)) (b := (49 / 100 : ℝ)) (by norm_num) (by norm_num),
      eventually_log_le_rpow (c := 10) (a := (1 / 2000000 : ℝ)) (by norm_num) (by norm_num),
      eventually_ge_atTop (4000000 : ℕ)] with Y hg h1 h2 h3 hlog hY
  have hYp : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  have hY1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (by omega : 1 ≤ Y)
  have hg1 : 1 ≤ powScale Y := by omega
  have hgpos : (0 : ℝ) < (powScale Y : ℝ) := by exact_mod_cast (by omega : 0 < powScale Y)
  have hwin_lo : (1 / 2 : ℝ) * (Y : ℝ) ^ (1 / 2 : ℝ) ≤ (winLen Y : ℝ) := by
    have hsq := Nat.lt_succ_sqrt' Y
    have hsqR : (Y : ℝ) < ((winLen Y : ℝ) + 1) ^ 2 := by exact_mod_cast hsq
    have hr : (Y : ℝ) ^ (1 / 2 : ℝ) < (winLen Y : ℝ) + 1 := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.sqrt_lt' (by positivity)).mpr hsqR
    have hYbig : (4 : ℝ) ≤ (Y : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.le_sqrt_of_sq_le (by exact_mod_cast (by omega : 16 ≤ Y))
    linarith only [hr, hYbig]
  have hwin_hi : (winLen Y : ℝ) ≤ (Y : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' Y)
  have hwin_pos : 24 ≤ winLen Y := Nat.le_sqrt'.mpr (by omega)
  have hphys_pos : 0 < physWin Y := Nat.div_pos hwin_pos (by norm_num)
  have hwin_pos0 : 0 < winLen Y := by omega
  have hgpow (k : ℕ) : (powScale Y : ℝ) ^ k ≤ (Y : ℝ) ^ ((k : ℝ) / 2000000) := by
    calc
      _ ≤ ((Y : ℝ) ^ (1 / 2000000 : ℝ)) ^ k := pow_le_pow_left₀ hgpos.le hg.2.1 k
      _ = (Y : ℝ) ^ ((1 / 2000000 : ℝ) * (k : ℕ)) := (Real.rpow_mul_natCast hYp.le _ _).symm
      _ = (Y : ℝ) ^ ((k : ℝ) / 2000000) := by ring_nf
  have h5000 : powScale Y ^ 5000 ≤ winLen Y := by
    have hA : ((powScale Y ^ 5000 : ℕ) : ℝ) ≤ (Y : ℝ) ^ (1 / 400 : ℝ) := by
      rw [Nat.cast_pow]
      simpa only [show ((5000 : ℕ) : ℝ) / 2000000 = 1 / 400 by norm_num] using hgpow 5000
    have hB : (Y : ℝ) ^ (1 / 400 : ℝ) ≤ (Y : ℝ) ^ (1 / 200 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
    have hC : ((powScale Y ^ 5000 : ℕ) : ℝ) ≤ (winLen Y : ℝ) :=
      hA.trans (hB.trans (by linarith only [h1, hwin_lo, Real.rpow_pos_of_pos hYp (1 / 2 : ℝ)]))
    exact_mod_cast hC
  have hup_lo : (Y : ℝ) ^ (49 / 100 : ℝ) ≤ (upFac Y : ℝ) := by
    have hd1 : (winLen Y : ℝ) / 24 - 1 ≤ (physWin Y : ℝ) := by
      have hlt := Nat.lt_mul_div_succ (winLen Y) (by norm_num : 0 < 24)
      have hltR : (winLen Y : ℝ) < 24 * ((physWin Y : ℝ) + 1) := by exact_mod_cast hlt
      linarith only [hltR]
    have hd2 : (physWin Y : ℝ) / (powScale Y : ℝ) ^ 100 - 1 ≤ (upFac Y : ℝ) := by
      have hlt := Nat.lt_mul_div_succ (physWin Y) (pow_pos (by omega : 0 < powScale Y) 100)
      have hltR : (physWin Y : ℝ) < (powScale Y : ℝ) ^ 100 * ((upFac Y : ℝ) + 1) := by exact_mod_cast hlt
      have hden : 0 < (powScale Y : ℝ) ^ 100 := pow_pos hgpos 100
      rw [sub_le_iff_le_add, div_le_iff₀ hden]
      linarith only [hltR]
    have h100 : (powScale Y : ℝ) ^ 100 ≤ (Y : ℝ) ^ (1 / 20000 : ℝ) := by
      simpa only [show ((100 : ℕ) : ℝ) / 2000000 = 1 / 20000 by norm_num] using hgpow 100
    have h49 : 100 * (Y : ℝ) ^ (49 / 100 : ℝ) * (Y : ℝ) ^ (1 / 20000 : ℝ) ≤ (Y : ℝ) ^ (1 / 2 : ℝ) := by
      have hsum : (Y : ℝ) ^ (49 / 100 : ℝ) * (Y : ℝ) ^ (1 / 20000 : ℝ) = (Y : ℝ) ^ (9801 / 20000 : ℝ) := by
        rw [← Real.rpow_add hYp]; norm_num
      rw [mul_assoc, hsum]
      have hexp : (Y : ℝ) ^ (9801 / 20000 : ℝ) ≤ (Y : ℝ) ^ (1 / 2 : ℝ) / 100 := by
        have hgap : (Y : ℝ) ^ (199 / 20000 : ℝ) ≥ 100 := by
          have hle := Real.rpow_le_rpow_of_exponent_le hY1 (show (1 / 2000000 : ℝ) ≤ 199 / 20000 by norm_num)
          have hge : (1000000 : ℝ) ≤ (Y : ℝ) ^ (1 / 2000000 : ℝ) :=
            (by exact_mod_cast hg.2.2 : (1000000 : ℝ) ≤ (powScale Y : ℝ)).trans hg.2.1
          linarith only [hle, hge]
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 100)]
        calc
          (Y : ℝ) ^ (9801 / 20000 : ℝ) * 100 ≤ (Y : ℝ) ^ (9801 / 20000 : ℝ) * (Y : ℝ) ^ (199 / 20000 : ℝ) :=
            mul_le_mul_of_nonneg_left hgap (by positivity)
          _ = (Y : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hYp]; norm_num
      linarith only [hexp]
    have hphys_big : (Y : ℝ) ^ (1 / 2 : ℝ) / 50 ≤ (physWin Y : ℝ) := by
      have hbig : (1200 : ℝ) ≤ (Y : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        exact Real.le_sqrt_of_sq_le (by exact_mod_cast (by omega : 1440000 ≤ Y))
      linarith only [hd1, hwin_lo, hbig]
    have hquot : 2 * (Y : ℝ) ^ (49 / 100 : ℝ) ≤ (physWin Y : ℝ) / (powScale Y : ℝ) ^ 100 := by
      rw [le_div_iff₀ (pow_pos hgpos 100)]
      calc
        2 * (Y : ℝ) ^ (49 / 100 : ℝ) * (powScale Y : ℝ) ^ 100
          ≤ 2 * (Y : ℝ) ^ (49 / 100 : ℝ) * (Y : ℝ) ^ (1 / 20000 : ℝ) := by gcongr
        _ ≤ (Y : ℝ) ^ (1 / 2 : ℝ) / 50 := by linarith only [h49]
        _ ≤ (physWin Y : ℝ) := hphys_big
    have hY49 : (1 : ℝ) ≤ (Y : ℝ) ^ (49 / 100 : ℝ) := Real.one_le_rpow hY1 (by norm_num)
    linarith only [hd2, hquot, hY49]
  have hlow2 : lowFac Y ^ 2 ≤ upFac Y := by
    have h202 : ((lowFac Y ^ 2 : ℕ) : ℝ) ≤ (Y : ℝ) ^ (1 / 2000 : ℝ) := by
      have : ((lowFac Y ^ 2 : ℕ) : ℝ) = (powScale Y : ℝ) ^ 202 := by
        unfold lowFac; push_cast; ring
      rw [this]
      exact (hgpow 202).trans (Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num))
    have hle : ((lowFac Y ^ 2 : ℕ) : ℝ) ≤ (upFac Y : ℝ) :=
      h202.trans (by linarith only [h3, hup_lo, Real.rpow_pos_of_pos hYp (1 / 2000 : ℝ)])
    exact_mod_cast hle
  have hcube : 64 * boxScale Y < upFac Y ^ 3 := by
    have hcu : (Y : ℝ) ^ (147 / 100 : ℝ) ≤ (upFac Y : ℝ) ^ 3 := by
      have := pow_le_pow_left₀ (by positivity) hup_lo 3
      rwa [← Real.rpow_mul_natCast hYp.le, show (49 / 100 : ℝ) * (3 : ℕ) = 147 / 100 by norm_num] at this
    have h192 : (192 : ℝ) * (Y : ℝ) < (Y : ℝ) ^ (147 / 100 : ℝ) := by
      have h47 : (192 : ℝ) < (Y : ℝ) ^ (47 / 100 : ℝ) := by
        have hge : (1000000 : ℝ) ≤ (Y : ℝ) ^ (1 / 2000000 : ℝ) :=
          (by exact_mod_cast hg.2.2 : (1000000 : ℝ) ≤ (powScale Y : ℝ)).trans hg.2.1
        have hle := Real.rpow_le_rpow_of_exponent_le hY1 (show (1 / 2000000 : ℝ) ≤ 47 / 100 by norm_num)
        linarith only [hge, hle]
      calc
        192 * (Y : ℝ) < (Y : ℝ) ^ (47 / 100 : ℝ) * (Y : ℝ) := mul_lt_mul_of_pos_right h47 hYp
        _ = (Y : ℝ) ^ (147 / 100 : ℝ) := by
          conv_lhs => rhs; rw [← Real.rpow_one (Y : ℝ)]
          rw [← Real.rpow_add hYp]; norm_num
    have hR : 64 * (boxScale Y : ℝ) < (upFac Y : ℝ) ^ 3 := by
      unfold boxScale; push_cast; linarith only [h192, hcu]
    exact_mod_cast hR
  have hmob : 2 * mobCut Y ≤ upFac Y := by
    have hmc : (mobCut Y : ℝ) ≤ 3 * (Y : ℝ) ^ (1 / 3 : ℝ) := by
      calc
        _ ≤ (boxScale Y : ℝ) ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
        _ = (3 : ℝ) ^ (1 / 3 : ℝ) * (Y : ℝ) ^ (1 / 3 : ℝ) := by
          unfold boxScale; push_cast; exact Real.mul_rpow (by norm_num) hYp.le
        _ ≤ 3 * (Y : ℝ) ^ (1 / 3 : ℝ) := by
          gcongr; exact Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)
    exact_mod_cast (show 2 * (mobCut Y : ℝ) ≤ (upFac Y : ℝ) by linarith only [hmc, h2, hup_lo, Real.rpow_pos_of_pos hYp (1 / 3 : ℝ)])
  have hsep : 4 * lowQ Y * appR Y ≤ winLen Y := by
    have h4 : 4 * lowQ Y ≤ powScale Y ^ 2000 := by
      unfold lowQ
      have hp : 4 ≤ powScale Y ^ 1000 := by
        calc 4 ≤ powScale Y := by omega
          _ ≤ powScale Y ^ 1000 := Nat.le_self_pow (by decide) _
      calc
        4 * powScale Y ^ 1000 ≤ powScale Y ^ 1000 * powScale Y ^ 1000 := Nat.mul_le_mul_right _ hp
        _ = powScale Y ^ 2000 := by rw [← pow_add]
    exact (Nat.mul_le_mul_right (appR Y) h4).trans (Nat.mul_div_le (winLen Y) (powScale Y ^ 2000))
  have h2QR : 2 * lowQ Y ≤ appR Y := by
    have h3000 : 2 * lowQ Y * powScale Y ^ 2000 ≤ winLen Y := by
      unfold lowQ
      have h2g : 2 ≤ powScale Y := by omega
      have hle : 2 * powScale Y ^ 1000 * powScale Y ^ 2000 ≤ powScale Y ^ 5000 := by
        calc
          2 * powScale Y ^ 1000 * powScale Y ^ 2000
            ≤ powScale Y * powScale Y ^ 1000 * powScale Y ^ 2000 := by gcongr
          _ = powScale Y ^ 3001 := by ring
          _ ≤ powScale Y ^ 5000 := pow_le_pow_right₀ hg1 (by decide)
      exact hle.trans h5000
    exact (Nat.le_div_iff_mul_le (pow_pos (by omega : 0 < powScale Y) 2000)).mpr h3000
  have happ_phys : (appR Y : ℝ) * (powScale Y : ℝ) ^ 100 ≤ (physWin Y : ℝ) := by
    have h24 : 24 * powScale Y ^ 100 ≤ powScale Y ^ 2000 := by
      calc
        24 * powScale Y ^ 100 ≤ powScale Y * powScale Y ^ 100 := Nat.mul_le_mul_right _ (by omega)
        _ = powScale Y ^ 101 := by ring
        _ ≤ powScale Y ^ 2000 := pow_le_pow_right₀ hg1 (by decide)
    have hnat : appR Y * powScale Y ^ 100 ≤ physWin Y := by
      apply (Nat.le_div_iff_mul_le (by norm_num : 0 < 24)).mpr
      calc
        appR Y * powScale Y ^ 100 * 24 = (24 * powScale Y ^ 100) * appR Y := by ring
        _ ≤ powScale Y ^ 2000 * appR Y := Nat.mul_le_mul_right _ h24
        _ ≤ winLen Y := Nat.mul_div_le _ _
    exact_mod_cast hnat
  have h412 : 4 * powScale Y ^ 12 ≤ winLen Y := by
    calc
      4 * powScale Y ^ 12 ≤ powScale Y * powScale Y ^ 12 := Nat.mul_le_mul_right _ (by omega)
      _ = powScale Y ^ 13 := by ring
      _ ≤ powScale Y ^ 5000 := pow_le_pow_right₀ hg1 (by decide)
      _ ≤ winLen Y := h5000
  have h6phys : 6 * (physWin Y : ℝ) / (winLen Y : ℝ) ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hwin_pos0)]
    have : 24 * physWin Y ≤ winLen Y := Nat.mul_div_le _ _
    exact_mod_cast (by omega : 6 * physWin Y ≤ winLen Y)
  have hNlo : winLen Y ^ 2 ≤ boxScale Y := (Nat.sqrt_le' Y).trans (by unfold boxScale; omega)
  have hNhi : boxScale Y ≤ 12 * winLen Y ^ 2 := by
    have hsuc : Y < (winLen Y + 1) ^ 2 := Nat.lt_succ_sqrt' Y
    have hww : winLen Y ≤ winLen Y ^ 2 := Nat.le_self_pow (by decide) _
    unfold boxScale
    nlinarith only [hsuc, hwin_pos, hww]
  have hRlo : (winLen Y : ℝ) / (2 * (powScale Y : ℝ) ^ 2000) ≤ (appR Y : ℝ) := by
    have hR1 : 1 ≤ appR Y := by
      have : 0 < lowQ Y := pow_pos (by omega : 0 < powScale Y) 1000
      omega
    have hR1R : (1 : ℝ) ≤ (appR Y : ℝ) := by exact_mod_cast hR1
    have hden : (0 : ℝ) < (powScale Y : ℝ) ^ 2000 := pow_pos hgpos 2000
    have hlt : (winLen Y : ℝ) < (powScale Y : ℝ) ^ 2000 * ((appR Y : ℝ) + 1) := by
      exact_mod_cast Nat.lt_mul_div_succ (winLen Y) (pow_pos (by omega : 0 < powScale Y) 2000)
    rw [div_le_iff₀ (mul_pos two_pos hden)]
    nlinarith only [hR1R, hden, hlt]
  have hlog64 : 1 + Real.log (64 * (boxScale Y : ℝ)) ≤ (powScale Y : ℝ) := by
    have h192 : Real.log (64 * (boxScale Y : ℝ)) = Real.log 192 + Real.log (Y : ℝ) := by
      unfold boxScale; push_cast
      rw [show (64 : ℝ) * (3 * (Y : ℝ)) = 192 * (Y : ℝ) by ring, Real.log_mul (by norm_num) hYp.ne']
    have h192b : Real.log 192 ≤ 6 := by
      have h64' : (192 : ℝ) ≤ Real.exp 6 := by
        have he := Real.exp_one_gt_d9
        have h6 : Real.exp 6 = (Real.exp 1) ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h6]
        calc (192 : ℝ) ≤ (2.7182818283 : ℝ) ^ 6 := by norm_num
          _ ≤ (Real.exp 1) ^ 6 := pow_le_pow_left₀ (by norm_num) he.le 6
      exact (Real.log_le_iff_le_exp (by norm_num)).mpr h64'
    rw [h192]
    have h10 : 1 + 6 + Real.log (Y : ℝ) ≤ 5 * Real.log (Y : ℝ) := by
      have hYlog : (2 : ℝ) ≤ Real.log (Y : ℝ) := by
        rw [Real.le_log_iff_exp_le hYp]
        have h2e : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h2e]
        have he := Real.exp_one_lt_d9
        calc (Real.exp 1) ^ 2 ≤ (3 : ℝ) ^ 2 := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith only [he]) 2
          _ ≤ (Y : ℝ) := by exact_mod_cast (by omega : 9 ≤ Y)
      linarith only [hYlog]
    linarith only [hg.1, hlog, h192b, h10]
  have hlog2 : ((Nat.log 2 (boxScale Y) + 1 : ℕ) : ℝ) ≤ 2 * (powScale Y : ℝ) := by
    have hpow2 : (2 : ℝ) ^ Nat.log 2 (boxScale Y) ≤ (boxScale Y : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by unfold boxScale; omega)
    have hln : (Nat.log 2 (boxScale Y) : ℝ) * Real.log 2 ≤ Real.log (boxScale Y : ℝ) := by
      have := Real.log_le_log (by positivity) hpow2
      rwa [Real.log_pow] at this
    have hlog2pos : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith only [this]
    have hle : (Nat.log 2 (boxScale Y) : ℝ) ≤ 2 * Real.log (boxScale Y : ℝ) := by
      nlinarith only [hln, hlog2pos]
    have hN64 : Real.log (boxScale Y : ℝ) ≤ Real.log (64 * (boxScale Y : ℝ)) :=
      Real.log_le_log (by unfold boxScale; positivity) (by unfold boxScale; linarith only [hYp])
    push_cast
    linarith only [hle, hN64, hlog64]
  exact ⟨hphys_pos, hwin_pos0, hg.2.2, hlow2, hcube, hmob, hsep, h2QR, happ_phys,
    h412, h6phys, h5000, hNlo, hNhi, hRlo, Nat.div_le_self _ _, hlog64, hlog2⟩

private def mkReducedRat (a q : ℕ) (hq : 0 < q) (hc : a.Coprime q) : ℚ :=
  ⟨(a : ℤ), q, hq.ne', by simpa using hc⟩

private lemma mkReducedRat_cast (a q : ℕ) (hq : 0 < q) (hc : a.Coprime q) :
    ((mkReducedRat a q hq hc : ℚ) : ℝ) = (a : ℝ) / q := by
  simp [mkReducedRat, Rat.cast_def]

theorem eventually_pow_high_primeSum_cells :
    ∀ᶠ Y : ℕ in atTop, ∀ C ≤ boxScale Y, ∀ α : ℝ, ∀ a q : ℕ,
      lowQ Y < q → q ≤ appR Y → a.Coprime q →
      |α - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * (appR Y : ℝ)) →
      (∫ θ in α..(α + 1 / (winLen Y : ℝ)),
        ‖GoldbachMajorArc.primeSum C θ‖ ^ 2) ≤
        4 * (boxScale Y : ℝ) / (powScale Y : ℝ) ^ 10 := by
  filter_upwards [eventually_beaumont_pow_geom, eventually_ge_atTop (1 : ℕ)] with Y hg hY
  obtain ⟨hphys, hwin, hg106, hlow2, hcube, hmob, hsep, h2QR, happ_phys,
    h412, h6phys, h5000, hNlo, hNhi, hRlo, hRhi, hlog64, hlog2⟩ := hg
  intro C hCN α a q hqlo hqhi hc happ
  have hcut := mobCut_bounds hY
  have hgpos : 0 < powScale Y := by omega
  have hgR : (128 : ℝ) ≤ (powScale Y : ℝ) := by exact_mod_cast (by omega : 128 ≤ powScale Y)
  have hg16 : (16 : ℝ) ≤ (powScale Y : ℝ) := by linarith
  have hN1 : 1 ≤ boxScale Y := by unfold boxScale; omega
  have hq : 0 < q := (pow_pos hgpos 1000).trans hqlo
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hRN : appR Y ≤ boxScale Y :=
    hRhi.trans ((Nat.sqrt_le_self Y).trans (by unfold boxScale; omega))
  have hlogN : Real.log (boxScale Y : ℝ) ≤ (powScale Y : ℝ) := by
    have hle := Real.log_le_log (by exact_mod_cast hN1 : (0 : ℝ) < boxScale Y)
      (by linarith [show (0 : ℝ) < boxScale Y by exact_mod_cast hN1] : (boxScale Y : ℝ) ≤ 64 * (boxScale Y : ℝ))
    linarith
  have hbox : ∀ j < 3, ∀ b ∈ activeChoices (boxScale Y) (mobCut Y) j (Finset.Ioc 0 C),
      (∫ θ in α..(α + 1 / (winLen Y : ℝ)),
        ‖boxPrefix (mobCut Y) j b C θ‖ ^ 2) ≤ (boxScale Y : ℝ) / (powScale Y : ℝ) ^ 30 := by
    intro j hj b hb
    obtain ⟨n, hn, hnz⟩ := (Finset.mem_filter.mp hb).2
    have hnN := (Finset.mem_Ioc.mp hn).2.trans hCN
    have hA : (1 : ℝ) ≤ lowFac Y := by exact_mod_cast one_le_pow₀ (by omega : 1 ≤ powScale Y) (n := 101)
    have hAB : (lowFac Y : ℝ) ^ 2 ≤ upFac Y := by exact_mod_cast hlow2
    have hN : (n : ℝ) ≤ boxScale Y := by exact_mod_cast hnN
    have hB : 64 * (boxScale Y : ℝ) < (upFac Y : ℝ) ^ 3 := by exact_mod_cast hcube
    rcases box_grouping hj b hnz hA hAB hN hB with hbalanced | hrest
    · obtain ⟨t, ht, hlo, hhi⟩ := hbalanced
      have happ2 : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 := by
        apply happ.trans
        apply one_div_le_one_div_of_le (by positivity)
        have hqR : (q : ℝ) ≤ appR Y := by exact_mod_cast hqhi
        nlinarith only [hqR, hqr]
      have hwidth : 6 * (physWin Y : ℝ) * (1 / (winLen Y : ℝ)) ≤ 1 := by
        simpa only [mul_one_div] using h6phys
      have hbound : (upFac Y : ℝ) * (powScale Y : ℝ) ^ 100 ≤ (physWin Y : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self (physWin Y) (powScale Y ^ 100)
      have hhi' : (∏ i ∈ t, upper j b i) * (powScale Y : ℝ) ^ 100 ≤ (physWin Y : ℝ) :=
        (mul_le_mul_of_nonneg_right hhi (by positivity)).trans hbound
      have hqlo' : (powScale Y : ℝ) ^ 100 ≤ (q : ℝ) := by
        have : powScale Y ^ 100 ≤ q := (pow_le_pow_right₀ (by omega) (by decide : 100 ≤ 1000)).trans hqlo.le
        exact_mod_cast this
      have hqhi' : (q : ℝ) * (powScale Y : ℝ) ^ 100 ≤ (physWin Y : ℝ) :=
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hqhi) (by positivity)).trans happ_phys
      have hlogq : 1 + Real.log (2 * (q : ℝ)) ≤ (powScale Y : ℝ) := by
        have hqN : q ≤ boxScale Y := hqhi.trans hRN
        have hle := Real.log_le_log (by positivity : (0 : ℝ) < 2 * q)
          (show (2 : ℝ) * (q : ℝ) ≤ 64 * (boxScale Y : ℝ) by exact_mod_cast (by omega : 2 * q ≤ 64 * boxScale Y))
        linarith
      exact typeII_box_cell hj b hb hCN t ht α (1 / (winLen Y : ℝ)) (powScale Y : ℝ)
        hgR hphys hq (by positivity) hwidth (a : ℤ) hc.isCoprime
        (by simpa using happ2) (by simpa [lowFac] using hlo) hhi' hqlo' hqhi' hlogq hlog64
    · let S := (slots j).attach
      let t := S.filter (fun i => upper j b i < (lowFac Y : ℝ))
      have ht : t ⊆ S := Finset.filter_subset _ _
      have hts : upperNat b t ≤ powScale Y ^ 101 := by
        have hh : (upperNat b t : ℝ) < (lowFac Y : ℝ) := by
          simpa only [cast_upperNat] using hrest.1
        exact_mod_cast hh.le
      have htN : upperNat b t ≤ boxScale Y :=
        hts.trans ((pow_le_pow_right₀ (by omega) (by decide : 101 ≤ 5000)).trans
          (h5000.trans ((Nat.sqrt_le_self Y).trans (by unfold boxScale; omega))))
      have hcomp (i : {i // i ∈ slots j}) (hi : i ∈ S \ t) : (upFac Y : ℝ) < upper j b i := by
        have hh := Finset.mem_sdiff.mp hi
        rcases hrest.2.2 i hh.1 with hs | hb'
        · exact False.elim (hh.2 (Finset.mem_filter.mpr ⟨hh.1, hs⟩))
        · exact hb'
      have hcompcard : (S \ t).card ≤ 2 :=
        (Finset.card_le_card (show S \ t ⊆ S.filter (fun i => (upFac Y : ℝ) < upper j b i) from
          fun i hi => Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1, hcomp i hi⟩)).trans hrest.2.1
      have hlarge : ∀ i ∈ S \ t, i.1 < j + 1 := fun i hi =>
        large_box_factor_is_smooth (Finset.mem_filter.mp hb).1 (Nat.ne_of_gt hcut.1)
          (B := (upFac Y : ℝ)) (by exact_mod_cast hmob) (hcomp i hi)
      let r := mkReducedRat a q hq hc
      have he := GoldbachBeaumontResidualSmooth.residual_box_cell
        (HC := mobCut Y) (N := boxScale Y) (g := powScale Y) (H := winLen Y) (R := appR Y)
        hj hCN b t ht hts htN hcompcard hlarge hg106 hN1 (by exact_mod_cast h5000)
        (by exact_mod_cast hNlo) (by exact_mod_cast hNhi) hRlo (by exact_mod_cast hRhi)
        hRN (by exact_mod_cast h2QR) (by exact_mod_cast hsep) hlog64 r
        (by simpa [r, mkReducedRat, lowQ] using hqlo)
        (by simpa [r, mkReducedRat] using hqhi)
        (by
          have hr_den : r.den = q := rfl
          have hr_cast : (r : ℝ) = (a : ℝ) / q := mkReducedRat_cast a q hq hc
          rw [hr_den, hr_cast]; exact happ)
      simpa only [boxPrefix, coefficientPolynomial] using he
  have hwinR : (0 : ℝ) < (winLen Y : ℝ) := by exact_mod_cast hwin
  have hmang := mangoldt_prefix_energy (boxScale Y) (mobCut Y) C hCN hcut.2.1 hcut.2.2
    (powScale Y : ℝ) α (α + 1 / (winLen Y : ℝ)) hg16 (by linarith [one_div_pos.mpr hwinR]) hlog2 hbox
  exact prime_cell_of_mangoldt (boxScale Y) C (winLen Y) α (powScale Y : ℝ)
    hN1 hCN hwin hg16 hlogN (by exact_mod_cast h412)
    (by simpa only [mangoldtPrefix_eq_prefixPoly] using hmang)

private lemma abel_sum_sq_le {ι : Type*} (s : Finset ι) (c : ι → ℂ) (F : ι → ℂ) :
    ‖∑ i ∈ s, c i * F i‖ ^ 2 ≤ (∑ i ∈ s, ‖c i‖) * (∑ i ∈ s, ‖c i‖ * ‖F i‖ ^ 2) := by
  have h1 : ‖∑ i ∈ s, c i * F i‖ ≤ ∑ i ∈ s, Real.sqrt ‖c i‖ * (Real.sqrt ‖c i‖ * ‖F i‖) := by
    refine (norm_sum_le s _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, ← mul_assoc, Real.mul_self_sqrt (norm_nonneg _)]
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt ‖c i‖)
    (fun i => Real.sqrt ‖c i‖ * ‖F i‖)
  have hsq : ‖∑ i ∈ s, c i * F i‖ ^ 2 ≤
      (∑ i ∈ s, Real.sqrt ‖c i‖ * (Real.sqrt ‖c i‖ * ‖F i‖)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  refine hsq.trans (h2.trans_eq ?_)
  congr 1
  · exact Finset.sum_congr rfl fun i _ => Real.sq_sqrt (norm_nonneg _)
  · exact Finset.sum_congr rfl fun i _ => by rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]

private lemma primeSeries_abel_eq [GoldbachMajorCutoff] {Y : ℕ} (hY : 2 ≤ Y) (t : ℝ) :
    let w (k : ℕ) : ℂ := (scaledWeight (Y : ℝ) (k : ℝ) : ℂ)
    let D (j : ℕ) : ℂ := GoldbachMajorArc.primeSum j t - GoldbachMajorArc.primeSum Y t
    primeSeries Y t =
      w (2 * Y - 1) * D (2 * Y - 1) +
      ∑ j ∈ Finset.Ioc Y (2 * Y - 2), (w j - w (j + 1)) * D j := by
  intro w D
  have hY0 : 0 < Y := by omega
  have hab : Y < 2 * Y - 1 := by omega
  rw [primeSeries_eq_block hY0 t]
  let f (k : ℕ) : ℂ := (GoldbachMovingWindows.primeLog k : ℂ) * GoldbachPolynomialMinor205.wave ((k : ℝ) * t)
  let g (k : ℕ) : ℂ := if Y < k then f k else 0
  have hg (j : ℕ) (hj : Y ≤ j) : (∑ k ∈ Finset.range (j + 1), g k) = D j := by
    have h1 : (∑ k ∈ Finset.range (j + 1), g k) = ∑ k ∈ Finset.Ioc Y j, f k := by
      rw [← Finset.sum_filter]
      congr 1
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc, Nat.lt_succ_iff]
      tauto
    rw [h1, ← Finset.Ico_add_one_add_one_eq_Ioc, Finset.sum_Ico_eq_sub _ (by omega : Y + 1 ≤ j + 1)]
    rfl
  have hparts := Finset.sum_Ioc_by_parts w g hab
  simp only [smul_eq_mul] at hparts
  have hsum_eq : (∑ k ∈ Finset.Ioc Y (2 * Y - 1), w k * f k) =
      ∑ k ∈ Finset.Ioc Y (2 * Y - 1), w k * g k :=
    Finset.sum_congr rfl fun k hk => by simp [g, (Finset.mem_Ioc.mp hk).1]
  change (∑ k ∈ Finset.Ioc Y (2 * Y - 1), w k * f k) = _
  rw [hsum_eq, hparts, hg (2 * Y - 1) (by omega), hg Y le_rfl]
  simp only [D, sub_self, mul_zero, sub_zero]
  have hsub_eq : (2 * Y - 1) - 1 = 2 * Y - 2 := by omega
  rw [hsub_eq, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [hg j (Finset.mem_Ioc.mp hj).1.le]
  ring

private lemma scaledWeight_lip [GoldbachMajorCutoff] :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {Y : ℝ}, 0 < Y → ∀ x y : ℝ,
      |scaledWeight Y x - scaledWeight Y y| ≤ (K / Y) * |x - y| := by
  obtain ⟨K, hK, hW⟩ := GoldbachSignedPairs.scaledWeight_deriv_bound
  refine ⟨K, hK, ?_⟩
  intro Y hY x y
  have hdiff : Differentiable ℝ (scaledWeight Y) :=
    (GoldbachSmoothWindow.weight_smooth (n := 1)).differentiable (by decide : (1 : WithTop ℕ∞) ≠ 0) |>.comp
      (differentiable_id.div_const Y)
  have hbound : ∀ t : ℝ, ‖deriv (scaledWeight Y) t‖ ≤ K / Y := fun t => hW hY t
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (fun t _ => hdiff t)
    (fun t _ => hbound t) convex_univ (Set.mem_univ y) (Set.mem_univ x)
  simpa only [Real.norm_eq_abs] using h

private lemma weight_abel_variation [GoldbachMajorCutoff] :
    ∃ K_var : ℝ, 0 < K_var ∧ ∀ Y : ℕ, 2 ≤ Y →
      ‖(scaledWeight (Y : ℝ) ((2 * Y - 1 : ℕ) : ℝ) : ℂ)‖ +
      ∑ j ∈ Finset.Ioc Y (2 * Y - 2),
        ‖(scaledWeight (Y : ℝ) (j : ℝ) : ℂ) - (scaledWeight (Y : ℝ) ((j + 1 : ℕ) : ℝ) : ℂ)‖ ≤ K_var := by
  obtain ⟨K, hK, hLip⟩ := scaledWeight_lip
  refine ⟨1 + K, by positivity, ?_⟩
  intro Y hY
  have hYp : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  let w (k : ℕ) := scaledWeight (Y : ℝ) (k : ℝ)
  have hw (k : ℕ) : 0 ≤ w k ∧ w k ≤ 1 := weight_range ((k : ℝ) / (Y : ℝ))
  have hterm (k : ℕ) : ‖((w k : ℝ) : ℂ) - ((w (k + 1) : ℝ) : ℂ)‖ ≤ K / (Y : ℝ) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hl := hLip hYp (k : ℝ) ((k + 1 : ℕ) : ℝ)
    have hdist : |(k : ℝ) - ((k + 1 : ℕ) : ℝ)| = 1 := by
      push_cast; rw [show (k : ℝ) - ((k : ℝ) + 1) = -1 by ring, abs_neg, abs_one]
    rw [hdist, mul_one] at hl
    exact hl
  change ‖((w (2 * Y - 1) : ℝ) : ℂ)‖ +
    ∑ j ∈ Finset.Ioc Y (2 * Y - 2), ‖((w j : ℝ) : ℂ) - ((w (j + 1) : ℝ) : ℂ)‖ ≤ 1 + K
  refine add_le_add ?_ ?_
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw _).1]; exact (hw _).2
  · calc
      _ ≤ ∑ _j ∈ Finset.Ioc Y (2 * Y - 2), K / (Y : ℝ) :=
        Finset.sum_le_sum fun j _ => hterm j
      _ = ((Finset.Ioc Y (2 * Y - 2)).card : ℝ) * (K / (Y : ℝ)) := by simp
      _ ≤ (Y : ℝ) * (K / (Y : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hc : (Finset.Ioc Y (2 * Y - 2)).card ≤ Y := by rw [Nat.card_Ioc]; omega
        exact_mod_cast hc
      _ = K := mul_div_cancel₀ K hYp.ne'

theorem eventually_pow_high_primeSeries_cells [GoldbachMajorCutoff] :
    ∃ C_hi : ℝ, 0 < C_hi ∧ ∀ᶠ Y : ℕ in atTop, ∀ α : ℝ, ∀ a q : ℕ,
      lowQ Y < q → q ≤ appR Y → a.Coprime q →
      |α - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * (appR Y : ℝ)) →
      (∫ θ in α..(α + 1 / (winLen Y : ℝ)), ‖primeSeries Y θ‖ ^ 2) ≤
        C_hi * (Y : ℝ) / (powScale Y : ℝ) ^ 10 := by
  obtain ⟨K_var, hKv, hvar⟩ := weight_abel_variation
  refine ⟨48 * K_var ^ 2, by positivity, ?_⟩
  filter_upwards [eventually_pow_high_primeSum_cells, eventually_beaumont_pow_geom,
      eventually_ge_atTop (2 : ℕ)] with Y hps hg hY
  intro α a q hqlo hqhi hc happ
  have hwin : (0 : ℝ) < (winLen Y : ℝ) := by exact_mod_cast hg.2.1
  have hab_le : α ≤ α + 1 / (winLen Y : ℝ) := by linarith [one_div_pos.mpr hwin]
  let w (k : ℕ) : ℂ := (scaledWeight (Y : ℝ) (k : ℝ) : ℂ)
  let c (j : ℕ) : ℂ := if j = 2 * Y - 1 then w (2 * Y - 1) else w j - w (j + 1)
  let D (j : ℕ) (θ : ℝ) : ℂ := GoldbachMajorArc.primeSum j θ - GoldbachMajorArc.primeSum Y θ
  let S_idx := Finset.Ioc Y (2 * Y - 1)
  have hsplit_idx : S_idx = insert (2 * Y - 1) (Finset.Ioc Y (2 * Y - 2)) := by
    ext j; simp only [S_idx, Finset.mem_Ioc, Finset.mem_insert]; omega
  have hnotmem : 2 * Y - 1 ∉ Finset.Ioc Y (2 * Y - 2) := by simp only [Finset.mem_Ioc]; omega
  have hsum_c : (∑ j ∈ S_idx, ‖c j‖) ≤ K_var := by
    rw [hsplit_idx, Finset.sum_insert hnotmem]
    have h1 : ‖c (2 * Y - 1)‖ = ‖w (2 * Y - 1)‖ := by simp [c]
    have h2 : (∑ j ∈ Finset.Ioc Y (2 * Y - 2), ‖c j‖) =
        ∑ j ∈ Finset.Ioc Y (2 * Y - 2), ‖w j - w (j + 1)‖ :=
      Finset.sum_congr rfl fun j hj => by
        have hne : j ≠ 2 * Y - 1 := by have := (Finset.mem_Ioc.mp hj).2; omega
        simp [c, hne]
    rw [h1, h2]
    exact hvar Y hY
  have hps_eq (θ : ℝ) : primeSeries Y θ = ∑ j ∈ S_idx, c j * D j θ := by
    rw [primeSeries_abel_eq hY θ, hsplit_idx, Finset.sum_insert hnotmem]
    have h1 : c (2 * Y - 1) = w (2 * Y - 1) := by simp [c]
    have h2 : (∑ j ∈ Finset.Ioc Y (2 * Y - 2), c j * D j θ) =
        ∑ j ∈ Finset.Ioc Y (2 * Y - 2), (w j - w (j + 1)) * D j θ :=
      Finset.sum_congr rfl fun j hj => by
        have hne : j ≠ 2 * Y - 1 := by have := (Finset.mem_Ioc.mp hj).2; omega
        simp [c, hne]
    rw [h1, h2]
  have hpt (θ : ℝ) : ‖primeSeries Y θ‖ ^ 2 ≤ K_var * ∑ j ∈ S_idx, ‖c j‖ * ‖D j θ‖ ^ 2 := by
    rw [hps_eq θ]
    refine (abel_sum_sq_le S_idx c (fun j => D j θ)).trans ?_
    exact mul_le_mul_of_nonneg_right hsum_c (Finset.sum_nonneg fun _ _ => by positivity)
  have hcont_S : Continuous (fun θ => ‖primeSeries Y θ‖ ^ 2) := by
    unfold primeSeries GoldbachPolynomialMinor205.series GoldbachPolynomialMinor205.wave
    fun_prop
  have hcont_D (j : ℕ) : Continuous (fun θ => ‖D j θ‖ ^ 2) := by
    unfold D GoldbachMajorArc.primeSum GoldbachMajorArc.phase
    fun_prop
  have hD_int (j : ℕ) (hj : j ∈ S_idx) :
      (∫ θ in α..(α + 1 / (winLen Y : ℝ)), ‖D j θ‖ ^ 2) ≤
        48 * (Y : ℝ) / (powScale Y : ℝ) ^ 10 := by
    have hjN : j ≤ boxScale Y := by
      have := (Finset.mem_Ioc.mp hj).2; unfold boxScale; omega
    have hYN : Y ≤ boxScale Y := by unfold boxScale; omega
    have h1 := hps j hjN α a q hqlo hqhi hc happ
    have h2 := hps Y hYN α a q hqlo hqhi hc happ
    have hp (n : ℕ) : Continuous (fun θ => ‖GoldbachMajorArc.primeSum n θ‖ ^ 2) := by
      unfold GoldbachMajorArc.primeSum GoldbachMajorArc.phase; fun_prop
    calc
      _ ≤ ∫ θ in α..(α + 1 / (winLen Y : ℝ)),
            2 * ‖GoldbachMajorArc.primeSum j θ‖ ^ 2 +
            2 * ‖GoldbachMajorArc.primeSum Y θ‖ ^ 2 := by
        apply intervalIntegral.integral_mono_on hab_le ((hcont_D j).intervalIntegrable _ _)
          (((hp j).const_mul 2 |>.add ((hp Y).const_mul 2)).intervalIntegrable _ _)
        intro θ _
        dsimp [D]
        have hsub : ‖GoldbachMajorArc.primeSum j θ - GoldbachMajorArc.primeSum Y θ‖ ≤
            ‖GoldbachMajorArc.primeSum j θ‖ + ‖GoldbachMajorArc.primeSum Y θ‖ := norm_sub_le _ _
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hsub 2
        nlinarith only [hsq, sq_nonneg (‖GoldbachMajorArc.primeSum j θ‖ - ‖GoldbachMajorArc.primeSum Y θ‖)]
      _ = 2 * (∫ θ in α..(α + 1 / (winLen Y : ℝ)), ‖GoldbachMajorArc.primeSum j θ‖ ^ 2) +
          2 * (∫ θ in α..(α + 1 / (winLen Y : ℝ)), ‖GoldbachMajorArc.primeSum Y θ‖ ^ 2) := by
        rw [intervalIntegral.integral_add (((hp j).const_mul 2).intervalIntegrable _ _)
          (((hp Y).const_mul 2).intervalIntegrable _ _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      _ ≤ 2 * (4 * (boxScale Y : ℝ) / (powScale Y : ℝ) ^ 10) +
          2 * (4 * (boxScale Y : ℝ) / (powScale Y : ℝ) ^ 10) := by gcongr
      _ = 48 * (Y : ℝ) / (powScale Y : ℝ) ^ 10 := by unfold boxScale; push_cast; ring
  calc
    _ ≤ ∫ θ in α..(α + 1 / (winLen Y : ℝ)), K_var * ∑ j ∈ S_idx, ‖c j‖ * ‖D j θ‖ ^ 2 := by
      apply intervalIntegral.integral_mono_on hab_le (hcont_S.intervalIntegrable _ _)
        ((continuous_const.mul (continuous_finsetSum _ fun j _ =>
          continuous_const.mul (hcont_D j))).intervalIntegrable _ _)
      exact fun θ _ => hpt θ
    _ = K_var * ∑ j ∈ S_idx, ‖c j‖ * (∫ θ in α..(α + 1 / (winLen Y : ℝ)), ‖D j θ‖ ^ 2) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum
        (fun j _ => ((hcont_D j).const_mul ‖c j‖).intervalIntegrable _ _)]
      congr 1
      exact Finset.sum_congr rfl fun j _ => intervalIntegral.integral_const_mul _ _
    _ ≤ K_var * ∑ j ∈ S_idx, ‖c j‖ * (48 * (Y : ℝ) / (powScale Y : ℝ) ^ 10) := by
      apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj =>
        mul_le_mul_of_nonneg_left (hD_int j hj) (norm_nonneg _)) hKv.le
    _ = K_var * (∑ j ∈ S_idx, ‖c j‖) * (48 * (Y : ℝ) / (powScale Y : ℝ) ^ 10) := by
      rw [← Finset.sum_mul]; ring
    _ ≤ K_var * K_var * (48 * (Y : ℝ) / (powScale Y : ℝ) ^ 10) := by
      apply mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsum_c hKv.le) (by positivity)
    _ = (48 * K_var ^ 2) * (Y : ℝ) / (powScale Y : ℝ) ^ 10 := by ring

theorem primeSeries_L2_le [GoldbachMajorCutoff] (Y : ℕ) :
    (∫ t in (0 : ℝ)..1, ‖primeSeries Y t‖ ^ 2) ≤
      Real.log 4 * ((4 * Y : ℕ) : ℝ) * Real.log ((4 * Y : ℕ) : ℝ) := by
  have heq (t : ℝ) : primeSeries Y t =
      GoldbachWindow.poly (4 * Y + 1) (fun k => (primeWeight Y k : ℂ)) t := rfl
  simp_rw [heq]
  rw [GoldbachWindow.parseval]
  refine (Finset.sum_le_sum (g := fun k => (GoldbachMovingWindows.primeLog k) ^ 2) fun k _ => ?_).trans
    (GoldbachMovingWindows.primeLog_energy (4 * Y))
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, primeWeight, mul_pow]
  obtain ⟨hl, hu⟩ := weight_range ((k : ℝ) / (Y : ℝ))
  have hw : (scaledWeight (Y : ℝ) (k : ℝ)) ^ 2 ≤ 1 := by
    simpa only [scaledWeight, one_pow] using pow_le_pow_left₀ hl hu 2
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hw (sq_nonneg _)

theorem eventually_W_high_window_bessel [GoldbachMajorCutoff] :
    ∃ C_hiW : ℝ, 0 < C_hiW ∧ ∀ᶠ Y : ℕ in atTop, ∀ y : ℕ,
      (∑ m ∈ Finset.Icc y (y + winLen Y),
        ‖maskedCoeff (W_high Y) (fun t => (primeSeries Y t) ^ 2) m‖ ^ 2) ≤
        C_hiW * (winLen Y : ℝ) * (Y : ℝ) ^ (2 - 1 / 250000 : ℝ) := by
  obtain ⟨C_hi, hChi, hcells⟩ := eventually_pow_high_primeSeries_cells
  let C_hiW := 2 * (1 + 4 * Real.pi) * (C_hi * 1024) * (4 * Real.log 4)
  refine ⟨C_hiW, by positivity, ?_⟩
  filter_upwards [hcells, eventually_beaumont_pow_geom, eventually_powScale_bounds,
      eventually_log_le_rpow (c := 2) (a := (1 / 1000000 : ℝ)) (by norm_num) (by norm_num),
      eventually_ge_atTop (16 : ℕ)] with Y hcells hg hgpow hlog hY
  intro y
  have hwin : 0 < winLen Y := hg.2.1
  have hwinR : (0 : ℝ) < (winLen Y : ℝ) := by exact_mod_cast hwin
  have hYp : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  have hY1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (by omega : 1 ≤ Y)
  have hgpos : (0 : ℝ) < (powScale Y : ℝ) := by exact_mod_cast (by omega : 0 < powScale Y)
  have hRpos : 0 < appR Y := by
    have : 0 < lowQ Y := pow_pos (by omega : 0 < powScale Y) 1000
    have := hg.2.2.2.2.2.2.2.1
    omega
  have hScont : Continuous (primeSeries Y) := by
    unfold primeSeries GoldbachPolynomialMinor205.series GoldbachPolynomialMinor205.wave
    fun_prop
  let E := C_hi * (Y : ℝ) / (powScale Y : ℝ) ^ 10
  have hE : 0 < E := by dsimp [E]; positivity
  have hloc : ∀ j < winLen Y,
      (∫ t in ((j : ℝ) / (winLen Y : ℝ))..(((j : ℝ) + 1) / (winLen Y : ℝ)),
        (W_high Y).indicator (fun u => ‖primeSeries Y u‖ ^ 2) t) ≤ E := by
    intro j hj
    let α : ℝ := (j : ℝ) / (winLen Y : ℝ)
    have hα_end : ((j : ℝ) + 1) / (winLen Y : ℝ) = α + 1 / (winLen Y : ℝ) := by
      dsimp [α]; ring
    rw [hα_end]
    have hα_mem : α ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨by positivity, (div_le_one hwinR).mpr (by exact_mod_cast hj.le)⟩
    obtain ⟨q, a, hq0, hqR, haq, hcop, happ⟩ :=
      GoldbachBeaumontHigh.endpoint_approximant (appR Y) hRpos α hα_mem
    by_cases hq_low : q ≤ lowQ Y
    · have hzero : ∀ t ∈ Set.Icc α (α + 1 / (winLen Y : ℝ)),
          (W_high Y).indicator (fun u => ‖primeSeries Y u‖ ^ 2) t = 0 := by
        intro t ht
        have ht_in : t ∈ U_low Y := by
          refine Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hq0, hq_low⟩) ?_
          refine Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hcop⟩) ?_
          have hdist1 : |t - α| ≤ 1 / (winLen Y : ℝ) := by
            rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
          have h1 : 1 / (winLen Y : ℝ) ≤ 1 / (appR Y : ℝ) :=
            one_div_le_one_div_of_le (by exact_mod_cast hRpos) (by exact_mod_cast hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          have h2 : 1 / ((q : ℝ) * (appR Y : ℝ)) ≤ 1 / (appR Y : ℝ) := by
            apply one_div_le_one_div_of_le (by exact_mod_cast hRpos)
            have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq0
            nlinarith only [hq1, show (0 : ℝ) < appR Y by exact_mod_cast hRpos]
          have htri : |t - (a : ℝ) / q| ≤ lowRad Y := by
            calc
              |t - (a : ℝ) / q| = |(t - α) + (α - (a : ℝ) / q)| := by ring_nf
              _ ≤ |t - α| + |α - (a : ℝ) / q| := abs_add_le _ _
              _ ≤ 1 / (winLen Y : ℝ) + 1 / ((q : ℝ) * (appR Y : ℝ)) := add_le_add hdist1 happ
              _ ≤ 1 / (appR Y : ℝ) + 1 / (appR Y : ℝ) := add_le_add h1 h2
              _ = lowRad Y := by unfold lowRad; ring
          exact ⟨by linarith [(abs_sub_le_iff.mp htri).2], by linarith [(abs_sub_le_iff.mp htri).1]⟩
        have hnot : t ∉ W_high Y := fun h => h.2 ht_in
        exact Set.indicator_of_notMem hnot _
      have hint0 : (∫ t in α..(α + 1 / (winLen Y : ℝ)),
          (W_high Y).indicator (fun u => ‖primeSeries Y u‖ ^ 2) t) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
        · simp
        · intro t ht
          rw [Set.uIcc_of_le (by linarith [one_div_pos.mpr hwinR])] at ht
          exact hzero t ht
      rw [hint0]; exact hE.le
    · have hqhi : lowQ Y < q := Nat.lt_of_not_ge hq_low
      exact (GoldbachBeaumontHigh.masked_cell_le (W_high Y) (W_high_measurable Y)
        (primeSeries Y) hScont α (α + 1 / (winLen Y : ℝ))
        (by linarith [one_div_pos.mpr hwinR])).trans (hcells α a q hqhi hqR hcop happ)
  have hbess := masked_square_window_bessel (winLen Y) y hwin (W_high Y) (W_high_measurable Y)
    (primeSeries Y) hScont E hE hloc
  have hglob : (∫ t in (0 : ℝ)..1, (W_high Y).indicator (fun u => ‖primeSeries Y u‖ ^ 2) t) ≤
      Real.log 4 * (4 * (Y : ℝ)) * Real.log (4 * (Y : ℝ)) := by
    have h1 := GoldbachBeaumontHigh.masked_cell_le (W_high Y) (W_high_measurable Y)
      (primeSeries Y) hScont 0 1 (by norm_num)
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using h1.trans (primeSeries_L2_le Y)
  have hE_bound : E ≤ (C_hi * 1024) * (Y : ℝ) ^ (1 - 1 / 200000 : ℝ) := by
    have hglo : (1 / 1024 : ℝ) * (Y : ℝ) ^ (1 / 200000 : ℝ) ≤ (powScale Y : ℝ) ^ 10 := by
      have hp := pow_le_pow_left₀ (by positivity) hgpow.1 10
      rw [mul_pow, ← Real.rpow_mul_natCast hYp.le] at hp
      norm_num at hp
      exact hp
    dsimp [E]
    rw [div_le_iff₀ (pow_pos hgpos 10)]
    calc
      C_hi * (Y : ℝ)
        = (C_hi * 1024) * (Y : ℝ) ^ (1 - 1 / 200000 : ℝ) *
            ((1 / 1024 : ℝ) * (Y : ℝ) ^ (1 / 200000 : ℝ)) := by
          have : (Y : ℝ) ^ (1 - 1 / 200000 : ℝ) * (Y : ℝ) ^ (1 / 200000 : ℝ) = (Y : ℝ) := by
            rw [← Real.rpow_add hYp]; norm_num
          linear_combination C_hi * this.symm
      _ ≤ (C_hi * 1024) * (Y : ℝ) ^ (1 - 1 / 200000 : ℝ) * (powScale Y : ℝ) ^ 10 :=
        mul_le_mul_of_nonneg_left hglo (by positivity)
  have hlog4Y : Real.log (4 * (Y : ℝ)) ≤ (Y : ℝ) ^ (1 / 1000000 : ℝ) := by
    rw [Real.log_mul (by norm_num) hYp.ne']
    have h4le : Real.log 4 ≤ Real.log (Y : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 4 ≤ Y))
    linarith
  have hlog4pos : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num)
  have hprod : E * (Real.log 4 * (4 * (Y : ℝ)) * Real.log (4 * (Y : ℝ))) ≤
      (C_hi * 1024) * (4 * Real.log 4) * (Y : ℝ) ^ (2 - 1 / 250000 : ℝ) := by
    have hlog4Y0 : 0 ≤ Real.log (4 * (Y : ℝ)) :=
      Real.log_nonneg (by linarith : (1 : ℝ) ≤ 4 * (Y : ℝ))
    calc
      E * (Real.log 4 * (4 * (Y : ℝ)) * Real.log (4 * (Y : ℝ)))
        ≤ ((C_hi * 1024) * (Y : ℝ) ^ (1 - 1 / 200000 : ℝ)) *
            (Real.log 4 * (4 * (Y : ℝ)) * (Y : ℝ) ^ (1 / 1000000 : ℝ)) := by
          apply mul_le_mul hE_bound _ (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left hlog4Y (by positivity)
      _ = (C_hi * 1024) * (4 * Real.log 4) *
            ((Y : ℝ) ^ (1 - 1 / 200000 : ℝ) * (Y : ℝ) * (Y : ℝ) ^ (1 / 1000000 : ℝ)) := by ring
      _ = (C_hi * 1024) * (4 * Real.log 4) * (Y : ℝ) ^ (2 - 1 / 250000 : ℝ) := by
          congr 1
          conv_lhs => rw [mul_assoc, mul_comm (Y : ℝ), ← mul_assoc]
          rw [← Real.rpow_add hYp]
          conv_lhs => rhs; rw [← Real.rpow_one (Y : ℝ)]
          rw [← Real.rpow_add hYp]
          norm_num
  calc
    _ ≤ (2 * (1 + 4 * Real.pi) * (winLen Y : ℝ) * E) *
          (Real.log 4 * (4 * (Y : ℝ)) * Real.log (4 * (Y : ℝ))) :=
      hbess.trans (mul_le_mul_of_nonneg_left hglob (by positivity))
    _ = (2 * (1 + 4 * Real.pi) * (winLen Y : ℝ)) *
          (E * (Real.log 4 * (4 * (Y : ℝ)) * Real.log (4 * (Y : ℝ)))) := by ring
    _ ≤ (2 * (1 + 4 * Real.pi) * (winLen Y : ℝ)) *
          ((C_hi * 1024) * (4 * Real.log 4) * (Y : ℝ) ^ (2 - 1 / 250000 : ℝ)) :=
      mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = C_hiW * (winLen Y : ℝ) * (Y : ℝ) ^ (2 - 1 / 250000 : ℝ) := by dsimp [C_hiW]; ring

end Parts2And3

/-! ### Part 4A: Near-1 zero model, tent extension, and pointwise convolution bound -/

section Part4A

open GoldbachWeightedException GoldbachSignedPairs GoldbachSmoothWindow GoldbachSmoothMellin
open GoldbachTwistedMellin GoldbachBeaumontLocalBessel
open GoldbachPolynomialMinor205 (wave)
open scoped FourierTransform ContDiff

section SmoothHelpers

variable [GoldbachMajorCutoff]

/-- Generalize `GoldbachSignedPairs.norm_smoothDensity_convolution_le` to ALL `m : ℝ`. -/
private def sAmp (X r x : ℝ) : ℝ := scaledWeight X x * x ^ r
private def sAmpDeriv (X r x : ℝ) : ℝ :=
  deriv (scaledWeight X) x * x ^ r + scaledWeight X x * (r * x ^ (r - 1))

private lemma sAmp_hasDerivAt (X r : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (sAmp X r) (sAmpDeriv X r x) x := by
  have hW : ContDiff ℝ 1 (scaledWeight X) := weight_smooth.comp (contDiff_id.div_const X)
  have hw := (hW.differentiable_one x).hasDerivAt
  have hp := Real.hasDerivAt_rpow_const (p := r) (Or.inl hx.ne')
  convert hw.mul hp using 1 <;> rfl

private lemma sAmp_continuousOn (X r : ℝ) : ContinuousOn (sAmp X r) (Set.Ioi 0) := by
  have hW : ContDiff ℝ 1 (scaledWeight X) := weight_smooth.comp (contDiff_id.div_const X)
  exact hW.continuous.continuousOn.mul fun x hx =>
    (Real.continuousAt_rpow_const x r (Or.inl (show 0 < x from hx).ne')).continuousWithinAt

private lemma sAmpDeriv_continuousOn (X r : ℝ) : ContinuousOn (sAmpDeriv X r) (Set.Ioi 0) := by
  have hW : ContDiff ℝ 1 (scaledWeight X) := weight_smooth.comp (contDiff_id.div_const X)
  have hp (d : ℝ) : ContinuousOn (fun x : ℝ => x ^ d) (Set.Ioi 0) := fun x hx =>
    (Real.continuousAt_rpow_const x d (Or.inl (show 0 < x from hx).ne')).continuousWithinAt
  exact ((hW.continuous_deriv le_rfl).continuousOn.mul (hp r)).add
    (hW.continuous.continuousOn.mul (continuousOn_const.mul (hp (r - 1))))

private lemma sAmp_norm_le {X r x : ℝ} (hX : 0 < X) (hx : X ≤ x) (hr : r ≤ 0) :
    ‖sAmp X r x‖ ≤ X ^ r := by
  have hx₀ := hX.trans_le hx
  have hw := weight_range (x / X)
  rw [sAmp, norm_mul, scaledWeight, Real.norm_of_nonneg hw.1,
    Real.norm_of_nonneg (Real.rpow_nonneg hx₀.le _)]
  exact (mul_le_of_le_one_left (Real.rpow_nonneg hx₀.le _) hw.2).trans
    (Real.rpow_le_rpow_of_nonpos hX hx hr)

private lemma sAmpDeriv_norm_le {X r x K : ℝ} (hX : 0 < X)
    (hx : X ≤ x) (hr₀ : -1 ≤ r) (hr₁ : r ≤ 0) (hK : 0 ≤ K)
    (hW : ‖deriv (scaledWeight X) x‖ ≤ K / X) :
    ‖sAmpDeriv X r x‖ ≤ (K + 1) * X ^ r / X := by
  have hx₀ := hX.trans_le hx
  have hpow : x ^ r ≤ X ^ r := Real.rpow_le_rpow_of_nonpos hX hx hr₁
  have hpow' : x ^ (r - 1) ≤ X ^ r / X := by
    rw [Real.rpow_sub hx₀, Real.rpow_one]
    exact div_le_div₀ (by positivity) hpow hX hx
  have hw := weight_range (x / X)
  have hweight : ‖scaledWeight X x‖ ≤ 1 := by
    rw [scaledWeight, Real.norm_of_nonneg hw.1]; exact hw.2
  have hr : ‖r‖ ≤ 1 := by rw [Real.norm_eq_abs, abs_of_nonpos hr₁]; linarith only [hr₀]
  unfold sAmpDeriv
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hx₀.le _)]
  have h₁ := mul_le_mul hW hpow (Real.rpow_nonneg hx₀.le _) (div_nonneg hK hX.le)
  have h₂ := mul_le_mul hweight (mul_le_mul hr hpow' (Real.rpow_nonneg hx₀.le _) zero_le_one)
    (by positivity : 0 ≤ ‖r‖ * x ^ (r - 1)) zero_le_one
  calc
    _ ≤ K / X * X ^ r + 1 * (1 * (X ^ r / X)) := add_le_add h₁ h₂
    _ = _ := by ring

set_option maxHeartbeats 1200000 in
theorem norm_smoothDensity_convolution_le_all_m :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : ℝ} (m : ℝ), 0 < X →
      ∀ s z : ℂ, 0 ≤ s.re → s.re ≤ 1 → 0 ≤ z.re → z.re ≤ 1 → 1 ≤ |s.im| + |z.im| →
      ‖∫ x : ℝ, smoothDensity X s x * smoothDensity X z (m - x)‖ ≤
        C * X * X ^ (s.re - 1) * X ^ (z.re - 1) * (|s.im| + |z.im|) ^ (-1 / 3 : ℝ) := by
  obtain ⟨K, hK, hW⟩ := scaledWeight_deriv_bound
  let B := 2 * (K + 1)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨50 + 8 * B, by positivity, ?_⟩
  intro X m hX s z hs₀ hs₁ hz₀ hz₁ hM
  by_cases hm : 2 * X ≤ m ∧ m ≤ 4 * X
  · let rs := s.re - 1
    let rz := z.re - 1
    let M := |s.im| + |z.im|
    let H := M ^ (1 / 3 : ℝ)
    let A := X ^ rs * X ^ rz
    let D := H ^ 2 / (4 * X)
    let a := max X (m - 2 * X)
    let b := min (2 * X) (m - X)
    let f (x : ℝ) : ℂ := ((sAmp X rs x * sAmp X rz (m - x) : ℝ) : ℂ)
    let df (x : ℝ) : ℂ := ((sAmpDeriv X rs x * sAmp X rz (m - x) -
      sAmp X rs x * sAmpDeriv X rz (m - x) : ℝ) : ℂ)
    let p := convolutionPhase m s.im z.im
    let dp := convolutionPhaseDeriv m s.im z.im
    let ddp := convolutionPhaseSecond m s.im z.im
    have hH : 1 ≤ H := Real.one_le_rpow hM (by norm_num)
    have hH₀ := zero_lt_one.trans_le hH
    have hCube : H ^ 3 = M := by
      dsimp only [H]
      rw [← Real.rpow_mul_natCast (zero_le_one.trans hM),
        show (1 / 3 : ℝ) * (3 : ℕ) = 1 by norm_num, Real.rpow_one]
    have hD : 0 < D := by dsimp [D]; positivity
    have hA : 0 ≤ A := by dsimp [A]; positivity
    have hab : a ≤ b := by
      dsimp only [a, b]
      apply max_le <;> apply le_min <;> linarith only [hX, hm.1, hm.2]
    have hlen : b - a ≤ X := by
      linarith only [show X ≤ a from le_max_left _ _, show b ≤ 2 * X from min_le_left _ _]
    have hxI (x : ℝ) (hx : x ∈ Set.Icc a b) : x ∈ Set.Icc X (2 * X) :=
      ⟨(le_max_left _ _).trans hx.1, hx.2.trans (min_le_left _ _)⟩
    have hyI (x : ℝ) (hx : x ∈ Set.Icc a b) : m - x ∈ Set.Icc X (2 * X) :=
      ⟨by linarith only [hx.2.trans (show b ≤ m - X from min_le_right _ _)],
       by linarith only [(show m - 2 * X ≤ a from le_max_right _ _).trans hx.1]⟩
    have hx₀ (x : ℝ) (hx : x ∈ Set.Icc a b) : 0 < x := hX.trans_le (hxI x hx).1
    have hy₀ (x : ℝ) (hx : x ∈ Set.Icc a b) : 0 < m - x := hX.trans_le (hyI x hx).1
    have hf (x : ℝ) (hx : x ∈ Set.Icc a b) : HasDerivAt f (df x) x := by
      have hh := sAmp_hasDerivAt X rs (hx₀ x hx)
      have hh' := (sAmp_hasDerivAt X rz (hy₀ x hx)).comp x
        ((hasDerivAt_const x m).sub (hasDerivAt_id x))
      convert (hh.mul hh').ofReal_comp using 1 <;> try rfl
      simp [df, sub_eq_add_neg]
    have hdf : ContinuousOn df (Set.Icc a b) := by
      have hleft : Set.Icc a b ⊆ Set.Ioi 0 := fun x hx => hx₀ x hx
      have hmap : Set.MapsTo (fun x : ℝ => m - x) (Set.Icc a b) (Set.Ioi 0) := fun x hx => hy₀ x hx
      have hcont : ContinuousOn (fun x : ℝ => m - x) (Set.Icc a b) :=
        continuousOn_const.sub continuousOn_id
      apply Complex.continuous_ofReal.comp_continuousOn
      exact (((sAmpDeriv_continuousOn X rs).mono hleft).mul
        ((sAmp_continuousOn X rz).comp hcont hmap)).sub
        (((sAmp_continuousOn X rs).mono hleft).mul
          ((sAmpDeriv_continuousOn X rz).comp hcont hmap))
    have hbound (x : ℝ) (hx : x ∈ Set.Icc a b) : ‖f x‖ ≤ A := by
      change ‖((sAmp X rs x * sAmp X rz (m - x) : ℝ) : ℂ)‖ ≤ A
      rw [Complex.norm_real, norm_mul]
      exact mul_le_mul (sAmp_norm_le hX (hxI x hx).1 (sub_nonpos.mpr hs₁))
        (sAmp_norm_le hX (hyI x hx).1 (sub_nonpos.mpr hz₁))
        (norm_nonneg _) (Real.rpow_nonneg hX.le _)
    have hdbound (x : ℝ) (hx : x ∈ Set.Icc a b) : ‖df x‖ ≤ B * A / X := by
      dsimp only [df]
      rw [Complex.norm_real]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      have hr : -1 ≤ rs := by dsimp [rs]; linarith only [hs₀]
      have hr' : -1 ≤ rz := by dsimp [rz]; linarith only [hz₀]
      have h₁ := sAmpDeriv_norm_le hX (hxI x hx).1 hr (sub_nonpos.mpr hs₁) hK (hW hX x)
      have h₂ := sAmpDeriv_norm_le hX (hyI x hx).1 hr' (sub_nonpos.mpr hz₁) hK (hW hX (m - x))
      have h₃ := sAmp_norm_le hX (hxI x hx).1 (sub_nonpos.mpr hs₁)
      have h₄ := sAmp_norm_le hX (hyI x hx).1 (sub_nonpos.mpr hz₁)
      calc
        _ ≤ ((K + 1) * X ^ rs / X) * X ^ rz + X ^ rs * ((K + 1) * X ^ rz / X) := add_le_add
          (mul_le_mul h₁ h₄ (norm_nonneg _) (by positivity))
          (mul_le_mul h₃ h₂ (norm_nonneg _) (by positivity))
        _ = _ := by dsimp only [A, B]; ring
    obtain ⟨c, hgap⟩ := convolutionPhase_stationary_gap (X := X) (m := m)
      (γ := s.im) (τ := z.im) hX hH hCube
    have hnorm := norm_oscillatory_integral_le_with_gap (R := X / H) (c := c) hab hA
      (show 0 ≤ B * A / X by positivity) (show 0 ≤ H ^ 3 / X ^ 2 by positivity) hD (by positivity)
      f df p dp ddp hf hdf (fun x hx => convolutionPhase_hasDerivAt (hx₀ x hx) (hy₀ x hx))
      (fun x hx => convolutionPhaseDeriv_hasDerivAt (hx₀ x hx) (hy₀ x hx))
      (convolutionPhaseSecond_continuousOn hx₀ hy₀) hbound hdbound
      (fun x hx => hgap x (hxI x hx) (hyI x hx)) (fun x hx => by
        rw [hCube]
        exact convolutionPhaseSecond_abs_le hX (hxI x hx).1 (hyI x hx).1)
    have hamp_phase (x : ℝ) (hx : 0 < x) (u : ℂ) :
        smoothDensity X u x = (sAmp X (u.re - 1) x : ℂ) * Complex.exp (((u.im * Real.log x : ℝ) : ℂ) * I) := by
      have hp : (x : ℂ) ^ (u - 1) =
          ((x ^ (u.re - 1) : ℝ) : ℂ) * Complex.exp (((u.im * Real.log x : ℝ) : ℂ) * I) := by
        simpa [GoldbachTwistedMellin.density, GoldbachTwistedMellin.phase] using density_rpow_phase hx 0 u
      rw [smoothDensity, hp, ← mul_assoc, sAmp]
      simp only [Complex.ofReal_mul]
    have harch : (∫ x : ℝ, smoothDensity X s x * smoothDensity X z (m - x)) =
        ∫ x in a..b, f x * Complex.exp ((p x : ℂ) * I) := by
      rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
      calc
        _ = ∫ x in Set.Icc a b, smoothDensity X s x * smoothDensity X z (m - x) := by
          symm
          apply setIntegral_eq_integral_of_forall_compl_eq_zero
          intro x hx
          by_cases hx' : x ∈ Set.Icc X (2 * X)
          · have hy' : m - x ∉ Set.Icc X (2 * X) := by
              intro hy
              exact hx ⟨max_le hx'.1 (by linarith only [hy.2]), le_min hx'.2 (by linarith only [hy.1])⟩
            rw [smoothDensity_zero_outside hX z hy', mul_zero]
          · rw [smoothDensity_zero_outside hX s hx', zero_mul]
        _ = _ := setIntegral_congr_fun measurableSet_Icc fun x hx => by
          rw [hamp_phase x (hx₀ x hx) s, hamp_phase (m - x) (hy₀ x hx) z, mul_mul_mul_comm,
            ← Complex.ofReal_mul, ← Complex.exp_add]
          dsimp only [f, p]
          unfold convolutionPhase
          rw [Complex.ofReal_add, add_mul]
    rw [harch]
    have hconst : 2 * (2 * A / D + (b - a) * ((B * A / X) / D + A * (H ^ 3 / X ^ 2) / D ^ 2)) +
        2 * (X / H) * A ≤ (50 + 8 * B) * X * A / H := by
      have hP : 0 ≤ (B * A / X) / D + A * (H ^ 3 / X ^ 2) / D ^ 2 := by positivity
      have hHH : H ≤ H ^ 2 := by nlinarith only [mul_nonneg hH₀.le (sub_nonneg.mpr hH)]
      calc
        _ ≤ 2 * (2 * A / D + X * ((B * A / X) / D + A * (H ^ 3 / X ^ 2) / D ^ 2)) + 2 * (X / H) * A := by
          linarith only [mul_le_mul_of_nonneg_right hlen hP]
        _ = (16 + 8 * B) * X * A / H ^ 2 + 34 * X * A / H := by
          dsimp only [D]; field_simp [hX.ne', hH₀.ne']; ring
        _ ≤ (16 + 8 * B) * X * A / H + 34 * X * A / H :=
          (add_le_add (div_le_div_of_nonneg_left (by positivity) hH₀ hHH) le_rfl)
        _ = _ := by ring
    refine hnorm.trans (hconst.trans_eq ?_)
    have hInv : H⁻¹ = M ^ (-1 / 3 : ℝ) := by
      rw [show (-1 / 3 : ℝ) = -(1 / 3 : ℝ) by ring, Real.rpow_neg (zero_le_one.trans hM)]
    change (50 + 8 * B) * X * A / H = (50 + 8 * B) * X * X ^ rs * X ^ rz * M ^ (-1 / 3 : ℝ)
    rw [← hInv, div_eq_mul_inv]; dsimp only [A]; ring
  · have hzero : ∀ x : ℝ, smoothDensity X s x * smoothDensity X z (m - x) = 0 := fun x => by
      by_cases hx : x ∈ Set.Icc X (2 * X)
      · have hy : m - x ∉ Set.Icc X (2 * X) := by
          intro hy; exact hm ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩
        simp [smoothDensity_zero_outside hX z hy]
      · simp [smoothDensity_zero_outside hX s hx]
    simp only [hzero, integral_zero, norm_zero]
    positivity

/-- Dirichlet kernel `∫_{[-R, R]} wave(u * β) dβ`. -/
noncomputable def dirKernel (R u : ℝ) : ℂ :=
  ∫ β in Set.Icc (-R) R, wave (u * β)

lemma dirKernel_norm_le {R : ℝ} (hR : 0 < R) (u : ℝ) :
    ‖dirKernel R u‖ ≤ 2 * R ∧ (u ≠ 0 → ‖dirKernel R u‖ ≤ 1 / (Real.pi * |u|)) := by
  have hwc : Continuous (fun β : ℝ => wave (u * β)) := by unfold wave; fun_prop
  have h1 : ‖dirKernel R u‖ ≤ 2 * R := by
    unfold dirKernel
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) fun β _ => ?_).trans_eq ?_
    · unfold wave; exact le_of_eq (Complex.norm_exp_ofReal_mul_I _)
    · rw [one_mul, abs_of_nonneg (by linarith : 0 ≤ R - -R)]; ring
  refine ⟨h1, fun hu => ?_⟩
  unfold dirKernel
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
  let c : ℂ := ((2 * Real.pi * u : ℝ) : ℂ) * I
  have hc : c ≠ 0 := by
    dsimp [c]
    exact mul_ne_zero (by exact_mod_cast mul_ne_zero (by positivity) hu) I_ne_zero
  have he (β : ℝ) : wave (u * β) = Complex.exp (c * (β : ℂ)) := by
    unfold wave c; congr 1; push_cast; ring
  simp_rw [he]
  rw [integral_exp_mul_complex hc]
  have hnum : ‖Complex.exp (c * (R : ℂ)) - Complex.exp (c * ((-R : ℝ) : ℂ))‖ ≤ 2 := by
    have h1' : ‖Complex.exp (c * (R : ℂ))‖ = 1 := by
      have : c * (R : ℂ) = (((2 * Real.pi * u * R : ℝ) : ℂ) * I) := by dsimp [c]; push_cast; ring
      rw [this]; exact Complex.norm_exp_ofReal_mul_I _
    have h2' : ‖Complex.exp (c * ((-R : ℝ) : ℂ))‖ = 1 := by
      have : c * ((-R : ℝ) : ℂ) = (((-(2 * Real.pi * u * R) : ℝ) : ℂ) * I) := by
        dsimp [c]; push_cast; ring
      rw [this]; exact Complex.norm_exp_ofReal_mul_I _
    exact (norm_sub_le _ _).trans (by linarith)
  have hden : ‖c‖ = 2 * Real.pi * |u| := by
    dsimp [c]
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  rw [norm_div, hden]
  calc
    _ ≤ 2 / (2 * Real.pi * |u|) := div_le_div_of_nonneg_right hnum (by positivity)
    _ = 1 / (Real.pi * |u|) := by field_simp

lemma dirKernel_continuous (R : ℝ) : Continuous (dirKernel R) := by
  unfold dirKernel
  exact MeasureTheory.continuous_of_dominated
    (bound := fun _ => (1 : ℝ))
    (fun v => (by unfold wave; fun_prop : Continuous fun β => wave (v * β)).aestronglyMeasurable)
    (fun v => Filter.Eventually.of_forall fun β => by
      unfold wave; exact le_of_eq (Complex.norm_exp_ofReal_mul_I _))
    (integrableOn_const (hs := measure_Icc_lt_top.ne))
    (Filter.Eventually.of_forall fun β =>
      (by unfold wave; fun_prop : Continuous fun v => wave (v * β)))

lemma dirKernel_norm_le_smooth {R : ℝ} (hR : 0 < R) (v : ℝ) :
    ‖dirKernel R v‖ ≤ (4 * R) / (1 + 2 * Real.pi * R * |v|) := by
  have hden : 0 < 1 + 2 * Real.pi * R * |v| := by positivity
  by_cases h1 : 2 * Real.pi * R * |v| ≤ 1
  · refine (dirKernel_norm_le hR v).1.trans ?_
    rw [le_div_iff₀ hden]; nlinarith only [h1, hR]
  · push_neg at h1
    have hv : v ≠ 0 := by
      intro hz; subst hz; simp at h1; linarith
    refine ((dirKernel_norm_le hR v).2 hv).trans ?_
    rw [div_le_div_iff₀ (by positivity) hden]
    nlinarith [Real.pi_pos]

lemma dirKernel_L1_symm {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M) :
    (∫ v in Set.Icc (-M) M, ‖dirKernel R v‖) ≤ (4 / Real.pi) * Real.log (1 + 2 * Real.pi * R * M) := by
  let g (v : ℝ) : ℝ := (4 * R) / (1 + 2 * Real.pi * R * |v|)
  have hg_cont : Continuous g := by
    refine continuous_const.div (continuous_const.add (continuous_const.mul continuous_abs)) fun v => ?_
    exact ne_of_gt (by positivity : (0 : ℝ) < 1 + 2 * Real.pi * R * |v|)
  have hk_cont : Continuous (fun v : ℝ => ‖dirKernel R v‖) := (dirKernel_continuous R).norm
  have hle : (∫ v in Set.Icc (-M) M, ‖dirKernel R v‖) ≤ ∫ v in (-M)..M, g v := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -M ≤ M)]
    exact intervalIntegral.integral_mono_on (by linarith) (hk_cont.intervalIntegrable _ _)
      (hg_cont.intervalIntegrable _ _) fun v _ => dirKernel_norm_le_smooth hR v
  have hpos_int : (∫ v in (0 : ℝ)..M, (4 * R) / (1 + 2 * Real.pi * R * v)) =
      (2 / Real.pi) * Real.log (1 + 2 * Real.pi * R * M) := by
    let F (v : ℝ) : ℝ := (2 / Real.pi) * Real.log (1 + 2 * Real.pi * R * v)
    have hderiv : ∀ v ∈ Set.uIcc (0 : ℝ) M,
        HasDerivAt F ((4 * R) / (1 + 2 * Real.pi * R * v)) v := by
      intro v hv
      rw [Set.uIcc_of_le hM] at hv
      have hd : 0 < 1 + 2 * Real.pi * R * v := by
        have hv0 := hv.1
        positivity
      have h1 : HasDerivAt (fun x : ℝ => 1 + 2 * Real.pi * R * x) (2 * Real.pi * R) v := by
        simpa using ((hasDerivAt_id v).const_mul (2 * Real.pi * R)).const_add (1 : ℝ)
      have h2 := (h1.log hd.ne').const_mul (2 / Real.pi)
      convert h2 using 1
      field_simp [Real.pi_ne_zero, hd.ne']
      ring
    have hcont_pos : ContinuousOn (fun v : ℝ => (4 * R) / (1 + 2 * Real.pi * R * v)) (Set.uIcc 0 M) := by
      rw [Set.uIcc_of_le hM]
      refine continuousOn_const.div (continuousOn_const.add (continuousOn_const.mul continuousOn_id)) ?_
      intro v hv
      have hv0 := hv.1
      exact ne_of_gt (by positivity : 0 < 1 + 2 * Real.pi * R * v)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_pos.intervalIntegrable]
    simp [F]
  have hsplit : (∫ v in (-M)..M, g v) = 2 * ∫ v in (0 : ℝ)..M, (4 * R) / (1 + 2 * Real.pi * R * v) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := (0 : ℝ))
      (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)]
    have hneg : (∫ v in (-M)..0, g v) = ∫ v in (0 : ℝ)..M, g v := by
      have hcomp := intervalIntegral.integral_comp_neg g (a := -M) (b := 0)
      simp only [neg_neg, neg_zero] at hcomp
      have heven : (fun v : ℝ => g (-v)) = g := by funext v; simp [g]
      rw [heven] at hcomp
      exact hcomp
    have hright : (∫ v in (0 : ℝ)..M, g v) = ∫ v in (0 : ℝ)..M, (4 * R) / (1 + 2 * Real.pi * R * v) := by
      apply intervalIntegral.integral_congr
      intro v hv
      rw [Set.uIcc_of_le hM] at hv
      simp [g, abs_of_nonneg hv.1]
    rw [hneg, hright]; ring
  refine hle.trans ?_
  rw [hsplit, hpos_int]
  ring_nf
  exact le_rfl

/-- Smooth Mellin transform at frequency `β`. -/
noncomputable def wHat (Y : ℕ) (s : ℂ) (β : ℝ) : ℂ :=
  smoothTransform (Y : ℝ) (2 * (Y : ℝ)) (2 * Real.pi * β) (scaledWeight (Y : ℝ)) s

lemma wHat_continuous {Y : ℕ} (hY : 0 < Y) (s : ℂ) : Continuous (wHat Y s) := by
  have hYp : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
  have heq : wHat Y s = fun β => (𝓕 (smoothDensity (Y : ℝ) s)) (-β) := by
    funext β
    rw [← Real.fourierInv_eq_fourier_neg, inverse_fourier_smoothDensity hYp s β]
    rfl
  rw [heq]
  have hint : Integrable (smoothDensity (Y : ℝ) s) :=
    (smoothDensity_smooth hYp s).continuous.integrable_of_hasCompactSupport
      (smoothDensity_compact hYp s)
  exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hint).comp continuous_neg

set_option maxHeartbeats 800000 in
/-- Fubini + Dirichlet kernel bound for `∫_{[-R, R]} wHat Y s β * wHat Y z β * wave (-m * β) dβ`. -/
theorem norm_pair_arc_integral_dirichlet :
    ∃ C : ℝ, 0 < C ∧ ∀ {Y : ℕ} {R : ℝ} (m : ℕ),
      0 < Y → 0 < R → m ≤ 4 * Y →
      ∀ s z : ℂ, 0 ≤ s.re → s.re ≤ 1 → 0 ≤ z.re → z.re ≤ 1 → 1 ≤ |s.im| + |z.im| →
      ‖∫ β in Set.Icc (-R) R, wHat Y s β * wHat Y z β * wave (-(m : ℝ) * β)‖ ≤
        C * Real.log (1 + 8 * Real.pi * R * (Y : ℝ)) * (Y : ℝ) *
          (|s.im| + |z.im|) ^ (-1 / 3 : ℝ) := by
  obtain ⟨C0, hC0, hconv⟩ := norm_smoothDensity_convolution_le_all_m
  refine ⟨(4 / Real.pi) * C0, by positivity, ?_⟩
  intro Y R m hY hR hm s z hs0 hs1 hz0 hz1 hM
  have hYp : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
  have hY1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
  let f : ℝ → ℂ := smoothDensity (Y : ℝ) s
  let g : ℝ → ℂ := smoothDensity (Y : ℝ) z
  have hf_cont : Continuous f := (smoothDensity_smooth hYp s).continuous
  have hg_cont : Continuous g := (smoothDensity_smooth hYp z).continuous
  have hf_supp : ∀ x ∉ Set.Icc (Y : ℝ) (2 * (Y : ℝ)), f x = 0 :=
    fun x hx => smoothDensity_zero_outside hYp s hx
  have hg_supp : ∀ y ∉ Set.Icc (Y : ℝ) (2 * (Y : ℝ)), g y = 0 :=
    fun y hy => smoothDensity_zero_outside hYp z hy
  have hwHat_eq (u : ℂ) (β : ℝ) :
      wHat Y u β = ∫ x in Set.Icc (Y : ℝ) (2 * (Y : ℝ)), smoothDensity (Y : ℝ) u x * wave (x * β) := by
    unfold wHat smoothTransform
    rw [intervalIntegral.integral_of_le (by linarith : (Y : ℝ) ≤ 2 * (Y : ℝ)),
      ← integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
    unfold smoothDensity GoldbachTwistedMellin.density GoldbachTwistedMellin.phase wave
    push_cast
    ring_nf
  let IY : Set ℝ := Set.Icc (Y : ℝ) (2 * (Y : ℝ))
  let IR : Set ℝ := Set.Icc (-R) R
  have hF_cont : Continuous (fun p : ℝ × (ℝ × ℝ) =>
      f p.2.1 * g p.2.2 * wave ((p.2.1 + p.2.2 - (m : ℝ)) * p.1)) := by
    unfold wave; fun_prop
  have hF_int : Integrable (fun p : ℝ × (ℝ × ℝ) =>
      f p.2.1 * g p.2.2 * wave ((p.2.1 + p.2.2 - (m : ℝ)) * p.1))
      ((volume.restrict IR).prod ((volume.restrict IY).prod (volume.restrict IY))) := by
    rw [Measure.prod_restrict, Measure.prod_restrict]
    exact hF_cont.continuousOn.integrableOn_compact
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  have hstep1 : (∫ β in IR, wHat Y s β * wHat Y z β * wave (-(m : ℝ) * β)) =
      ∫ xy in IY ×ˢ IY, f xy.1 * g xy.2 * dirKernel R (xy.1 + xy.2 - (m : ℝ)) := by
    have hinner (β : ℝ) :
        wHat Y s β * wHat Y z β * wave (-(m : ℝ) * β) =
          ∫ xy in IY ×ˢ IY, f xy.1 * g xy.2 * wave ((xy.1 + xy.2 - (m : ℝ)) * β) := by
      rw [hwHat_eq s β, hwHat_eq z β]
      have hprod := MeasureTheory.integral_prod_mul (μ := volume.restrict IY) (ν := volume.restrict IY)
        (fun x => f x * wave (x * β)) (fun y => g y * wave (y * β))
      rw [Measure.prod_restrict] at hprod
      rw [← hprod, ← integral_mul_const]
      refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun xy _ => ?_
      have hw : wave (xy.1 * β) * wave (xy.2 * β) * wave (-(m : ℝ) * β) =
          wave ((xy.1 + xy.2 - (m : ℝ)) * β) := by
        unfold wave
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1; push_cast; ring
      calc
        f xy.1 * wave (xy.1 * β) * (g xy.2 * wave (xy.2 * β)) * wave (-(m : ℝ) * β)
          = f xy.1 * g xy.2 * (wave (xy.1 * β) * wave (xy.2 * β) * wave (-(m : ℝ) * β)) := by ring
        _ = f xy.1 * g xy.2 * wave ((xy.1 + xy.2 - (m : ℝ)) * β) := by rw [hw]
    calc
      _ = ∫ β in IR, ∫ xy in IY ×ˢ IY, f xy.1 * g xy.2 * wave ((xy.1 + xy.2 - (m : ℝ)) * β) :=
        setIntegral_congr_fun measurableSet_Icc fun β _ => hinner β
      _ = ∫ xy in IY ×ˢ IY, ∫ β in IR, f xy.1 * g xy.2 * wave ((xy.1 + xy.2 - (m : ℝ)) * β) := by
        have hswap := MeasureTheory.integral_integral_swap
          (f := fun β (xy : ℝ × ℝ) => f xy.1 * g xy.2 * wave ((xy.1 + xy.2 - (m : ℝ)) * β)) hF_int
        simpa only [Measure.prod_restrict, ← Measure.volume_eq_prod] using hswap
      _ = _ := by
        refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun xy _ => ?_
        rw [integral_const_mul]; rfl
  let conv (u : ℝ) : ℂ := ∫ x : ℝ, f x * g (u - x)
  have hstep2 : (∫ xy in IY ×ˢ IY, f xy.1 * g xy.2 * dirKernel R (xy.1 + xy.2 - (m : ℝ))) =
      ∫ u in Set.Icc (2 * (Y : ℝ)) (4 * (Y : ℝ)), dirKernel R (u - (m : ℝ)) * conv u := by
    have hK_cont : Continuous (dirKernel R) := dirKernel_continuous R
    have hAll : Integrable (fun p : ℝ × ℝ => f p.1 * g p.2 * dirKernel R (p.1 + p.2 - (m : ℝ))) := by
      have hc : Continuous (fun p : ℝ × ℝ => f p.1 * g p.2 * dirKernel R (p.1 + p.2 - (m : ℝ))) :=
        (hf_cont.comp continuous_fst |>.mul (hg_cont.comp continuous_snd)).mul
          (hK_cont.comp ((continuous_fst.add continuous_snd).sub continuous_const))
      refine hc.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact
          ((isCompact_Icc (a := (Y : ℝ)) (b := 2 * (Y : ℝ))).prod
            (isCompact_Icc (a := (Y : ℝ)) (b := 2 * (Y : ℝ)))) ?_)
      intro p hp
      by_contra hnot
      rw [Set.mem_prod, not_and_or] at hnot
      rcases hnot with h1 | h2
      · exact hp (by simp [hf_supp p.1 h1])
      · exact hp (by simp [hg_supp p.2 h2])
    have hshear : (∫ p : ℝ × ℝ, f p.1 * g p.2 * dirKernel R (p.1 + p.2 - (m : ℝ))) =
        ∫ u : ℝ, ∫ x : ℝ, f x * g (u - x) * dirKernel R (u - (m : ℝ)) := by
      rw [Measure.volume_eq_prod, MeasureTheory.integral_prod _ (by rwa [← Measure.volume_eq_prod])]
      have htr (x : ℝ) : (∫ y : ℝ, f x * g y * dirKernel R (x + y - (m : ℝ))) =
          ∫ u : ℝ, f x * g (u - x) * dirKernel R (u - (m : ℝ)) := by
        rw [← MeasureTheory.integral_sub_right_eq_self (fun u => f x * g (u - x) * dirKernel R (u - (m : ℝ))) (-x)]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        dsimp only
        have h1 : y - -x - x = y := by ring
        have h2 : y - -x - (m : ℝ) = x + y - (m : ℝ) := by ring
        rw [h1, h2]
      simp_rw [htr]
      have hAll' : Integrable (fun p : ℝ × ℝ => f p.1 * g (p.2 - p.1) * dirKernel R (p.2 - (m : ℝ))) := by
        have hc : Continuous (fun p : ℝ × ℝ => f p.1 * g (p.2 - p.1) * dirKernel R (p.2 - (m : ℝ))) :=
          (hf_cont.comp continuous_fst |>.mul (hg_cont.comp (continuous_snd.sub continuous_fst))).mul
            (hK_cont.comp (continuous_snd.sub continuous_const))
        refine hc.integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact
            ((isCompact_Icc (a := (Y : ℝ)) (b := 2 * (Y : ℝ))).prod
              (isCompact_Icc (a := 2 * (Y : ℝ)) (b := 4 * (Y : ℝ)))) ?_)
        intro p hp
        by_contra hnot
        by_cases h1 : p.1 ∈ IY
        · have h2 : p.2 - p.1 ∉ IY := by
            intro h2; exact hnot ⟨h1, ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩⟩
          exact hp (by simp [hg_supp _ h2])
        · exact hp (by simp [hf_supp _ h1])
      exact MeasureTheory.integral_integral_swap
        (f := fun x u => f x * g (u - x) * dirKernel R (u - (m : ℝ))) (by rwa [← Measure.volume_eq_prod])
    have hlhs : (∫ xy in IY ×ˢ IY, f xy.1 * g xy.2 * dirKernel R (xy.1 + xy.2 - (m : ℝ))) =
        ∫ xy : ℝ × ℝ, f xy.1 * g xy.2 * dirKernel R (xy.1 + xy.2 - (m : ℝ)) := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro xy hxy
      rw [Set.mem_prod, not_and_or] at hxy
      rcases hxy with h1 | h2
      · simp [hf_supp _ h1]
      · simp [hg_supp _ h2]
    have hrhs : (∫ u : ℝ, ∫ x : ℝ, f x * g (u - x) * dirKernel R (u - (m : ℝ))) =
        ∫ u in Set.Icc (2 * (Y : ℝ)) (4 * (Y : ℝ)), dirKernel R (u - (m : ℝ)) * conv u := by
      have hpull (u : ℝ) : (∫ x : ℝ, f x * g (u - x) * dirKernel R (u - (m : ℝ))) =
          dirKernel R (u - (m : ℝ)) * conv u := by
        rw [integral_mul_const, mul_comm]
      simp_rw [hpull]
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro u hu
      have hcz : conv u = 0 := by
        unfold conv
        have h0 : ∀ x : ℝ, f x * g (u - x) = 0 := fun x => by
          by_cases hx : x ∈ IY
          · have hy : u - x ∉ IY := fun hy => hu ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩
            simp [hg_supp _ hy]
          · simp [hf_supp _ hx]
        simp [h0]
      rw [hcz, mul_zero]
    rw [hlhs, hshear, hrhs]
  rw [hstep1, hstep2]
  have hconv_bound (u : ℝ) : ‖conv u‖ ≤ C0 * (Y : ℝ) * (|s.im| + |z.im|) ^ (-1 / 3 : ℝ) := by
    have h := hconv u hYp s z hs0 hs1 hz0 hz1 hM
    have hsr : (Y : ℝ) ^ (s.re - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hY1 (by linarith)
    have hzr : (Y : ℝ) ^ (z.re - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hY1 (by linarith)
    refine h.trans ?_
    calc
      C0 * (Y : ℝ) * (Y : ℝ) ^ (s.re - 1) * (Y : ℝ) ^ (z.re - 1) * (|s.im| + |z.im|) ^ (-1 / 3 : ℝ)
        ≤ C0 * (Y : ℝ) * 1 * 1 * (|s.im| + |z.im|) ^ (-1 / 3 : ℝ) := by gcongr
      _ = C0 * (Y : ℝ) * (|s.im| + |z.im|) ^ (-1 / 3 : ℝ) := by ring
  have hK_int : IntegrableOn (fun u : ℝ => ‖dirKernel R (u - (m : ℝ))‖) (Set.Icc (2 * (Y : ℝ)) (4 * (Y : ℝ))) := by
    have hK_cont : Continuous (fun u : ℝ => ‖dirKernel R (u - (m : ℝ))‖) :=
      ((dirKernel_continuous R).comp (continuous_id.sub continuous_const)).norm
    exact hK_cont.continuousOn.integrableOn_compact isCompact_Icc
  let B : ℝ := C0 * (Y : ℝ) * (|s.im| + |z.im|) ^ (-1 / 3 : ℝ)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hmono : ‖∫ u in Set.Icc (2 * (Y : ℝ)) (4 * (Y : ℝ)), dirKernel R (u - (m : ℝ)) * conv u‖ ≤
      (∫ u in Set.Icc (2 * (Y : ℝ)) (4 * (Y : ℝ)), ‖dirKernel R (u - (m : ℝ))‖) * B := by
    rw [← integral_mul_const]
    refine norm_integral_le_of_norm_le (hK_int.mul_const B) ?_
    filter_upwards with u
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hconv_bound u) (norm_nonneg _)
  have hshift : (∫ u in Set.Icc (2 * (Y : ℝ)) (4 * (Y : ℝ)), ‖dirKernel R (u - (m : ℝ))‖) ≤
      ∫ v in Set.Icc (-(4 * (Y : ℝ))) (4 * (Y : ℝ)), ‖dirKernel R v‖ := by
    have htr : (∫ u in Set.Icc (2 * (Y : ℝ)) (4 * (Y : ℝ)), ‖dirKernel R (u - (m : ℝ))‖) =
        ∫ v in Set.Icc (2 * (Y : ℝ) - (m : ℝ)) (4 * (Y : ℝ) - (m : ℝ)), ‖dirKernel R v‖ := by
      rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith : 2 * (Y : ℝ) ≤ 4 * (Y : ℝ)),
        ← intervalIntegral.integral_of_le (by linarith : 2 * (Y : ℝ) - (m : ℝ) ≤ 4 * (Y : ℝ) - (m : ℝ))]
      exact intervalIntegral.integral_comp_sub_right (fun v => ‖dirKernel R v‖) (m : ℝ)
    rw [htr]
    have hsub : Set.Icc (2 * (Y : ℝ) - (m : ℝ)) (4 * (Y : ℝ) - (m : ℝ)) ⊆
        Set.Icc (-(4 * (Y : ℝ))) (4 * (Y : ℝ)) := by
      intro v hv
      have hmR : (m : ℝ) ≤ 4 * (Y : ℝ) := by exact_mod_cast hm
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have hK_big : IntegrableOn (fun v : ℝ => ‖dirKernel R v‖) (Set.Icc (-(4 * (Y : ℝ))) (4 * (Y : ℝ))) :=
      (dirKernel_continuous R).norm.continuousOn.integrableOn_compact isCompact_Icc
    exact setIntegral_mono_set hK_big (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      (Filter.Eventually.of_forall hsub)
  have hL1 := dirKernel_L1_symm hR (by positivity : (0 : ℝ) ≤ 4 * (Y : ℝ))
  have hL1' : (4 / Real.pi) * Real.log (1 + 2 * Real.pi * R * (4 * (Y : ℝ))) =
      (4 / Real.pi) * Real.log (1 + 8 * Real.pi * R * (Y : ℝ)) := by ring_nf
  rw [hL1'] at hL1
  refine hmono.trans ?_
  calc
    _ ≤ ((4 / Real.pi) * Real.log (1 + 8 * Real.pi * R * (Y : ℝ))) * B :=
      mul_le_mul_of_nonneg_right (hshift.trans hL1) hB
    _ = (4 / Real.pi) * C0 * Real.log (1 + 8 * Real.pi * R * (Y : ℝ)) * (Y : ℝ) *
          (|s.im| + |z.im|) ^ (-1 / 3 : ℝ) := by dsimp [B]; ring

end SmoothHelpers

/-- Near-1 zero parameters and finite zero sets. -/
def δ_gap : ℝ := 1 / 100
noncomputable def T_near (Y : ℕ) : ℝ := (Y : ℝ) ^ (55 / 100 : ℝ)

noncomputable def nearZeta (Y : ℕ) : Finset Vx.V1o :=
  (Vx.V3b (T_near Y)).filter (fun c => 1 - δ_gap < c.val.1.re)

noncomputable def nearChar (Y : ℕ) (χ : OAI.Ostmann.PrimitiveComplexCharacter) : Finset ℕ :=
  ((OAI.Ostmann.V1 χ).V14 (T_near Y)).filter
    (fun i => 1 - δ_gap < ((OAI.Ostmann.V1 χ).zeros i).re)

/-- Primitive character map `χ ↦ Vni χ hχ` is injective on nonprincipal characters mod `q`. -/
lemma Vni_injective {q : ℕ} [NeZero q] (χ₁ χ₂ : DirichletCharacter ℂ q)
    (h₁ : χ₁ ≠ 1) (h₂ : χ₂ ≠ 1) (heq : V7e.Vni χ₁ h₁ = V7e.Vni χ₂ h₂) : χ₁ = χ₂ := by
  have hcast : ∀ (p₁ p₂ : OAI.Ostmann.PrimitiveComplexCharacter) (_ : p₁ = p₂)
      (h₁d : p₁.modulus ∣ q) (h₂d : p₂.modulus ∣ q),
      DirichletCharacter.changeLevel h₁d p₁.character =
        DirichletCharacter.changeLevel h₂d p₂.character := by
    rintro p _ rfl h₁d h₂d
    rfl
  rw [← DirichletCharacter.changeLevel_primitiveCharacter χ₁,
      ← DirichletCharacter.changeLevel_primitiveCharacter χ₂]
  exact hcast (V7e.Vni χ₁ h₁) (V7e.Vni χ₂ h₂) heq χ₁.conductor_dvd_level χ₂.conductor_dvd_level

/-- Residue-class near-1 zero model for `q ≥ 1`. -/
noncomputable def modeRes (Y q : ℕ) [NeZero q] (r : ZMod q) (β : ℝ) : ℂ :=
  if IsUnit r then
    (1 / (q.totient : ℂ)) * (
      wHat Y 1 β -
      (∑ c ∈ nearZeta Y, wHat Y c.val.1 β) -
      ∑ χ : DirichletCharacter ℂ q,
        if hχ : χ ≠ 1 then
          χ⁻¹ r * ∑ i ∈ nearChar Y (V7e.Vni χ hχ),
            wHat Y ((OAI.Ostmann.V1 (V7e.Vni χ hχ)).zeros i) β
        else 0)
  else 0

/-- Near-1 arc model at `(q, a)`. -/
noncomputable def S_near_arc (Y q a : ℕ) (β : ℝ) : ℂ :=
  if hq : q = 0 then 0
  else
    letI : NeZero q := ⟨hq⟩
    ∑ r : ZMod q, modeRes Y q r β * ZMod.stdAddChar ((a : ZMod q) * r)

lemma S_near_arc_continuous [GoldbachMajorCutoff] {Y : ℕ} (hY : 0 < Y) (q a : ℕ) :
    Continuous (S_near_arc Y q a) := by
  unfold S_near_arc
  split_ifs with hq
  · exact continuous_const
  · letI : NeZero q := ⟨hq⟩
    refine continuous_finsetSum _ fun r _ => Continuous.mul ?_ continuous_const
    unfold modeRes
    split_ifs
    · refine continuous_const.mul ((wHat_continuous hY 1).sub
        (continuous_finsetSum _ fun c _ => wHat_continuous hY c.val.1) |>.sub ?_)
      refine continuous_finsetSum _ fun χ _ => ?_
      split_ifs
      · exact continuous_const.mul (continuous_finsetSum _ fun i _ => wHat_continuous hY _)
      · exact continuous_const
    · exact continuous_const

/-- Piecewise-linear tent bump equal to `1` on `[c - R, c + R]` and `0` outside `[c - 2R, c + 2R]`. -/
noncomputable def tent (c R t : ℝ) : ℝ := max 0 (min 1 (2 - |t - c| / R))

lemma tent_continuous (c R : ℝ) : Continuous (tent c R) := by
  unfold tent; fun_prop

lemma tent_eq_one {c R t : ℝ} (hR : 0 < R) (ht : |t - c| ≤ R) : tent c R t = 1 := by
  have h1 : |t - c| / R ≤ 1 := (div_le_one hR).mpr ht
  unfold tent
  rw [min_eq_left (by linarith), max_eq_right (by norm_num)]

lemma tent_eq_zero {c R t : ℝ} (hR : 0 < R) (ht : 2 * R ≤ |t - c|) : tent c R t = 0 := by
  have h1 : 2 ≤ |t - c| / R := (le_div_iff₀ hR).mpr ht
  unfold tent
  rw [min_eq_right (by linarith), max_eq_left (by linarith)]

/-- Continuous global extension of `S_near_arc` via disjoint tent bumps around low-denominator centers. -/
noncomputable def S_near_glob (Y : ℕ) (t : ℝ) : ℂ :=
  ∑ q ∈ Finset.Icc 1 (lowQ Y),
    ∑ a ∈ (Finset.range (q + 1)).filter (fun a => a.Coprime q),
      (tent ((a : ℝ) / q) (lowRad Y) t : ℂ) * S_near_arc Y q a (t - (a : ℝ) / q)

lemma S_near_glob_continuous [GoldbachMajorCutoff] {Y : ℕ} (hY : 0 < Y) :
    Continuous (S_near_glob Y) := by
  unfold S_near_glob
  refine continuous_finsetSum _ fun q _ => continuous_finsetSum _ fun a _ => ?_
  exact (Complex.continuous_ofReal.comp (tent_continuous _ _)).mul
    ((S_near_arc_continuous hY q a).comp (continuous_id.sub continuous_const))

/-- Distinct reduced fractions with denominators `≤ Q` are at distance `≥ 1 / Q^2`. -/
lemma reduced_frac_sep {q₁ a₁ q₂ a₂ Q : ℕ}
    (hq₁ : 1 ≤ q₁) (hq₁Q : q₁ ≤ Q) (hc₁ : a₁.Coprime q₁)
    (hq₂ : 1 ≤ q₂) (hq₂Q : q₂ ≤ Q) (hc₂ : a₂.Coprime q₂)
    (hne : (q₁, a₁) ≠ (q₂, a₂)) :
    1 / ((Q : ℝ) ^ 2) ≤ |(a₁ : ℝ) / q₁ - (a₂ : ℝ) / q₂| := by
  have hq₁p : (0 : ℝ) < q₁ := by exact_mod_cast (by omega : 0 < q₁)
  have hq₂p : (0 : ℝ) < q₂ := by exact_mod_cast (by omega : 0 < q₂)
  have hdiff_ne : (a₁ : ℤ) * q₂ - (a₂ : ℤ) * q₁ ≠ 0 := by
    intro h0
    have heq_nat : a₁ * q₂ = a₂ * q₁ := by exact_mod_cast sub_eq_zero.mp h0
    have hd1 : q₁ ∣ q₂ := hc₁.symm.dvd_of_dvd_mul_left ⟨a₂, by linarith⟩
    have hd2 : q₂ ∣ q₁ := hc₂.symm.dvd_of_dvd_mul_left ⟨a₁, by linarith⟩
    have hqq : q₁ = q₂ := Nat.dvd_antisymm hd1 hd2
    subst hqq
    have haa : a₁ = a₂ := Nat.eq_of_mul_eq_mul_right (by omega : 0 < q₁) heq_nat
    exact hne (by rw [haa])
  have habs_int : (1 : ℤ) ≤ |(a₁ : ℤ) * q₂ - (a₂ : ℤ) * q₁| :=
    Int.one_le_abs hdiff_ne
  have habs_real : (1 : ℝ) ≤ |(a₁ : ℝ) * q₂ - (a₂ : ℝ) * q₁| := by exact_mod_cast habs_int
  have hsub : (a₁ : ℝ) / q₁ - (a₂ : ℝ) / q₂ = ((a₁ : ℝ) * q₂ - (a₂ : ℝ) * q₁) / ((q₁ : ℝ) * q₂) := by
    field_simp [hq₁p.ne', hq₂p.ne']
  rw [hsub, abs_div, abs_of_pos (mul_pos hq₁p hq₂p)]
  calc
    1 / ((Q : ℝ) ^ 2) ≤ 1 / ((q₁ : ℝ) * q₂) := by
      apply one_div_le_one_div_of_le (mul_pos hq₁p hq₂p)
      have h1 : (q₁ : ℝ) ≤ Q := by exact_mod_cast hq₁Q
      have h2 : (q₂ : ℝ) ≤ Q := by exact_mod_cast hq₂Q
      nlinarith only [h1, h2, hq₁p, hq₂p]
    _ ≤ |(a₁ : ℝ) * q₂ - (a₂ : ℝ) * q₁| / ((q₁ : ℝ) * q₂) :=
      div_le_div_of_nonneg_right habs_real (mul_pos hq₁p hq₂p).le

/-- On `lowArc Y q a`, `S_near_glob Y t` equals `S_near_arc Y q a (t - a/q)` whenever `3 * lowRad Y < 1 / lowQ^2`. -/
lemma S_near_glob_eq_on_lowArc {Y q a : ℕ}
    (hR : 0 < lowRad Y) (hsep : 3 * lowRad Y < 1 / ((lowQ Y : ℝ) ^ 2))
    (hq1 : 1 ≤ q) (hqQ : q ≤ lowQ Y) (haq : a ≤ q) (hc : a.Coprime q)
    {t : ℝ} (ht : t ∈ lowArc Y q a) :
    S_near_glob Y t = S_near_arc Y q a (t - (a : ℝ) / q) := by
  have ht_abs : |t - (a : ℝ) / q| ≤ lowRad Y := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  unfold S_near_glob
  rw [Finset.sum_eq_single q]
  · rw [Finset.sum_eq_single a]
    · rw [tent_eq_one hR ht_abs, Complex.ofReal_one, one_mul]
    · intro a' ha' hne
      have ha'f := Finset.mem_filter.mp ha'
      have hdist := reduced_frac_sep hq1 hqQ hc hq1 hqQ ha'f.2 (fun h => hne (Prod.mk.inj h).2.symm)
      have hfar : 2 * lowRad Y ≤ |t - (a' : ℝ) / q| := by
        have htri : |(a : ℝ) / q - (a' : ℝ) / q| ≤ |t - (a : ℝ) / q| + |t - (a' : ℝ) / q| := by
          have := abs_sub_le ((a : ℝ) / q) t ((a' : ℝ) / q)
          rwa [abs_sub_comm ((a : ℝ) / q) t] at this
        linarith
      rw [tent_eq_zero hR hfar, Complex.ofReal_zero, zero_mul]
    · intro hnot
      exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hc⟩))
  · intro q' hq' hqne
    apply Finset.sum_eq_zero
    intro a' ha'
    have hq'm := Finset.mem_Icc.mp hq'
    have ha'f := Finset.mem_filter.mp ha'
    have hdist := reduced_frac_sep hq1 hqQ hc hq'm.1 hq'm.2 ha'f.2 (fun h => hqne (Prod.mk.inj h).1.symm)
    have hfar : 2 * lowRad Y ≤ |t - (a' : ℝ) / q'| := by
      have htri : |(a : ℝ) / q - (a' : ℝ) / q'| ≤ |t - (a : ℝ) / q| + |t - (a' : ℝ) / q'| := by
        have := abs_sub_le ((a : ℝ) / q) t ((a' : ℝ) / q')
        rwa [abs_sub_comm ((a : ℝ) / q) t] at this
      linarith
    rw [tent_eq_zero hR hfar, Complex.ofReal_zero, zero_mul]
  · intro hnot
    exact False.elim (hnot (Finset.mem_Icc.mpr ⟨hq1, hqQ⟩))

set_option maxHeartbeats 800000 in
/-- Uniform upper bound on the number of near-1 zeros at a modulus `q ≤ lowQ Y`. -/
theorem eventually_near_zero_count :
    ∃ C_nz : ℝ, 0 < C_nz ∧ ∀ᶠ Y : ℕ in atTop, ∀ (q : ℕ) [NeZero q], q ≤ lowQ Y →
      (1 : ℝ) + ((nearZeta Y).card : ℝ) +
        (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)),
          if hχ : χ ≠ 1 then ((nearChar Y (V7e.Vni χ hχ)).card : ℝ) else 0) ≤
        C_nz * (Y : ℝ) ^ (17 / 1000 : ℝ) := by
  obtain ⟨C1, hC1, hDensChar⟩ := V1eq.Thin_family_three
  obtain ⟨C2, hC2, hDensZeta⟩ := GoldbachPrincipalDensityThree.principal_density_three
  refine ⟨1 + C1 + C2, by positivity, ?_⟩
  filter_upwards [eventually_powScale_bounds,
      eventually_log_le_rpow (c := 2) (a := (1 / 30000 : ℝ)) (by norm_num) (by norm_num),
      eventually_ge_atTop (1000000 : ℕ)] with Y hg hlog hY
  intro q _ hqQ
  have hYp : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  have hY1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (by omega : 1 ≤ Y)
  have hQ1 : 1 ≤ lowQ Y := pow_pos (by omega : 0 < powScale Y) 1000
  have hQ_le : (lowQ Y : ℝ) ≤ (Y : ℝ) ^ (1 / 2000 : ℝ) := by
    unfold lowQ
    calc
      ((powScale Y ^ 1000 : ℕ) : ℝ) = (powScale Y : ℝ) ^ 1000 := by push_cast; rfl
      _ ≤ ((Y : ℝ) ^ (1 / 2000000 : ℝ)) ^ 1000 := pow_le_pow_left₀ (by positivity) hg.2.1 1000
      _ = (Y : ℝ) ^ (1 / 2000 : ℝ) := by rw [← Real.rpow_mul_natCast hYp.le]; norm_num
  have hT2 : 2 ≤ T_near Y := by
    unfold T_near
    have h4 : (2 : ℝ) ≤ (Y : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.le_sqrt_of_sq_le (by exact_mod_cast (by omega : 4 ≤ Y))
    exact h4.trans (Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num))
  have hlogQT : Real.log ((lowQ Y : ℝ) * T_near Y) ≤ 2 * Real.log (Y : ℝ) := by
    have hle : (lowQ Y : ℝ) * T_near Y ≤ (Y : ℝ) ^ 2 := by
      unfold T_near
      calc
        _ ≤ (Y : ℝ) ^ (1 / 2000 : ℝ) * (Y : ℝ) ^ (55 / 100 : ℝ) := by gcongr
        _ = (Y : ℝ) ^ (1101 / 2000 : ℝ) := by rw [← Real.rpow_add hYp]; norm_num
        _ ≤ (Y : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
        _ = (Y : ℝ) ^ 2 := Real.rpow_ofNat _ 2
    have h := Real.log_le_log (by positivity) hle
    simpa [Real.log_pow] using h
  have hlog_pow : (Real.log ((lowQ Y : ℝ) * T_near Y)) ^ 13 ≤ (Y : ℝ) ^ (13 / 30000 : ℝ) := by
    have h0 : 0 ≤ Real.log ((lowQ Y : ℝ) * T_near Y) :=
      Real.log_nonneg (by nlinarith only [hT2, show (1 : ℝ) ≤ lowQ Y by exact_mod_cast hQ1])
    calc
      _ ≤ ((Y : ℝ) ^ (1 / 30000 : ℝ)) ^ 13 := pow_le_pow_left₀ h0 (hlogQT.trans hlog) 13
      _ = (Y : ℝ) ^ (13 / 30000 : ℝ) := by rw [← Real.rpow_mul_natCast hYp.le]; norm_num
  have hlogT_pow : (Real.log (T_near Y)) ^ 13 ≤ (Y : ℝ) ^ (13 / 30000 : ℝ) := by
    have h0 : 0 ≤ Real.log (T_near Y) := Real.log_nonneg (by linarith only [hT2])
    have hle : Real.log (T_near Y) ≤ Real.log ((lowQ Y : ℝ) * T_near Y) :=
      Real.log_le_log (by linarith only [hT2]) (le_mul_of_one_le_left (by linarith only [hT2]) (by exact_mod_cast hQ1))
    exact (pow_le_pow_left₀ h0 hle 13).trans hlog_pow
  -- Zeta near-1 count
  have hZeta : ((nearZeta Y).card : ℝ) ≤ C2 * (Y : ℝ) ^ (17 / 1000 : ℝ) := by
    have h := hDensZeta (T_near Y) (1 - δ_gap) hT2 (by unfold δ_gap; norm_num)
      (by unfold δ_gap; norm_num) (nearZeta Y)
      (fun c hc => (Finset.mem_filter.mp hc).2.le)
      (fun c hc => (Vx.V5l (T_near Y) c).mp (Finset.mem_filter.mp hc).1)
    refine h.trans ?_
    have hpow : (T_near Y) ^ (3 * (1 - (1 - δ_gap))) = (Y : ℝ) ^ (33 / 2000 : ℝ) := by
      unfold T_near δ_gap
      rw [← Real.rpow_mul hYp.le]; norm_num
    rw [hpow]
    calc
      C2 * (Y : ℝ) ^ (33 / 2000 : ℝ) * (Real.log (T_near Y)) ^ 13
        ≤ C2 * (Y : ℝ) ^ (33 / 2000 : ℝ) * (Y : ℝ) ^ (13 / 30000 : ℝ) := by gcongr
      _ = C2 * (Y : ℝ) ^ (33 / 2000 + 13 / 30000 : ℝ) := by rw [mul_assoc, ← Real.rpow_add hYp]
      _ ≤ C2 * (Y : ℝ) ^ (17 / 1000 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)) hC2.le
  -- Character near-1 count via injective image into PrimitiveComplexCharacter
  let nonprin := (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1)
  have hne_of : ∀ x : {χ : DirichletCharacter ℂ q // χ ∈ nonprin}, x.1 ≠ 1 :=
    fun x => (Finset.mem_filter.mp x.2).2
  let F : Finset OAI.Ostmann.PrimitiveComplexCharacter :=
    nonprin.attach.image (fun x => V7e.Vni x.1 (hne_of x))
  have hF_mod : ∀ ψ ∈ F, ψ.modulus ≤ lowQ Y := by
    intro ψ hψ
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hψ
    exact (V7e.V18g x.1 (hne_of x)).trans hqQ
  have hsum_eq : (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)),
        if hχ : χ ≠ 1 then ((nearChar Y (V7e.Vni χ hχ)).card : ℝ) else 0) =
      ∑ ψ ∈ F, ((nearChar Y ψ).card : ℝ) := by
    have h1 : (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)),
          if hχ : χ ≠ 1 then ((nearChar Y (V7e.Vni χ hχ)).card : ℝ) else 0) =
        ∑ x ∈ nonprin.attach, ((nearChar Y (V7e.Vni x.1 (hne_of x))).card : ℝ) := by
      rw [← Finset.sum_subset (s₁ := nonprin) (Finset.filter_subset _ _)]
      · conv_lhs => rw [← Finset.sum_attach nonprin]
        refine Finset.sum_congr rfl fun x _ => ?_
        exact dif_pos (hne_of x)
      · intro χ _ hnot
        have h1' : ¬ (χ ≠ 1) := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        exact dif_neg h1'
    rw [h1]
    symm
    refine Finset.sum_image fun x _ y _ hxy => ?_
    exact Subtype.ext (Vni_injective x.1 y.1 (hne_of x) (hne_of y) hxy)
  have hChar : (∑ ψ ∈ F, ((nearChar Y ψ).card : ℝ)) ≤ C1 * (Y : ℝ) ^ (17 / 1000 : ℝ) := by
    have hle_cnt : (∑ ψ ∈ F, ((nearChar Y ψ).card : ℝ)) ≤
        ∑ ψ ∈ F, ((OAI.Ostmann.V1 ψ).count (1 - δ_gap) (T_near Y) : ℝ) := by
      refine Finset.sum_le_sum fun ψ _ => ?_
      exact_mod_cast Finset.card_le_card fun i hi => by
        obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hi
        exact Finset.mem_filter.mpr ⟨h1, h2.le⟩
    have h := hDensChar (lowQ Y) hQ1 (T_near Y) (1 - δ_gap) hT2
      (by unfold δ_gap; norm_num) (by unfold δ_gap; norm_num) F hF_mod
    refine hle_cnt.trans (h.trans ?_)
    have hQT : ((lowQ Y : ℝ) ^ 2 * T_near Y) ^ (3 * (1 - (1 - δ_gap))) ≤ (Y : ℝ) ^ (1653 / 100000 : ℝ) := by
      have hbase : (lowQ Y : ℝ) ^ 2 * T_near Y ≤ (Y : ℝ) ^ (551 / 1000 : ℝ) := by
        unfold T_near
        calc
          _ ≤ ((Y : ℝ) ^ (1 / 2000 : ℝ)) ^ 2 * (Y : ℝ) ^ (55 / 100 : ℝ) := by gcongr
          _ = (Y : ℝ) ^ (1 / 1000 : ℝ) * (Y : ℝ) ^ (55 / 100 : ℝ) := by
            rw [← Real.rpow_mul_natCast hYp.le]; norm_num
          _ = (Y : ℝ) ^ (551 / 1000 : ℝ) := by rw [← Real.rpow_add hYp]; norm_num
      have hexp : (3 : ℝ) * (1 - (1 - δ_gap)) = 3 / 100 := by unfold δ_gap; ring
      rw [hexp]
      calc
        _ ≤ ((Y : ℝ) ^ (551 / 1000 : ℝ)) ^ (3 / 100 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hbase (by norm_num)
        _ = (Y : ℝ) ^ (1653 / 100000 : ℝ) := by rw [← Real.rpow_mul hYp.le]; norm_num
    calc
      C1 * ((lowQ Y : ℝ) ^ 2 * T_near Y) ^ (3 * (1 - (1 - δ_gap))) *
          (Real.log ((lowQ Y : ℝ) * T_near Y)) ^ 13
        ≤ C1 * (Y : ℝ) ^ (1653 / 100000 : ℝ) * (Y : ℝ) ^ (13 / 30000 : ℝ) := by
          have hlog0 : 0 ≤ Real.log ((lowQ Y : ℝ) * T_near Y) :=
            Real.log_nonneg (by nlinarith only [hT2, show (1 : ℝ) ≤ lowQ Y by exact_mod_cast hQ1])
          apply mul_le_mul (mul_le_mul_of_nonneg_left hQT hC1.le) hlog_pow (pow_nonneg hlog0 13) (by positivity)
      _ = C1 * (Y : ℝ) ^ (1653 / 100000 + 13 / 30000 : ℝ) := by rw [mul_assoc, ← Real.rpow_add hYp]
      _ ≤ C1 * (Y : ℝ) ^ (17 / 1000 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)) hC1.le
  rw [hsum_eq]
  have h1le : (1 : ℝ) ≤ (Y : ℝ) ^ (17 / 1000 : ℝ) := Real.one_le_rpow hY1 (by norm_num)
  linarith only [hZeta, hChar, h1le]

/-- Express `S_near_arc Y q a β` uniformly in `β` as a finite sum over near-1 modes with coefficients bounded by `1`. -/
lemma S_near_arc_expand {Y q a : ℕ} [NeZero q] :
    ∃ (ι : Type) (_ : DecidableEq ι) (S : Finset ι) (c : ι → ℂ) (pt : ι → ℂ),
      (S.card : ℝ) = (1 : ℝ) + ((nearZeta Y).card : ℝ) +
        (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)),
          if hχ : χ ≠ 1 then ((nearChar Y (V7e.Vni χ hχ)).card : ℝ) else 0) ∧
      (∀ i ∈ S, ‖c i‖ ≤ 1) ∧
      (∀ i ∈ S, 0 ≤ (pt i).re ∧ (pt i).re ≤ 1) ∧
      (∀ β : ℝ, S_near_arc Y q a β = ∑ i ∈ S, c i * wHat Y (pt i) β) := by
  classical
  let nonprin := (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1)
  let σ := nonprin.attach.sigma (fun x => nearChar Y (V7e.Vni x.1 (Finset.mem_filter.mp x.2).2))
  let ι := Option (Vx.V1o ⊕ (Σ x : {χ : DirichletCharacter ℂ q // χ ∈ nonprin}, ℕ))
  let S : Finset ι := insert none ((nearZeta Y).image (fun c => some (Sum.inl c)) ∪
    σ.image (fun p => some (Sum.inr p)))
  let c0 : ℂ := (1 / (q.totient : ℂ)) *
    ∑ r : ZMod q, if IsUnit r then ZMod.stdAddChar ((a : ZMod q) * r) else 0
  let cχ (χ : DirichletCharacter ℂ q) : ℂ := (1 / (q.totient : ℂ)) *
    ∑ r : ZMod q, if IsUnit r then χ⁻¹ r * ZMod.stdAddChar ((a : ZMod q) * r) else 0
  let c : ι → ℂ := fun
    | none => c0
    | some (Sum.inl _) => -c0
    | some (Sum.inr p) => -(cχ p.1.1)
  let pt : ι → ℂ := fun
    | none => 1
    | some (Sum.inl z) => z.val.1
    | some (Sum.inr p) => (OAI.Ostmann.V1 (V7e.Vni p.1.1 (Finset.mem_filter.mp p.1.2).2)).zeros p.2
  have hc_norm (χ : DirichletCharacter ℂ q) : ‖cχ χ‖ ≤ 1 := by
    have hφ : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
    dsimp [cχ]
    rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
    have hsum : ‖∑ r : ZMod q, if IsUnit r then χ⁻¹ r * ZMod.stdAddChar ((a : ZMod q) * r) else 0‖ ≤
        (q.totient : ℝ) := by
      refine (norm_sum_le _ _).trans ?_
      have hcard : ((Finset.univ : Finset (ZMod q)).filter IsUnit).card = q.totient := by
        rw [← ZMod.card_units_eq_totient q]
        have hs : (Finset.univ : Finset (ZMod q)).filter IsUnit =
            (Finset.univ : Finset (ZMod q)ˣ).map ⟨(↑), Units.val_injective⟩ := by
          ext r; simp [IsUnit]
        rw [hs, Finset.card_map, Finset.card_univ]
      calc
        _ ≤ ∑ r : ZMod q, if IsUnit r then (1 : ℝ) else 0 := by
          refine Finset.sum_le_sum fun r _ => ?_
          split_ifs with hr
          · rw [norm_mul]
            have h1 : ‖χ⁻¹ r‖ ≤ 1 := by
              obtain ⟨u, rfl⟩ := hr
              have hpow : ‖χ⁻¹ (u : ZMod q)‖ ^ Fintype.card (ZMod q)ˣ = 1 := by
                rw [← norm_pow, ← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one,
                  Units.val_one, map_one, norm_one]
              by_contra hgt
              push_neg at hgt
              have : (1 : ℝ) < ‖χ⁻¹ (u : ZMod q)‖ ^ Fintype.card (ZMod q)ˣ :=
                one_lt_pow₀ hgt Fintype.card_ne_zero
              linarith
            have h2' : ‖ZMod.stdAddChar ((a : ZMod q) * r)‖ ≤ 1 := by
              have hc' := ZMod.stdAddChar_coe (N := q) ((((a : ZMod q) * r).val : ℕ) : ℤ)
              rw [Int.cast_natCast, ZMod.natCast_zmod_val] at hc'
              rw [hc']
              have hexp : 2 * ↑Real.pi * I * ↑((((a : ZMod q) * r).val : ℕ) : ℤ) / ↑q =
                  (((2 * Real.pi * (((a : ZMod q) * r).val : ℝ) / (q : ℝ) : ℝ) : ℂ) * I) := by
                push_cast; ring
              rw [hexp]
              exact le_of_eq (Complex.norm_exp_ofReal_mul_I _)
            nlinarith [norm_nonneg (χ⁻¹ r), norm_nonneg (ZMod.stdAddChar ((a : ZMod q) * r))]
          · simp
        _ = (((Finset.univ : Finset (ZMod q)).filter IsUnit).card : ℝ) := by
          rw [← Finset.sum_filter]; simp
        _ = (q.totient : ℝ) := by exact_mod_cast hcard
    calc
      (1 / (q.totient : ℝ)) * _ ≤ (1 / (q.totient : ℝ)) * (q.totient : ℝ) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 := one_div_mul_cancel hφ.ne'
  have hc0_eq : c0 = cχ 1 := by
    dsimp [c0, cχ]; congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs with hr
    · obtain ⟨u, rfl⟩ := hr; simp
    · rfl
  have hdisj : Disjoint ((nearZeta Y).image (fun c => (some (Sum.inl c) : ι)))
      (σ.image (fun p => (some (Sum.inr p) : ι))) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨_, _, h⟩ := Finset.mem_image.mp hy
    cases h
  have hnot_none : none ∉ (nearZeta Y).image (fun c => (some (Sum.inl c) : ι)) ∪
      σ.image (fun p => (some (Sum.inr p) : ι)) := by
    simp
  refine ⟨ι, inferInstance, S, c, pt, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hnot_none, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl),
      Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl),
      Finset.card_sigma]
    have hfil : (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)),
          if hχ : χ ≠ 1 then ((nearChar Y (V7e.Vni χ hχ)).card : ℝ) else 0) =
        ∑ x ∈ nonprin.attach, ((nearChar Y (V7e.Vni x.1 (Finset.mem_filter.mp x.2).2)).card : ℝ) := by
      rw [← Finset.sum_subset (s₁ := nonprin) (Finset.filter_subset _ _)]
      · conv_lhs => rw [← Finset.sum_attach nonprin]
        refine Finset.sum_congr rfl fun x _ => dif_pos (Finset.mem_filter.mp x.2).2
      · intro χ _ hnot
        exact dif_neg (fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    rw [hfil]; push_cast; ring
  · intro i _
    rcases i with _ | (z | p)
    · simpa [c, hc0_eq] using hc_norm 1
    · simpa [c, hc0_eq, norm_neg] using hc_norm 1
    · simpa [c, norm_neg] using hc_norm p.1.1
  · intro i _
    rcases i with _ | (z | p)
    · simp [pt]
    · exact ⟨z.property.1.1.le, z.property.1.2.1.le⟩
    · have hst := (OAI.Ostmann.V1 (V7e.Vni p.1.1 (Finset.mem_filter.mp p.1.2).2)).in_strip p.2
      exact ⟨hst.1.le, hst.2.le⟩
  · intro β
    have hqne : q ≠ 0 := NeZero.ne q
    unfold S_near_arc
    rw [dif_neg hqne]
    rw [Finset.sum_insert hnot_none, Finset.sum_union hdisj,
      Finset.sum_image (fun _ _ _ _ h => by cases h; rfl),
      Finset.sum_image (fun _ _ _ _ h => by cases h; rfl),
      Finset.sum_sigma]
    simp only [c, pt, neg_mul, Finset.sum_neg_distrib]
    have hsplit_r : (∑ r : ZMod q, modeRes Y q r β * ZMod.stdAddChar ((a : ZMod q) * r)) =
        c0 * wHat Y 1 β -
        (∑ z ∈ nearZeta Y, c0 * wHat Y z.val.1 β) -
        ∑ χ : DirichletCharacter ℂ q,
          if hχ : χ ≠ 1 then
            cχ χ * ∑ i ∈ nearChar Y (V7e.Vni χ hχ),
              wHat Y ((OAI.Ostmann.V1 (V7e.Vni χ hχ)).zeros i) β
          else 0 := by
      have hterm1 : c0 * wHat Y 1 β =
          ∑ r : ZMod q, (1 / (q.totient : ℂ)) *
            (if IsUnit r then ZMod.stdAddChar ((a : ZMod q) * r) else 0) * wHat Y 1 β := by
        dsimp [c0]; rw [Finset.mul_sum, Finset.sum_mul]
      have hterm2 : (∑ z ∈ nearZeta Y, c0 * wHat Y z.val.1 β) =
          ∑ r : ZMod q, (1 / (q.totient : ℂ)) *
            (if IsUnit r then ZMod.stdAddChar ((a : ZMod q) * r) else 0) *
            (∑ z ∈ nearZeta Y, wHat Y z.val.1 β) := by
        rw [← Finset.mul_sum]
        conv_lhs => lhs; dsimp [c0]; rw [Finset.mul_sum]
        rw [Finset.sum_mul]
      have hterm3 : (∑ χ : DirichletCharacter ℂ q,
            if hχ : χ ≠ 1 then
              cχ χ * ∑ i ∈ nearChar Y (V7e.Vni χ hχ),
                wHat Y ((OAI.Ostmann.V1 (V7e.Vni χ hχ)).zeros i) β
            else 0) =
          ∑ r : ZMod q, ∑ χ : DirichletCharacter ℂ q,
            if hχ : χ ≠ 1 then
              (1 / (q.totient : ℂ)) *
                (if IsUnit r then χ⁻¹ r * ZMod.stdAddChar ((a : ZMod q) * r) else 0) *
                (∑ i ∈ nearChar Y (V7e.Vni χ hχ),
                  wHat Y ((OAI.Ostmann.V1 (V7e.Vni χ hχ)).zeros i) β)
            else 0 := by
        symm
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun χ _ => ?_
        split_ifs with hχ
        · symm
          conv_lhs => lhs; dsimp [cχ]; rw [Finset.mul_sum]
          rw [Finset.sum_mul]
        · simp
      rw [hterm1, hterm2, hterm3, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      unfold modeRes
      split_ifs with hr
      · rw [mul_sub, mul_sub, sub_mul, sub_mul]
        congr 1
        · congr 1 <;> ring
        · rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun χ _ => ?_
          split_ifs <;> ring
      · simp
    rw [hsplit_r]
    have hnonprin_sum : (∑ χ : DirichletCharacter ℂ q,
          if hχ : χ ≠ 1 then
            cχ χ * ∑ i ∈ nearChar Y (V7e.Vni χ hχ),
              wHat Y ((OAI.Ostmann.V1 (V7e.Vni χ hχ)).zeros i) β
          else 0) =
        ∑ x ∈ nonprin.attach, ∑ i ∈ nearChar Y (V7e.Vni x.1 (Finset.mem_filter.mp x.2).2),
          cχ x.1 * wHat Y ((OAI.Ostmann.V1 (V7e.Vni x.1 (Finset.mem_filter.mp x.2).2)).zeros i) β := by
      rw [← Finset.sum_subset (s₁ := nonprin) (Finset.filter_subset _ _)]
      · conv_lhs => rw [← Finset.sum_attach nonprin]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [dif_pos (Finset.mem_filter.mp x.2).2, Finset.mul_sum]
      · intro χ _ hnot
        exact dif_neg (fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    rw [hnonprin_sum]
    ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
/-- On a single annulus `[-R₂, R₂] \ [-R₁, R₁]`, bound the oscillatory integral of `(S_near_arc Y q a β)^2 * wave (-m * β)`. -/
theorem eventually_near_arc_annulus_bound [GoldbachMajorCutoff] :
    ∃ C_ann : ℝ, 0 < C_ann ∧ ∀ᶠ Y : ℕ in atTop, ∀ (q a m : ℕ),
      1 ≤ q → q ≤ lowQ Y → m ≤ 4 * Y →
      let R₁ := GoldbachWeightedMajorResidual.arcRadius Y q
      let R₂ := lowRad Y
      ‖(∫ β in Set.Icc (-R₂) R₂, (S_near_arc Y q a β) ^ 2 * wave (-(m : ℝ) * β)) -
       (∫ β in Set.Icc (-R₁) R₁, (S_near_arc Y q a β) ^ 2 * wave (-(m : ℝ) * β))‖ ≤
        C_ann * (Y : ℝ) ^ (97 / 100 : ℝ) := by
  obtain ⟨C_tail, hCt, hTail⟩ := GoldbachSignedPairs.smooth_arc_to_full_error
  obtain ⟨C_dir, hCd, hDir⟩ := norm_pair_arc_integral_dirichlet
  obtain ⟨C_nz, hCnz, hNZ⟩ := eventually_near_zero_count
  let C_ann := C_nz ^ 2 * (8 * C_tail + 4 * C_dir + 1)
  refine ⟨C_ann, by positivity, ?_⟩
  filter_upwards [hNZ, eventually_beaumont_pow_geom, eventually_powScale_bounds,
      eventually_log_le_rpow (c := 2) (a := (1 / 1000 : ℝ)) (by norm_num) (by norm_num),
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 5 / 10000)).comp
        tendsto_natCast_atTop_atTop).eventually_ge_atTop (2 : ℝ),
      eventually_ge_atTop (2 ^ 200 : ℕ)] with Y hNZ hg hgpow hlog hY5 hY
  intro q a m hq1 hqQ hm
  have hY0 : 0 < Y := by omega
  have hYp : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY0
  have hY1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY0
  have hq0 : 0 < q := by omega
  letI : NeZero q := ⟨hq0.ne'⟩
  obtain ⟨hP1, hPlow, hPup, _, _⟩ := chosen_cutoff_bounds (X := Y) (by omega)
  have hQ_le : (lowQ Y : ℝ) ≤ (Y : ℝ) ^ (1 / 2000 : ℝ) := by
    unfold lowQ
    calc
      ((powScale Y ^ 1000 : ℕ) : ℝ) = (powScale Y : ℝ) ^ 1000 := by push_cast; rfl
      _ ≤ ((Y : ℝ) ^ (1 / 2000000 : ℝ)) ^ 1000 := pow_le_pow_left₀ (by positivity) hgpow.2.1 1000
      _ = (Y : ℝ) ^ (1 / 2000 : ℝ) := by rw [← Real.rpow_mul_natCast hYp.le]; norm_num
  have hqR : (q : ℝ) ≤ (Y : ℝ) ^ (1 / 2000 : ℝ) := (Nat.cast_le.mpr hqQ).trans hQ_le
  have hq1R : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  let R₁ := GoldbachWeightedMajorResidual.arcRadius Y q
  let R₂ := lowRad Y
  have hR₁_pos : 0 < R₁ := by
    dsimp [R₁, GoldbachWeightedMajorResidual.arcRadius]
    have hPpos : (0 : ℝ) < (cutoff Y : ℝ) := by exact_mod_cast hP1
    positivity
  have hR₁_lo : (1 / 4 : ℝ) * (Y : ℝ) ^ (-4 / 5 - 1 / 2000 : ℝ) ≤ R₁ := by
    dsimp [R₁, GoldbachWeightedMajorResidual.arcRadius]
    have h4Y : (Y : ℝ) ^ (1 / 5 : ℝ) ≤ ((4 * Y : ℕ) : ℝ) ^ (1 / 5 : ℝ) :=
      Real.rpow_le_rpow hYp.le (by push_cast; linarith) (by norm_num)
    have hPge : (Y : ℝ) ^ (1 / 5 : ℝ) ≤ (cutoff Y : ℝ) := h4Y.trans hPlow
    calc
      (1 / 4 : ℝ) * (Y : ℝ) ^ (-4 / 5 - 1 / 2000 : ℝ)
        = (Y : ℝ) ^ (1 / 5 : ℝ) / ((Y : ℝ) ^ (1 / 2000 : ℝ) * (4 * (Y : ℝ))) := by
          have : (Y : ℝ) ^ (1 / 5 : ℝ) = (Y : ℝ) ^ (-4 / 5 - 1 / 2000 : ℝ) * (Y : ℝ) ^ (1 / 2000 : ℝ) * (Y : ℝ) := by
            rw [← Real.rpow_add hYp]
            conv_rhs => rhs; rw [← Real.rpow_one (Y : ℝ)]
            rw [← Real.rpow_add hYp]; norm_num
          rw [this]; field_simp [hYp.ne']
      _ ≤ (cutoff Y : ℝ) / ((q : ℝ) * ((4 * Y : ℕ) : ℝ)) := by
          push_cast
          exact div_le_div₀ (by positivity) hPge (by positivity) (by gcongr)
  have hRapp_pos : 0 < appR Y := by
    have : 0 < lowQ Y := pow_pos (by omega : 0 < powScale Y) 1000
    have := hg.2.2.2.2.2.2.2.1
    omega
  have hR₂_pos : 0 < R₂ := by unfold R₂ lowRad; positivity
  have hR₂_le : R₂ ≤ 1 := by
    unfold R₂ lowRad
    have hR2 : 2 ≤ appR Y := by
      have : 1 ≤ lowQ Y := pow_pos (by omega : 0 < powScale Y) 1000
      have := hg.2.2.2.2.2.2.2.1
      omega
    exact (div_le_one (by exact_mod_cast hRapp_pos)).mpr (by exact_mod_cast hR2)
  have hR₁_le_R₂ : R₁ ≤ R₂ := by
    have hR₁_up : R₁ ≤ (Y : ℝ) ^ (-79 / 100 : ℝ) := by
      dsimp [R₁, GoldbachWeightedMajorResidual.arcRadius]
      have h4p : ((4 * Y : ℕ) : ℝ) ^ (41 / 200 : ℝ) ≤ 4 * (Y : ℝ) ^ (41 / 200 : ℝ) := by
        push_cast
        rw [Real.mul_rpow (by norm_num) hYp.le]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)) (by positivity)
      calc
        (cutoff Y : ℝ) / ((q : ℝ) * ((4 * Y : ℕ) : ℝ))
          ≤ (4 * (Y : ℝ) ^ (41 / 200 : ℝ)) / (1 * (4 * (Y : ℝ))) := by
            push_cast
            exact div_le_div₀ (by positivity) (hPup.trans h4p) (by positivity) (by gcongr)
        _ = (Y : ℝ) ^ (41 / 200 : ℝ) / (Y : ℝ) := by field_simp [hYp.ne']
        _ = (Y : ℝ) ^ (-159 / 200 : ℝ) := by
            rw [← Real.rpow_sub_one hYp.ne']; norm_num
        _ ≤ (Y : ℝ) ^ (-79 / 100 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
    have hR₂_lo : (Y : ℝ) ^ (-1 / 2 : ℝ) ≤ R₂ := by
      unfold R₂ lowRad
      have hle : (appR Y : ℝ) ≤ (Y : ℝ) ^ (1 / 2 : ℝ) := by
        have h1 : appR Y ≤ winLen Y := hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have h2 : (winLen Y : ℝ) ≤ (Y : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow]
          exact Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' Y)
        exact (Nat.cast_le.mpr h1).trans h2
      calc
        (Y : ℝ) ^ (-1 / 2 : ℝ) = 1 / (Y : ℝ) ^ (1 / 2 : ℝ) := by
          rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hYp.le, ← one_div]
        _ ≤ 2 / (appR Y : ℝ) := div_le_div₀ (by positivity) (by norm_num) (by exact_mod_cast hRapp_pos) hle
    exact hR₁_up.trans ((Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)).trans hR₂_lo)
  obtain ⟨ι, _, S, c, pt, hcard, hc_le, hpt_re, hexp⟩ := S_near_arc_expand (Y := Y) (q := q) (a := a)
  have hS_card : (S.card : ℝ) ≤ C_nz * (Y : ℝ) ^ (17 / 1000 : ℝ) := hcard.le.trans (hNZ q hqQ)
  let pairInt (R : ℝ) (i j : ι) : ℂ :=
    ∫ β in Set.Icc (-R) R, wHat Y (pt i) β * wHat Y (pt j) β * wave (-(m : ℝ) * β)
  have hI_expand (R : ℝ) :
      (∫ β in Set.Icc (-R) R, (S_near_arc Y q a β) ^ 2 * wave (-(m : ℝ) * β)) =
        ∑ i ∈ S, ∑ j ∈ S, c i * c j * pairInt R i j := by
    have hpt_eq (β : ℝ) :
        (S_near_arc Y q a β) ^ 2 * wave (-(m : ℝ) * β) =
          ∑ i ∈ S, ∑ j ∈ S, c i * c j * (wHat Y (pt i) β * wHat Y (pt j) β * wave (-(m : ℝ) * β)) := by
      rw [hexp β, sq, Finset.sum_mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hpt_eq]
    have hcont (i j : ι) : Continuous (fun β : ℝ =>
        c i * c j * (wHat Y (pt i) β * wHat Y (pt j) β * wave (-(m : ℝ) * β))) := by
      refine continuous_const.mul (((wHat_continuous hY0 _).mul (wHat_continuous hY0 _)).mul ?_)
      unfold wave; fun_prop
    rw [MeasureTheory.integral_finsetSum _ fun i _ =>
      (continuous_finsetSum _ fun j _ => hcont i j).continuousOn.integrableOn_compact isCompact_Icc]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MeasureTheory.integral_finsetSum _ fun j _ => (hcont i j).continuousOn.integrableOn_compact isCompact_Icc]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul]
  dsimp only
  change ‖(∫ β in Set.Icc (-R₂) R₂, (S_near_arc Y q a β) ^ 2 * wave (-(m : ℝ) * β)) -
      (∫ β in Set.Icc (-R₁) R₁, (S_near_arc Y q a β) ^ 2 * wave (-(m : ℝ) * β))‖ ≤ _
  rw [hI_expand R₂, hI_expand R₁, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
  have hpair_bound (i : ι) (hi : i ∈ S) (j : ι) (hj : j ∈ S) :
      ‖pairInt R₂ i j - pairInt R₁ i j‖ ≤
        (8 * C_tail + 4 * C_dir + 1) * (Y : ℝ) ^ (935 / 1000 : ℝ) := by
    obtain ⟨hs0, hs1⟩ := hpt_re i hi
    obtain ⟨hz0, hz1⟩ := hpt_re j hj
    have hsr : (Y : ℝ) ^ ((pt i).re - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hY1 (by linarith)
    have hzr : (Y : ℝ) ^ ((pt j).re - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hY1 (by linarith)
    by_cases hlow : |(pt i).im| ≤ Real.pi * (Y : ℝ) * R₁ ∧ |(pt j).im| ≤ Real.pi * (Y : ℝ) * R₁
    · have hlow2_i : |(pt i).im| ≤ Real.pi * (Y : ℝ) * R₂ :=
        hlow.1.trans (mul_le_mul_of_nonneg_left hR₁_le_R₂ (by positivity))
      have hlow2_j : |(pt j).im| ≤ Real.pi * (Y : ℝ) * R₂ :=
        hlow.2.trans (mul_le_mul_of_nonneg_left hR₁_le_R₂ (by positivity))
      have h1 := hTail hYp hR₁_pos (pt i) (pt j) hs0 hs1 hz0 hz1 hlow.1 hlow.2 (m : ℝ)
      have h2 := hTail hYp hR₂_pos (pt i) (pt j) hs0 hs1 hz0 hz1 hlow2_i hlow2_j (m : ℝ)
      let F := ∫ t : ℝ, wHat Y (pt i) t * wHat Y (pt j) t * wave (-(m : ℝ) * t)
      have htri : ‖pairInt R₂ i j - pairInt R₁ i j‖ ≤ ‖F - pairInt R₂ i j‖ + ‖F - pairInt R₁ i j‖ := by
        have : pairInt R₂ i j - pairInt R₁ i j = -(F - pairInt R₂ i j) + (F - pairInt R₁ i j) := by ring
        rw [this]; exact (norm_add_le _ _).trans (by rw [norm_neg])
      have hinvR₁ : 1 / R₁ ≤ 4 * (Y : ℝ) ^ (4 / 5 + 1 / 2000 : ℝ) := by
        rw [div_le_iff₀ hR₁_pos]
        calc
          (1 : ℝ) = (4 * (Y : ℝ) ^ (4 / 5 + 1 / 2000 : ℝ)) * ((1 / 4 : ℝ) * (Y : ℝ) ^ (-4 / 5 - 1 / 2000 : ℝ)) := by
            have : (Y : ℝ) ^ (4 / 5 + 1 / 2000 : ℝ) * (Y : ℝ) ^ (-4 / 5 - 1 / 2000 : ℝ) = 1 := by
              rw [← Real.rpow_add hYp]; norm_num
            linear_combination this.symm
          _ ≤ (4 * (Y : ℝ) ^ (4 / 5 + 1 / 2000 : ℝ)) * R₁ :=
            mul_le_mul_of_nonneg_left hR₁_lo (by positivity)
      have hinvR₂ : 1 / R₂ ≤ 1 / R₁ := one_div_le_one_div_of_le hR₁_pos hR₁_le_R₂
      have hb1 : ‖F - pairInt R₁ i j‖ ≤ C_tail * (1 / R₁) := by
        refine h1.trans ?_
        rw [mul_one_div]
        apply div_le_div_of_nonneg_right _ hR₁_pos.le
        calc C_tail * (Y : ℝ) ^ ((pt i).re - 1) * (Y : ℝ) ^ ((pt j).re - 1)
            ≤ C_tail * 1 * 1 := by gcongr
          _ = C_tail := by ring
      have hb2 : ‖F - pairInt R₂ i j‖ ≤ C_tail * (1 / R₂) := by
        refine h2.trans ?_
        rw [mul_one_div]
        apply div_le_div_of_nonneg_right _ hR₂_pos.le
        calc C_tail * (Y : ℝ) ^ ((pt i).re - 1) * (Y : ℝ) ^ ((pt j).re - 1)
            ≤ C_tail * 1 * 1 := by gcongr
          _ = C_tail := by ring
      have hexp_le : (Y : ℝ) ^ (4 / 5 + 1 / 2000 : ℝ) ≤ (Y : ℝ) ^ (935 / 1000 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
      calc
        ‖pairInt R₂ i j - pairInt R₁ i j‖
          ≤ C_tail * (1 / R₂) + C_tail * (1 / R₁) := htri.trans (add_le_add hb2 hb1)
        _ ≤ 2 * C_tail * (1 / R₁) := by nlinarith [hinvR₂]
        _ ≤ 2 * C_tail * (4 * (Y : ℝ) ^ (4 / 5 + 1 / 2000 : ℝ)) := by gcongr
        _ = 8 * C_tail * (Y : ℝ) ^ (4 / 5 + 1 / 2000 : ℝ) := by ring
        _ ≤ 8 * C_tail * (Y : ℝ) ^ (935 / 1000 : ℝ) := by gcongr
        _ ≤ (8 * C_tail + 4 * C_dir + 1) * (Y : ℝ) ^ (935 / 1000 : ℝ) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity); linarith
    · have hhigh : Real.pi * (Y : ℝ) * R₁ ≤ |(pt i).im| + |(pt j).im| := by
        rw [not_and_or] at hlow
        rcases hlow with h | h <;> linarith [abs_nonneg (pt i).im, abs_nonneg (pt j).im]
      have hYR₁ : (1 / 2 : ℝ) * (Y : ℝ) ^ (1995 / 10000 : ℝ) ≤ Real.pi * (Y : ℝ) * R₁ := by
        have hπ : (2 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
        calc
          (1 / 2 : ℝ) * (Y : ℝ) ^ (1995 / 10000 : ℝ)
            = 2 * (Y : ℝ) * ((1 / 4 : ℝ) * (Y : ℝ) ^ (-4 / 5 - 1 / 2000 : ℝ)) := by
              have : (Y : ℝ) * (Y : ℝ) ^ (-4 / 5 - 1 / 2000 : ℝ) = (Y : ℝ) ^ (1995 / 10000 : ℝ) := by
                conv_lhs => lhs; rw [← Real.rpow_one (Y : ℝ)]
                rw [← Real.rpow_add hYp]; norm_num
              linear_combination (1 / 2 : ℝ) * this.symm
          _ ≤ Real.pi * (Y : ℝ) * R₁ := by gcongr
      have hbig_sum : (Y : ℝ) ^ (199 / 1000 : ℝ) ≤ |(pt i).im| + |(pt j).im| := by
        have h1 : (2 : ℝ) ≤ (Y : ℝ) ^ (5 / 10000 : ℝ) := hY5
        have hstep : (Y : ℝ) ^ (199 / 1000 : ℝ) ≤ (1 / 2 : ℝ) * (Y : ℝ) ^ (1995 / 10000 : ℝ) := by
          calc
            (Y : ℝ) ^ (199 / 1000 : ℝ)
              = (1 / 2 : ℝ) * (2 * (Y : ℝ) ^ (199 / 1000 : ℝ)) := by ring
            _ ≤ (1 / 2 : ℝ) * ((Y : ℝ) ^ (5 / 10000 : ℝ) * (Y : ℝ) ^ (199 / 1000 : ℝ)) := by gcongr
            _ = (1 / 2 : ℝ) * (Y : ℝ) ^ (1995 / 10000 : ℝ) := by
              congr 1; rw [← Real.rpow_add hYp]; norm_num
        exact hstep.trans (hYR₁.trans hhigh)
      have hM1 : 1 ≤ |(pt i).im| + |(pt j).im| :=
        (Real.one_le_rpow hY1 (by norm_num)).trans hbig_sum
      have hM_pow : (|(pt i).im| + |(pt j).im|) ^ (-1 / 3 : ℝ) ≤ (Y : ℝ) ^ (-199 / 3000 : ℝ) := by
        have hle := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hYp _) hbig_sum (by norm_num : (-1 / 3 : ℝ) ≤ 0)
        rwa [← Real.rpow_mul hYp.le, show (199 / 1000 : ℝ) * (-1 / 3 : ℝ) = -199 / 3000 by norm_num] at hle
      have hlog_R (R : ℝ) (hR : 0 < R) (hR1 : R ≤ 1) :
          Real.log (1 + 8 * Real.pi * R * (Y : ℝ)) ≤ (Y : ℝ) ^ (1 / 1000 : ℝ) := by
        have hle : 1 + 8 * Real.pi * R * (Y : ℝ) ≤ (Y : ℝ) ^ 2 := by
          have hY40 : (40 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (by omega : 40 ≤ Y)
          have hπ4 : Real.pi < 4 := Real.pi_lt_four
          nlinarith [mul_le_mul_of_nonneg_left hR1 (show 0 ≤ 8 * Real.pi * (Y : ℝ) by positivity)]
        have hl := Real.log_le_log (by positivity) hle
        rw [Real.log_pow] at hl
        exact hl.trans (by simpa using hlog)
      have hb1 := hDir m hY0 hR₁_pos hm (pt i) (pt j) hs0 hs1 hz0 hz1 hM1
      have hb2 := hDir m hY0 hR₂_pos hm (pt i) (pt j) hs0 hs1 hz0 hz1 hM1
      have hb_each (R : ℝ) (hRp : 0 < R) (hR1 : R ≤ 1)
          (hD : ‖pairInt R i j‖ ≤ C_dir * Real.log (1 + 8 * Real.pi * R * (Y : ℝ)) * (Y : ℝ) *
            (|(pt i).im| + |(pt j).im|) ^ (-1 / 3 : ℝ)) :
          ‖pairInt R i j‖ ≤ C_dir * (Y : ℝ) ^ (935 / 1000 : ℝ) := by
        refine hD.trans ?_
        calc
          C_dir * Real.log (1 + 8 * Real.pi * R * (Y : ℝ)) * (Y : ℝ) * (|(pt i).im| + |(pt j).im|) ^ (-1 / 3 : ℝ)
            ≤ C_dir * (Y : ℝ) ^ (1 / 1000 : ℝ) * (Y : ℝ) * (Y : ℝ) ^ (-199 / 3000 : ℝ) := by
              have hln0 : 0 ≤ Real.log (1 + 8 * Real.pi * R * (Y : ℝ)) :=
                Real.log_nonneg (by linarith [show 0 < 8 * Real.pi * R * (Y : ℝ) by positivity])
              gcongr; exact hlog_R R hRp hR1
          _ = C_dir * (Y : ℝ) ^ (1 / 1000 + 1 + (-199 / 3000) : ℝ) := by
              rw [mul_assoc C_dir, mul_assoc C_dir]
              congr 1
              conv_lhs => rw [mul_assoc, mul_comm (Y : ℝ), ← mul_assoc]
              rw [← Real.rpow_add hYp]
              conv_lhs => rhs; rw [← Real.rpow_one (Y : ℝ)]
              rw [← Real.rpow_add hYp]; ring_nf
          _ ≤ C_dir * (Y : ℝ) ^ (935 / 1000 : ℝ) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)) hCd.le
      have h1' := hb_each R₁ hR₁_pos (hR₁_le_R₂.trans hR₂_le) hb1
      have h2' := hb_each R₂ hR₂_pos hR₂_le hb2
      calc
        ‖pairInt R₂ i j - pairInt R₁ i j‖ ≤ ‖pairInt R₂ i j‖ + ‖pairInt R₁ i j‖ := norm_sub_le _ _
        _ ≤ 2 * C_dir * (Y : ℝ) ^ (935 / 1000 : ℝ) := by linarith
        _ ≤ (8 * C_tail + 4 * C_dir + 1) * (Y : ℝ) ^ (935 / 1000 : ℝ) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity); linarith
  calc
    ‖∑ i ∈ S, ∑ j ∈ S, c i * c j * (pairInt R₂ i j - pairInt R₁ i j)‖
      ≤ ∑ i ∈ S, ∑ j ∈ S, ‖c i * c j * (pairInt R₂ i j - pairInt R₁ i j)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, (8 * C_tail + 4 * C_dir + 1) * (Y : ℝ) ^ (935 / 1000 : ℝ) := by
        refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
        rw [norm_mul, norm_mul]
        have hcc : ‖c i‖ * ‖c j‖ ≤ 1 := by
          have := mul_le_mul (hc_le i hi) (hc_le j hj) (norm_nonneg _) zero_le_one
          simpa using this
        calc
          ‖c i‖ * ‖c j‖ * ‖pairInt R₂ i j - pairInt R₁ i j‖
            ≤ 1 * ‖pairInt R₂ i j - pairInt R₁ i j‖ :=
              mul_le_mul_of_nonneg_right hcc (norm_nonneg _)
          _ = ‖pairInt R₂ i j - pairInt R₁ i j‖ := one_mul _
          _ ≤ _ := hpair_bound i hi j hj
    _ = (S.card : ℝ) ^ 2 * ((8 * C_tail + 4 * C_dir + 1) * (Y : ℝ) ^ (935 / 1000 : ℝ)) := by
        simp [sq]; ring
    _ ≤ (C_nz * (Y : ℝ) ^ (17 / 1000 : ℝ)) ^ 2 *
          ((8 * C_tail + 4 * C_dir + 1) * (Y : ℝ) ^ (935 / 1000 : ℝ)) := by gcongr
    _ = C_ann * ((Y : ℝ) ^ (17 / 1000 : ℝ)) ^ 2 * (Y : ℝ) ^ (935 / 1000 : ℝ) := by
        dsimp [C_ann]; ring
    _ = C_ann * (Y : ℝ) ^ (969 / 1000 : ℝ) := by
        rw [mul_assoc, ← Real.rpow_mul_natCast hYp.le, ← Real.rpow_add hYp]; norm_num
    _ ≤ C_ann * (Y : ℝ) ^ (97 / 100 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)) (by positivity)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1200000 in
/-- Pointwise bound on `maskedCoeff (W_low Y) (fun t => (S_near_glob Y t) ^ 2) m` for `m ≤ 4 * Y`. -/
theorem eventually_W_low_S_near_sq_pointwise [GoldbachMajorCutoff] :
    ∀ᶠ Y : ℕ in atTop, ∀ m : ℕ, m ≤ 4 * Y →
      ‖maskedCoeff (W_low Y) (fun t => (S_near_glob Y t) ^ 2) m‖ ≤ (Y : ℝ) ^ (98 / 100 : ℝ) := by
  obtain ⟨C_ann, hCann, hAnn⟩ := eventually_near_arc_annulus_bound
  filter_upwards [hAnn, eventually_beaumont_pow_geom, eventually_powScale_bounds,
      eventually_pow_le_rpow (c := C_ann) (a := (971 / 1000 : ℝ)) (b := (98 / 100 : ℝ)) hCann (by norm_num),
      eventually_ge_atTop (2 ^ 200 : ℕ)] with Y hAnn hg hgpow hdom hY
  intro m hm
  have hY0 : 0 < Y := by omega
  have hYp : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY0
  have hY1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY0
  obtain ⟨hP1, hPlow, hPup, _, _⟩ := chosen_cutoff_bounds (X := Y) (by omega)
  have hQ_le : (lowQ Y : ℝ) ≤ (Y : ℝ) ^ (1 / 2000 : ℝ) := by
    unfold lowQ
    calc
      ((powScale Y ^ 1000 : ℕ) : ℝ) = (powScale Y : ℝ) ^ 1000 := by push_cast; rfl
      _ ≤ ((Y : ℝ) ^ (1 / 2000000 : ℝ)) ^ 1000 := pow_le_pow_left₀ (by positivity) hgpow.2.1 1000
      _ = (Y : ℝ) ^ (1 / 2000 : ℝ) := by rw [← Real.rpow_mul_natCast hYp.le]; norm_num
  have hRapp_pos : 0 < appR Y := by
    have : 0 < lowQ Y := pow_pos (by omega : 0 < powScale Y) 1000
    have := hg.2.2.2.2.2.2.2.1; omega
  have hR₂_pos : 0 < lowRad Y := by unfold lowRad; positivity
  have hR₂_up : lowRad Y ≤ 8 * (Y : ℝ) ^ (-499 / 1000 : ℝ) := by
    unfold lowRad
    have hwin_lo : (1 / 2 : ℝ) * (Y : ℝ) ^ (1 / 2 : ℝ) ≤ (winLen Y : ℝ) := by
      have hsq := Nat.lt_succ_sqrt' Y
      have hr : (Y : ℝ) ^ (1 / 2 : ℝ) < (winLen Y : ℝ) + 1 := by
        rw [← Real.sqrt_eq_rpow]
        exact (Real.sqrt_lt' (by positivity)).mpr (by exact_mod_cast hsq)
      have hY4 : (4 : ℝ) ≤ (Y : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]; exact Real.le_sqrt_of_sq_le (by exact_mod_cast (by omega : 16 ≤ Y))
      linarith
    have hg2000 : (powScale Y : ℝ) ^ 2000 ≤ (Y : ℝ) ^ (1 / 1000 : ℝ) := by
      calc
        _ ≤ ((Y : ℝ) ^ (1 / 2000000 : ℝ)) ^ 2000 := pow_le_pow_left₀ (by positivity) hgpow.2.1 2000
        _ = (Y : ℝ) ^ (1 / 1000 : ℝ) := by rw [← Real.rpow_mul_natCast hYp.le]; norm_num
    have hRlo : (1 / 4 : ℝ) * (Y : ℝ) ^ (499 / 1000 : ℝ) ≤ (appR Y : ℝ) := by
      have h1 := hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hgpos : (0 : ℝ) < (powScale Y : ℝ) := by exact_mod_cast (by omega : 0 < powScale Y)
      refine le_trans ?_ h1
      rw [le_div_iff₀ (mul_pos (two_pos : (0 : ℝ) < 2) (pow_pos hgpos 2000))]
      calc
        (1 / 4 : ℝ) * (Y : ℝ) ^ (499 / 1000 : ℝ) * (2 * (powScale Y : ℝ) ^ 2000)
          = (1 / 2 : ℝ) * (Y : ℝ) ^ (499 / 1000 : ℝ) * (powScale Y : ℝ) ^ 2000 := by ring
        _ ≤ (1 / 2 : ℝ) * (Y : ℝ) ^ (499 / 1000 : ℝ) * (Y : ℝ) ^ (1 / 1000 : ℝ) :=
            mul_le_mul_of_nonneg_left hg2000 (by positivity)
        _ = (1 / 2 : ℝ) * (Y : ℝ) ^ (1 / 2 : ℝ) := by
            rw [mul_assoc, ← Real.rpow_add hYp]; norm_num
        _ ≤ (winLen Y : ℝ) := hwin_lo
    rw [div_le_iff₀ (by exact_mod_cast hRapp_pos)]
    calc
      (2 : ℝ) = (8 * (Y : ℝ) ^ (-499 / 1000 : ℝ)) * ((1 / 4 : ℝ) * (Y : ℝ) ^ (499 / 1000 : ℝ)) := by
        have : (Y : ℝ) ^ (-499 / 1000 : ℝ) * (Y : ℝ) ^ (499 / 1000 : ℝ) = 1 := by
          rw [← Real.rpow_add hYp]; norm_num
        linear_combination 2 * this.symm
      _ ≤ (8 * (Y : ℝ) ^ (-499 / 1000 : ℝ)) * (appR Y : ℝ) :=
        mul_le_mul_of_nonneg_left hRlo (by positivity)
  have hQ_lt_P : lowQ Y ≤ cutoff Y := by
    have h4Y : (Y : ℝ) ^ (1 / 5 : ℝ) ≤ (cutoff Y : ℝ) :=
      (Real.rpow_le_rpow hYp.le (by push_cast; linarith) (by norm_num)).trans hPlow
    exact_mod_cast (hQ_le.trans ((Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)).trans h4Y))
  have hsep_low : 3 * lowRad Y < 1 / ((lowQ Y : ℝ) ^ 2) := by
    have hY_big : (24 : ℝ) < (Y : ℝ) ^ (498 / 1000 : ℝ) := by
      have h2200 : (2 : ℝ) ^ 200 ≤ (Y : ℝ) := by exact_mod_cast hY
      calc
        (24 : ℝ) < ((2 : ℝ) ^ 200) ^ (498 / 1000 : ℝ) := by
          rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]
          push_cast
          rw [show (200 : ℝ) * (498 / 1000 : ℝ) = 996 / 10 by norm_num]
          have h5 : (2 : ℝ) ^ (5 : ℝ) ≤ (2 : ℝ) ^ (996 / 10 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          norm_num at h5; linarith
        _ ≤ (Y : ℝ) ^ (498 / 1000 : ℝ) := Real.rpow_le_rpow (by positivity) h2200 (by norm_num)
    have hQ2 : (lowQ Y : ℝ) ^ 2 ≤ (Y : ℝ) ^ (1 / 1000 : ℝ) := by
      calc _ ≤ ((Y : ℝ) ^ (1 / 2000 : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hQ_le 2
        _ = (Y : ℝ) ^ (1 / 1000 : ℝ) := by rw [← Real.rpow_mul_natCast hYp.le]; norm_num
    have hQpos : (0 : ℝ) < (lowQ Y : ℝ) ^ 2 := by
      have : 0 < lowQ Y := pow_pos (by omega : 0 < powScale Y) 1000
      positivity
    rw [lt_div_iff₀ hQpos]
    calc
      3 * lowRad Y * (lowQ Y : ℝ) ^ 2
        ≤ 3 * (8 * (Y : ℝ) ^ (-499 / 1000 : ℝ)) * (Y : ℝ) ^ (1 / 1000 : ℝ) := by gcongr
      _ = 24 * (Y : ℝ) ^ (-498 / 1000 : ℝ) := by
          rw [show 3 * (8 * (Y : ℝ) ^ (-499 / 1000 : ℝ)) * (Y : ℝ) ^ (1 / 1000 : ℝ) =
            24 * ((Y : ℝ) ^ (-499 / 1000 : ℝ) * (Y : ℝ) ^ (1 / 1000 : ℝ)) by ring,
            ← Real.rpow_add hYp]; norm_num
      _ < (Y : ℝ) ^ (498 / 1000 : ℝ) * (Y : ℝ) ^ (-498 / 1000 : ℝ) :=
          mul_lt_mul_of_pos_right hY_big (Real.rpow_pos_of_pos hYp _)
      _ = 1 := by rw [← Real.rpow_add hYp]; norm_num
  have hsep_maj : ∀ q a q' a' : ℕ, 1 ≤ q → q ≤ lowQ Y → a.Coprime q →
      1 ≤ q' → q' ≤ cutoff Y → a'.Coprime q' → (q, a) ≠ (q', a') →
      lowRad Y + GoldbachWeightedMajorResidual.arcRadius Y q' < |(a : ℝ) / q - (a' : ℝ) / q'| := by
    intro q a q' a' hq1 hqQ hc hq'1 hq'P hc' hne
    have hdist : 1 / ((lowQ Y : ℝ) * (cutoff Y : ℝ)) ≤ |(a : ℝ) / q - (a' : ℝ) / q'| := by
      have hq1p : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
      have hq2p : (0 : ℝ) < q' := by exact_mod_cast (by omega : 0 < q')
      have hne_z : (a : ℤ) * q' - (a' : ℤ) * q ≠ 0 := by
        intro h0
        have heq_n : a * q' = a' * q := by exact_mod_cast sub_eq_zero.mp h0
        have hqq : q = q' := Nat.dvd_antisymm
          (hc.symm.dvd_of_dvd_mul_left ⟨a', by linarith⟩)
          (hc'.symm.dvd_of_dvd_mul_left ⟨a, by linarith⟩)
        subst hqq
        exact hne (by rw [Nat.eq_of_mul_eq_mul_right (by omega : 0 < q) heq_n])
      have habs : (1 : ℝ) ≤ |(a : ℝ) * q' - (a' : ℝ) * q| := by
        exact_mod_cast Int.one_le_abs hne_z
      have hsub : (a : ℝ) / q - (a' : ℝ) / q' = ((a : ℝ) * q' - (a' : ℝ) * q) / ((q : ℝ) * q') := by
        field_simp [hq1p.ne', hq2p.ne']
      rw [hsub, abs_div, abs_of_pos (mul_pos hq1p hq2p)]
      calc
        1 / ((lowQ Y : ℝ) * (cutoff Y : ℝ)) ≤ 1 / ((q : ℝ) * q') := by
          apply one_div_le_one_div_of_le (mul_pos hq1p hq2p)
          exact mul_le_mul (by exact_mod_cast hqQ) (by exact_mod_cast hq'P) hq2p.le (by positivity)
        _ ≤ |(a : ℝ) * q' - (a' : ℝ) * q| / ((q : ℝ) * q') :=
          div_le_div_of_nonneg_right habs (mul_pos hq1p hq2p).le
    refine lt_of_lt_of_le ?_ hdist
    have hP_up : (cutoff Y : ℝ) ≤ 4 * (Y : ℝ) ^ (41 / 200 : ℝ) := by
      refine hPup.trans ?_
      push_cast; rw [Real.mul_rpow (by norm_num) hYp.le]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)) (by positivity)
    have hR1_up : GoldbachWeightedMajorResidual.arcRadius Y q' ≤ (Y : ℝ) ^ (-499 / 1000 : ℝ) := by
      unfold GoldbachWeightedMajorResidual.arcRadius
      have hq'1R : (1 : ℝ) ≤ q' := by exact_mod_cast hq'1
      calc
        (cutoff Y : ℝ) / ((q' : ℝ) * ((4 * Y : ℕ) : ℝ))
          ≤ (4 * (Y : ℝ) ^ (41 / 200 : ℝ)) / (1 * (4 * (Y : ℝ))) := by
            push_cast; exact div_le_div₀ (by positivity) hP_up (by positivity) (by gcongr)
        _ = (Y : ℝ) ^ (-159 / 200 : ℝ) := by
            rw [one_mul, mul_div_mul_left _ _ (by norm_num : (4 : ℝ) ≠ 0),
              ← Real.rpow_sub_one hYp.ne']; norm_num
        _ ≤ (Y : ℝ) ^ (-499 / 1000 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
    have hQP_pos : (0 : ℝ) < (lowQ Y : ℝ) * (cutoff Y : ℝ) := by
      have : 0 < lowQ Y := pow_pos (by omega : 0 < powScale Y) 1000
      have : 0 < cutoff Y := hP1
      positivity
    rw [lt_div_iff₀ hQP_pos]
    have hY_big : (36 : ℝ) < (Y : ℝ) ^ (2935 / 10000 : ℝ) := by
      have h2200 : (2 : ℝ) ^ 200 ≤ (Y : ℝ) := by exact_mod_cast hY
      calc
        (36 : ℝ) < ((2 : ℝ) ^ 200) ^ (2935 / 10000 : ℝ) := by
          rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]
          push_cast
          rw [show (200 : ℝ) * (2935 / 10000 : ℝ) = 587 / 10 by norm_num]
          have h6 : (2 : ℝ) ^ (6 : ℝ) ≤ (2 : ℝ) ^ (587 / 10 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          norm_num at h6; linarith
        _ ≤ (Y : ℝ) ^ (2935 / 10000 : ℝ) := Real.rpow_le_rpow (by positivity) h2200 (by norm_num)
    calc
      (lowRad Y + GoldbachWeightedMajorResidual.arcRadius Y q') * ((lowQ Y : ℝ) * (cutoff Y : ℝ))
        ≤ (9 * (Y : ℝ) ^ (-499 / 1000 : ℝ)) * ((Y : ℝ) ^ (1 / 2000 : ℝ) * (4 * (Y : ℝ) ^ (41 / 200 : ℝ))) := by
          apply mul_le_mul (by linarith) (mul_le_mul hQ_le hP_up (by positivity) (by positivity))
            (by positivity) (by positivity)
      _ = 36 * (Y : ℝ) ^ (-2935 / 10000 : ℝ) := by
          have : (Y : ℝ) ^ (-499 / 1000 : ℝ) * ((Y : ℝ) ^ (1 / 2000 : ℝ) * (Y : ℝ) ^ (41 / 200 : ℝ)) =
              (Y : ℝ) ^ (-2935 / 10000 : ℝ) := by
            rw [← Real.rpow_add hYp, ← Real.rpow_add hYp]; norm_num
          linear_combination 36 * this
      _ < (Y : ℝ) ^ (2935 / 10000 : ℝ) * (Y : ℝ) ^ (-2935 / 10000 : ℝ) :=
          mul_lt_mul_of_pos_right hY_big (Real.rpow_pos_of_pos hYp _)
      _ = 1 := by rw [← Real.rpow_add hYp]; norm_num
  -- Now express `maskedCoeff (W_low Y) (S_near_glob Y ^ 2) m` as a finite sum over `1 ≤ q ≤ lowQ Y`, `a ∈ range q`, `a.Coprime q`
  let F : ℝ → ℂ := fun t => (S_near_glob Y t) ^ 2 * wave (-(m : ℝ) * t)
  have hF_cont : Continuous F := by
    refine ((S_near_glob_continuous hY0).pow 2).mul ?_
    unfold wave; fun_prop
  have hmask_eq : maskedCoeff (W_low Y) (fun t => (S_near_glob Y t) ^ 2) m =
      ∫ t in W_low Y ∩ Set.Icc (0 : ℝ) 1, F t := by
    unfold maskedCoeff
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      ← integral_Icc_eq_integral_Ioc, setIntegral_indicator (W_low_measurable Y), Set.inter_comm]
    refine setIntegral_congr_fun ((W_low_measurable Y).inter measurableSet_Icc) fun t _ => ?_
    dsimp [F]; rw [GoldbachBeaumontLocalBessel.conj_wave]; rfl
  let piece (q a : ℕ) : Set ℝ := W_low Y ∩ lowArc Y q a ∩ Set.Icc (0 : ℝ) 1
  have hpiece_meas (q a : ℕ) : MeasurableSet (piece q a) :=
    ((W_low_measurable Y).inter measurableSet_Icc).inter measurableSet_Icc
  have hpiece_eq (q a : ℕ) (hq1 : 1 ≤ q) (hqQ : q ≤ lowQ Y) (haq : a ≤ q) (hc : a.Coprime q) :
      piece q a = (lowArc Y q a \ Set.Icc ((a : ℝ) / q - GoldbachWeightedMajorResidual.arcRadius Y q)
        ((a : ℝ) / q + GoldbachWeightedMajorResidual.arcRadius Y q)) ∩ Set.Icc (0 : ℝ) 1 := by
    ext t
    simp only [piece, W_low, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_diff,
      GoldbachWeightedMajorResidual.arcRadius, GoldbachNarrowMajor.arcs, Set.mem_setOf_eq,
      Set.mem_Icc]
    constructor
    · rintro ⟨⟨⟨hnotM, _⟩, htA⟩, ht01⟩
      refine ⟨⟨htA, fun htR => hnotM ?_⟩, ht01⟩
      refine ⟨q, a, hq1, hqQ.trans hQ_lt_P, haq, hc, ?_⟩
      exact abs_le.mpr ⟨by linarith [htR.1], by linarith [htR.2]⟩
    · rintro ⟨⟨htA, hnotR⟩, ht01⟩
      refine ⟨⟨⟨fun hM => ?_, ?_⟩, htA⟩, ht01⟩
      · obtain ⟨q', a', hq'1, hq'P, ha'q', hc', hdist'⟩ := hM
        by_cases heq : (q, a) = (q', a')
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          exact hnotR ⟨by linarith [(abs_le.mp hdist').1], by linarith [(abs_le.mp hdist').2]⟩
        · have hsep' := hsep_maj q a q' a' hq1 hqQ hc hq'1 hq'P hc' heq
          unfold GoldbachWeightedMajorResidual.arcRadius at hsep'
          have htri : |(a : ℝ) / q - (a' : ℝ) / q'| ≤ |t - (a : ℝ) / q| + |t - (a' : ℝ) / q'| := by
            have := abs_sub_le ((a : ℝ) / q) t ((a' : ℝ) / q')
            rwa [abs_sub_comm ((a : ℝ) / q) t] at this
          have htA' : |t - (a : ℝ) / q| ≤ lowRad Y := abs_le.mpr ⟨by linarith [htA.1], by linarith [htA.2]⟩
          linarith
      · exact Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hq1, hqQ⟩)
          (Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hc⟩) htA)
  let pairs := (Finset.Icc 1 (lowQ Y)).biUnion fun q =>
    ((Finset.range (q + 1)).filter (fun a => a.Coprime q)).image (fun a => (q, a))
  have hunion : W_low Y ∩ Set.Icc (0 : ℝ) 1 = ⋃ p ∈ pairs, piece p.1 p.2 := by
    ext t
    simp only [Set.mem_iUnion, pairs, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
      Finset.mem_range, Finset.mem_Icc, piece, W_low, U_low, Set.mem_inter_iff, Set.mem_compl_iff]
    constructor
    · rintro ⟨⟨hnotM, q, hq, a, ha, htA⟩, ht01⟩
      exact ⟨(q, a), ⟨q, hq, a, ha, rfl⟩, ⟨⟨⟨hnotM, q, hq, a, ha, htA⟩, htA⟩, ht01⟩⟩
    · rintro ⟨p, _, ⟨⟨hW, _⟩, ht01⟩⟩
      exact ⟨hW, ht01⟩
  have hdisj_pairs : (pairs : Set (ℕ × ℕ)).PairwiseDisjoint fun p => piece p.1 p.2 := by
    intro p₁ hp₁ p₂ hp₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro t ht₁ ht₂
    simp only [pairs, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
      Finset.mem_range, Finset.mem_Icc] at hp₁ hp₂
    obtain ⟨q₁, hq₁, a₁, ⟨_, hc₁⟩, rfl⟩ := hp₁
    obtain ⟨q₂, hq₂, a₂, ⟨_, hc₂⟩, rfl⟩ := hp₂
    have hdist := reduced_frac_sep hq₁.1 hq₁.2 hc₁ hq₂.1 hq₂.2 hc₂ hne
    have h1 : |t - (a₁ : ℝ) / q₁| ≤ lowRad Y := abs_le.mpr ⟨by linarith [ht₁.1.2.1], by linarith [ht₁.1.2.2]⟩
    have h2 : |t - (a₂ : ℝ) / q₂| ≤ lowRad Y := abs_le.mpr ⟨by linarith [ht₂.1.2.1], by linarith [ht₂.1.2.2]⟩
    have htri : |(a₁ : ℝ) / q₁ - (a₂ : ℝ) / q₂| ≤ |t - (a₁ : ℝ) / q₁| + |t - (a₂ : ℝ) / q₂| := by
      have := abs_sub_le ((a₁ : ℝ) / q₁) t ((a₂ : ℝ) / q₂)
      rwa [abs_sub_comm ((a₁ : ℝ) / q₁) t] at this
    linarith
  have hF_int (p : ℕ × ℕ) : IntegrableOn F (piece p.1 p.2) :=
    (hF_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.inter_subset_right
  have hsum_pieces : (∫ t in W_low Y ∩ Set.Icc (0 : ℝ) 1, F t) =
      ∑ q ∈ Finset.Icc 1 (lowQ Y),
        ∑ a ∈ (Finset.range (q + 1)).filter (fun a => a.Coprime q), ∫ t in piece q a, F t := by
    rw [hunion, integral_biUnion_finset pairs (fun p _ => hpiece_meas p.1 p.2) hdisj_pairs
      (fun p _ => hF_int p)]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_image fun _ _ _ _ h => (Prod.mk.inj h).2]
    · intro q₁ _ q₂ _ hqne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp₁ hp₂
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp₁
      obtain ⟨_, _, h⟩ := Finset.mem_image.mp hp₂
      exact hqne (Prod.mk.inj h).1.symm
  -- Split `q = 1` vs `2 ≤ q ≤ lowQ Y`, and bound each `q`-term by `C_ann * Y^(97/100)` per `a ∈ range q`
  have hq1_in : 1 ∈ Finset.Icc 1 (lowQ Y) :=
    Finset.mem_Icc.mpr ⟨le_rfl, pow_pos (by omega : 0 < powScale Y) 1000⟩
  have hinner_ge2 (q a : ℕ) (hq2 : 2 ≤ q) (hqQ : q ≤ lowQ Y) (haq : a ≤ q) (hc : a.Coprime q) :
      ‖∫ t in piece q a, F t‖ ≤ C_ann * (Y : ℝ) ^ (97 / 100 : ℝ) := by
    have ha_pos : 1 ≤ a := by
      by_contra h; push_neg at h; obtain rfl : a = 0 := by omega
      simp at hc; omega
    have ha_lt : a < q := by
      by_contra h
      have heq : a = q := by omega
      subst heq
      have : a = 1 := by simpa using hc
      omega
    have hlow_sub : lowArc Y q a ⊆ Set.Icc (0 : ℝ) 1 := by
      intro t ht
      have hqR : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
      have hQ1R : (lowQ Y : ℝ) ≤ (lowQ Y : ℝ) ^ 2 :=
        le_self_pow₀ (by exact_mod_cast (pow_pos (by omega : 0 < powScale Y) 1000 : 1 ≤ lowQ Y)) (by decide)
      have hR_lt : lowRad Y < 1 / (q : ℝ) := by
        have h1 : 1 / ((lowQ Y : ℝ) ^ 2) ≤ 1 / (q : ℝ) :=
          one_div_le_one_div_of_le hqR ((by exact_mod_cast hqQ : (q : ℝ) ≤ lowQ Y).trans hQ1R)
        linarith
      have hlo : 1 / (q : ℝ) ≤ (a : ℝ) / q := div_le_div_of_nonneg_right (by exact_mod_cast ha_pos) hqR.le
      have hhi : (a : ℝ) / q ≤ 1 - 1 / (q : ℝ) := by
        rw [le_sub_iff_add_le, ← add_div, div_le_one hqR]
        exact_mod_cast (by omega : a + 1 ≤ q)
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [hpiece_eq q a (by omega) hqQ haq hc,
      Set.inter_eq_left.mpr (Set.diff_subset.trans hlow_sub)]
    let R₁ := GoldbachWeightedMajorResidual.arcRadius Y q
    let R₂ := lowRad Y
    have hR₁_le_R₂ : R₁ ≤ R₂ := by
      -- R₁ ≤ Y^(-79/100) ≤ Y^(-1/2) ≤ R₂
      have hP_up : (cutoff Y : ℝ) ≤ 4 * (Y : ℝ) ^ (41 / 200 : ℝ) := by
        refine hPup.trans ?_; push_cast; rw [Real.mul_rpow (by norm_num) hYp.le]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)) (by positivity)
      have h1 : R₁ ≤ (Y : ℝ) ^ (-159 / 200 : ℝ) := by
        dsimp [R₁, GoldbachWeightedMajorResidual.arcRadius]
        have hq1R : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
        calc _ ≤ (4 * (Y : ℝ) ^ (41 / 200 : ℝ)) / (1 * (4 * (Y : ℝ))) := by
              push_cast; exact div_le_div₀ (by positivity) hP_up (by positivity) (by gcongr)
          _ = (Y : ℝ) ^ (-159 / 200 : ℝ) := by
              rw [one_mul, mul_div_mul_left _ _ (by norm_num : (4 : ℝ) ≠ 0),
                ← Real.rpow_sub_one hYp.ne']; norm_num
      have h2 : (Y : ℝ) ^ (-1 / 2 : ℝ) ≤ R₂ := by
        dsimp [R₂, lowRad]
        have hle : (appR Y : ℝ) ≤ (Y : ℝ) ^ (1 / 2 : ℝ) := by
          have h1' : appR Y ≤ winLen Y := hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          have h2' : (winLen Y : ℝ) ≤ (Y : ℝ) ^ (1 / 2 : ℝ) := by
            rw [← Real.sqrt_eq_rpow]; exact Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' Y)
          exact (Nat.cast_le.mpr h1').trans h2'
        calc (Y : ℝ) ^ (-1 / 2 : ℝ) = 1 / (Y : ℝ) ^ (1 / 2 : ℝ) := by
              rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hYp.le, ← one_div]
          _ ≤ 2 / (appR Y : ℝ) := div_le_div₀ (by positivity) (by norm_num) (by exact_mod_cast hRapp_pos) hle
      exact h1.trans ((Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)).trans h2)
    have hsub_R : Set.Icc ((a : ℝ) / q - R₁) ((a : ℝ) / q + R₁) ⊆ Set.Icc ((a : ℝ) / q - R₂) ((a : ℝ) / q + R₂) :=
      Set.Icc_subset_Icc (by linarith) (by linarith)
    change ‖∫ t in Set.Icc ((a : ℝ) / q - R₂) ((a : ℝ) / q + R₂) \ Set.Icc ((a : ℝ) / q - R₁) ((a : ℝ) / q + R₁), F t‖ ≤ _
    rw [setIntegral_sdiff measurableSet_Icc
      (hF_cont.continuousOn.integrableOn_compact isCompact_Icc) hsub_R]
    have htr (R : ℝ) (hR : R ≤ R₂) :
        (∫ t in Set.Icc ((a : ℝ) / q - R) ((a : ℝ) / q + R), F t) =
          wave (-(m : ℝ) * ((a : ℝ) / q)) *
            ∫ β in Set.Icc (-R) R, (S_near_arc Y q a β) ^ 2 * wave (-(m : ℝ) * β) := by
      have hcongr : (∫ t in Set.Icc ((a : ℝ) / q - R) ((a : ℝ) / q + R), F t) =
          ∫ t in Set.Icc ((a : ℝ) / q - R) ((a : ℝ) / q + R),
            wave (-(m : ℝ) * ((a : ℝ) / q)) *
              ((S_near_arc Y q a (t - (a : ℝ) / q)) ^ 2 * wave (-(m : ℝ) * (t - (a : ℝ) / q))) := by
        refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
        have htA : t ∈ lowArc Y q a := ⟨by linarith [ht.1], by linarith [ht.2]⟩
        dsimp [F]
        rw [S_near_glob_eq_on_lowArc hR₂_pos hsep_low (by omega) hqQ haq hc htA]
        have hw : wave (-(m : ℝ) * t) = wave (-(m : ℝ) * ((a : ℝ) / q)) * wave (-(m : ℝ) * (t - (a : ℝ) / q)) := by
          unfold wave; rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [hw]; ring
      rw [hcongr, integral_const_mul]
      apply congrArg (wave (-(m : ℝ) * ((a : ℝ) / q)) * ·)
      by_cases hR0 : 0 ≤ R
      · rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (by linarith : (a : ℝ) / q - R ≤ (a : ℝ) / q + R),
          ← intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
        have hcomp := intervalIntegral.integral_comp_sub_right
          (fun β => (S_near_arc Y q a β) ^ 2 * wave (-(m : ℝ) * β)) ((a : ℝ) / q)
          (a := (a : ℝ) / q - R) (b := (a : ℝ) / q + R)
        simpa only [sub_sub_cancel_left, add_sub_cancel_left] using hcomp
      · have he1 : Set.Icc ((a : ℝ) / q - R) ((a : ℝ) / q + R) = ∅ :=
          Set.Icc_eq_empty (by linarith)
        have he2 : Set.Icc (-R) R = ∅ := Set.Icc_eq_empty (by linarith)
        rw [he1, he2]; simp
    rw [htr R₂ le_rfl, htr R₁ hR₁_le_R₂, ← mul_sub, norm_mul]
    have hw1 : ‖wave (-(m : ℝ) * ((a : ℝ) / q))‖ = 1 := by
      unfold wave; exact Complex.norm_exp_ofReal_mul_I _
    rw [hw1, one_mul]
    exact hAnn q a m (by omega) hqQ hm
  have hinner_q1 :
      ‖∑ a ∈ (Finset.range (1 + 1)).filter (fun a => a.Coprime 1), ∫ t in piece 1 a, F t‖ ≤
        C_ann * (Y : ℝ) ^ (97 / 100 : ℝ) := by
    have hfilt : (Finset.range (1 + 1)).filter (fun a => a.Coprime 1) = {0, 1} := by decide
    rw [hfilt, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
    let R₁ := GoldbachWeightedMajorResidual.arcRadius Y 1
    let R₂ := lowRad Y
    have hR₁_pos : 0 < R₁ := by
      dsimp [R₁, GoldbachWeightedMajorResidual.arcRadius]
      have : (0 : ℝ) < (cutoff Y : ℝ) := by exact_mod_cast hP1
      positivity
    have hR₁_le_R₂ : R₁ ≤ R₂ := by
      have hP_up : (cutoff Y : ℝ) ≤ 4 * (Y : ℝ) ^ (41 / 200 : ℝ) := by
        refine hPup.trans ?_; push_cast; rw [Real.mul_rpow (by norm_num) hYp.le]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)) (by positivity)
      have h1 : R₁ ≤ (Y : ℝ) ^ (-159 / 200 : ℝ) := by
        dsimp [R₁, GoldbachWeightedMajorResidual.arcRadius]
        calc _ ≤ (4 * (Y : ℝ) ^ (41 / 200 : ℝ)) / (1 * (4 * (Y : ℝ))) := by
              push_cast; exact div_le_div₀ (by positivity) hP_up (by positivity) le_rfl
          _ = (Y : ℝ) ^ (-159 / 200 : ℝ) := by
              rw [one_mul, mul_div_mul_left _ _ (by norm_num : (4 : ℝ) ≠ 0),
                ← Real.rpow_sub_one hYp.ne']; norm_num
      have h2 : (Y : ℝ) ^ (-1 / 2 : ℝ) ≤ R₂ := by
        dsimp [R₂, lowRad]
        have hle : (appR Y : ℝ) ≤ (Y : ℝ) ^ (1 / 2 : ℝ) := by
          have h1' : appR Y ≤ winLen Y := hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          have h2' : (winLen Y : ℝ) ≤ (Y : ℝ) ^ (1 / 2 : ℝ) := by
            rw [← Real.sqrt_eq_rpow]; exact Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' Y)
          exact (Nat.cast_le.mpr h1').trans h2'
        calc (Y : ℝ) ^ (-1 / 2 : ℝ) = 1 / (Y : ℝ) ^ (1 / 2 : ℝ) := by
              rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hYp.le, ← one_div]
          _ ≤ 2 / (appR Y : ℝ) := div_le_div₀ (by positivity) (by norm_num) (by exact_mod_cast hRapp_pos) hle
      exact h1.trans ((Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)).trans h2)
    have hR₂_half : R₂ < 1 / 2 := by
      have : (1 : ℝ) / ((lowQ Y : ℝ) ^ 2) ≤ 1 := by
        apply div_le_one_of_le₀ _ (by positivity)
        have : 1 ≤ lowQ Y := pow_pos (by omega : 0 < powScale Y) 1000
        have : (1 : ℝ) ≤ (lowQ Y : ℝ) := by exact_mod_cast this
        nlinarith
      linarith
    have hQ1_ge : 1 ≤ lowQ Y := pow_pos (by omega : 0 < powScale Y) 1000
    have hp0 : piece 1 0 = Set.Ioc R₁ R₂ := by
      rw [hpiece_eq 1 0 le_rfl hQ1_ge (by omega) (by decide)]
      ext t; simp only [lowArc, Nat.cast_zero, Nat.cast_one, zero_div, zero_sub, zero_add,
        Set.mem_inter_iff, Set.mem_diff, Set.mem_Icc, Set.mem_Ioc]
      constructor
      · rintro ⟨⟨⟨_, ht2⟩, hnot⟩, ht0, _⟩
        exact ⟨by by_contra! h; exact hnot ⟨by linarith, h⟩, ht2⟩
      · rintro ⟨ht1, ht2⟩
        exact ⟨⟨⟨by linarith, ht2⟩, fun h => by linarith [h.2]⟩, by linarith, by linarith⟩
    have hp1 : piece 1 1 = Set.Ico (1 - R₂) (1 - R₁) := by
      rw [hpiece_eq 1 1 le_rfl hQ1_ge le_rfl (by decide)]
      ext t; simp only [lowArc, Nat.cast_one, div_one,
        Set.mem_inter_iff, Set.mem_diff, Set.mem_Icc, Set.mem_Ico]
      constructor
      · rintro ⟨⟨⟨ht1, _⟩, hnot⟩, _, ht1'⟩
        exact ⟨ht1, by by_contra! h; exact hnot ⟨h, by linarith⟩⟩
      · rintro ⟨ht1, ht2⟩
        exact ⟨⟨⟨ht1, by linarith⟩, fun h => by linarith [h.1]⟩, by linarith, by linarith⟩
    let G (β : ℝ) : ℂ := (S_near_arc Y 1 0 β) ^ 2 * wave (-(m : ℝ) * β)
    have hG_cont : Continuous G := by
      refine ((S_near_arc_continuous hY0 1 0).pow 2).mul ?_; unfold wave; fun_prop
    have hS1_eq (β : ℝ) : S_near_arc Y 1 1 β = S_near_arc Y 1 0 β := by
      unfold S_near_arc; simp
    have hi0 : (∫ t in piece 1 0, F t) = ∫ β in R₁..R₂, G β := by
      rw [hp0, ← intervalIntegral.integral_of_le hR₁_le_R₂]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hR₁_le_R₂] at ht
      have htA : t ∈ lowArc Y 1 0 := by
        unfold lowArc; simp only [Nat.cast_zero, Nat.cast_one, zero_div, zero_sub, zero_add]
        exact ⟨by linarith [ht.1], ht.2⟩
      dsimp [F, G]
      have hs := S_near_glob_eq_on_lowArc hR₂_pos hsep_low le_rfl hQ1_ge (by omega) (by decide) htA
      simp only [Nat.cast_zero, Nat.cast_one, zero_div, sub_zero] at hs
      rw [hs]
    have hi1 : (∫ t in piece 1 1, F t) = ∫ β in (-R₂)..(-R₁), G β := by
      rw [hp1, integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : 1 - R₂ ≤ 1 - R₁)]
      have hcongr : (∫ t in (1 - R₂)..(1 - R₁), F t) = ∫ t in (1 - R₂)..(1 - R₁), G (t - 1) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [Set.uIcc_of_le (by linarith : 1 - R₂ ≤ 1 - R₁)] at ht
        have htA : t ∈ lowArc Y 1 1 := by
          unfold lowArc; simp only [Nat.cast_one, div_one]
          exact ⟨ht.1, by linarith [ht.2]⟩
        dsimp [F, G]
        have hs := S_near_glob_eq_on_lowArc hR₂_pos hsep_low le_rfl hQ1_ge le_rfl (by decide) htA
        simp only [Nat.cast_one, div_one] at hs
        rw [hs, hS1_eq]
        have hw : wave (-(m : ℝ) * t) = wave (-(m : ℝ) * (t - 1)) := by
          unfold wave
          have he : (((2 * Real.pi * (-(m : ℝ) * t) : ℝ) : ℂ) * I) =
              (((2 * Real.pi * (-(m : ℝ) * (t - 1)) : ℝ) : ℂ) * I) +
              (((-(m : ℤ) : ℤ) : ℂ) * (2 * Real.pi * I)) := by
            push_cast; ring
          rw [he, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
        rw [hw]
      rw [hcongr]
      have hcomp := intervalIntegral.integral_comp_sub_right G (1 : ℝ) (a := 1 - R₂) (b := 1 - R₁)
      simpa only [sub_sub_cancel_left] using hcomp
    have hcomb : (∫ t in piece 1 0, F t) + (∫ t in piece 1 1, F t) =
        (∫ β in Set.Icc (-R₂) R₂, G β) - (∫ β in Set.Icc (-R₁) R₁, G β) := by
      rw [hi0, hi1, integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith : -R₂ ≤ R₂),
        ← intervalIntegral.integral_of_le (by linarith : -R₁ ≤ R₁)]
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hG_cont.intervalIntegrable (μ := volume) (-R₂) (-R₁))
        (hG_cont.intervalIntegrable (μ := volume) (-R₁) R₁)
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (hG_cont.intervalIntegrable (μ := volume) (-R₂) R₁)
        (hG_cont.intervalIntegrable (μ := volume) R₁ R₂)
      linear_combination h1 + h2
    rw [hcomb]
    exact hAnn 1 0 m le_rfl hQ1_ge hm
  rw [hmask_eq, hsum_pieces]
  have hQ_sum : ‖∑ q ∈ Finset.Icc 1 (lowQ Y),
      ∑ a ∈ (Finset.range (q + 1)).filter (fun a => a.Coprime q), ∫ t in piece q a, F t‖ ≤
      ((lowQ Y : ℝ) ^ 2) * (C_ann * (Y : ℝ) ^ (97 / 100 : ℝ)) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ q ∈ Finset.Icc 1 (lowQ Y),
          ‖∑ a ∈ (Finset.range (q + 1)).filter (fun a => a.Coprime q), ∫ t in piece q a, F t‖
        ≤ ∑ q ∈ Finset.Icc 1 (lowQ Y), (q : ℝ) * (C_ann * (Y : ℝ) ^ (97 / 100 : ℝ)) := by
          refine Finset.sum_le_sum fun q hq => ?_
          have hqm := Finset.mem_Icc.mp hq
          by_cases hq1 : q = 1
          · subst hq1; simpa using hinner_q1
          · have hq2 : 2 ≤ q := by omega
            refine (norm_sum_le _ _).trans ?_
            have hle_sum : (∑ a ∈ (Finset.range (q + 1)).filter (fun a => a.Coprime q),
                ‖∫ t in piece q a, F t‖) ≤
                (((Finset.range (q + 1)).filter (fun a => a.Coprime q)).card : ℝ) *
                  (C_ann * (Y : ℝ) ^ (97 / 100 : ℝ)) := by
              calc
                _ ≤ ∑ _a ∈ (Finset.range (q + 1)).filter (fun a => a.Coprime q),
                      C_ann * (Y : ℝ) ^ (97 / 100 : ℝ) :=
                  Finset.sum_le_sum fun a ha =>
                    hinner_ge2 q a hq2 hqm.2 (Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp ha).1))
                      (Finset.mem_filter.mp ha).2
                _ = _ := by simp
            refine hle_sum.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
            have hsub : (Finset.range (q + 1)).filter (fun a => a.Coprime q) ⊆ Finset.range q := by
              intro a ha
              have hlt := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
              have hc := (Finset.mem_filter.mp ha).2
              refine Finset.mem_range.mpr ?_
              by_contra! hge
              have : a = q := by omega
              subst this; simp at hc; omega
            have hc_le : ((Finset.range (q + 1)).filter (fun a => a.Coprime q)).card ≤ q := by
              simpa using Finset.card_le_card hsub
            exact_mod_cast hc_le
      _ ≤ ∑ _q ∈ Finset.Icc 1 (lowQ Y), (lowQ Y : ℝ) * (C_ann * (Y : ℝ) ^ (97 / 100 : ℝ)) := by
          refine Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast (Finset.mem_Icc.mp hq).2
      _ = ((Finset.Icc 1 (lowQ Y)).card : ℝ) * ((lowQ Y : ℝ) * (C_ann * (Y : ℝ) ^ (97 / 100 : ℝ))) := by
          simp
      _ = ((lowQ Y : ℝ) ^ 2) * (C_ann * (Y : ℝ) ^ (97 / 100 : ℝ)) := by
          rw [Nat.card_Icc]; simp only [Nat.add_sub_cancel]; ring
  refine hQ_sum.trans ?_
  have hQ2 : (lowQ Y : ℝ) ^ 2 ≤ (Y : ℝ) ^ (1 / 1000 : ℝ) := by
    calc _ ≤ ((Y : ℝ) ^ (1 / 2000 : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hQ_le 2
      _ = (Y : ℝ) ^ (1 / 1000 : ℝ) := by rw [← Real.rpow_mul_natCast hYp.le]; norm_num
  calc
    ((lowQ Y : ℝ) ^ 2) * (C_ann * (Y : ℝ) ^ (97 / 100 : ℝ))
      ≤ (Y : ℝ) ^ (1 / 1000 : ℝ) * (C_ann * (Y : ℝ) ^ (97 / 100 : ℝ)) := by gcongr
    _ = C_ann * (Y : ℝ) ^ (971 / 1000 : ℝ) := by
        rw [mul_comm _ (C_ann * _), mul_assoc, ← Real.rpow_add hYp]; norm_num
    _ ≤ (Y : ℝ) ^ (98 / 100 : ℝ) := hdom

end Part4A

/-! ### Part 4B: Low-arc remainder L2 power saving and masked window Bessel -/

section Part4B

open GoldbachWeightedException GoldbachSignedPairs GoldbachSmoothWindow GoldbachSmoothMellin
open GoldbachTwistedMellin GoldbachBeaumontLocalBessel
open GoldbachPolynomialMinor205 (wave)
open scoped ComplexConjugate

/-! #### Part 4B.1: Finite-group Parseval and character orthogonality -/

private lemma norm_energy_of_columns {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] (K : A → B → ℂ) (D : A → ℝ)
    (hK : ∀ r s : A, (∑ b : B, conj (K r b) * K s b) =
      if r = s then (D r : ℂ) else 0) (f : A → ℂ) :
    (∑ b : B, ‖∑ r : A, f r * K r b‖ ^ 2) =
      ∑ r : A, D r * ‖f r‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.conj_mul']
  calc
    _ = ∑ b : B, ∑ r : A, ∑ s : A, conj (f r) * f s * (conj (K r b) * K s b) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
      ring
    _ = ∑ r : A, ∑ s : A, conj (f r) * f s * (∑ b : B, conj (K r b) * K s b) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = _ := by
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [hK, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      ring

private lemma additive_energy {q : ℕ} [NeZero q] (f : ZMod q → ℂ) :
    (∑ a : ZMod q, ‖∑ r : ZMod q, f r * ZMod.stdAddChar (a * r)‖ ^ 2) =
      (q : ℝ) * ∑ r : ZMod q, ‖f r‖ ^ 2 := by
  rw [Finset.mul_sum]
  apply norm_energy_of_columns (fun r a => ZMod.stdAddChar (a * r)) (fun _ => (q : ℝ))
  intro r s
  have hc (z : ZMod q) : conj (ZMod.stdAddChar z) = ZMod.stdAddChar (-z) := by
    rw [AddChar.map_neg_eq_inv]
    exact (Complex.inv_eq_conj (by simp [ZMod.stdAddChar_apply])).symm
  simp only [hc, ← AddChar.map_add_eq_mul, ← mul_neg, ← mul_add]
  by_cases h : r = s
  · simp [h, ZMod.card]
  · rw [if_neg h]
    have hne : -r + s ≠ 0 := by
      simpa only [sub_eq_add_neg, add_comm] using (sub_ne_zero.mpr (fun he : s = r => h he.symm) : s - r ≠ 0)
    calc
      _ = ∑ a : ZMod q, ZMod.stdAddChar ((-r + s) * a) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [mul_comm]
      _ = 0 := AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q hne)

private lemma char_conj_of_unit {q : ℕ} (χ : DirichletCharacter ℂ q) {r : ZMod q}
    (hr : IsUnit r) : conj (χ r) = χ r⁻¹ := by
  have hχr : χ r ≠ 0 := (hr.map χ).ne_zero
  have hi : χ r⁻¹ = (χ r)⁻¹ := by
    calc
      _ = χ r⁻¹ * (χ r * (χ r)⁻¹) := by rw [mul_inv_cancel₀ hχr, mul_one]
      _ = _ := by rw [← mul_assoc, ← map_mul, ZMod.inv_mul_of_unit r hr, map_one, one_mul]
  exact (MulChar.star_apply' χ r).trans ((MulChar.inv_apply_eq_inv' χ r).trans hi.symm)

private lemma multiplicative_energy {q : ℕ} [NeZero q] (f : ZMod q → ℂ) :
    (∑ χ : DirichletCharacter ℂ q, ‖∑ r : ZMod q, f r * χ r‖ ^ 2) =
      (q.totient : ℝ) * ∑ r ∈ (Finset.univ : Finset (ZMod q)).filter IsUnit, ‖f r‖ ^ 2 := by
  rw [Finset.sum_filter, Finset.mul_sum]
  have hParseval := norm_energy_of_columns (fun r (χ : DirichletCharacter ℂ q) => χ r)
    (fun r : ZMod q => if IsUnit r then (q.totient : ℝ) else 0)
    (f := f) (by
      intro r s
      by_cases hr : IsUnit r
      · simp only [char_conj_of_unit _ hr, if_pos hr, Complex.ofReal_natCast]
        exact DirichletCharacter.sum_char_inv_mul_char_eq ℂ hr s
      · simp [hr, MulChar.map_nonunit _ hr])
  rw [hParseval]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hr : IsUnit r <;> simp [hr]

private lemma sum_units_mul_char {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    (∑ r : ZMod q, if IsUnit r then χ r else 0) = if χ = 1 then (q.totient : ℂ) else 0 := by
  have heq : (∑ r : ZMod q, if IsUnit r then χ r else 0) = ∑ r : ZMod q, χ r := by
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : IsUnit r
    · simp [hr]
    · simp [hr, MulChar.map_nonunit χ hr]
  rw [heq]
  by_cases hχ : χ = 1
  · subst hχ
    rw [if_pos rfl, MulChar.sum_one_eq_card_units]
    rw [← ZMod.card_units_eq_totient q]
  · rw [if_neg hχ]
    exact MulChar.sum_eq_zero_of_ne_one hχ

private lemma sum_units_char_inv_mul_char {q : ℕ} [NeZero q]
    (ψ χ : DirichletCharacter ℂ q) :
    (∑ r : ZMod q, if IsUnit r then ψ⁻¹ r * χ r else 0) =
      if ψ = χ then (q.totient : ℂ) else 0 := by
  have heq : (∑ r : ZMod q, if IsUnit r then ψ⁻¹ r * χ r else 0) =
      ∑ r : ZMod q, if IsUnit r then (ψ⁻¹ * χ) r else 0 :=
    Finset.sum_congr rfl fun r _ => by simp [MulChar.mul_apply]
  rw [heq, sum_units_mul_char (ψ⁻¹ * χ)]
  have hiff : ψ⁻¹ * χ = 1 ↔ ψ = χ := by
    constructor
    · intro h; calc ψ = ψ * (ψ⁻¹ * χ) := by rw [h, mul_one]
        _ = (ψ * ψ⁻¹) * χ := (mul_assoc _ _ _).symm
        _ = χ := by rw [mul_inv_cancel, one_mul]
    · rintro rfl; exact inv_mul_cancel ψ
  by_cases h : ψ = χ
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (mt hiff.mp h), if_neg h]

/-! #### Part 4B.2: `Ve` Lipschitz, telescoping, and `wHat` vs `wDisc` discretization -/

private lemma hasDerivAt_ofReal_cpow_div {t : ℝ} (ht : 0 < t) {s : ℂ} (hs : s ≠ 0) :
    HasDerivAt (fun x : ℝ => ((x : ℂ) ^ s) / s) ((t : ℂ) ^ (s - 1)) t := by
  have hlog : HasDerivAt (fun x : ℝ => (Real.log x : ℂ)) ((t : ℂ)⁻¹) t := by
    simpa [Complex.ofReal_inv] using (Real.hasDerivAt_log ht.ne').ofReal_comp
  have hexp : HasDerivAt (fun x : ℝ => Complex.exp (s * (Real.log x : ℂ)))
      (Complex.exp (s * (Real.log t : ℂ)) * (s * (t : ℂ)⁻¹)) t := by
    simpa [mul_comm] using (hlog.const_mul s).cexp
  have hdiv : HasDerivAt (fun x : ℝ => Complex.exp (s * (Real.log x : ℂ)) / s)
      ((Complex.exp (s * (Real.log t : ℂ)) * (s * (t : ℂ)⁻¹)) / s) t :=
    hexp.div_const s
  have heq : (fun x : ℝ => Complex.exp (s * (Real.log x : ℂ)) / s) =ᶠ[𝓝 t]
      (fun x : ℝ => ((x : ℂ) ^ s) / s) := by
    filter_upwards [Ioi_mem_nhds ht] with x hx
    have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (show 0 < x from hx).ne'
    rw [Complex.cpow_def_of_ne_zero hxc, ← Complex.ofReal_log (show 0 ≤ x from (show 0 < x from hx).le), mul_comm]
  have hd_eq : (Complex.exp (s * (Real.log t : ℂ)) * (s * (t : ℂ)⁻¹)) / s = (t : ℂ) ^ (s - 1) := by
    have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    rw [show Complex.exp (s * (Real.log t : ℂ)) * (s * (t : ℂ)⁻¹) / s =
        Complex.exp (s * (Real.log t : ℂ)) * (t : ℂ)⁻¹ by field_simp [hs],
      Complex.cpow_sub _ _ htc, Complex.cpow_one, div_eq_mul_inv,
      Complex.cpow_def_of_ne_zero htc, ← Complex.ofReal_log ht.le, mul_comm (Real.log t : ℂ) s]
  rw [hd_eq] at hdiv
  exact hdiv.congr_of_eventuallyEq heq.symm

private lemma norm_cpow_sub_div_le {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {s : ℂ} (hs1 : s.re ≤ 1) (hs0 : s ≠ 0) :
    ‖(((a : ℝ) : ℂ) ^ s - ((b : ℝ) : ℂ) ^ s) / s‖ ≤ |a - b| := by
  let f : ℝ → ℂ := fun x => ((x : ℂ) ^ s) / s
  have hdiff : ∀ x ∈ Set.Ici (1 : ℝ), DifferentiableWithinAt ℝ f (Set.Ici 1) x := fun x hx =>
    (hasDerivAt_ofReal_cpow_div (lt_of_lt_of_le zero_lt_one hx) hs0).differentiableAt.differentiableWithinAt
  have hderiv : ∀ x ∈ Set.Ici (1 : ℝ), ‖derivWithin f (Set.Ici 1) x‖ ≤ 1 := by
    intro x hx
    have hxp : 0 < x := lt_of_lt_of_le zero_lt_one hx
    have hda := hasDerivAt_ofReal_cpow_div hxp hs0
    have huniq : UniqueDiffWithinAt ℝ (Set.Ici (1 : ℝ)) x := uniqueDiffOn_Ici 1 x hx
    rw [hda.hasDerivWithinAt.derivWithin huniq]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hxp]
    exact Real.rpow_le_one_of_one_le_of_nonpos hx (by simp; linarith)
  have h := Convex.norm_image_sub_le_of_norm_derivWithin_le hdiff hderiv
    (convex_Ici 1) hb ha
  have hsub : f a - f b = (((a : ℝ) : ℂ) ^ s - ((b : ℝ) : ℂ) ^ s) / s := by dsimp [f]; ring
  rw [hsub, one_mul, Real.norm_eq_abs] at h
  exact h

private lemma Ve_lip {u y h : ℝ} (hu : 1 ≤ u) (hy : 1 ≤ y) (hh : 0 ≤ h)
    {s : ℂ} (hs1 : s.re ≤ 1) (hs0 : s ≠ 0) :
    ‖V1e.Ve u h s - V1e.Ve y h s‖ ≤ 2 * |u - y| := by
  have heq : V1e.Ve u h s - V1e.Ve y h s =
      ((((u + h : ℝ) : ℂ) ^ s - ((y + h : ℝ) : ℂ) ^ s) / s) -
      ((((u : ℝ) : ℂ) ^ s - ((y : ℝ) : ℂ) ^ s) / s) := by
    unfold V1e.Ve; ring
  rw [heq]
  have h1 := norm_cpow_sub_div_le (by linarith : 1 ≤ u + h) (by linarith : 1 ≤ y + h) hs1 hs0
  have h2 := norm_cpow_sub_div_le hu hy hs1 hs0
  have h3 : |(u + h) - (y + h)| = |u - y| := by ring_nf
  rw [h3] at h1
  exact (norm_sub_le _ _).trans (by linarith)

private lemma Ve_step_norm_le {k : ℕ} (hk : 2 ≤ k) {s : ℂ} (hs1 : s.re ≤ 1) (hs0 : s ≠ 0) :
    ‖V1e.Ve ((k - 1 : ℕ) : ℝ) 1 s‖ ≤ 1 := by
  have h1 : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k - 1)
  have h2 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hadd : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast (by omega : k - 1 + 1 = k)
  unfold V1e.Ve
  rw [hadd]
  refine (norm_cpow_sub_div_le h2 h1 hs1 hs0).trans_eq ?_
  rw [show (k : ℝ) - ((k - 1 : ℕ) : ℝ) = 1 by linarith, abs_one]

private lemma sum_Ve_step (m h : ℕ) {s : ℂ} :
    (∑ k ∈ Finset.Ioc m (m + h), V1e.Ve ((k - 1 : ℕ) : ℝ) 1 s) = V1e.Ve (m : ℝ) (h : ℝ) s := by
  induction h with
  | zero =>
    simp [V1e.Ve]
  | succ h ih =>
    have hsplit : Finset.Ioc m (m + (h + 1)) = insert (m + h + 1) (Finset.Ioc m (m + h)) := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hnot : m + h + 1 ∉ Finset.Ioc m (m + h) := by simp only [Finset.mem_Ioc]; omega
    rw [hsplit, Finset.sum_insert hnot, ih]
    unfold V1e.Ve
    have h1 : (((m + h + 1 - 1 : ℕ) : ℝ) : ℂ) = ((m + h : ℝ) : ℂ) := by
      have : m + h + 1 - 1 = m + h := by omega
      rw [this]; push_cast; rfl
    have h2 : (((m + h + 1 - 1 : ℕ) : ℝ) + 1) = ((m : ℝ) + ((h + 1 : ℕ) : ℝ)) := by
      have : m + h + 1 - 1 = m + h := by omega
      rw [this]; push_cast; ring
    have h3 : ((m : ℝ) + (h : ℝ)) = ((m + h : ℝ)) := by ring
    rw [h2, h1, h3]
    ring

private lemma integral_cpow_step {k : ℕ} (hk : 2 ≤ k) {s : ℂ} (hs0 : s ≠ 0) :
    (∫ t in ((k - 1 : ℕ) : ℝ)..(k : ℝ), (t : ℂ) ^ (s - 1)) = V1e.Ve ((k - 1 : ℕ) : ℝ) 1 s := by
  have hle : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : k - 1 ≤ k)
  have hpos : ∀ t ∈ Set.uIcc ((k - 1 : ℕ) : ℝ) (k : ℝ), 0 < t := by
    intro t ht
    rw [Set.uIcc_of_le hle] at ht
    have h1 : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k - 1)
    linarith [ht.1]
  have hderiv : ∀ t ∈ Set.uIcc ((k - 1 : ℕ) : ℝ) (k : ℝ),
      HasDerivAt (fun x : ℝ => ((x : ℂ) ^ s) / s) ((t : ℂ) ^ (s - 1)) t :=
    fun t ht => hasDerivAt_ofReal_cpow_div (hpos t ht) hs0
  have hcont : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (s - 1)) (Set.uIcc ((k - 1 : ℕ) : ℝ) (k : ℝ)) := by
    intro t ht
    exact (Complex.continuousAt_ofReal_cpow_const t (s - 1) (Or.inr (hpos t ht).ne')).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have hadd : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast (by omega : k - 1 + 1 = k)
  unfold V1e.Ve
  rw [hadd]
  ring

private lemma norm_wave_sub_le (β x y : ℝ) :
    ‖wave (x * β) - wave (y * β)‖ ≤ 2 * Real.pi * |β| * |x - y| := by
  let f : ℝ → ℂ := fun t => wave (t * β)
  let c : ℂ := ((2 * Real.pi * β : ℝ) : ℂ) * I
  have hderiv (t : ℝ) : HasDerivAt f (c * f t) t := by
    have h1 : HasDerivAt (fun u : ℝ => ((2 * Real.pi * (u * β) : ℝ) : ℂ) * I) c t := by
      have hr : HasDerivAt (fun u : ℝ => 2 * Real.pi * (u * β)) (2 * Real.pi * β) t := by
        simpa [mul_assoc, mul_comm, mul_left_comm] using
          ((hasDerivAt_id t).mul_const β).const_mul (2 * Real.pi)
      simpa [c] using hr.ofReal_comp.mul_const I
    simpa [f, wave, mul_comm] using h1.cexp
  have hbound (t : ℝ) : ‖deriv f t‖ ≤ 2 * Real.pi * |β| := by
    rw [(hderiv t).deriv, norm_mul]
    have hf1 : ‖f t‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have hc : ‖c‖ = 2 * Real.pi * |β| := by
      dsimp [c]
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    rw [hf1, mul_one, hc]
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (fun t _ => (hderiv t).differentiableAt)
    (fun t _ => hbound t) convex_univ (Set.mem_univ y) (Set.mem_univ x)
  simpa [f, Real.dist_eq] using h

/-- Discrete Mellin sum matching `wHat Y s β`. -/
noncomputable def wDisc (Y : ℕ) (s : ℂ) (β : ℝ) : ℂ :=
  ∑ k ∈ Finset.Ioc Y (2 * Y - 1),
    (scaledWeight (Y : ℝ) (k : ℝ) : ℂ) * V1e.Ve ((k - 1 : ℕ) : ℝ) 1 s * wave ((k : ℝ) * β)

private lemma norm_wHat_sub_wDisc_le [GoldbachMajorCutoff] :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ Y : ℕ, 2 ≤ Y → ∀ s : ℂ, s.re ≤ 1 → s ≠ 0 → ∀ β : ℝ,
      ‖wHat Y s β - wDisc Y s β‖ ≤ K + 2 * Real.pi * (Y : ℝ) * |β| := by
  obtain ⟨K, hK, hLip⟩ := scaledWeight_lip
  refine ⟨K, hK, ?_⟩
  intro Y hY s hs1 hs0 β
  have hYp : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  have hw2Y : scaledWeight (Y : ℝ) ((2 * Y : ℕ) : ℝ) = 0 := by
    unfold scaledWeight
    apply GoldbachSmoothWindow.weight_zero (Or.inr ?_)
    push_cast
    rw [mul_div_cancel_right₀ _ hYp.ne']
    norm_num
  have hwDisc_eq : wDisc Y s β =
      ∑ k ∈ Finset.Ioc Y (2 * Y),
        (scaledWeight (Y : ℝ) (k : ℝ) : ℂ) * V1e.Ve ((k - 1 : ℕ) : ℝ) 1 s * wave ((k : ℝ) * β) := by
    unfold wDisc
    have hsplit : Finset.Ioc Y (2 * Y) = insert (2 * Y) (Finset.Ioc Y (2 * Y - 1)) := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hnot : 2 * Y ∉ Finset.Ioc Y (2 * Y - 1) := by simp only [Finset.mem_Ioc]; omega
    rw [hsplit, Finset.sum_insert hnot, hw2Y, Complex.ofReal_zero, zero_mul, zero_mul, zero_add]
  let g (t : ℝ) : ℂ := (scaledWeight (Y : ℝ) t : ℂ) * wave (t * β) * (t : ℂ) ^ (s - 1)
  have hwHat_eq : wHat Y s β = ∫ t in (Y : ℝ)..((2 * Y : ℕ) : ℝ), g t := by
    unfold wHat smoothTransform GoldbachTwistedMellin.density GoldbachTwistedMellin.phase g wave
    push_cast
    refine intervalIntegral.integral_congr fun t _ => ?_
    push_cast; ring_nf
  have hg_cont : ContinuousOn g (Set.Icc (Y : ℝ) ((2 * Y : ℕ) : ℝ)) := by
    have hW : Continuous (scaledWeight (Y : ℝ)) :=
      (GoldbachSmoothWindow.weight_smooth (n := 1)).continuous.comp (continuous_id.div_const _)
    have hwave : Continuous (fun t : ℝ => wave (t * β)) := by unfold wave; fun_prop
    refine ((Complex.continuous_ofReal.comp hW).mul hwave).continuousOn.mul ?_
    intro t ht
    have htp : 0 < t := lt_of_lt_of_le hYp ht.1
    exact (Complex.continuousAt_ofReal_cpow_const t (s - 1) (Or.inr htp.ne')).continuousWithinAt
  have hsum_int : (∫ t in (Y : ℝ)..((2 * Y : ℕ) : ℝ), g t) =
      ∑ k ∈ Finset.Ioc Y (2 * Y), ∫ t in ((k - 1 : ℕ) : ℝ)..(k : ℝ), g t := by
    have hbi : (∑ k ∈ Finset.Ioc Y (2 * Y), ∫ t in ((k - 1 : ℕ) : ℝ)..(k : ℝ), g t) =
        ∑ j ∈ Finset.range Y, ∫ t in (((Y + j : ℕ) : ℝ))..(((Y + (j + 1) : ℕ) : ℝ)), g t := by
      refine Finset.sum_bij (fun k _ => k - 1 - Y) ?_ ?_ ?_ ?_
      · intro k hk; have := Finset.mem_Ioc.mp hk; exact Finset.mem_range.mpr (by omega)
      · intro k₁ hk₁ k₂ hk₂ heq
        have := Finset.mem_Ioc.mp hk₁; have := Finset.mem_Ioc.mp hk₂; omega
      · intro j hj
        have := Finset.mem_range.mp hj
        exact ⟨Y + j + 1, Finset.mem_Ioc.mpr (by omega), by omega⟩
      · intro k hk
        have := Finset.mem_Ioc.mp hk
        have ha : Y + (k - 1 - Y) = k - 1 := by omega
        have hb : Y + (k - 1 - Y + 1) = k := by omega
        rw [ha, hb]
    rw [hbi]
    have hadj := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (f := g) (a := fun j => ((Y + j : ℕ) : ℝ)) (n := Y) (by
        intro j hj
        refine (hg_cont.mono (Set.Icc_subset_Icc
          (by exact_mod_cast (by omega : Y ≤ Y + j))
          (by exact_mod_cast (by omega : Y + (j + 1) ≤ 2 * Y)))).intervalIntegrable_of_Icc
          (by exact_mod_cast (by omega : Y + j ≤ Y + (j + 1))))
    simpa only [add_zero, show Y + Y = 2 * Y by omega] using hadj.symm
  rw [hwHat_eq, hsum_int, hwDisc_eq, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    ∑ k ∈ Finset.Ioc Y (2 * Y),
        ‖(∫ t in ((k - 1 : ℕ) : ℝ)..(k : ℝ), g t) -
          (scaledWeight (Y : ℝ) (k : ℝ) : ℂ) * V1e.Ve ((k - 1 : ℕ) : ℝ) 1 s * wave ((k : ℝ) * β)‖
      ≤ ∑ _k ∈ Finset.Ioc Y (2 * Y), (K / (Y : ℝ) + 2 * Real.pi * |β|) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hkm := Finset.mem_Ioc.mp hk
        have hk2 : 2 ≤ k := by omega
        have hle : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : k - 1 ≤ k)
        have hconst : (scaledWeight (Y : ℝ) (k : ℝ) : ℂ) * V1e.Ve ((k - 1 : ℕ) : ℝ) 1 s * wave ((k : ℝ) * β) =
            ∫ t in ((k - 1 : ℕ) : ℝ)..(k : ℝ),
              ((scaledWeight (Y : ℝ) (k : ℝ) : ℂ) * wave ((k : ℝ) * β)) * (t : ℂ) ^ (s - 1) := by
          rw [intervalIntegral.integral_const_mul, integral_cpow_step hk2 hs0]; ring
        rw [hconst]
        have hint1 : IntervalIntegrable g volume ((k - 1 : ℕ) : ℝ) (k : ℝ) :=
          (hg_cont.mono (Set.Icc_subset_Icc
            (by exact_mod_cast (by omega : Y ≤ k - 1))
            (by exact_mod_cast hkm.2))).intervalIntegrable_of_Icc hle
        have hint2 : IntervalIntegrable (fun t : ℝ =>
            ((scaledWeight (Y : ℝ) (k : ℝ) : ℂ) * wave ((k : ℝ) * β)) * (t : ℂ) ^ (s - 1))
            volume ((k - 1 : ℕ) : ℝ) (k : ℝ) := by
          have hc : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (s - 1)) (Set.Icc ((k - 1 : ℕ) : ℝ) (k : ℝ)) := by
            intro t ht
            have htp : 0 < t := lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < k - 1)) ht.1
            exact (Complex.continuousAt_ofReal_cpow_const t (s - 1) (Or.inr htp.ne')).continuousWithinAt
          exact (continuousOn_const.mul hc).intervalIntegrable_of_Icc hle
        rw [← intervalIntegral.integral_sub hint1 hint2]
        have hlen : |(k : ℝ) - ((k - 1 : ℕ) : ℝ)| = 1 := by
          have : (k : ℝ) - ((k - 1 : ℕ) : ℝ) = 1 := by
            have h1 : k - 1 + 1 = k := by omega
            have h1R : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast h1
            linarith
          rw [this, abs_one]
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := K / (Y : ℝ) + 2 * Real.pi * |β|)
          fun t ht => ?_).trans_eq (by rw [hlen, mul_one])
        rw [Set.uIoc_of_le hle] at ht
        have hdist : |t - (k : ℝ)| ≤ 1 := by
          have h1R : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast (by omega : k - 1 + 1 = k)
          rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
        have htp : 0 < t := lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < k - 1)) ht.1.le
        have ht1 : 1 ≤ t := le_trans (by exact_mod_cast (by omega : 1 ≤ k - 1)) ht.1.le
        have hcpow : ‖(t : ℂ) ^ (s - 1)‖ ≤ 1 := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos htp]
          exact Real.rpow_le_one_of_one_le_of_nonpos ht1 (by simp; linarith)
        have hsub : g t - (scaledWeight (Y : ℝ) (k : ℝ) : ℂ) * wave ((k : ℝ) * β) * (t : ℂ) ^ (s - 1) =
            (((scaledWeight (Y : ℝ) t - scaledWeight (Y : ℝ) (k : ℝ) : ℝ) : ℂ) * wave (t * β) +
             (scaledWeight (Y : ℝ) (k : ℝ) : ℂ) * (wave (t * β) - wave ((k : ℝ) * β))) * (t : ℂ) ^ (s - 1) := by
          dsimp [g]; push_cast; ring
        rw [hsub, norm_mul]
        refine (mul_le_of_le_one_right (norm_nonneg _) hcpow).trans ?_
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        have hw1 : ‖wave (t * β)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
        have hwk : |scaledWeight (Y : ℝ) (k : ℝ)| ≤ 1 := by
          obtain ⟨hl, hu⟩ := weight_range ((k : ℝ) / (Y : ℝ))
          rw [scaledWeight, abs_of_nonneg hl]; exact hu
        have h1' : |scaledWeight (Y : ℝ) t - scaledWeight (Y : ℝ) (k : ℝ)| ≤ K / (Y : ℝ) :=
          (hLip hYp t (k : ℝ)).trans (by
            simpa only [mul_one] using mul_le_mul_of_nonneg_left hdist (by positivity : 0 ≤ K / (Y : ℝ)))
        have h2' : ‖wave (t * β) - wave ((k : ℝ) * β)‖ ≤ 2 * Real.pi * |β| :=
          (norm_wave_sub_le β t (k : ℝ)).trans (by
            simpa only [mul_one] using mul_le_mul_of_nonneg_left hdist (by positivity : 0 ≤ 2 * Real.pi * |β|))
        rw [hw1, mul_one]
        exact add_le_add h1' (by
          calc |scaledWeight (Y : ℝ) (k : ℝ)| * ‖wave (t * β) - wave ((k : ℝ) * β)‖
              ≤ 1 * (2 * Real.pi * |β|) := mul_le_mul hwk h2' (norm_nonneg _) zero_le_one
            _ = 2 * Real.pi * |β| := one_mul _)
    _ = ((Finset.Ioc Y (2 * Y)).card : ℝ) * (K / (Y : ℝ) + 2 * Real.pi * |β|) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (Y : ℝ) * (K / (Y : ℝ) + 2 * Real.pi * |β|) := by
        rw [Nat.card_Ioc, show 2 * Y - Y = Y by omega]
    _ = K + 2 * Real.pi * (Y : ℝ) * |β| := by field_simp [hYp.ne']

/-! #### Part 4B.3: Fixed-`δ_gap` bulk zero and high-ordinate near-1 zero `L²` bounds -/

private lemma min_mul_max_eq {η T : ℝ} (hη : 0 < η) (hT : 0 < T) :
    min η (1 / T) * max 1 (η * T) = η := by
  by_cases h : η ≤ 1 / T
  · rw [min_eq_left h, max_eq_left ((le_div_iff₀ hT).mp h), mul_one]
  · push Not at h
    have hge : 1 ≤ η * T := by
      have := (div_lt_iff₀ hT).mp h
      linarith
    rw [min_eq_right h.le, max_eq_right hge]
    field_simp [hT.ne']

set_option maxHeartbeats 1600000 in
/-- Fixed-`δ_gap = 1/100` bulk character zero mean square over `[X, 2X]`. -/
private theorem bulk_char_zero_L2 :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : ℕ), 1 ≤ Q → ∀ (K : ℕ) (X h : ℝ),
      Real.exp 1 ≤ X → 0 < h → h ≤ X →
      (Q : ℝ) ^ 2 / (h / X) ≤ X ^ (5 / 9 : ℝ) →
      Real.log ((Q : ℝ) * (2 : ℝ) ^ (K + 1)) ≤ 2 * Real.log X →
      ∀ F : Finset OAI.Ostmann.PrimitiveComplexCharacter, (∀ χ ∈ F, χ.modulus ≤ Q) →
      (∑ χ ∈ F, ∫ y in X..2 * X,
        ‖∑ i ∈ ((OAI.Ostmann.V1 χ).V14 ((2 : ℝ) ^ (K + 1))).filter
            (fun i => ((OAI.Ostmann.V1 χ).zeros i).re ≤ 1 - δ_gap),
          V1e.Ve y h ((OAI.Ostmann.V1 χ).zeros i)‖ ^ 2) ≤
        C * h ^ 2 * X * (Real.log X) ^ 20 * X ^ (-1 / 300 : ℝ) := by
  obtain ⟨C1, hC1, hVwf⟩ := Vmn.Thin_Vwf
  let D_mean : ℝ := 41600 / Real.log (14 / 13)
  let D_cnt : ℝ := 32 / Real.log (14 / 13)
  have hlog14 : 0 < Real.log (14 / 13 : ℝ) := Real.log_pos (by norm_num)
  have hDm : 0 < D_mean := by dsimp [D_mean]; positivity
  have hDc : 0 < D_cnt := by dsimp [D_cnt]; positivity
  let C_w : ℝ := 2 ^ 14 * C1 + 8 * D_cnt
  have hCw : 0 < C_w := by dsimp [C_w]; positivity
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C_tot : ℝ := (2 / Real.log 2) ^ 2 * (64 * D_mean * C_w)
  refine ⟨C_tot, by positivity, ?_⟩
  intro Q hQ K X h hXe hh hhX hscale hlog F hF
  have hXp : 0 < X := (Real.exp_pos 1).trans_le hXe
  have hX1 : 1 ≤ X := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hXe
  have hL1 : 1 ≤ Real.log X := by
    have := Real.log_le_log (Real.exp_pos 1) hXe
    simpa only [Real.log_exp] using this
  have hLp : 0 < Real.log X := by linarith
  have hQR : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hQp : (0 : ℝ) < (Q : ℝ) := by linarith
  let η : ℝ := h / X
  have hη : 0 < η := div_pos hh hXp
  -- Helper: weight bound for any `T ≥ 2` with `log(Q*T) ≤ 2*log X`
  have hweight (T : ℝ) (hT : 2 ≤ T) (hlogT : Real.log ((Q : ℝ) * T) ≤ 2 * Real.log X) :
      (∑ χ ∈ F, ∑ i ∈ ((OAI.Ostmann.V1 χ).V14 T).filter
          (fun i => 0 ≤ ((OAI.Ostmann.V1 χ).zeros i).re ∧
            ((OAI.Ostmann.V1 χ).zeros i).re ≤ 1 - δ_gap),
          X ^ (2 * ((OAI.Ostmann.V1 χ).zeros i).re - 2)) ≤
        C_w * (Real.log X) ^ 14 * (max 1 (η * T)) ^ 2 * X ^ (-1 / 300 : ℝ) := by
    have hsplit := Finset.sum_le_sum (s := F) fun χ _ =>
      ThinWeights.split_card_bound ((OAI.Ostmann.V1 χ).V14 T)
        (fun i => ((OAI.Ostmann.V1 χ).zeros i).re) (1 - δ_gap) X hX1
    rw [Finset.sum_add_distrib, ← Finset.sum_div] at hsplit
    have hright : (∑ χ ∈ F, ∑ i ∈ ((OAI.Ostmann.V1 χ).V14 T).filter
          (fun i => 1 / 2 ≤ ((OAI.Ostmann.V1 χ).zeros i).re ∧
            ((OAI.Ostmann.V1 χ).zeros i).re ≤ 1 - δ_gap),
          X ^ (2 * ((OAI.Ostmann.V1 χ).zeros i).re - 2)) ≤
        (2 ^ 14 * C1) * (Real.log X) ^ 14 * (max 1 (η * T)) ^ 2 * X ^ (-1 / 300 : ℝ) := by
      have hv := hVwf Q hQ X T η δ_gap hX1 hT hη (by unfold δ_gap; norm_num)
        (by unfold δ_gap; norm_num) hscale F hF
      have hlogQT0 : 0 ≤ Real.log ((Q : ℝ) * T) :=
        Real.log_nonneg (one_le_mul_of_one_le_of_one_le hQR (by linarith))
      have hpow13 : (Real.log ((Q : ℝ) * T)) ^ 13 ≤ (2 * Real.log X) ^ 13 :=
        pow_le_pow_left₀ hlogQT0 hlogT 13
      have h1L : 1 + Real.log X ≤ 2 * Real.log X := by linarith
      have hexp : -δ_gap / 3 = (-1 / 300 : ℝ) := by unfold δ_gap; norm_num
      rw [hexp] at hv
      refine hv.trans ?_
      calc
        C1 * (Real.log ((Q : ℝ) * T)) ^ 13 * (1 + Real.log X) * (max 1 (η * T)) ^ 2 * X ^ (-1 / 300 : ℝ)
          ≤ C1 * (2 * Real.log X) ^ 13 * (2 * Real.log X) * (max 1 (η * T)) ^ 2 * X ^ (-1 / 300 : ℝ) := by
            gcongr
        _ = (2 ^ 14 * C1) * (Real.log X) ^ 14 * (max 1 (η * T)) ^ 2 * X ^ (-1 / 300 : ℝ) := by ring
    have hleft : (∑ χ ∈ F, (((OAI.Ostmann.V1 χ).V14 T).card : ℝ)) / X ≤
        (8 * D_cnt) * (Real.log X) ^ 14 * (max 1 (η * T)) ^ 2 * X ^ (-1 / 300 : ℝ) := by
      have hQt2 : 2 ≤ (Q : ℝ) * T := hT.trans (le_mul_of_one_le_left (by linarith) hQR)
      have hlogT2 : Real.log ((Q : ℝ) * (T + 2)) ≤ 2 * Real.log ((Q : ℝ) * T) := by
        calc
          _ ≤ Real.log (2 * ((Q : ℝ) * T)) :=
            Real.log_le_log (by positivity) (by nlinarith [mul_le_mul_of_nonneg_left hT hQp.le])
          _ = Real.log 2 + Real.log ((Q : ℝ) * T) := Real.log_mul (by norm_num) (by positivity)
          _ ≤ _ := by linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) hQt2]
      have hord := OAI.Ostmann.Vn5 Q hQ T (by linarith) 0 F hF
      have hN : (∑ χ ∈ F, (((OAI.Ostmann.V1 χ).V14 T).card : ℝ)) ≤
          (4 * D_cnt) * ((Q : ℝ) ^ 2 * T) * Real.log ((Q : ℝ) * T) := by
        have hs : (∑ χ ∈ F, (((OAI.Ostmann.V1 χ).V14 T).card : ℝ)) ≤
            D_cnt * (Q : ℝ) ^ 2 * (T + 1) * Real.log ((Q : ℝ) * (T + 2)) := by
          simpa only [D_cnt, OAI.Ostmann.ComplexZeroEnumeration.Vgd] using hord
        calc
          _ ≤ D_cnt * (Q : ℝ) ^ 2 * (T + 1) * Real.log ((Q : ℝ) * (T + 2)) := hs
          _ ≤ D_cnt * (Q : ℝ) ^ 2 * (2 * T) * (2 * Real.log ((Q : ℝ) * T)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hlogT2
              (Real.log_nonneg (by linarith)) (by positivity)
          _ = _ := by ring
      let B := max 1 (η * T)
      have hB1 : 1 ≤ B := le_max_left _ _
      have hBB : B ≤ B ^ 2 := by nlinarith [sq_nonneg (B - 1)]
      have hQTb : (Q : ℝ) ^ 2 * T ≤ X ^ (5 / 9 : ℝ) * B := by
        calc
          (Q : ℝ) ^ 2 * T ≤ (X ^ (5 / 9 : ℝ) * η) * T :=
            mul_le_mul_of_nonneg_right ((div_le_iff₀ hη).mp hscale) (by linarith)
          _ = X ^ (5 / 9 : ℝ) * (η * T) := by ring
          _ ≤ X ^ (5 / 9 : ℝ) * B := mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
      have hX49 : X ^ (5 / 9 : ℝ) / X ≤ X ^ (-1 / 300 : ℝ) := by
        rw [← Real.rpow_sub_one hXp.ne']
        exact Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
      have hL14 : Real.log X ≤ (Real.log X) ^ 14 := le_self_pow₀ hL1 (by decide)
      calc
        (∑ χ ∈ F, (((OAI.Ostmann.V1 χ).V14 T).card : ℝ)) / X
          ≤ ((4 * D_cnt) * (X ^ (5 / 9 : ℝ) * B) * (2 * Real.log X)) / X := by
            apply div_le_div_of_nonneg_right _ hXp.le
            have hlog0 : 0 ≤ Real.log ((Q : ℝ) * T) := Real.log_nonneg (by linarith)
            exact hN.trans (mul_le_mul (mul_le_mul_of_nonneg_left hQTb (by positivity)) hlogT hlog0 (by positivity))
        _ = (8 * D_cnt) * Real.log X * B * (X ^ (5 / 9 : ℝ) / X) := by ring
        _ ≤ (8 * D_cnt) * (Real.log X) ^ 14 * B ^ 2 * X ^ (-1 / 300 : ℝ) := by gcongr
    refine hsplit.trans ?_
    calc
      _ ≤ (2 ^ 14 * C1) * (Real.log X) ^ 14 * (max 1 (η * T)) ^ 2 * X ^ (-1 / 300 : ℝ) +
          (8 * D_cnt) * (Real.log X) ^ 14 * (max 1 (η * T)) ^ 2 * X ^ (-1 / 300 : ℝ) :=
        (add_le_add hright hleft)
      _ = C_w * (Real.log X) ^ 14 * (max 1 (η * T)) ^ 2 * X ^ (-1 / 300 : ℝ) := by dsimp [C_w]; ring
  -- Helper: single packet bound for `S χ ⊆ ((V1 χ).V14 T).filter (0 ≤ Re ≤ 1 - δ_gap)`
  have hpacket (T : ℝ) (hT : 2 ≤ T) (hlogT : Real.log ((Q : ℝ) * T) ≤ 2 * Real.log X)
      (S : OAI.Ostmann.PrimitiveComplexCharacter → Finset ℕ)
      (hS : ∀ χ ∈ F, S χ ⊆ ((OAI.Ostmann.V1 χ).V14 T).filter
        (fun i => 0 ≤ ((OAI.Ostmann.V1 χ).zeros i).re ∧
          ((OAI.Ostmann.V1 χ).zeros i).re ≤ 1 - δ_gap))
      (hH : T = 2 ∨ ∀ χ ∈ F, ∀ i ∈ S χ, T / 2 ≤ |((OAI.Ostmann.V1 χ).zeros i).im|) :
      (∑ χ ∈ F, ∫ y in X..2 * X, ‖∑ i ∈ S χ, V1e.Ve y h ((OAI.Ostmann.V1 χ).zeros i)‖ ^ 2) ≤
        (64 * D_mean * C_w) * h ^ 2 * X * (Real.log X) ^ 18 * X ^ (-1 / 300 : ℝ) := by
    have hTp : 0 < T := by linarith
    have hmean (A_c : ℝ) (hAc : 0 ≤ A_c)
        (a : OAI.Ostmann.PrimitiveComplexCharacter → ℕ → ℂ)
        (ha : ∀ χ ∈ F, ∀ i ∈ S χ, ‖a χ i‖ ≤ A_c * min η (1 / T) * Real.log X) :
        (∑ χ ∈ F, ∫ y in X..4 * X, ‖∑ i ∈ S χ, a χ i * (y : ℂ) ^ ((OAI.Ostmann.V1 χ).zeros i)‖ ^ 2) ≤
          (4 * D_mean * C_w) * A_c ^ 2 * h ^ 2 * X * (Real.log X) ^ 18 * X ^ (-1 / 300 : ℝ) := by
      let b (χ : OAI.Ostmann.PrimitiveComplexCharacter) (i : ℕ) : ℂ := if i ∈ S χ then a χ i else 0
      have hb : ∀ χ ∈ F, ∀ i ∈ ((OAI.Ostmann.V1 χ).V14 T).filter
          (fun i => 0 ≤ ((OAI.Ostmann.V1 χ).zeros i).re ∧
            ((OAI.Ostmann.V1 χ).zeros i).re ≤ 1 - δ_gap),
          ‖b χ i‖ ≤ A_c * min η (1 / T) * Real.log X := by
        intro χ hχ i _
        by_cases hi : i ∈ S χ
        · simpa only [b, if_pos hi] using ha χ hχ i hi
        · simp only [b, if_neg hi, norm_zero]; positivity
      have heq_s (χ : OAI.Ostmann.PrimitiveComplexCharacter) (hχ : χ ∈ F) (y : ℝ) :
          (∑ i ∈ S χ, a χ i * (y : ℂ) ^ ((OAI.Ostmann.V1 χ).zeros i)) =
            ∑ i ∈ ((OAI.Ostmann.V1 χ).V14 T).filter
              (fun i => 0 ≤ ((OAI.Ostmann.V1 χ).zeros i).re ∧
                ((OAI.Ostmann.V1 χ).zeros i).re ≤ 1 - δ_gap),
              b χ i * (y : ℂ) ^ ((OAI.Ostmann.V1 χ).zeros i) := by
        rw [← Finset.sum_subset (hS χ hχ) (fun i _ hi => by simp [b, hi])]
        exact Finset.sum_congr rfl fun i hi => by simp [b, hi]
      have h1 : (∑ χ ∈ F, ∫ y in X..4 * X, ‖∑ i ∈ S χ, a χ i * (y : ℂ) ^ ((OAI.Ostmann.V1 χ).zeros i)‖ ^ 2) =
          ∑ χ ∈ F, ∫ y in X..4 * X, ‖∑ i ∈ ((OAI.Ostmann.V1 χ).V14 T).filter
            (fun i => 0 ≤ ((OAI.Ostmann.V1 χ).zeros i).re ∧
              ((OAI.Ostmann.V1 χ).zeros i).re ≤ 1 - δ_gap),
            b χ i * (y : ℂ) ^ ((OAI.Ostmann.V1 χ).zeros i)‖ ^ 2 :=
        Finset.sum_congr rfl fun χ hχ => intervalIntegral.integral_congr fun y _ => by rw [heq_s χ hχ y]
      rw [h1]
      have hV18 := Vtb.Full_V18h Q hQ X T (A_c * min η (1 / T) * Real.log X) δ_gap hXp hT F hF b hb
      change _ ≤ D_mean * (A_c * min η (1 / T) * Real.log X) ^ 2 * X ^ 3 * (Real.log ((Q : ℝ) * T)) ^ 2 * _ at hV18
      have hlog0 : 0 ≤ Real.log ((Q : ℝ) * T) :=
        Real.log_nonneg (one_le_mul_of_one_le_of_one_le hQR (by linarith))
      refine hV18.trans ?_
      calc
        D_mean * (A_c * min η (1 / T) * Real.log X) ^ 2 * X ^ 3 * (Real.log ((Q : ℝ) * T)) ^ 2 *
            (∑ χ ∈ F, ∑ i ∈ ((OAI.Ostmann.V1 χ).V14 T).filter
              (fun i => 0 ≤ ((OAI.Ostmann.V1 χ).zeros i).re ∧
                ((OAI.Ostmann.V1 χ).zeros i).re ≤ 1 - δ_gap),
              X ^ (2 * ((OAI.Ostmann.V1 χ).zeros i).re - 2))
          ≤ D_mean * (A_c * min η (1 / T) * Real.log X) ^ 2 * X ^ 3 * (2 * Real.log X) ^ 2 *
              (C_w * (Real.log X) ^ 14 * (max 1 (η * T)) ^ 2 * X ^ (-1 / 300 : ℝ)) := by
            have hw := hweight T hT hlogT
            have hl2' : (Real.log ((Q : ℝ) * T)) ^ 2 ≤ (2 * Real.log X) ^ 2 :=
              pow_le_pow_left₀ hlog0 hlogT 2
            exact mul_le_mul (mul_le_mul_of_nonneg_left hl2' (by positivity)) hw
              (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Real.rpow_nonneg hXp.le _)
              (by positivity)
        _ = (4 * D_mean * C_w) * A_c ^ 2 * (min η (1 / T) * max 1 (η * T)) ^ 2 *
              X ^ 3 * (Real.log X) ^ 18 * X ^ (-1 / 300 : ℝ) := by ring
        _ = (4 * D_mean * C_w) * A_c ^ 2 * η ^ 2 * X ^ 3 * (Real.log X) ^ 18 * X ^ (-1 / 300 : ℝ) := by
            rw [min_mul_max_eq hη hTp]
        _ = (4 * D_mean * C_w) * A_c ^ 2 * h ^ 2 * X * (Real.log X) ^ 18 * X ^ (-1 / 300 : ℝ) := by
            dsimp [η]; field_simp [hXp.ne']
    rcases hH with rfl | hH
    · -- Low band `T = 2`: always use `V1dq` (since `η ≤ 1`, `η = 2 * min η (1/2)` at worst!)
      have hη_le : η ≤ 2 * min η (1 / 2) := by
        by_cases h12 : η ≤ 1 / 2
        · rw [min_eq_left h12]; linarith
        · rw [min_eq_right (le_of_not_ge h12)]
          have : η ≤ 1 := (div_le_one hXp).mpr hhX
          linarith
      have ha : ∀ χ ∈ F, ∀ i ∈ S χ, ‖(η : ℂ)‖ ≤ 2 * min η (1 / 2) * Real.log X := by
        intro χ _ i _
        rw [Complex.norm_real, Real.norm_of_nonneg hη.le]
        exact hη_le.trans (le_mul_of_one_le_right (by positivity) hL1)
      have he : (∑ χ ∈ F, ∫ y in X..2 * X, ‖∑ i ∈ S χ, V1e.Ve y h ((OAI.Ostmann.V1 χ).zeros i)‖ ^ 2) ≤
          ∑ χ ∈ F, ∫ y in X..4 * X, ‖∑ i ∈ S χ, (η : ℂ) * (y : ℂ) ^ ((OAI.Ostmann.V1 χ).zeros i)‖ ^ 2 := by
        refine Finset.sum_le_sum fun χ _ => ?_
        rw [V1e.Vp0 _ _ X η hη.le]
        exact V1e.V1dq _ _ (fun i _ => ((OAI.Ostmann.V1 χ).in_strip i).1) X h hXp hh.le hhX
      refine he.trans ((hmean 2 (by norm_num) (fun _ _ => (η : ℂ)) ha).trans ?_)
      have hp : 0 ≤ D_mean * C_w * h ^ 2 * X * (Real.log X) ^ 18 * X ^ (-1 / 300 : ℝ) := by positivity
      linarith
    · by_cases hlow : η ≤ 1 / T
      · have ha : ∀ χ ∈ F, ∀ i ∈ S χ, ‖(η : ℂ)‖ ≤ 1 * min η (1 / T) * Real.log X := by
          intro χ _ i _
          rw [Complex.norm_real, Real.norm_of_nonneg hη.le, min_eq_left hlow, one_mul]
          exact le_mul_of_one_le_right hη.le hL1
        have he : (∑ χ ∈ F, ∫ y in X..2 * X, ‖∑ i ∈ S χ, V1e.Ve y h ((OAI.Ostmann.V1 χ).zeros i)‖ ^ 2) ≤
            ∑ χ ∈ F, ∫ y in X..4 * X, ‖∑ i ∈ S χ, (η : ℂ) * (y : ℂ) ^ ((OAI.Ostmann.V1 χ).zeros i)‖ ^ 2 := by
          refine Finset.sum_le_sum fun χ _ => ?_
          rw [V1e.Vp0 _ _ X η hη.le]
          exact V1e.V1dq _ _ (fun i _ => ((OAI.Ostmann.V1 χ).in_strip i).1) X h hXp hh.le hhX
        refine he.trans ((hmean 1 (by norm_num) (fun _ _ => (η : ℂ)) ha).trans ?_)
        have hp : 0 ≤ D_mean * C_w * h ^ 2 * X * (Real.log X) ^ 18 * X ^ (-1 / 300 : ℝ) := by positivity
        linarith
      · have hhigh : 1 / T ≤ η := le_of_not_ge hlow
        have ha : ∀ χ ∈ F, ∀ i ∈ S χ,
            ‖(1 : ℂ) / ((OAI.Ostmann.V1 χ).zeros i)‖ ≤ 2 * min η (1 / T) * Real.log X := by
          intro χ hχ i hi
          have hc := V1e.Vhl _ T hTp (hH χ hχ i hi)
          rw [min_eq_right hhigh]
          exact hc.trans (by
            have : 2 / T = 2 * (1 / T) := by ring
            rw [this]; exact le_mul_of_one_le_right (by positivity) hL1)
        have he : (∑ χ ∈ F, ∫ y in X..2 * X, ‖∑ i ∈ S χ, V1e.Ve y h ((OAI.Ostmann.V1 χ).zeros i)‖ ^ 2) ≤
            4 * (∑ χ ∈ F, ∫ y in X..4 * X,
              ‖∑ i ∈ S χ, (1 / ((OAI.Ostmann.V1 χ).zeros i)) * (y : ℂ) ^ ((OAI.Ostmann.V1 χ).zeros i)‖ ^ 2) := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun χ _ => V1e.V1p0 _ _ X h hXp hh.le hhX
        refine he.trans ((mul_le_mul_of_nonneg_left
          (hmean 2 (by norm_num) (fun χ i => (1 : ℂ) / ((OAI.Ostmann.V1 χ).zeros i)) ha)
          (by norm_num : (0 : ℝ) ≤ 4)).trans_eq ?_)
        ring
  -- Dyadic decomposition over `k ∈ range (K + 1)`
  let S_all (χ : OAI.Ostmann.PrimitiveComplexCharacter) :=
    ((OAI.Ostmann.V1 χ).V14 ((2 : ℝ) ^ (K + 1))).filter
      (fun i => ((OAI.Ostmann.V1 χ).zeros i).re ≤ 1 - δ_gap)
  let P (k : ℕ) (χ : OAI.Ostmann.PrimitiveComplexCharacter) :=
    V6b.Vpt (S_all χ) (fun i => ((OAI.Ostmann.V1 χ).zeros i).im) k
  have hlogk (k : ℕ) (hk : k ∈ Finset.range (K + 1)) :
      Real.log ((Q : ℝ) * (2 : ℝ) ^ (k + 1)) ≤ 2 * Real.log X := by
    refine le_trans ?_ hlog
    apply Real.log_le_log (by positivity)
    apply mul_le_mul_of_nonneg_left _ hQp.le
    exact pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
  have hband (k : ℕ) (hk : k ∈ Finset.range (K + 1)) :
      (∑ χ ∈ F, ∫ y in X..2 * X, ‖∑ i ∈ P k χ, V1e.Ve y h ((OAI.Ostmann.V1 χ).zeros i)‖ ^ 2) ≤
        (64 * D_mean * C_w) * h ^ 2 * X * (Real.log X) ^ 18 * X ^ (-1 / 300 : ℝ) := by
    have hTk : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 1 ≤ k + 1 by omega)
    refine hpacket ((2 : ℝ) ^ (k + 1)) hTk (hlogk k hk) (P k) ?_ ?_
    · intro χ _ i hi
      obtain ⟨hiS, hiT, _⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨((OAI.Ostmann.V1 χ).V2r _ i).mpr hiT,
        ((OAI.Ostmann.V1 χ).in_strip i).1.le, (Finset.mem_filter.mp hiS).2⟩
    · by_cases hk0 : k = 0
      · left; simp [hk0]
      · right
        intro χ _ i hi
        have hl := (Finset.mem_filter.mp hi).2.2.resolve_left hk0
        rw [pow_succ]; linarith
  have hid (χ : OAI.Ostmann.PrimitiveComplexCharacter) (y : ℝ) :
      (∑ i ∈ S_all χ, V1e.Ve y h ((OAI.Ostmann.V1 χ).zeros i)) =
        ∑ k ∈ Finset.range (K + 1), ∑ i ∈ P k χ, V1e.Ve y h ((OAI.Ostmann.V1 χ).zeros i) :=
    V6b.V9u (S_all χ) (fun i => ((OAI.Ostmann.V1 χ).zeros i).im)
      (fun i => V1e.Ve y h ((OAI.Ostmann.V1 χ).zeros i)) K
      (fun i hi => ((OAI.Ostmann.V1 χ).V2r _ i).mp (Finset.mem_filter.mp hi).1)
  have hen (χ : OAI.Ostmann.PrimitiveComplexCharacter) :
      (∫ y in X..2 * X, ‖∑ i ∈ S_all χ, V1e.Ve y h ((OAI.Ostmann.V1 χ).zeros i)‖ ^ 2) ≤
        ((K + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.range (K + 1),
          ∫ y in X..2 * X, ‖∑ i ∈ P k χ, V1e.Ve y h ((OAI.Ostmann.V1 χ).zeros i)‖ ^ 2 := by
    have hg := V6b.V1dr (Finset.range (K + 1))
      (fun k y => ∑ i ∈ P k χ, V1e.Ve y h ((OAI.Ostmann.V1 χ).zeros i)) X hXp.le
      (fun k _ => ((V6b.V6e (P k χ) (OAI.Ostmann.V1 χ).zeros X h hXp hh.le hhX).norm.pow 2).intervalIntegrable_of_Icc (by linarith))
    simpa only [← hid χ, Finset.card_range] using hg
  have hcount := V6b.Vhn Q K hQ X hlog
  calc
    (∑ χ ∈ F, ∫ y in X..2 * X, ‖∑ i ∈ S_all χ, V1e.Ve y h ((OAI.Ostmann.V1 χ).zeros i)‖ ^ 2)
      ≤ ∑ χ ∈ F, ((K + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.range (K + 1),
          ∫ y in X..2 * X, ‖∑ i ∈ P k χ, V1e.Ve y h ((OAI.Ostmann.V1 χ).zeros i)‖ ^ 2 :=
        Finset.sum_le_sum fun χ _ => hen χ
    _ = ((K + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.range (K + 1),
          ∑ χ ∈ F, ∫ y in X..2 * X, ‖∑ i ∈ P k χ, V1e.Ve y h ((OAI.Ostmann.V1 χ).zeros i)‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ ((K + 1 : ℕ) : ℝ) * ∑ _k ∈ Finset.range (K + 1),
          (64 * D_mean * C_w) * h ^ 2 * X * (Real.log X) ^ 18 * X ^ (-1 / 300 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hband) (by positivity)
    _ = ((K + 1 : ℕ) : ℝ) ^ 2 * ((64 * D_mean * C_w) * h ^ 2 * X * (Real.log X) ^ 18 * X ^ (-1 / 300 : ℝ)) := by
        simp [sq]; ring
    _ ≤ ((2 / Real.log 2) * Real.log X) ^ 2 *
          ((64 * D_mean * C_w) * h ^ 2 * X * (Real.log X) ^ 18 * X ^ (-1 / 300 : ℝ)) := by
        gcongr; simpa only [Nat.cast_add, Nat.cast_one] using hcount
    _ = C_tot * h ^ 2 * X * (Real.log X) ^ 20 * X ^ (-1 / 300 : ℝ) := by dsimp [C_tot]; ring

set_option maxHeartbeats 1200000 in
/-- Fixed-`δ_gap = 1/100` bulk zeta zero mean square over `[X, 2X]`. -/
private theorem bulk_zeta_zero_L2 :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : ℕ) (X h : ℝ),
      Real.exp 1 ≤ X → 0 < h → h ≤ X →
      1 / (h / X) ≤ X ^ (5 / 9 : ℝ) →
      Real.log ((2 : ℝ) ^ (K + 1)) ≤ 2 * Real.log X →
      (∫ y in X..2 * X,
        ‖∑ c ∈ (Vx.V3b ((2 : ℝ) ^ (K + 1))).filter (fun c => c.val.1.re ≤ 1 - δ_gap),
          V1e.Ve y h c.val.1‖ ^ 2) ≤
        C * h ^ 2 * X * (Real.log X) ^ 20 * X ^ (-1 / 300 : ℝ) := by
  obtain ⟨C1, hC1, hVzi⟩ := Vno.Thin_Vzi
  let D_mean : ℝ := 67600 / Real.log (14 / 13)
  let D_cnt : ℝ := 78 / Real.log (14 / 13)
  have hlog14 : 0 < Real.log (14 / 13 : ℝ) := Real.log_pos (by norm_num)
  have hDm : 0 < D_mean := by dsimp [D_mean]; positivity
  have hDc : 0 < D_cnt := by dsimp [D_cnt]; positivity
  let C_w : ℝ := 2 ^ 14 * C1 + 2 * D_cnt
  have hCw : 0 < C_w := by dsimp [C_w]; positivity
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C_tot : ℝ := (2 / Real.log 2) ^ 2 * (64 * D_mean * C_w)
  refine ⟨C_tot, by positivity, ?_⟩
  intro K X h hXe hh hhX hscale hlog
  have hXp : 0 < X := (Real.exp_pos 1).trans_le hXe
  have hX1 : 1 ≤ X := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hXe
  have hL1 : 1 ≤ Real.log X := by
    have := Real.log_le_log (Real.exp_pos 1) hXe
    simpa only [Real.log_exp] using this
  let η : ℝ := h / X
  have hη : 0 < η := div_pos hh hXp
  have hweight (T : ℝ) (hT : 2 ≤ T) (hlogT : Real.log T ≤ 2 * Real.log X)
      (S : Finset Vx.V1o) (hSt : ∀ c ∈ S, |c.val.1.im| ≤ T)
      (hSr : ∀ c ∈ S, 0 ≤ c.val.1.re ∧ c.val.1.re ≤ 1 - δ_gap) :
      (∑ c ∈ S, X ^ (2 * c.val.1.re - 2)) ≤
        C_w * (Real.log X) ^ 14 * (max 1 (η * T)) ^ 2 * X ^ (-1 / 300 : ℝ) := by
    have hsplit := ThinWeights.split_card_bound S (fun c => c.val.1.re) (1 - δ_gap) X hX1
    have heqS : S.filter (fun c => 0 ≤ c.val.1.re ∧ c.val.1.re ≤ 1 - δ_gap) = S :=
      Finset.filter_true_of_mem hSr
    rw [heqS] at hsplit
    have hright : (∑ c ∈ S.filter (fun c => 1 / 2 ≤ c.val.1.re ∧ c.val.1.re ≤ 1 - δ_gap),
          X ^ (2 * c.val.1.re - 2)) ≤
        (2 ^ 14 * C1) * (Real.log X) ^ 14 * (max 1 (η * T)) ^ 2 * X ^ (-1 / 300 : ℝ) := by
      have hv := hVzi X T η δ_gap hX1 hT hη (by unfold δ_gap; norm_num)
        (by unfold δ_gap; norm_num) hscale
        (S.filter (fun c => 1 / 2 ≤ c.val.1.re ∧ c.val.1.re ≤ 1 - δ_gap))
        (fun c hc => hSt c (Finset.mem_filter.mp hc).1)
        (fun c hc => (Finset.mem_filter.mp hc).2)
      have hlogT0 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
      have hexp : -δ_gap / 3 = (-1 / 300 : ℝ) := by unfold δ_gap; norm_num
      rw [hexp] at hv
      refine hv.trans ?_
      have h1L : 1 + Real.log X ≤ 2 * Real.log X := by linarith
      have hpow13 : (Real.log T) ^ 13 ≤ (2 * Real.log X) ^ 13 := pow_le_pow_left₀ hlogT0 hlogT 13
      calc
        C1 * (Real.log T) ^ 13 * (1 + Real.log X) * (max 1 (η * T)) ^ 2 * X ^ (-1 / 300 : ℝ)
          ≤ C1 * (2 * Real.log X) ^ 13 * (2 * Real.log X) * (max 1 (η * T)) ^ 2 * X ^ (-1 / 300 : ℝ) := by
            gcongr
        _ = (2 ^ 14 * C1) * (Real.log X) ^ 14 * (max 1 (η * T)) ^ 2 * X ^ (-1 / 300 : ℝ) := by ring
    have hleft : (S.card : ℝ) / X ≤
        (2 * D_cnt) * (Real.log X) ^ 14 * (max 1 (η * T)) ^ 2 * X ^ (-1 / 300 : ℝ) := by
      have hN : (S.card : ℝ) ≤ D_cnt * T * Real.log T := V5s.Vhe T hT S hSt
      let B := max 1 (η * T)
      have hB1 : 1 ≤ B := le_max_left _ _
      have hBB : B ≤ B ^ 2 := by nlinarith [sq_nonneg (B - 1)]
      have hTb : T ≤ X ^ (5 / 9 : ℝ) * B := by
        have h1 : 1 ≤ X ^ (5 / 9 : ℝ) * η := (div_le_iff₀ hη).mp hscale
        calc T = 1 * T := (one_mul T).symm
          _ ≤ (X ^ (5 / 9 : ℝ) * η) * T := mul_le_mul_of_nonneg_right h1 (by linarith)
          _ = X ^ (5 / 9 : ℝ) * (η * T) := by ring
          _ ≤ X ^ (5 / 9 : ℝ) * B := mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
      have hX49 : X ^ (5 / 9 : ℝ) / X ≤ X ^ (-1 / 300 : ℝ) := by
        rw [← Real.rpow_sub_one hXp.ne']
        exact Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
      have hL14 : Real.log X ≤ (Real.log X) ^ 14 := le_self_pow₀ hL1 (by decide)
      calc
        (S.card : ℝ) / X ≤ (D_cnt * (X ^ (5 / 9 : ℝ) * B) * (2 * Real.log X)) / X := by
          apply div_le_div_of_nonneg_right _ hXp.le
          exact hN.trans (mul_le_mul (mul_le_mul_of_nonneg_left hTb hDc.le) hlogT
            (Real.log_nonneg (by linarith)) (by positivity))
        _ = (2 * D_cnt) * Real.log X * B * (X ^ (5 / 9 : ℝ) / X) := by ring
        _ ≤ (2 * D_cnt) * (Real.log X) ^ 14 * B ^ 2 * X ^ (-1 / 300 : ℝ) := by gcongr
    refine hsplit.trans ((add_le_add hright hleft).trans_eq ?_)
    dsimp [C_w]; ring
  have hpacket (T : ℝ) (hT : 2 ≤ T) (hlogT : Real.log T ≤ 2 * Real.log X)
      (S : Finset Vx.V1o) (hSt : ∀ c ∈ S, |c.val.1.im| ≤ T)
      (hSr : ∀ c ∈ S, 0 ≤ c.val.1.re ∧ c.val.1.re ≤ 1 - δ_gap)
      (hH : T = 2 ∨ ∀ c ∈ S, T / 2 ≤ |c.val.1.im|) :
      (∫ y in X..2 * X, ‖∑ c ∈ S, V1e.Ve y h c.val.1‖ ^ 2) ≤
        (64 * D_mean * C_w) * h ^ 2 * X * (Real.log X) ^ 18 * X ^ (-1 / 300 : ℝ) := by
    have hTp : 0 < T := by linarith
    have hmean (A_c : ℝ) (hAc : 0 ≤ A_c) (a : Vx.V1o → ℂ)
        (ha : ∀ c ∈ S, ‖a c‖ ≤ A_c * min η (1 / T) * Real.log X) :
        (∫ y in X..4 * X, ‖∑ c ∈ S, a c * (y : ℂ) ^ c.val.1‖ ^ 2) ≤
          (4 * D_mean * C_w) * A_c ^ 2 * h ^ 2 * X * (Real.log X) ^ 18 * X ^ (-1 / 300 : ℝ) := by
      have hV := Vqu.Full_V1c8 X T (A_c * min η (1 / T) * Real.log X) hXp hT S hSt
        (fun c hc => (hSr c hc).1) a ha
      change _ ≤ D_mean * (A_c * min η (1 / T) * Real.log X) ^ 2 * X ^ 3 * (Real.log T) ^ 2 * _ at hV
      have hlog0 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
      refine hV.trans ?_
      calc
        D_mean * (A_c * min η (1 / T) * Real.log X) ^ 2 * X ^ 3 * (Real.log T) ^ 2 *
            (∑ c ∈ S, X ^ (2 * c.val.1.re - 2))
          ≤ D_mean * (A_c * min η (1 / T) * Real.log X) ^ 2 * X ^ 3 * (2 * Real.log X) ^ 2 *
              (C_w * (Real.log X) ^ 14 * (max 1 (η * T)) ^ 2 * X ^ (-1 / 300 : ℝ)) := by
            have hw := hweight T hT hlogT S hSt hSr
            have hl2' : (Real.log T) ^ 2 ≤ (2 * Real.log X) ^ 2 := pow_le_pow_left₀ hlog0 hlogT 2
            gcongr
        _ = (4 * D_mean * C_w) * A_c ^ 2 * (min η (1 / T) * max 1 (η * T)) ^ 2 *
              X ^ 3 * (Real.log X) ^ 18 * X ^ (-1 / 300 : ℝ) := by ring
        _ = (4 * D_mean * C_w) * A_c ^ 2 * η ^ 2 * X ^ 3 * (Real.log X) ^ 18 * X ^ (-1 / 300 : ℝ) := by
            rw [min_mul_max_eq hη hTp]
        _ = (4 * D_mean * C_w) * A_c ^ 2 * h ^ 2 * X * (Real.log X) ^ 18 * X ^ (-1 / 300 : ℝ) := by
            dsimp [η]; field_simp [hXp.ne']
    rcases hH with rfl | hH
    · have hη_le : η ≤ 2 * min η (1 / 2) := by
        by_cases h12 : η ≤ 1 / 2
        · rw [min_eq_left h12]; linarith
        · rw [min_eq_right (le_of_not_ge h12)]
          have : η ≤ 1 := (div_le_one hXp).mpr hhX
          linarith
      have ha : ∀ c ∈ S, ‖(η : ℂ)‖ ≤ 2 * min η (1 / 2) * Real.log X := by
        intro c _
        rw [Complex.norm_real, Real.norm_of_nonneg hη.le]
        exact hη_le.trans (le_mul_of_one_le_right (by positivity) hL1)
      have he : (∫ y in X..2 * X, ‖∑ c ∈ S, V1e.Ve y h c.val.1‖ ^ 2) ≤
          ∫ y in X..4 * X, ‖∑ c ∈ S, (η : ℂ) * (y : ℂ) ^ c.val.1‖ ^ 2 := by
        rw [V1e.Vp0 _ _ X η hη.le]
        exact V1e.V1dq _ _ (fun c _ => c.property.1.1) X h hXp hh.le hhX
      refine he.trans ((hmean 2 (by norm_num) (fun _ => (η : ℂ)) ha).trans ?_)
      have hp : 0 ≤ D_mean * C_w * h ^ 2 * X * (Real.log X) ^ 18 * X ^ (-1 / 300 : ℝ) := by positivity
      linarith
    · by_cases hlow : η ≤ 1 / T
      · have ha : ∀ c ∈ S, ‖(η : ℂ)‖ ≤ 1 * min η (1 / T) * Real.log X := by
          intro c _
          rw [Complex.norm_real, Real.norm_of_nonneg hη.le, min_eq_left hlow, one_mul]
          exact le_mul_of_one_le_right hη.le hL1
        have he : (∫ y in X..2 * X, ‖∑ c ∈ S, V1e.Ve y h c.val.1‖ ^ 2) ≤
            ∫ y in X..4 * X, ‖∑ c ∈ S, (η : ℂ) * (y : ℂ) ^ c.val.1‖ ^ 2 := by
          rw [V1e.Vp0 _ _ X η hη.le]
          exact V1e.V1dq _ _ (fun c _ => c.property.1.1) X h hXp hh.le hhX
        refine he.trans ((hmean 1 (by norm_num) (fun _ => (η : ℂ)) ha).trans ?_)
        have hp : 0 ≤ D_mean * C_w * h ^ 2 * X * (Real.log X) ^ 18 * X ^ (-1 / 300 : ℝ) := by positivity
        linarith
      · have hhigh : 1 / T ≤ η := le_of_not_ge hlow
        have ha : ∀ c ∈ S, ‖(1 : ℂ) / c.val.1‖ ≤ 2 * min η (1 / T) * Real.log X := by
          intro c hc
          have h1 := V1e.Vhl _ T hTp (hH c hc)
          rw [min_eq_right hhigh]
          exact h1.trans (by
            have : 2 / T = 2 * (1 / T) := by ring
            rw [this]; exact le_mul_of_one_le_right (by positivity) hL1)
        refine (V1e.V1p0 _ _ X h hXp hh.le hhX).trans ?_
        exact (mul_le_mul_of_nonneg_left (hmean 2 (by norm_num) (fun c => (1 : ℂ) / c.val.1) ha)
          (by norm_num : (0 : ℝ) ≤ 4)).trans_eq (by ring)
  let S_all := (Vx.V3b ((2 : ℝ) ^ (K + 1))).filter (fun c => c.val.1.re ≤ 1 - δ_gap)
  let P (k : ℕ) := V6b.Vpt S_all (fun c => c.val.1.im) k
  have hlogk (k : ℕ) (hk : k ∈ Finset.range (K + 1)) :
      Real.log ((2 : ℝ) ^ (k + 1)) ≤ 2 * Real.log X := by
    refine le_trans ?_ hlog
    exact Real.log_le_log (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ (Nat.le_of_lt_succ (Finset.mem_range.mp hk))))
  have hband (k : ℕ) (hk : k ∈ Finset.range (K + 1)) :
      (∫ y in X..2 * X, ‖∑ c ∈ P k, V1e.Ve y h c.val.1‖ ^ 2) ≤
        (64 * D_mean * C_w) * h ^ 2 * X * (Real.log X) ^ 18 * X ^ (-1 / 300 : ℝ) := by
    have hTk : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 1 ≤ k + 1 by omega)
    refine hpacket ((2 : ℝ) ^ (k + 1)) hTk (hlogk k hk) (P k)
      (fun c hc => (Finset.mem_filter.mp hc).2.1)
      (fun c hc => ⟨c.property.1.1.le, (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2⟩) ?_
    by_cases hk0 : k = 0
    · left; simp [hk0]
    · right; intro c hc
      have hl := (Finset.mem_filter.mp hc).2.2.resolve_left hk0
      rw [pow_succ]; linarith
  have hid (y : ℝ) : (∑ c ∈ S_all, V1e.Ve y h c.val.1) =
      ∑ k ∈ Finset.range (K + 1), ∑ c ∈ P k, V1e.Ve y h c.val.1 :=
    V6b.V9u S_all (fun c => c.val.1.im) (fun c => V1e.Ve y h c.val.1) K
      (fun c hc => (Vx.V5l _ c).mp (Finset.mem_filter.mp hc).1)
  have hen : (∫ y in X..2 * X, ‖∑ c ∈ S_all, V1e.Ve y h c.val.1‖ ^ 2) ≤
      ((K + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.range (K + 1),
        ∫ y in X..2 * X, ‖∑ c ∈ P k, V1e.Ve y h c.val.1‖ ^ 2 := by
    have hg := V6b.V1dr (Finset.range (K + 1))
      (fun k y => ∑ c ∈ P k, V1e.Ve y h c.val.1) X hXp.le
      (fun k _ => ((V6b.V6e (P k) (fun c => c.val.1) X h hXp hh.le hhX).norm.pow 2).intervalIntegrable_of_Icc (by linarith))
    simpa only [← hid, Finset.card_range] using hg
  have hcount := V6b.Vhn 1 K le_rfl X (by simpa using hlog)
  calc
    _ ≤ ((K + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.range (K + 1),
          ∫ y in X..2 * X, ‖∑ c ∈ P k, V1e.Ve y h c.val.1‖ ^ 2 := hen
    _ ≤ ((K + 1 : ℕ) : ℝ) * ∑ _k ∈ Finset.range (K + 1),
          (64 * D_mean * C_w) * h ^ 2 * X * (Real.log X) ^ 18 * X ^ (-1 / 300 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hband) (by positivity)
    _ = ((K + 1 : ℕ) : ℝ) ^ 2 * ((64 * D_mean * C_w) * h ^ 2 * X * (Real.log X) ^ 18 * X ^ (-1 / 300 : ℝ)) := by
        simp [sq]; ring
    _ ≤ ((2 / Real.log 2) * Real.log X) ^ 2 *
          ((64 * D_mean * C_w) * h ^ 2 * X * (Real.log X) ^ 18 * X ^ (-1 / 300 : ℝ)) := by
        gcongr; simpa only [Nat.cast_add, Nat.cast_one] using hcount
    _ = C_tot * h ^ 2 * X * (Real.log X) ^ 20 * X ^ (-1 / 300 : ℝ) := by dsimp [C_tot]; ring

set_option maxHeartbeats 1200000 in
/-- High-ordinate near-1 character zero mean square (`Re > 1 - δ_gap`, `T₀ < |γ| ≤ 2^(K+1)`). -/
private theorem high_near_char_zero_L2 :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : ℕ), 1 ≤ Q → ∀ (K : ℕ) (X h T₀ : ℝ),
      Real.exp 1 ≤ X → 2 ≤ T₀ → 0 < h → h ≤ X →
      Real.log ((Q : ℝ) * (2 : ℝ) ^ (K + 1)) ≤ 2 * Real.log X →
      ∀ F : Finset OAI.Ostmann.PrimitiveComplexCharacter, (∀ χ ∈ F, χ.modulus ≤ Q) →
      (∑ χ ∈ F, ∫ y in X..2 * X,
        ‖∑ i ∈ ((OAI.Ostmann.V1 χ).V14 ((2 : ℝ) ^ (K + 1))).filter
            (fun i => 1 - δ_gap < ((OAI.Ostmann.V1 χ).zeros i).re ∧
              T₀ < |((OAI.Ostmann.V1 χ).zeros i).im|),
          V1e.Ve y h ((OAI.Ostmann.V1 χ).zeros i)‖ ^ 2) ≤
        C * X ^ 3 * (Q : ℝ) ^ (6 / 100 : ℝ) * T₀ ^ (-197 / 100 : ℝ) * (Real.log X) ^ 17 := by
  obtain ⟨C1, hC1, hDens⟩ := V1eq.Thin_family_three
  let D_mean : ℝ := 41600 / Real.log (14 / 13)
  have hlog14 : 0 < Real.log (14 / 13 : ℝ) := Real.log_pos (by norm_num)
  have hDm : 0 < D_mean := by dsimp [D_mean]; positivity
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C_tot : ℝ := (2 / Real.log 2) ^ 2 * (16 * D_mean * C1 * 2 ^ 15)
  refine ⟨C_tot, by positivity, ?_⟩
  intro Q hQ K X h T₀ hXe hT₀ hh hhX hlog F hF
  have hXp : 0 < X := (Real.exp_pos 1).trans_le hXe
  have hX1 : 1 ≤ X := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hXe
  have hL1 : 1 ≤ Real.log X := by
    have := Real.log_le_log (Real.exp_pos 1) hXe; simpa only [Real.log_exp] using this
  have hQR : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hQp : (0 : ℝ) < (Q : ℝ) := by linarith
  have hT₀p : 0 < T₀ := by linarith
  let S_hi (χ : OAI.Ostmann.PrimitiveComplexCharacter) :=
    ((OAI.Ostmann.V1 χ).V14 ((2 : ℝ) ^ (K + 1))).filter
      (fun i => 1 - δ_gap < ((OAI.Ostmann.V1 χ).zeros i).re ∧
        T₀ < |((OAI.Ostmann.V1 χ).zeros i).im|)
  let P (k : ℕ) (χ : OAI.Ostmann.PrimitiveComplexCharacter) :=
    V6b.Vpt (S_hi χ) (fun i => ((OAI.Ostmann.V1 χ).zeros i).im) k
  have hlogk (k : ℕ) (hk : k ∈ Finset.range (K + 1)) :
      Real.log ((Q : ℝ) * (2 : ℝ) ^ (k + 1)) ≤ 2 * Real.log X := by
    refine le_trans ?_ hlog
    apply Real.log_le_log (by positivity)
    apply mul_le_mul_of_nonneg_left _ hQp.le
    exact pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
  have hband (k : ℕ) (hk : k ∈ Finset.range (K + 1)) :
      (∑ χ ∈ F, ∫ y in X..2 * X, ‖∑ i ∈ P k χ, V1e.Ve y h ((OAI.Ostmann.V1 χ).zeros i)‖ ^ 2) ≤
        (16 * D_mean * C1 * 2 ^ 15) * X ^ 3 * (Q : ℝ) ^ (6 / 100 : ℝ) *
          T₀ ^ (-197 / 100 : ℝ) * (Real.log X) ^ 15 := by
    let T_k : ℝ := (2 : ℝ) ^ (k + 1)
    have hTk2 : 2 ≤ T_k := by
      dsimp [T_k]; simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 1 ≤ k + 1 by omega)
    have hTkp : 0 < T_k := by linarith
    by_cases hTk_small : T_k ≤ T₀
    · have hemp : ∀ χ ∈ F, P k χ = ∅ := by
        intro χ _
        refine Finset.eq_empty_iff_forall_notMem.mpr fun i hi => ?_
        obtain ⟨hiS, hiT, _⟩ := Finset.mem_filter.mp hi
        have hgt := (Finset.mem_filter.mp hiS).2.2
        linarith
      have hz : (∑ χ ∈ F, ∫ y in X..2 * X, ‖∑ i ∈ P k χ, V1e.Ve y h ((OAI.Ostmann.V1 χ).zeros i)‖ ^ 2) = 0 := by
        refine Finset.sum_eq_zero fun χ hχ => ?_
        simp [hemp χ hχ]
      rw [hz]; positivity
    · push Not at hTk_small
      have hk_ne0 : k ≠ 0 := by
        intro hk0; subst hk0; dsimp [T_k] at hTk_small; norm_num at hTk_small; linarith
      have hhe : ∀ χ ∈ F, ∀ i ∈ P k χ, T_k / 2 ≤ |((OAI.Ostmann.V1 χ).zeros i).im| := by
        intro χ _ i hi
        have hl := (Finset.mem_filter.mp hi).2.2.resolve_left hk_ne0
        dsimp [T_k]; rw [pow_succ]; linarith
      have hstep1 : (∑ χ ∈ F, ∫ y in X..2 * X, ‖∑ i ∈ P k χ, V1e.Ve y h ((OAI.Ostmann.V1 χ).zeros i)‖ ^ 2) ≤
          4 * ∑ χ ∈ F, ∫ y in X..4 * X,
            ‖∑ i ∈ P k χ, (1 / ((OAI.Ostmann.V1 χ).zeros i)) * (y : ℂ) ^ ((OAI.Ostmann.V1 χ).zeros i)‖ ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun χ _ => V1e.V1p0 _ _ X h hXp hh.le hhX
      have hstep2 : (∑ χ ∈ F, ∫ y in X..4 * X,
            ‖∑ i ∈ P k χ, (1 / ((OAI.Ostmann.V1 χ).zeros i)) * (y : ℂ) ^ ((OAI.Ostmann.V1 χ).zeros i)‖ ^ 2) ≤
          D_mean * (2 / T_k) ^ 2 * X ^ 3 * (Real.log ((Q : ℝ) * T_k)) ^ 2 *
            ∑ χ ∈ F, ((OAI.Ostmann.V1 χ).count (1 - δ_gap) T_k : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun χ hχ => ?_
        have hV := Vtb.Full_V1mc Q hQ X T_k (2 / T_k) hXp hTk2 χ (hF χ hχ) (P k χ)
          (fun i hi => ((OAI.Ostmann.V1 χ).V2r T_k i).mpr (Finset.mem_filter.mp hi).2.1)
          (fun i _ => ((OAI.Ostmann.V1 χ).in_strip i).1.le)
          (fun i => (1 : ℂ) / ((OAI.Ostmann.V1 χ).zeros i))
          (fun i hi => V1e.Vhl _ T_k hTkp (hhe χ hχ i hi))
        change _ ≤ D_mean * (2 / T_k) ^ 2 * X ^ 3 * (Real.log ((Q : ℝ) * T_k)) ^ 2 * _ at hV
        refine hV.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        have h1 : (∑ i ∈ P k χ, X ^ (2 * ((OAI.Ostmann.V1 χ).zeros i).re - 2)) ≤ ((P k χ).card : ℝ) := by
          calc
            _ ≤ ∑ _i ∈ P k χ, (1 : ℝ) := Finset.sum_le_sum fun i _ =>
              Real.rpow_le_one_of_one_le_of_nonpos hX1 (by linarith [((OAI.Ostmann.V1 χ).in_strip i).2])
            _ = _ := by simp
        refine h1.trans ?_
        exact_mod_cast Finset.card_le_card fun i hi => by
          obtain ⟨hiS, hiT, _⟩ := Finset.mem_filter.mp hi
          exact Finset.mem_filter.mpr ⟨((OAI.Ostmann.V1 χ).V2r T_k i).mpr hiT,
            (Finset.mem_filter.mp hiS).2.1.le⟩
      have hcnt := hDens Q hQ T_k (1 - δ_gap) hTk2 (by unfold δ_gap; norm_num)
        (by unfold δ_gap; norm_num) F hF
      have hlog0 : 0 ≤ Real.log ((Q : ℝ) * T_k) :=
        Real.log_nonneg (one_le_mul_of_one_le_of_one_le hQR (by linarith))
      have hpow_split : ((Q : ℝ) ^ 2 * T_k) ^ (3 * (1 - (1 - δ_gap))) =
          (Q : ℝ) ^ (6 / 100 : ℝ) * T_k ^ (3 / 100 : ℝ) := by
        rw [show (3 : ℝ) * (1 - (1 - δ_gap)) = 3 / 100 by unfold δ_gap; ring,
          Real.mul_rpow (by positivity) hTkp.le, ← Real.rpow_natCast_mul hQp.le]
        norm_num
      have hTk_pow : (1 / T_k ^ 2) * T_k ^ (3 / 100 : ℝ) ≤ T₀ ^ (-197 / 100 : ℝ) := by
        have h1 : (1 / T_k ^ 2) * T_k ^ (3 / 100 : ℝ) = T_k ^ (-197 / 100 : ℝ) := by
          rw [one_div, ← Real.rpow_natCast T_k 2, ← Real.rpow_neg hTkp.le, ← Real.rpow_add hTkp]
          norm_num
        rw [h1]
        exact Real.rpow_le_rpow_of_nonpos hT₀p hTk_small.le (by norm_num)
      refine hstep1.trans ?_
      calc
        4 * ∑ χ ∈ F, ∫ y in X..4 * X,
            ‖∑ i ∈ P k χ, (1 / ((OAI.Ostmann.V1 χ).zeros i)) * (y : ℂ) ^ ((OAI.Ostmann.V1 χ).zeros i)‖ ^ 2
          ≤ 4 * (D_mean * (2 / T_k) ^ 2 * X ^ 3 * (Real.log ((Q : ℝ) * T_k)) ^ 2 *
              (C1 * ((Q : ℝ) ^ 2 * T_k) ^ (3 * (1 - (1 - δ_gap))) * (Real.log ((Q : ℝ) * T_k)) ^ 13)) :=
            mul_le_mul_of_nonneg_left (hstep2.trans (mul_le_mul_of_nonneg_left hcnt (by positivity)))
              (by norm_num)
        _ = 16 * D_mean * C1 * X ^ 3 * (Q : ℝ) ^ (6 / 100 : ℝ) *
              ((1 / T_k ^ 2) * T_k ^ (3 / 100 : ℝ)) * (Real.log ((Q : ℝ) * T_k)) ^ 15 := by
            rw [hpow_split]; ring
        _ ≤ 16 * D_mean * C1 * X ^ 3 * (Q : ℝ) ^ (6 / 100 : ℝ) *
              T₀ ^ (-197 / 100 : ℝ) * (2 * Real.log X) ^ 15 := by
            have hl15 : (Real.log ((Q : ℝ) * T_k)) ^ 15 ≤ (2 * Real.log X) ^ 15 :=
              pow_le_pow_left₀ hlog0 (hlogk k hk) 15
            have hnn1 : 0 ≤ (1 / T_k ^ 2) * T_k ^ (3 / 100 : ℝ) := by positivity
            have hnn2 : 0 ≤ (Real.log ((Q : ℝ) * T_k)) ^ 15 := pow_nonneg hlog0 15
            gcongr
        _ = (16 * D_mean * C1 * 2 ^ 15) * X ^ 3 * (Q : ℝ) ^ (6 / 100 : ℝ) *
              T₀ ^ (-197 / 100 : ℝ) * (Real.log X) ^ 15 := by ring
  have hid (χ : OAI.Ostmann.PrimitiveComplexCharacter) (y : ℝ) :
      (∑ i ∈ S_hi χ, V1e.Ve y h ((OAI.Ostmann.V1 χ).zeros i)) =
        ∑ k ∈ Finset.range (K + 1), ∑ i ∈ P k χ, V1e.Ve y h ((OAI.Ostmann.V1 χ).zeros i) :=
    V6b.V9u (S_hi χ) (fun i => ((OAI.Ostmann.V1 χ).zeros i).im)
      (fun i => V1e.Ve y h ((OAI.Ostmann.V1 χ).zeros i)) K
      (fun i hi => ((OAI.Ostmann.V1 χ).V2r _ i).mp (Finset.mem_filter.mp hi).1)
  have hen (χ : OAI.Ostmann.PrimitiveComplexCharacter) :
      (∫ y in X..2 * X, ‖∑ i ∈ S_hi χ, V1e.Ve y h ((OAI.Ostmann.V1 χ).zeros i)‖ ^ 2) ≤
        ((K + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.range (K + 1),
          ∫ y in X..2 * X, ‖∑ i ∈ P k χ, V1e.Ve y h ((OAI.Ostmann.V1 χ).zeros i)‖ ^ 2 := by
    have hg := V6b.V1dr (Finset.range (K + 1))
      (fun k y => ∑ i ∈ P k χ, V1e.Ve y h ((OAI.Ostmann.V1 χ).zeros i)) X hXp.le
      (fun k _ => ((V6b.V6e (P k χ) (OAI.Ostmann.V1 χ).zeros X h hXp hh.le hhX).norm.pow 2).intervalIntegrable_of_Icc (by linarith))
    simpa only [← hid χ, Finset.card_range] using hg
  have hcount := V6b.Vhn Q K hQ X hlog
  calc
    (∑ χ ∈ F, ∫ y in X..2 * X, ‖∑ i ∈ S_hi χ, V1e.Ve y h ((OAI.Ostmann.V1 χ).zeros i)‖ ^ 2)
      ≤ ∑ χ ∈ F, ((K + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.range (K + 1),
          ∫ y in X..2 * X, ‖∑ i ∈ P k χ, V1e.Ve y h ((OAI.Ostmann.V1 χ).zeros i)‖ ^ 2 :=
        Finset.sum_le_sum fun χ _ => hen χ
    _ = ((K + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.range (K + 1),
          ∑ χ ∈ F, ∫ y in X..2 * X, ‖∑ i ∈ P k χ, V1e.Ve y h ((OAI.Ostmann.V1 χ).zeros i)‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ ((K + 1 : ℕ) : ℝ) * ∑ _k ∈ Finset.range (K + 1),
          (16 * D_mean * C1 * 2 ^ 15) * X ^ 3 * (Q : ℝ) ^ (6 / 100 : ℝ) *
            T₀ ^ (-197 / 100 : ℝ) * (Real.log X) ^ 15 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hband) (by positivity)
    _ = ((K + 1 : ℕ) : ℝ) ^ 2 * ((16 * D_mean * C1 * 2 ^ 15) * X ^ 3 * (Q : ℝ) ^ (6 / 100 : ℝ) *
          T₀ ^ (-197 / 100 : ℝ) * (Real.log X) ^ 15) := by simp [sq]; ring
    _ ≤ ((2 / Real.log 2) * Real.log X) ^ 2 * ((16 * D_mean * C1 * 2 ^ 15) * X ^ 3 *
          (Q : ℝ) ^ (6 / 100 : ℝ) * T₀ ^ (-197 / 100 : ℝ) * (Real.log X) ^ 15) := by
        gcongr; simpa only [Nat.cast_add, Nat.cast_one] using hcount
    _ = C_tot * X ^ 3 * (Q : ℝ) ^ (6 / 100 : ℝ) * T₀ ^ (-197 / 100 : ℝ) * (Real.log X) ^ 17 := by
        dsimp [C_tot]; ring

set_option maxHeartbeats 1200000 in
/-- High-ordinate near-1 zeta zero mean square (`Re > 1 - δ_gap`, `T₀ < |γ| ≤ 2^(K+1)`). -/
private theorem high_near_zeta_zero_L2 :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : ℕ) (X h T₀ : ℝ),
      Real.exp 1 ≤ X → 2 ≤ T₀ → 0 < h → h ≤ X →
      Real.log ((2 : ℝ) ^ (K + 1)) ≤ 2 * Real.log X →
      (∫ y in X..2 * X,
        ‖∑ c ∈ (Vx.V3b ((2 : ℝ) ^ (K + 1))).filter
            (fun c => 1 - δ_gap < c.val.1.re ∧ T₀ < |c.val.1.im|),
          V1e.Ve y h c.val.1‖ ^ 2) ≤
        C * X ^ 3 * T₀ ^ (-197 / 100 : ℝ) * (Real.log X) ^ 17 := by
  obtain ⟨C2, hC2, hDens⟩ := GoldbachPrincipalDensityThree.principal_density_three
  let D_mean : ℝ := 67600 / Real.log (14 / 13)
  have hlog14 : 0 < Real.log (14 / 13 : ℝ) := Real.log_pos (by norm_num)
  have hDm : 0 < D_mean := by dsimp [D_mean]; positivity
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C_tot : ℝ := (2 / Real.log 2) ^ 2 * (16 * D_mean * C2 * 2 ^ 15)
  refine ⟨C_tot, by positivity, ?_⟩
  intro K X h T₀ hXe hT₀ hh hhX hlog
  have hXp : 0 < X := (Real.exp_pos 1).trans_le hXe
  have hX1 : 1 ≤ X := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hXe
  have hL1 : 1 ≤ Real.log X := by
    have := Real.log_le_log (Real.exp_pos 1) hXe; simpa only [Real.log_exp] using this
  have hT₀p : 0 < T₀ := by linarith
  let S_hi := (Vx.V3b ((2 : ℝ) ^ (K + 1))).filter
    (fun c => 1 - δ_gap < c.val.1.re ∧ T₀ < |c.val.1.im|)
  let P (k : ℕ) := V6b.Vpt S_hi (fun c => c.val.1.im) k
  have hlogk (k : ℕ) (hk : k ∈ Finset.range (K + 1)) :
      Real.log ((2 : ℝ) ^ (k + 1)) ≤ 2 * Real.log X := by
    refine le_trans ?_ hlog
    exact Real.log_le_log (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ (Nat.le_of_lt_succ (Finset.mem_range.mp hk))))
  have hband (k : ℕ) (hk : k ∈ Finset.range (K + 1)) :
      (∫ y in X..2 * X, ‖∑ c ∈ P k, V1e.Ve y h c.val.1‖ ^ 2) ≤
        (16 * D_mean * C2 * 2 ^ 15) * X ^ 3 * T₀ ^ (-197 / 100 : ℝ) * (Real.log X) ^ 15 := by
    let T_k : ℝ := (2 : ℝ) ^ (k + 1)
    have hTk2 : 2 ≤ T_k := by
      dsimp [T_k]; simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 1 ≤ k + 1 by omega)
    have hTkp : 0 < T_k := by linarith
    by_cases hTk_small : T_k ≤ T₀
    · have hemp : P k = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun c hc => by
        obtain ⟨hcS, hcT, _⟩ := Finset.mem_filter.mp hc
        linarith [(Finset.mem_filter.mp hcS).2.2]
      rw [hemp]; simp; positivity
    · push Not at hTk_small
      have hk_ne0 : k ≠ 0 := by
        intro hk0; subst hk0; dsimp [T_k] at hTk_small; norm_num at hTk_small; linarith
      have hhe : ∀ c ∈ P k, T_k / 2 ≤ |c.val.1.im| := by
        intro c hc
        have hl := (Finset.mem_filter.mp hc).2.2.resolve_left hk_ne0
        dsimp [T_k]; rw [pow_succ]; linarith
      have hV := Vqu.Full_V1c8 X T_k (2 / T_k) hXp hTk2 (P k)
        (fun c hc => (Finset.mem_filter.mp hc).2.1)
        (fun c _ => c.property.1.1.le)
        (fun c => (1 : ℂ) / c.val.1)
        (fun c hc => V1e.Vhl _ T_k hTkp (hhe c hc))
      change _ ≤ D_mean * (2 / T_k) ^ 2 * X ^ 3 * (Real.log T_k) ^ 2 * _ at hV
      have h1 : (∑ c ∈ P k, X ^ (2 * c.val.1.re - 2)) ≤ ((P k).card : ℝ) := by
        calc
          _ ≤ ∑ _c ∈ P k, (1 : ℝ) := Finset.sum_le_sum fun c _ =>
            Real.rpow_le_one_of_one_le_of_nonpos hX1 (by linarith [c.property.1.2.1])
          _ = _ := by simp
      have hcnt := hDens T_k (1 - δ_gap) hTk2 (by unfold δ_gap; norm_num)
        (by unfold δ_gap; norm_num) (P k)
        (fun c hc => (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2.1.le)
        (fun c hc => (Finset.mem_filter.mp hc).2.1)
      have hlog0 : 0 ≤ Real.log T_k := Real.log_nonneg (by linarith)
      have hTk_pow : (1 / T_k ^ 2) * T_k ^ (3 * (1 - (1 - δ_gap))) ≤ T₀ ^ (-197 / 100 : ℝ) := by
        have h1' : (1 / T_k ^ 2) * T_k ^ (3 * (1 - (1 - δ_gap))) = T_k ^ (-197 / 100 : ℝ) := by
          rw [show (3 : ℝ) * (1 - (1 - δ_gap)) = 3 / 100 by unfold δ_gap; ring,
            one_div, ← Real.rpow_natCast T_k 2, ← Real.rpow_neg hTkp.le, ← Real.rpow_add hTkp]
          norm_num
        rw [h1']
        exact Real.rpow_le_rpow_of_nonpos hT₀p hTk_small.le (by norm_num)
      refine (V1e.V1p0 _ _ X h hXp hh.le hhX).trans ?_
      calc
        4 * ∫ y in X..4 * X, ‖∑ c ∈ P k, (1 / c.val.1) * (y : ℂ) ^ c.val.1‖ ^ 2
          ≤ 4 * (D_mean * (2 / T_k) ^ 2 * X ^ 3 * (Real.log T_k) ^ 2 *
              (C2 * T_k ^ (3 * (1 - (1 - δ_gap))) * (Real.log T_k) ^ 13)) :=
            mul_le_mul_of_nonneg_left (hV.trans (mul_le_mul_of_nonneg_left (h1.trans hcnt) (by positivity)))
              (by norm_num)
        _ = 16 * D_mean * C2 * X ^ 3 * ((1 / T_k ^ 2) * T_k ^ (3 * (1 - (1 - δ_gap)))) *
              (Real.log T_k) ^ 15 := by ring
        _ ≤ 16 * D_mean * C2 * X ^ 3 * T₀ ^ (-197 / 100 : ℝ) * (2 * Real.log X) ^ 15 := by
            have hl15 : (Real.log T_k) ^ 15 ≤ (2 * Real.log X) ^ 15 :=
              pow_le_pow_left₀ hlog0 (hlogk k hk) 15
            have hnn1 : 0 ≤ (1 / T_k ^ 2) * T_k ^ (3 * (1 - (1 - δ_gap))) := by positivity
            have hnn2 : 0 ≤ (Real.log T_k) ^ 15 := pow_nonneg hlog0 15
            gcongr
        _ = (16 * D_mean * C2 * 2 ^ 15) * X ^ 3 * T₀ ^ (-197 / 100 : ℝ) * (Real.log X) ^ 15 := by ring
  have hid (y : ℝ) : (∑ c ∈ S_hi, V1e.Ve y h c.val.1) =
      ∑ k ∈ Finset.range (K + 1), ∑ c ∈ P k, V1e.Ve y h c.val.1 :=
    V6b.V9u S_hi (fun c => c.val.1.im) (fun c => V1e.Ve y h c.val.1) K
      (fun c hc => (Vx.V5l _ c).mp (Finset.mem_filter.mp hc).1)
  have hen : (∫ y in X..2 * X, ‖∑ c ∈ S_hi, V1e.Ve y h c.val.1‖ ^ 2) ≤
      ((K + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.range (K + 1),
        ∫ y in X..2 * X, ‖∑ c ∈ P k, V1e.Ve y h c.val.1‖ ^ 2 := by
    have hg := V6b.V1dr (Finset.range (K + 1))
      (fun k y => ∑ c ∈ P k, V1e.Ve y h c.val.1) X hXp.le
      (fun k _ => ((V6b.V6e (P k) (fun c => c.val.1) X h hXp hh.le hhX).norm.pow 2).intervalIntegrable_of_Icc (by linarith))
    simpa only [← hid, Finset.card_range] using hg
  have hcount := V6b.Vhn 1 K le_rfl X (by simpa using hlog)
  calc
    _ ≤ ((K + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.range (K + 1),
          ∫ y in X..2 * X, ‖∑ c ∈ P k, V1e.Ve y h c.val.1‖ ^ 2 := hen
    _ ≤ ((K + 1 : ℕ) : ℝ) * ∑ _k ∈ Finset.range (K + 1),
          (16 * D_mean * C2 * 2 ^ 15) * X ^ 3 * T₀ ^ (-197 / 100 : ℝ) * (Real.log X) ^ 15 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hband) (by positivity)
    _ = ((K + 1 : ℕ) : ℝ) ^ 2 * ((16 * D_mean * C2 * 2 ^ 15) * X ^ 3 *
          T₀ ^ (-197 / 100 : ℝ) * (Real.log X) ^ 15) := by simp [sq]; ring
    _ ≤ ((2 / Real.log 2) * Real.log X) ^ 2 * ((16 * D_mean * C2 * 2 ^ 15) * X ^ 3 *
          T₀ ^ (-197 / 100 : ℝ) * (Real.log X) ^ 15) := by
        gcongr; simpa only [Nat.cast_add, Nat.cast_one] using hcount
    _ = C_tot * X ^ 3 * T₀ ^ (-197 / 100 : ℝ) * (Real.log X) ^ 17 := by dsimp [C_tot]; ring

/-! #### Part 4B.4: Discrete short-window `L²` bounds from explicit formulas -/

private lemma V3q_sub_norm_le {f : ℝ → ℂ} {y δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M)
    (hf : ContinuousOn f (Set.Icc (y - δ) y))
    (hdiff : ∀ u ∈ Set.Icc (y - δ) y, ‖f u - f y‖ ≤ M) :
    ‖V6i.V3q f δ y - f y‖ ≤ M := by
  have hle : y - δ ≤ y := by linarith
  have hconst : f y = ((δ : ℂ)⁻¹) * ∫ _u in (y - δ)..y, f y := by
    rw [intervalIntegral.integral_const, Complex.real_smul]
    have hsub : y - (y - δ) = δ := by ring
    rw [hsub]
    have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
    field_simp [hδc]
  have hint1 : IntervalIntegrable f volume (y - δ) y := hf.intervalIntegrable_of_Icc hle
  have hint2 : IntervalIntegrable (fun _ => f y) volume (y - δ) y := intervalIntegrable_const
  unfold V6i.V3q
  conv_lhs => arg 1; arg 2; rw [hconst]
  rw [← mul_sub, ← intervalIntegral.integral_sub hint1 hint2, norm_mul, norm_inv,
    Complex.norm_real, Real.norm_of_nonneg hδ.le]
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const (C := M) (f := fun u => f u - f y)
    (a := y - δ) (b := y) (fun u hu => by
      rw [Set.uIoc_of_le hle] at hu
      exact hdiff u ⟨hu.1.le, hu.2⟩)
  have habs : |y - (y - δ)| = δ := by rw [show y - (y - δ) = δ by ring, abs_of_pos hδ]
  rw [habs] at hint_le
  calc
    δ⁻¹ * ‖∫ u in (y - δ)..y, (f u - f y)‖ ≤ δ⁻¹ * (M * δ) :=
      mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = M := by field_simp [hδ.ne']

private lemma V3q_continuousOn {f : ℝ → ℂ} {X δ : ℝ} (hX : 0 ≤ X) (hδ : 0 < δ)
    (hf : ContinuousOn f (Set.Icc (X - δ) (2 * X))) :
    ContinuousOn (V6i.V3q f δ) (Set.Icc X (2 * X)) := by
  have hsub : ∀ y ∈ Set.Icc X (2 * X), Set.uIcc (y - δ) y ⊆ Set.Icc (X - δ) (2 * X) := by
    intro y hy u hu
    rw [Set.uIcc_of_le (by linarith : y - δ ≤ y)] at hu
    exact ⟨by linarith [hy.1, hu.1], by linarith [hy.2, hu.2]⟩
  have hF : ContinuousOn (fun y : ℝ => ∫ u in (X - δ)..y, f u) (Set.Icc (X - δ) (2 * X)) := by
    intro y hy
    have hi : ∀ a ∈ Set.Icc (X - δ) (2 * X), ∀ b ∈ Set.Icc (X - δ) (2 * X),
        IntervalIntegrable f volume a b := by
      intro a ha b hb
      rcases le_total a b with hab | hba
      · exact (hf.mono (Set.Icc_subset_Icc ha.1 hb.2)).intervalIntegrable_of_Icc hab
      · exact ((hf.mono (Set.Icc_subset_Icc hb.1 ha.2)).intervalIntegrable_of_Icc hba).symm
    have hcont_at : ContinuousWithinAt (fun z => ∫ u in (X - δ)..z, f u) (Set.Icc (X - δ) (2 * X)) y := by
      have hbd : ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ Set.Icc (X - δ) (2 * X), ‖f u‖ ≤ M := by
        obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
        exact ⟨max 0 M, le_max_left _ _, fun u hu => (hM u hu).trans (le_max_right _ _)⟩
      obtain ⟨M, hM0, hM⟩ := hbd
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      refine ⟨ε / (M + 1), by positivity, fun z hz hdist => ?_⟩
      rw [dist_eq_norm]
      have heq : (∫ u in (X - δ)..z, f u) - (∫ u in (X - δ)..y, f u) = ∫ u in y..z, f u := by
        have h1 := intervalIntegral.integral_add_adjacent_intervals
          (hi (X - δ) ⟨le_rfl, by linarith⟩ y hy) (hi y hy z hz)
        exact (eq_sub_of_add_eq' h1).symm
      rw [heq]
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := M) (f := f) (a := y) (b := z)
        (fun u hu => by
          apply hM u
          rcases le_total y z with hyz | hzy
          · rw [Set.uIoc_of_le hyz] at hu; exact ⟨hy.1.trans hu.1.le, hu.2.trans hz.2⟩
          · rw [Set.uIoc_of_ge hzy] at hu; exact ⟨hz.1.trans hu.1.le, hu.2.trans hy.2⟩)
      refine hle.trans_lt ?_
      rw [Real.dist_eq] at hdist
      calc M * |z - y| ≤ (M + 1) * |z - y| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ < (M + 1) * (ε / (M + 1)) := mul_lt_mul_of_pos_left hdist (by positivity)
        _ = ε := mul_div_cancel₀ ε (by positivity)
    exact hcont_at
  have heq : Set.EqOn (V6i.V3q f δ)
      (fun y => ((δ : ℂ)⁻¹) * ((∫ u in (X - δ)..y, f u) - (∫ u in (X - δ)..(y - δ), f u)))
      (Set.Icc X (2 * X)) := by
    intro y hy
    unfold V6i.V3q
    congr 1
    have h1 : IntervalIntegrable f volume (X - δ) (y - δ) :=
      (hf.mono (Set.Icc_subset_Icc le_rfl (by linarith [hy.2]))).intervalIntegrable_of_Icc (by linarith [hy.1])
    have h2 : IntervalIntegrable f volume (y - δ) y :=
      (hf.mono (Set.Icc_subset_Icc (by linarith [hy.1]) hy.2)).intervalIntegrable_of_Icc (by linarith)
    exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals h1 h2)
  refine ContinuousOn.congr ?_ heq
  refine continuousOn_const.mul ((hF.mono (Set.Icc_subset_Icc (by linarith) le_rfl)).sub ?_)
  exact hF.comp (continuousOn_id.sub continuousOn_const) (fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩)

private lemma V3q_add {f g : ℝ → ℂ} {y δ : ℝ}
    (hf : IntervalIntegrable f volume (y - δ) y) (hg : IntervalIntegrable g volume (y - δ) y) :
    V6i.V3q (fun u => f u + g u) δ y = V6i.V3q f δ y + V6i.V3q g δ y := by
  unfold V6i.V3q
  rw [intervalIntegral.integral_add hf hg, mul_add]

private lemma norm_sum_four_sq_le (a b c d : ℂ) :
    ‖a + b + c + d‖ ^ 2 ≤ 4 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2) := by
  have h1 : ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ :=
    by linarith [norm_add_le (a + b + c) d, norm_add_le (a + b) c, norm_add_le a b]
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith only [h2, sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ - ‖c‖), sq_nonneg (‖a‖ - ‖d‖),
    sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖b‖ - ‖d‖), sq_nonneg (‖c‖ - ‖d‖)]

private lemma norm_sum_five_sq_le (a b c d e : ℂ) :
    ‖a + b + c + d + e‖ ^ 2 ≤ 5 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2 + ‖e‖ ^ 2) := by
  have h1 : ‖a + b + c + d + e‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ :=
    by linarith [norm_add_le (a + b + c + d) e, norm_add_le (a + b + c) d, norm_add_le (a + b) c, norm_add_le a b]
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith only [h2, sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ - ‖c‖), sq_nonneg (‖a‖ - ‖d‖),
    sq_nonneg (‖a‖ - ‖e‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖b‖ - ‖d‖), sq_nonneg (‖b‖ - ‖e‖),
    sq_nonneg (‖c‖ - ‖d‖), sq_nonneg (‖c‖ - ‖e‖), sq_nonneg (‖d‖ - ‖e‖)]

set_option maxRecDepth 100000 in
private lemma shiftH_bounds :
    ∀ᶠ Y : ℕ in atTop,
      0 < shiftH Y ∧
      (1 / 60 : ℝ) * (Y : ℝ) ^ (499 / 1000 : ℝ) ≤ (shiftH Y : ℝ) ∧
      (shiftH Y : ℝ) ≤ (Y : ℝ) ^ (1 / 2 : ℝ) ∧
      6 * (shiftH Y : ℝ) * lowRad Y ≤ 1 ∧
      shiftH Y < Y / 32 := by
  filter_upwards [eventually_beaumont_pow_geom, eventually_powScale_bounds,
      eventually_pow_le_rpow (c := 240) (a := (0 : ℝ)) (b := (499 / 1000 : ℝ)) (by norm_num) (by norm_num),
      eventually_pow_le_rpow (c := 64) (a := (1 / 2 : ℝ)) (b := (1 : ℝ)) (by norm_num) (by norm_num),
      eventually_ge_atTop (4000000 : ℕ)] with Y hg hgpow h240 h64 hY
  have hYp : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  have hwin_lo : (1 / 2 : ℝ) * (Y : ℝ) ^ (1 / 2 : ℝ) ≤ (winLen Y : ℝ) := by
    have hsq := Nat.lt_succ_sqrt' Y
    have hr : (Y : ℝ) ^ (1 / 2 : ℝ) < (winLen Y : ℝ) + 1 := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.sqrt_lt' (by positivity)).mpr (by exact_mod_cast hsq)
    have hY4 : (4 : ℝ) ≤ (Y : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.le_sqrt_of_sq_le (by exact_mod_cast (by omega : 16 ≤ Y))
    linarith only [hr, hY4]
  have hwin_hi : (winLen Y : ℝ) ≤ (Y : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' Y)
  have hgpos : (0 : ℝ) < (powScale Y : ℝ) := by exact_mod_cast (by omega : 0 < powScale Y)
  have hg2000 : (powScale Y : ℝ) ^ 2000 ≤ (Y : ℝ) ^ (1 / 1000 : ℝ) := by
    calc
      _ ≤ ((Y : ℝ) ^ (1 / 2000000 : ℝ)) ^ 2000 := pow_le_pow_left₀ hgpos.le hgpow.2.1 2000
      _ = (Y : ℝ) ^ (1 / 1000 : ℝ) := by rw [← Real.rpow_mul_natCast hYp.le]; norm_num
  have hRlo : (1 / 4 : ℝ) * (Y : ℝ) ^ (499 / 1000 : ℝ) ≤ (appR Y : ℝ) := by
    refine le_trans ?_ hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hden : (0 : ℝ) < 2 * (powScale Y : ℝ) ^ 2000 := by positivity
    rw [le_div_iff₀ hden]
    calc
      (1 / 4 : ℝ) * (Y : ℝ) ^ (499 / 1000 : ℝ) * (2 * (powScale Y : ℝ) ^ 2000)
        = (1 / 2 : ℝ) * (Y : ℝ) ^ (499 / 1000 : ℝ) * (powScale Y : ℝ) ^ 2000 := by ring
      _ ≤ (1 / 2 : ℝ) * (Y : ℝ) ^ (499 / 1000 : ℝ) * (Y : ℝ) ^ (1 / 1000 : ℝ) :=
          mul_le_mul_of_nonneg_left hg2000 (by positivity)
      _ = (1 / 2 : ℝ) * (Y : ℝ) ^ (1 / 2 : ℝ) := by rw [mul_assoc, ← Real.rpow_add hYp]; norm_num
      _ ≤ (winLen Y : ℝ) := hwin_lo
  have hY499 : (240 : ℝ) ≤ (Y : ℝ) ^ (499 / 1000 : ℝ) := by
    simpa only [Real.rpow_zero, mul_one] using h240
  -- Cleanly establish `shiftH_lo` without unreachable branches!
  have hsh_lo : (1 / 60 : ℝ) * (Y : ℝ) ^ (499 / 1000 : ℝ) ≤ (shiftH Y : ℝ) := by
    have hlt := Nat.lt_mul_div_succ (appR Y) (by norm_num : 0 < 12)
    have hltR : (appR Y : ℝ) < 12 * ((shiftH Y : ℝ) + 1) := by exact_mod_cast hlt
    linarith only [hRlo, hltR, hY499]
  have hsh_pos : 0 < shiftH Y := by
    have hRpos : (0 : ℝ) < (shiftH Y : ℝ) := by linarith only [hsh_lo, hY499]
    exact_mod_cast hRpos
  have hsh_hi : (shiftH Y : ℝ) ≤ (Y : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 : shiftH Y ≤ winLen Y := (Nat.div_le_self _ _).trans hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    exact (Nat.cast_le.mpr h1).trans hwin_hi
  have hwidth : 6 * (shiftH Y : ℝ) * lowRad Y ≤ 1 := by
    unfold lowRad
    have hRpos : (0 : ℝ) < (appR Y : ℝ) := by linarith only [hRlo, hY499]
    have h12 : 12 * (shiftH Y : ℝ) ≤ (appR Y : ℝ) := by
      exact_mod_cast Nat.mul_div_le (appR Y) 12
    rw [mul_div_assoc', div_le_one hRpos]
    linarith only [h12]
  have h32 : shiftH Y < Y / 32 := by
    have hY64 : 64 * (shiftH Y : ℝ) ≤ (Y : ℝ) := by
      have : 64 * (Y : ℝ) ^ (1 / 2 : ℝ) ≤ (Y : ℝ) := by simpa only [Real.rpow_one] using h64
      linarith only [hsh_hi, this]
    have hnat : 64 * shiftH Y ≤ Y := by exact_mod_cast hY64
    omega
  exact ⟨hsh_pos, hsh_lo, hsh_hi, hwidth, h32⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
/-- Discrete short-window `L²` power saving for primitive nonprincipal characters at `q ≤ lowQ Y`. -/
private theorem eventually_char_short_window_L2 :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y : ℕ in atTop, ∀ (q : ℕ), 1 ≤ q → q ≤ lowQ Y →
      ∀ F : Finset OAI.Ostmann.PrimitiveComplexCharacter,
        (∀ ψ ∈ F, ψ.modulus ≤ lowQ Y) → F.card ≤ q →
        (∑ ψ ∈ F, ∑ m ∈ Finset.Ico Y (2 * Y),
          ‖V7e.V4q ψ (shiftH Y) (m : ℝ) +
            ∑ i ∈ nearChar Y ψ, V1e.Ve (m : ℝ) (shiftH Y : ℝ) ((OAI.Ostmann.V1 ψ).zeros i)‖ ^ 2) ≤
          C * (shiftH Y : ℝ) ^ 2 * (Y : ℝ) ^ (1 - 1 / 400 : ℝ) := by
  obtain ⟨D_exp, hDexp, hV10t⟩ := BeaumontPolylogBoundary.largeModulus_V10t
  obtain ⟨C_bulk, hCbulk, hBulk⟩ := bulk_char_zero_L2
  obtain ⟨C_hi, hChi, hHi⟩ := high_near_char_zero_L2
  obtain ⟨C1, hC1, hDens⟩ := V1eq.Thin_family_three
  let C_out : ℝ := 5 * (16 * D_exp ^ 2 + 4 * C1 ^ 2 + 4 * C1 ^ 2 + 2 * C_bulk + 2 * C_hi + 1)
  refine ⟨C_out, by positivity, ?_⟩
  filter_upwards [shiftH_bounds, eventually_powScale_bounds,
      eventually_log_le_rpow (c := 2) (a := (1 / 40000 : ℝ)) (by norm_num) (by norm_num),
      eventually_pow_le_rpow (c := 1000000) (a := (1 / 400 : ℝ)) (b := (1 / 300 : ℝ)) (by norm_num) (by norm_num),
      eventually_pow_le_rpow (c := 1000000) (a := (99 / 100 : ℝ)) (b := (1 : ℝ)) (by norm_num) (by norm_num),
      eventually_ge_atTop (4000000 : ℕ)] with Y hsh hgpow hlog hpow1 hpow2 hY
  intro q hq1 hqQ F hF hFcard
  have hYp : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  have hY1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (by omega : 1 ≤ Y)
  have hY2_exp : Real.exp 1 ≤ (Y : ℝ) / 2 := by
    have he := Real.exp_one_lt_d9; linarith [show (4000000 : ℝ) ≤ (Y : ℝ) by exact_mod_cast hY]
  have hY_exp : Real.exp 1 ≤ (Y : ℝ) := by linarith
  have hQ1 : 1 ≤ lowQ Y := pow_pos (by omega : 0 < powScale Y) 1000
  have hQ_le : (lowQ Y : ℝ) ≤ (Y : ℝ) ^ (1 / 2000 : ℝ) := by
    unfold lowQ
    calc
      ((powScale Y ^ 1000 : ℕ) : ℝ) = (powScale Y : ℝ) ^ 1000 := by push_cast; rfl
      _ ≤ ((Y : ℝ) ^ (1 / 2000000 : ℝ)) ^ 1000 := pow_le_pow_left₀ (by positivity) hgpow.2.1 1000
      _ = (Y : ℝ) ^ (1 / 2000 : ℝ) := by rw [← Real.rpow_mul_natCast hYp.le]; norm_num
  have hQ_le_Y : (lowQ Y : ℝ) ≤ (Y : ℝ) :=
    hQ_le.trans (Real.rpow_le_self_of_one_le hY1 (by norm_num))
  let h := shiftH Y
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hsh.1
  have hh_lo : (1 / 60 : ℝ) * (Y : ℝ) ^ (499 / 1000 : ℝ) ≤ (h : ℝ) := hsh.2.1
  have hh_hi : (h : ℝ) ≤ (Y : ℝ) ^ (1 / 2 : ℝ) := hsh.2.2.1
  have hh_le_Y2 : (h : ℝ) ≤ (Y : ℝ) / 2 := by
    have : (h : ℝ) ≤ (Y : ℝ) / 32 := by
      have h1 : h ≤ Y / 32 := hsh.2.2.2.2.le
      have h2 : 32 * h ≤ Y := (Nat.le_div_iff_mul_le (by norm_num)).mp h1 |>.trans_eq (by ring) |> fun h' => by omega
      have h2R : 32 * (h : ℝ) ≤ (Y : ℝ) := by exact_mod_cast h2
      linarith
    linarith
  have hh_le_Y : (h : ℝ) ≤ (Y : ℝ) := by linarith
  -- Choose `δ_sm = Y^(1/12)` and `U = 2^(K + 1) ∈ [Y^(3/2), 4 * Y^(3/2)]`
  let δ_sm : ℝ := (Y : ℝ) ^ (1 / 12 : ℝ)
  have hδ_ge1 : 1 ≤ δ_sm := Real.one_le_rpow hY1 (by norm_num)
  have hδ_pos : 0 < δ_sm := by linarith
  have hδ_le : δ_sm ≤ (Y : ℝ) / 2 := by
    have h1 : δ_sm ≤ (Y : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
    have h2 : (Y : ℝ) ^ (1 / 2 : ℝ) ≤ (Y : ℝ) / 2 := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.sqrt_le_iff).mpr ⟨by positivity, by nlinarith [show (4000000 : ℝ) ≤ (Y : ℝ) by exact_mod_cast hY]⟩
    linarith
  let K : ℕ := Nat.log 2 ⌈(Y : ℝ) ^ (3 / 2 : ℝ)⌉₊
  let U : ℝ := (2 : ℝ) ^ (K + 1)
  have hU_lo : (Y : ℝ) ^ (3 / 2 : ℝ) ≤ U := by
    have h1 : (Y : ℝ) ^ (3 / 2 : ℝ) ≤ (⌈(Y : ℝ) ^ (3 / 2 : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ⌈(Y : ℝ) ^ (3 / 2 : ℝ)⌉₊ < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have h2R : (⌈(Y : ℝ) ^ (3 / 2 : ℝ)⌉₊ : ℝ) < U := by unfold U; exact_mod_cast h2
    linarith
  have hU_hi : U ≤ 4 * (Y : ℝ) ^ (3 / 2 : ℝ) := by
    have hceil_pos : ⌈(Y : ℝ) ^ (3 / 2 : ℝ)⌉₊ ≠ 0 := by
      have : (1 : ℝ) ≤ (Y : ℝ) ^ (3 / 2 : ℝ) := Real.one_le_rpow hY1 (by norm_num)
      have : 1 ≤ ⌈(Y : ℝ) ^ (3 / 2 : ℝ)⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
        intro hz; have := Nat.le_ceil ((Y : ℝ) ^ (3 / 2 : ℝ)); rw [hz] at this; norm_num at this; linarith)
      omega
    have h1 : 2 ^ K ≤ ⌈(Y : ℝ) ^ (3 / 2 : ℝ)⌉₊ := Nat.pow_log_le_self 2 hceil_pos
    have h1R : (2 : ℝ) ^ K ≤ (⌈(Y : ℝ) ^ (3 / 2 : ℝ)⌉₊ : ℝ) := by exact_mod_cast h1
    have h2 : (⌈(Y : ℝ) ^ (3 / 2 : ℝ)⌉₊ : ℝ) < (Y : ℝ) ^ (3 / 2 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hY32 : (1 : ℝ) ≤ (Y : ℝ) ^ (3 / 2 : ℝ) := Real.one_le_rpow hY1 (by norm_num)
    have : U = 2 * (2 : ℝ) ^ K := by dsimp [U]; rw [pow_succ]; ring
    linarith
  have hU2 : 2 ≤ U := by
    have h1 : (2 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (by omega : 2 ≤ Y)
    have h2 : (Y : ℝ) ≤ (Y : ℝ) ^ (3 / 2 : ℝ) := by
      conv_lhs => rw [← Real.rpow_one (Y : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
    linarith
  have hTnear_le_U : T_near Y ≤ U :=
    (Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num : (55 / 100 : ℝ) ≤ 3 / 2)).trans hU_lo
  have hTnear_ge2 : 2 ≤ T_near Y := by
    unfold T_near
    have h4 : (2 : ℝ) ≤ (Y : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.le_sqrt_of_sq_le (by exact_mod_cast (by omega : 4 ≤ Y))
    exact h4.trans (Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num))
  -- Verify log and scale conditions for BOTH `X' = Y / 2` and `X' = Y`
  have hlog_Y2 : Real.log ((lowQ Y : ℝ) * U) ≤ 2 * Real.log ((Y : ℝ) / 2) := by
    have hprod : (lowQ Y : ℝ) * U ≤ ((Y : ℝ) / 2) ^ 2 := by
      have h1 : (lowQ Y : ℝ) * U ≤ 4 * (Y : ℝ) ^ (3001 / 2000 : ℝ) := by
        calc (lowQ Y : ℝ) * U ≤ (Y : ℝ) ^ (1 / 2000 : ℝ) * (4 * (Y : ℝ) ^ (3 / 2 : ℝ)) := by gcongr
          _ = 4 * ((Y : ℝ) ^ (1 / 2000 : ℝ) * (Y : ℝ) ^ (3 / 2 : ℝ)) := by ring
          _ = 4 * (Y : ℝ) ^ (3001 / 2000 : ℝ) := by rw [← Real.rpow_add hYp]; norm_num
      have h2 : 16 * (Y : ℝ) ^ (3001 / 2000 : ℝ) ≤ (Y : ℝ) ^ 2 := by
        have h16 : (16 : ℝ) ≤ (Y : ℝ) ^ (999 / 2000 : ℝ) := by
          have : (2000 : ℝ) ≤ (Y : ℝ) ^ (1 / 2 : ℝ) := by
            rw [← Real.sqrt_eq_rpow]; exact Real.le_sqrt_of_sq_le (by exact_mod_cast hY)
          have hpow : (Y : ℝ) ^ (999 / 2000 : ℝ) ≥ (Y : ℝ) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
          have h14 : (16 : ℝ) ≤ (Y : ℝ) ^ (1 / 4 : ℝ) := by
            have h16_4 : (16 : ℝ) ^ (4 : ℕ) ≤ (Y : ℝ) := by exact_mod_cast (by omega : 16 ^ 4 ≤ Y)
            have := Real.rpow_le_rpow (by positivity) h16_4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
            rwa [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 16), show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at this
          linarith
        calc 16 * (Y : ℝ) ^ (3001 / 2000 : ℝ)
            ≤ (Y : ℝ) ^ (999 / 2000 : ℝ) * (Y : ℝ) ^ (3001 / 2000 : ℝ) :=
              mul_le_mul_of_nonneg_right h16 (by positivity)
          _ = (Y : ℝ) ^ (2 : ℝ) := by rw [← Real.rpow_add hYp]; norm_num
          _ = (Y : ℝ) ^ 2 := Real.rpow_ofNat _ 2
      linarith
    have h := Real.log_le_log (by positivity) hprod
    simpa [Real.log_pow] using h
  have hlog_Y : Real.log ((lowQ Y : ℝ) * U) ≤ 2 * Real.log (Y : ℝ) :=
    hlog_Y2.trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by linarith)) (by norm_num))
  have hscale_Y2 : (lowQ Y : ℝ) ^ 2 / ((h : ℝ) / ((Y : ℝ) / 2)) ≤ ((Y : ℝ) / 2) ^ (5 / 9 : ℝ) := by
    have hQ2 : (lowQ Y : ℝ) ^ 2 ≤ (Y : ℝ) ^ (1 / 1000 : ℝ) := by
      calc _ ≤ ((Y : ℝ) ^ (1 / 2000 : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hQ_le 2
        _ = (Y : ℝ) ^ (1 / 1000 : ℝ) := by rw [← Real.rpow_mul_natCast hYp.le]; norm_num
    have hquot : (lowQ Y : ℝ) ^ 2 / ((h : ℝ) / ((Y : ℝ) / 2)) ≤ 30 * (Y : ℝ) ^ (502 / 1000 : ℝ) := by
      rw [div_div_eq_mul_div, div_le_iff₀ hh_pos]
      calc
        (lowQ Y : ℝ) ^ 2 * ((Y : ℝ) / 2)
          ≤ (Y : ℝ) ^ (1 / 1000 : ℝ) * ((Y : ℝ) / 2) := by gcongr
        _ = (30 * (Y : ℝ) ^ (502 / 1000 : ℝ)) * ((1 / 60 : ℝ) * (Y : ℝ) ^ (499 / 1000 : ℝ)) := by
            have : (Y : ℝ) ^ (502 / 1000 : ℝ) * (Y : ℝ) ^ (499 / 1000 : ℝ) = (Y : ℝ) ^ (1 / 1000 : ℝ) * (Y : ℝ) := by
              rw [← Real.rpow_add hYp]
              conv_rhs => rhs; rw [← Real.rpow_one (Y : ℝ)]
              rw [← Real.rpow_add hYp]; norm_num
            linear_combination (1 / 2 : ℝ) * this.symm
        _ ≤ (30 * (Y : ℝ) ^ (502 / 1000 : ℝ)) * (h : ℝ) :=
            mul_le_mul_of_nonneg_left hh_lo (by positivity)
    refine hquot.trans ?_
    have hhalf : (1 / 2 : ℝ) * (Y : ℝ) ^ (5 / 9 : ℝ) ≤ ((Y : ℝ) / 2) ^ (5 / 9 : ℝ) := by
      conv_rhs => rw [div_eq_mul_inv, Real.mul_rpow hYp.le (by positivity), mul_comm]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [← Real.rpow_neg_one, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have : (2 : ℝ) ^ (-1 : ℝ) ≤ (2 : ℝ) ^ ((-1 : ℝ) * (5 / 9 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      simpa [Real.rpow_neg_one] using this
    have h60 : 60 * (Y : ℝ) ^ (502 / 1000 : ℝ) ≤ (Y : ℝ) ^ (5 / 9 : ℝ) := by
      have hgap : (60 : ℝ) ≤ (Y : ℝ) ^ (1 / 20 : ℝ) := by
        have hYpow : (1000000 : ℝ) * (Y : ℝ) ^ (99 / 100 : ℝ) ≤ (Y : ℝ) := by simpa only [Real.rpow_one] using hpow2
        have h100 : (1000000 : ℝ) ≤ (Y : ℝ) ^ (1 / 100 : ℝ) := by
          have : (Y : ℝ) = (Y : ℝ) ^ (1 / 100 : ℝ) * (Y : ℝ) ^ (99 / 100 : ℝ) := by
            rw [← Real.rpow_add hYp]; norm_num
          exact le_of_mul_le_mul_right (hYpow.trans_eq this) (Real.rpow_pos_of_pos hYp _)
        exact (by linarith : (60 : ℝ) ≤ 1000000).trans
          (h100.trans (Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)))
      calc
        60 * (Y : ℝ) ^ (502 / 1000 : ℝ)
          ≤ (Y : ℝ) ^ (1 / 20 : ℝ) * (Y : ℝ) ^ (502 / 1000 : ℝ) := mul_le_mul_of_nonneg_right hgap (by positivity)
        _ = (Y : ℝ) ^ (552 / 1000 : ℝ) := by rw [← Real.rpow_add hYp]; norm_num
        _ ≤ (Y : ℝ) ^ (5 / 9 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
    linarith
  have hscale_Y : (lowQ Y : ℝ) ^ 2 / ((h : ℝ) / (Y : ℝ)) ≤ (Y : ℝ) ^ (5 / 9 : ℝ) := by
    have h1 : (lowQ Y : ℝ) ^ 2 / ((h : ℝ) / (Y : ℝ)) = 2 * ((lowQ Y : ℝ) ^ 2 / ((h : ℝ) / ((Y : ℝ) / 2))) := by
      field_simp [hh_pos.ne', hYp.ne']
    rw [h1]
    have h2 : 2 * ((Y : ℝ) / 2) ^ (5 / 9 : ℝ) ≤ 2 * (Y : ℝ) ^ (5 / 9 : ℝ) := by gcongr; linarith
    -- Better: directly bound `60 * Y^(502/1000) ≤ Y^(5/9)`!
    have hQ2 : (lowQ Y : ℝ) ^ 2 ≤ (Y : ℝ) ^ (1 / 1000 : ℝ) := by
      calc _ ≤ ((Y : ℝ) ^ (1 / 2000 : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hQ_le 2
        _ = (Y : ℝ) ^ (1 / 1000 : ℝ) := by rw [← Real.rpow_mul_natCast hYp.le]; norm_num
    rw [← h1, div_div_eq_mul_div, div_le_iff₀ hh_pos]
    have h60 : 60 * (Y : ℝ) ^ (502 / 1000 : ℝ) ≤ (Y : ℝ) ^ (5 / 9 : ℝ) := by
      have hYpow : (1000000 : ℝ) * (Y : ℝ) ^ (99 / 100 : ℝ) ≤ (Y : ℝ) := by simpa only [Real.rpow_one] using hpow2
      have h100 : (1000000 : ℝ) ≤ (Y : ℝ) ^ (1 / 100 : ℝ) := by
        have : (Y : ℝ) = (Y : ℝ) ^ (1 / 100 : ℝ) * (Y : ℝ) ^ (99 / 100 : ℝ) := by
          rw [← Real.rpow_add hYp]; norm_num
        exact le_of_mul_le_mul_right (hYpow.trans_eq this) (Real.rpow_pos_of_pos hYp _)
      calc 60 * (Y : ℝ) ^ (502 / 1000 : ℝ)
          ≤ (Y : ℝ) ^ (1 / 20 : ℝ) * (Y : ℝ) ^ (502 / 1000 : ℝ) :=
            mul_le_mul_of_nonneg_right ((by linarith : (60 : ℝ) ≤ 1000000).trans
              (h100.trans (Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)))) (by positivity)
        _ = (Y : ℝ) ^ (552 / 1000 : ℝ) := by rw [← Real.rpow_add hYp]; norm_num
        _ ≤ (Y : ℝ) ^ (5 / 9 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
    calc
      (lowQ Y : ℝ) ^ 2 * (Y : ℝ)
        ≤ (Y : ℝ) ^ (1 / 1000 : ℝ) * (Y : ℝ) := by gcongr
      _ = (60 * (Y : ℝ) ^ (502 / 1000 : ℝ)) * ((1 / 60 : ℝ) * (Y : ℝ) ^ (499 / 1000 : ℝ)) := by
          have : (Y : ℝ) ^ (502 / 1000 : ℝ) * (Y : ℝ) ^ (499 / 1000 : ℝ) = (Y : ℝ) ^ (1 / 1000 : ℝ) * (Y : ℝ) := by
            rw [← Real.rpow_add hYp]
            conv_rhs => rhs; rw [← Real.rpow_one (Y : ℝ)]
            rw [← Real.rpow_add hYp]; norm_num
          linear_combination this.symm
      _ ≤ (Y : ℝ) ^ (5 / 9 : ℝ) * (h : ℝ) :=
          mul_le_mul h60 hh_lo (by positivity) (by positivity)
  -- Define bulk and high-near zero sets for each `ψ ∈ F`
  let S_bulk (ψ : OAI.Ostmann.PrimitiveComplexCharacter) :=
    ((OAI.Ostmann.V1 ψ).V14 U).filter (fun i => ((OAI.Ostmann.V1 ψ).zeros i).re ≤ 1 - δ_gap)
  let S_hi (ψ : OAI.Ostmann.PrimitiveComplexCharacter) :=
    ((OAI.Ostmann.V1 ψ).V14 U).filter (fun i =>
      1 - δ_gap < ((OAI.Ostmann.V1 ψ).zeros i).re ∧ T_near Y < |((OAI.Ostmann.V1 ψ).zeros i).im|)
  have hsplit_V14 (ψ : OAI.Ostmann.PrimitiveComplexCharacter) (u : ℝ) :
      (∑ i ∈ (OAI.Ostmann.V1 ψ).V14 U, V1e.Ve u (h : ℝ) ((OAI.Ostmann.V1 ψ).zeros i)) =
        (∑ i ∈ nearChar Y ψ, V1e.Ve u (h : ℝ) ((OAI.Ostmann.V1 ψ).zeros i)) +
        (∑ i ∈ S_bulk ψ, V1e.Ve u (h : ℝ) ((OAI.Ostmann.V1 ψ).zeros i)) +
        (∑ i ∈ S_hi ψ, V1e.Ve u (h : ℝ) ((OAI.Ostmann.V1 ψ).zeros i)) := by
    have hdisj1 : Disjoint (nearChar Y ψ) (S_bulk ψ) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
    have hdisj2 : Disjoint (nearChar Y ψ ∪ S_bulk ψ) (S_hi ψ) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      obtain ⟨_, hre, him⟩ := Finset.mem_filter.mp h2
      rcases Finset.mem_union.mp h1 with ha | hb
      · have hle := ((OAI.Ostmann.V1 ψ).V2r (T_near Y) i).mp (Finset.mem_filter.mp ha).1
        linarith
      · linarith [(Finset.mem_filter.mp hb).2]
    have hunion : (OAI.Ostmann.V1 ψ).V14 U = (nearChar Y ψ ∪ S_bulk ψ) ∪ S_hi ψ := by
      ext i
      simp only [Finset.mem_union, nearChar, S_bulk, S_hi, Finset.mem_filter]
      constructor
      · intro hi
        by_cases hre : ((OAI.Ostmann.V1 ψ).zeros i).re ≤ 1 - δ_gap
        · exact Or.inl (Or.inr ⟨hi, hre⟩)
        · push Not at hre
          by_cases him : |((OAI.Ostmann.V1 ψ).zeros i).im| ≤ T_near Y
          · exact Or.inl (Or.inl ⟨((OAI.Ostmann.V1 ψ).V2r _ i).mpr him, hre⟩)
          · push Not at him
            exact Or.inr ⟨hi, hre, him⟩
      · rintro ((⟨h1, _⟩ | ⟨h1, _⟩) | ⟨h1, _, _⟩)
        · exact ((OAI.Ostmann.V1 ψ).V2r U i).mpr
            ((((OAI.Ostmann.V1 ψ).V2r (T_near Y) i).mp h1).trans hTnear_le_U)
        · exact h1
        · exact h1
    rw [hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
  -- Explicit-formula residual constant `E_res`
  let E_res : ℝ := D_exp * (δ_sm * Real.log (Y : ℝ) + Real.sqrt (Y : ℝ) * Real.log (Y : ℝ) / δ_sm +
    (lowQ Y : ℝ) ^ 2 * (Y : ℝ) ^ 2 * Real.log ((lowQ Y : ℝ) * U) / (δ_sm * U))
  have hEres_nn : 0 ≤ E_res := by
    dsimp [E_res]
    have hlogY0 : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg hY1
    have hlogQU0 : 0 ≤ Real.log ((lowQ Y : ℝ) * U) :=
      Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hQ1) (by linarith))
    positivity
  -- Per-character discrete sum bound via integrating pointwise over `(m, m + 1)`
  have hchar_sum (ψ : OAI.Ostmann.PrimitiveComplexCharacter) (hψ : ψ ∈ F) :
      (∑ m ∈ Finset.Ico Y (2 * Y),
        ‖V7e.V4q ψ h (m : ℝ) +
          ∑ i ∈ nearChar Y ψ, V1e.Ve (m : ℝ) (h : ℝ) ((OAI.Ostmann.V1 ψ).zeros i)‖ ^ 2) ≤
        5 * ((Y : ℝ) * E_res ^ 2 +
          (Y : ℝ) * (2 * δ_sm * ((nearChar Y ψ).card : ℝ)) ^ 2 +
          (Y : ℝ) * (2 * ((nearChar Y ψ).card : ℝ)) ^ 2 +
          (∫ u in ((Y : ℝ) / 2)..((2 * Y : ℕ) : ℝ), ‖∑ i ∈ S_bulk ψ, V1e.Ve u (h : ℝ) ((OAI.Ostmann.V1 ψ).zeros i)‖ ^ 2) +
          (∫ u in ((Y : ℝ) / 2)..((2 * Y : ℕ) : ℝ), ‖∑ i ∈ S_hi ψ, V1e.Ve u (h : ℝ) ((OAI.Ostmann.V1 ψ).zeros i)‖ ^ 2)) := by
    let f_near (u : ℝ) : ℂ := ∑ i ∈ nearChar Y ψ, V1e.Ve u (h : ℝ) ((OAI.Ostmann.V1 ψ).zeros i)
    let f_bulk (u : ℝ) : ℂ := ∑ i ∈ S_bulk ψ, V1e.Ve u (h : ℝ) ((OAI.Ostmann.V1 ψ).zeros i)
    let f_hi (u : ℝ) : ℂ := ∑ i ∈ S_hi ψ, V1e.Ve u (h : ℝ) ((OAI.Ostmann.V1 ψ).zeros i)
    have hc_base (S : Finset ℕ) : ContinuousOn (fun u => ∑ i ∈ S, V1e.Ve u (h : ℝ) ((OAI.Ostmann.V1 ψ).zeros i))
        (Set.Icc ((Y : ℝ) / 2) (2 * (Y : ℝ))) := by
      have h1 := V6b.V6e S (OAI.Ostmann.V1 ψ).zeros ((Y : ℝ) / 2) (h : ℝ) (by positivity) hh_pos.le hh_le_Y2
      have h2 := V6b.V6e S (OAI.Ostmann.V1 ψ).zeros (Y : ℝ) (h : ℝ) hYp hh_pos.le hh_le_Y
      have hunion : Set.Icc ((Y : ℝ) / 2) (2 * (Y : ℝ)) =
          Set.Icc ((Y : ℝ) / 2) (2 * ((Y : ℝ) / 2)) ∪ Set.Icc (Y : ℝ) (2 * (Y : ℝ)) := by
        ext u; simp only [Set.mem_Icc, Set.mem_union]; constructor <;> intro hu
        · rcases le_total u (Y : ℝ) with hle | hge
          · left; exact ⟨hu.1, by linarith⟩
          · right; exact ⟨hge, hu.2⟩
        · rcases hu with h' | h' <;> exact ⟨by linarith [h'.1], by linarith [h'.2]⟩
      rw [hunion]
      exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
    have hc_near := (hc_base (nearChar Y ψ)).mono (Set.Icc_subset_Icc (by linarith) le_rfl :
      Set.Icc ((Y : ℝ) - δ_sm) (2 * (Y : ℝ)) ⊆ Set.Icc ((Y : ℝ) / 2) (2 * (Y : ℝ)))
    have hc_bulk := (hc_base (S_bulk ψ)).mono (Set.Icc_subset_Icc (by linarith) le_rfl :
      Set.Icc ((Y : ℝ) - δ_sm) (2 * (Y : ℝ)) ⊆ Set.Icc ((Y : ℝ) / 2) (2 * (Y : ℝ)))
    have hc_hi := (hc_base (S_hi ψ)).mono (Set.Icc_subset_Icc (by linarith) le_rfl :
      Set.Icc ((Y : ℝ) - δ_sm) (2 * (Y : ℝ)) ⊆ Set.Icc ((Y : ℝ) / 2) (2 * (Y : ℝ)))
    have hc_V3q_bulk : ContinuousOn (fun y => ‖V6i.V3q f_bulk δ_sm y‖ ^ 2) (Set.Icc (Y : ℝ) (2 * (Y : ℝ))) :=
      (V3q_continuousOn hYp.le hδ_pos hc_bulk).norm.pow 2
    have hc_V3q_hi : ContinuousOn (fun y => ‖V6i.V3q f_hi δ_sm y‖ ^ 2) (Set.Icc (Y : ℝ) (2 * (Y : ℝ))) :=
      (V3q_continuousOn hYp.le hδ_pos hc_hi).norm.pow 2
    have hm_bound (m : ℕ) (hm : m ∈ Finset.Ico Y (2 * Y)) :
        ‖V7e.V4q ψ h (m : ℝ) + f_near (m : ℝ)‖ ^ 2 ≤
          5 * (E_res ^ 2 + (2 * δ_sm * ((nearChar Y ψ).card : ℝ)) ^ 2 +
            (2 * ((nearChar Y ψ).card : ℝ)) ^ 2 +
            (∫ y in (m : ℝ)..((m + 1 : ℕ) : ℝ), ‖V6i.V3q f_bulk δ_sm y‖ ^ 2) +
            (∫ y in (m : ℝ)..((m + 1 : ℕ) : ℝ), ‖V6i.V3q f_hi δ_sm y‖ ^ 2)) := by
      have hmm := Finset.mem_Ico.mp hm
      have hm_le : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
      have hsub_m : Set.Icc (m : ℝ) ((m + 1 : ℕ) : ℝ) ⊆ Set.Icc (Y : ℝ) (2 * (Y : ℝ)) := fun y hy =>
        ⟨(by exact_mod_cast hmm.1 : (Y : ℝ) ≤ m).trans hy.1,
         hy.2.trans (by exact_mod_cast (by omega : m + 1 ≤ 2 * Y))⟩
      have hpt : ∀ y ∈ Set.Ioo (m : ℝ) ((m + 1 : ℕ) : ℝ),
          ‖V7e.V4q ψ h (m : ℝ) + f_near (m : ℝ)‖ ^ 2 ≤
            5 * (E_res ^ 2 + (2 * δ_sm * ((nearChar Y ψ).card : ℝ)) ^ 2 +
              (2 * ((nearChar Y ψ).card : ℝ)) ^ 2 +
              ‖V6i.V3q f_bulk δ_sm y‖ ^ 2 + ‖V6i.V3q f_hi δ_sm y‖ ^ 2) := by
        intro y hy
        have hyI : y ∈ Set.Icc (Y : ℝ) (2 * (Y : ℝ)) := hsub_m ⟨hy.1.le, hy.2.le⟩
        have hfl : ⌊y⌋₊ = m := Nat.floor_eq_iff (le_trans hYp.le hyI.1) |>.mpr
          ⟨hy.1.le, by push_cast at hy; exact hy.2⟩
        have hV4_eq : V7e.V4q ψ h (m : ℝ) = V7e.V4q ψ h y := by
          unfold V7e.V4q V2h.V9a; rw [hfl, Nat.floor_natCast]
        have hsub_y : Set.Icc (y - δ_sm) y ⊆ Set.Icc ((Y : ℝ) - δ_sm) (2 * (Y : ℝ)) :=
          Set.Icc_subset_Icc (by linarith [hyI.1]) hyI.2
        have hint_n : IntervalIntegrable f_near volume (y - δ_sm) y :=
          (hc_near.mono hsub_y).intervalIntegrable_of_Icc (by linarith)
        have hint_b : IntervalIntegrable f_bulk volume (y - δ_sm) y :=
          (hc_bulk.mono hsub_y).intervalIntegrable_of_Icc (by linarith)
        have hint_h : IntervalIntegrable f_hi volume (y - δ_sm) y :=
          (hc_hi.mono hsub_y).intervalIntegrable_of_Icc (by linarith)
        have hV3_split : V6i.V3q (fun u => ∑ i ∈ (OAI.Ostmann.V1 ψ).V14 U,
              V1e.Ve u (h : ℝ) ((OAI.Ostmann.V1 ψ).zeros i)) δ_sm y =
            V6i.V3q f_near δ_sm y + V6i.V3q f_bulk δ_sm y + V6i.V3q f_hi δ_sm y := by
          have heq : (fun u => ∑ i ∈ (OAI.Ostmann.V1 ψ).V14 U, V1e.Ve u (h : ℝ) ((OAI.Ostmann.V1 ψ).zeros i)) =
              fun u => (f_near u + f_bulk u) + f_hi u := funext fun u => hsplit_V14 ψ u
          rw [heq, V3q_add (hint_n.add hint_b) hint_h, V3q_add hint_n hint_b]
        have hdecomp : V7e.V4q ψ h (m : ℝ) + f_near (m : ℝ) =
            (V7e.V4q ψ h y + V6i.V3q (fun u => ∑ i ∈ (OAI.Ostmann.V1 ψ).V14 U,
              V1e.Ve u (h : ℝ) ((OAI.Ostmann.V1 ψ).zeros i)) δ_sm y) +
            (f_near y - V6i.V3q f_near δ_sm y) +
            (f_near (m : ℝ) - f_near y) +
            (-V6i.V3q f_bulk δ_sm y) + (-V6i.V3q f_hi δ_sm y) := by
          rw [hV4_eq, hV3_split]; ring
        rw [hdecomp]
        refine (norm_sum_five_sq_le _ _ _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
        have ht1 : ‖V7e.V4q ψ h y + V6i.V3q (fun u => ∑ i ∈ (OAI.Ostmann.V1 ψ).V14 U,
              V1e.Ve u (h : ℝ) ((OAI.Ostmann.V1 ψ).zeros i)) δ_sm y‖ ≤ E_res :=
          hV10t (lowQ Y) hQ1 (Y : ℝ) y δ_sm U h (by exact_mod_cast (by omega : 4 ≤ Y))
            hyI hh_le_Y hδ_ge1 hδ_le hU2 hQ_le_Y ψ (hF ψ hψ)
        have ht2 : ‖f_near y - V6i.V3q f_near δ_sm y‖ ≤ 2 * δ_sm * ((nearChar Y ψ).card : ℝ) := by
          rw [norm_sub_rev]
          refine V3q_sub_norm_le hδ_pos (by positivity) (hc_near.mono hsub_y) fun u hu => ?_
          dsimp [f_near]
          rw [← Finset.sum_sub_distrib]
          refine (norm_sum_le _ _).trans ?_
          calc
            _ ≤ ∑ _i ∈ nearChar Y ψ, 2 * δ_sm := Finset.sum_le_sum fun i hi => by
              have hst := (OAI.Ostmann.V1 ψ).in_strip i
              have hne : ((OAI.Ostmann.V1 ψ).zeros i) ≠ 0 := by
                intro hz; have := hst.1; rw [hz] at this; simp at this
              have hu1 : 1 ≤ u := le_trans (by linarith [show (4000000 : ℝ) ≤ Y by exact_mod_cast hY]) (hsub_y hu).1
              have hy1 : 1 ≤ y := hY1.trans hyI.1
              refine (Ve_lip hu1 hy1 hh_pos.le hst.2.le hne).trans ?_
              have : |u - y| ≤ δ_sm := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
              linarith
            _ = 2 * δ_sm * ((nearChar Y ψ).card : ℝ) := by simp [mul_comm]
        have ht3 : ‖f_near (m : ℝ) - f_near y‖ ≤ 2 * ((nearChar Y ψ).card : ℝ) := by
          dsimp [f_near]
          rw [← Finset.sum_sub_distrib]
          refine (norm_sum_le _ _).trans ?_
          calc
            _ ≤ ∑ _i ∈ nearChar Y ψ, (2 : ℝ) := Finset.sum_le_sum fun i _ => by
              have hst := (OAI.Ostmann.V1 ψ).in_strip i
              have hne : ((OAI.Ostmann.V1 ψ).zeros i) ≠ 0 := by
                intro hz; have := hst.1; rw [hz] at this; simp at this
              have hm1 : (1 : ℝ) ≤ (m : ℝ) := hY1.trans (by exact_mod_cast hmm.1)
              have hy1 : (1 : ℝ) ≤ y := hY1.trans hyI.1
              refine (Ve_lip hm1 hy1 hh_pos.le hst.2.le hne).trans ?_
              have : |(m : ℝ) - y| ≤ 1 := by
                push_cast at hy; exact abs_le.mpr ⟨by linarith [hy.2], by linarith [hy.1]⟩
              linarith
            _ = 2 * ((nearChar Y ψ).card : ℝ) := by simp [mul_comm]
        simp only [norm_neg]
        have hs1 := pow_le_pow_left₀ (norm_nonneg _) ht1 2
        have hs2 := pow_le_pow_left₀ (norm_nonneg _) ht2 2
        have hs3 := pow_le_pow_left₀ (norm_nonneg _) ht3 2
        linarith only [hs1, hs2, hs3]
      -- Integrate `hpt` over `y ∈ (m, m + 1)` (whose length is `1`)
      have hlen1 : ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 := by push_cast; ring
      have hconst_int : (∫ _y in (m : ℝ)..((m + 1 : ℕ) : ℝ),
          ‖V7e.V4q ψ h (m : ℝ) + f_near (m : ℝ)‖ ^ 2) =
          ‖V7e.V4q ψ h (m : ℝ) + f_near (m : ℝ)‖ ^ 2 := by
        rw [intervalIntegral.integral_const, smul_eq_mul, hlen1, one_mul]
      have hib : IntervalIntegrable (fun y => ‖V6i.V3q f_bulk δ_sm y‖ ^ 2) volume (m : ℝ) ((m + 1 : ℕ) : ℝ) :=
        (hc_V3q_bulk.mono hsub_m).intervalIntegrable_of_Icc hm_le
      have hih : IntervalIntegrable (fun y => ‖V6i.V3q f_hi δ_sm y‖ ^ 2) volume (m : ℝ) ((m + 1 : ℕ) : ℝ) :=
        (hc_V3q_hi.mono hsub_m).intervalIntegrable_of_Icc hm_le
      have hrhs_int : (∫ y in (m : ℝ)..((m + 1 : ℕ) : ℝ),
            5 * (E_res ^ 2 + (2 * δ_sm * ((nearChar Y ψ).card : ℝ)) ^ 2 +
              (2 * ((nearChar Y ψ).card : ℝ)) ^ 2 +
              ‖V6i.V3q f_bulk δ_sm y‖ ^ 2 + ‖V6i.V3q f_hi δ_sm y‖ ^ 2)) =
          5 * (E_res ^ 2 + (2 * δ_sm * ((nearChar Y ψ).card : ℝ)) ^ 2 +
            (2 * ((nearChar Y ψ).card : ℝ)) ^ 2 +
            (∫ y in (m : ℝ)..((m + 1 : ℕ) : ℝ), ‖V6i.V3q f_bulk δ_sm y‖ ^ 2) +
            (∫ y in (m : ℝ)..((m + 1 : ℕ) : ℝ), ‖V6i.V3q f_hi δ_sm y‖ ^ 2)) := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add (intervalIntegrable_const.add hib) hih,
          intervalIntegral.integral_add intervalIntegrable_const hib,
          intervalIntegral.integral_const, smul_eq_mul, hlen1, one_mul]
      rw [← hconst_int, ← hrhs_int]
      apply intervalIntegral.integral_mono_ae_restrict hm_le intervalIntegrable_const
        (((intervalIntegrable_const.add hib).add hih).const_mul 5)
      have hae : ∀ᵐ y ∂volume.restrict (Set.Icc (m : ℝ) ((m + 1 : ℕ) : ℝ)),
          y ∈ Set.Ioo (m : ℝ) ((m + 1 : ℕ) : ℝ) := by
        rw [ae_restrict_iff' measurableSet_Icc]
        have hdiff_s : Set.Icc (m : ℝ) ((m + 1 : ℕ) : ℝ) \ Set.Ioo (m : ℝ) ((m + 1 : ℕ) : ℝ) ⊆
            {(m : ℝ)} ∪ {((m + 1 : ℕ) : ℝ)} := by
          intro y hy
          rcases hy with ⟨⟨h1, h2⟩, hnot⟩
          by_cases hlm : y = (m : ℝ)
          · exact Or.inl hlm
          · refine Or.inr ?_
            by_contra hne
            exact hnot ⟨lt_of_le_of_ne h1 (Ne.symm hlm), lt_of_le_of_ne h2 hne⟩
        have hzero : volume (Set.Icc (m : ℝ) ((m + 1 : ℕ) : ℝ) \ Set.Ioo (m : ℝ) ((m + 1 : ℕ) : ℝ)) = 0 :=
          measure_mono_null hdiff_s (measure_union_null Real.volume_singleton Real.volume_singleton)
        filter_upwards [compl_mem_ae_iff.mpr hzero] with y hy hyIcc
        by_contra hnot
        exact hy ⟨hyIcc, hnot⟩
      filter_upwards [hae] with y hy
      exact hpt y hy
    -- Sum `hm_bound` over `m ∈ Ico Y (2 * Y)` and apply `V6i.V1qh`
    have hsum_adj (g : ℝ → ℝ) (hg_cont : ContinuousOn g (Set.Icc (Y : ℝ) (2 * (Y : ℝ)))) :
        (∑ m ∈ Finset.Ico Y (2 * Y), ∫ y in (m : ℝ)..((m + 1 : ℕ) : ℝ), g y) =
          ∫ y in (Y : ℝ)..(2 * (Y : ℝ)), g y := by
      have hbi : (∑ m ∈ Finset.Ico Y (2 * Y), ∫ y in (m : ℝ)..((m + 1 : ℕ) : ℝ), g y) =
          ∑ j ∈ Finset.range Y, ∫ y in (((Y + j : ℕ) : ℝ))..(((Y + (j + 1) : ℕ) : ℝ)), g y := by
        refine Finset.sum_bij (fun m _ => m - Y) ?_ ?_ ?_ ?_
        · intro m hm; have := Finset.mem_Ico.mp hm; exact Finset.mem_range.mpr (by omega)
        · intro m₁ h₁ m₂ h₂ heq
          have := Finset.mem_Ico.mp h₁; have := Finset.mem_Ico.mp h₂; omega
        · intro j hj; exact ⟨Y + j, Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, by omega⟩
        · intro m hm
          have := Finset.mem_Ico.mp hm
          have h1 : Y + (m - Y) = m := by omega
          have h2 : Y + (m - Y + 1) = m + 1 := by omega
          rw [h1, h2]
      rw [hbi]
      have hadj := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
        (f := g) (a := fun j => ((Y + j : ℕ) : ℝ)) (n := Y) (by
          intro j hj
          exact (hg_cont.mono (Set.Icc_subset_Icc
            (by exact_mod_cast (by omega : Y ≤ Y + j))
            (by exact_mod_cast (by omega : Y + (j + 1) ≤ 2 * Y)))).intervalIntegrable_of_Icc
            (by exact_mod_cast (by omega : Y + j ≤ Y + (j + 1))))
      have h2Y : ((Y + Y : ℕ) : ℝ) = 2 * (Y : ℝ) := by push_cast; ring
      simpa only [add_zero, h2Y] using hadj
    have hV1qh_mono (f : ℝ → ℂ) (hf_base : ContinuousOn f (Set.Icc ((Y : ℝ) / 2) (2 * (Y : ℝ)))) :
        (∫ y in (Y : ℝ)..(2 * (Y : ℝ)), ‖V6i.V3q f δ_sm y‖ ^ 2) ≤
          ∫ u in ((Y : ℝ) / 2)..((2 * Y : ℕ) : ℝ), ‖f u‖ ^ 2 := by
      have hf_sm := hf_base.mono (Set.Icc_subset_Icc (by linarith) le_rfl :
        Set.Icc ((Y : ℝ) - δ_sm) (2 * (Y : ℝ)) ⊆ Set.Icc ((Y : ℝ) / 2) (2 * (Y : ℝ)))
      refine (V6i.V1qh f (Y : ℝ) δ_sm hYp.le hδ_pos hf_sm).trans ?_
      have h2Y : ((2 * Y : ℕ) : ℝ) = 2 * (Y : ℝ) := by push_cast; rfl
      rw [h2Y]
      exact intervalIntegral.integral_mono_interval (by linarith) (by linarith) le_rfl
        (Filter.Eventually.of_forall fun _ => by positivity)
        ((hf_base.norm.pow 2).intervalIntegrable_of_Icc (by linarith))
    have hcard_Y : ((Finset.Ico Y (2 * Y)).card : ℝ) = (Y : ℝ) := by
      rw [Nat.card_Ico, show 2 * Y - Y = Y by omega]
    calc
      _ ≤ ∑ m ∈ Finset.Ico Y (2 * Y), 5 * (E_res ^ 2 + (2 * δ_sm * ((nearChar Y ψ).card : ℝ)) ^ 2 +
            (2 * ((nearChar Y ψ).card : ℝ)) ^ 2 +
            (∫ y in (m : ℝ)..((m + 1 : ℕ) : ℝ), ‖V6i.V3q f_bulk δ_sm y‖ ^ 2) +
            (∫ y in (m : ℝ)..((m + 1 : ℕ) : ℝ), ‖V6i.V3q f_hi δ_sm y‖ ^ 2)) :=
          Finset.sum_le_sum hm_bound
      _ = 5 * ((Y : ℝ) * E_res ^ 2 +
            (Y : ℝ) * (2 * δ_sm * ((nearChar Y ψ).card : ℝ)) ^ 2 +
            (Y : ℝ) * (2 * ((nearChar Y ψ).card : ℝ)) ^ 2 +
            (∫ y in (Y : ℝ)..(2 * (Y : ℝ)), ‖V6i.V3q f_bulk δ_sm y‖ ^ 2) +
            (∫ y in (Y : ℝ)..(2 * (Y : ℝ)), ‖V6i.V3q f_hi δ_sm y‖ ^ 2)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
            Finset.sum_add_distrib, Finset.sum_add_distrib,
            Finset.sum_const, Finset.sum_const, Finset.sum_const,
            nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, hcard_Y,
            hsum_adj _ hc_V3q_bulk, hsum_adj _ hc_V3q_hi]
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          have h1 := hV1qh_mono f_bulk (hc_base (S_bulk ψ))
          have h2 := hV1qh_mono f_hi (hc_base (S_hi ψ))
          linarith only [h1, h2]
  -- Now sum `hchar_sum` over `ψ ∈ F` and bound all 5 totals!
  have hlogY_le : Real.log (Y : ℝ) ≤ (Y : ℝ) ^ (1 / 40000 : ℝ) := by linarith [hlog, Real.log_nonneg hY1]
  have hEres_le : E_res ≤ 4 * D_exp * (Y : ℝ) ^ (5 / 12 + 1 / 1000 : ℝ) * Real.log (Y : ℝ) := by
    have hlogY0 : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg hY1
    have ht1 : δ_sm * Real.log (Y : ℝ) ≤ (Y : ℝ) ^ (5 / 12 + 1 / 1000 : ℝ) * Real.log (Y : ℝ) :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)) hlogY0
    have ht2 : Real.sqrt (Y : ℝ) * Real.log (Y : ℝ) / δ_sm ≤ (Y : ℝ) ^ (5 / 12 + 1 / 1000 : ℝ) * Real.log (Y : ℝ) := by
      rw [Real.sqrt_eq_rpow, mul_div_right_comm]
      have hsub : (Y : ℝ) ^ (1 / 2 : ℝ) / δ_sm = (Y : ℝ) ^ (5 / 12 : ℝ) := by
        dsimp [δ_sm]; rw [← Real.rpow_sub hYp]; norm_num
      rw [hsub]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)) hlogY0
    have ht3 : (lowQ Y : ℝ) ^ 2 * (Y : ℝ) ^ 2 * Real.log ((lowQ Y : ℝ) * U) / (δ_sm * U) ≤
        2 * (Y : ℝ) ^ (5 / 12 + 1 / 1000 : ℝ) * Real.log (Y : ℝ) := by
      have hQ2 : (lowQ Y : ℝ) ^ 2 ≤ (Y : ℝ) ^ (1 / 1000 : ℝ) := by
        calc _ ≤ ((Y : ℝ) ^ (1 / 2000 : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hQ_le 2
          _ = (Y : ℝ) ^ (1 / 1000 : ℝ) := by rw [← Real.rpow_mul_natCast hYp.le]; norm_num
      have hden : (Y : ℝ) ^ (19 / 12 : ℝ) ≤ δ_sm * U := by
        calc (Y : ℝ) ^ (19 / 12 : ℝ) = (Y : ℝ) ^ (1 / 12 : ℝ) * (Y : ℝ) ^ (3 / 2 : ℝ) := by
              rw [← Real.rpow_add hYp]; norm_num
          _ ≤ δ_sm * U := mul_le_mul_of_nonneg_left hU_lo hδ_pos.le
      calc
        (lowQ Y : ℝ) ^ 2 * (Y : ℝ) ^ 2 * Real.log ((lowQ Y : ℝ) * U) / (δ_sm * U)
          ≤ ((Y : ℝ) ^ (1 / 1000 : ℝ) * (Y : ℝ) ^ 2 * (2 * Real.log (Y : ℝ))) / (Y : ℝ) ^ (19 / 12 : ℝ) := by
            have hlogQU0 : 0 ≤ Real.log ((lowQ Y : ℝ) * U) :=
              Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hQ1) (by linarith))
            exact div_le_div₀ (by positivity) (by gcongr) (by positivity) hden
        _ = 2 * ((Y : ℝ) ^ (1 / 1000 : ℝ) * (Y : ℝ) ^ (2 : ℝ) / (Y : ℝ) ^ (19 / 12 : ℝ)) * Real.log (Y : ℝ) := by
            rw [Real.rpow_ofNat]; ring
        _ = 2 * (Y : ℝ) ^ (5 / 12 + 1 / 1000 : ℝ) * Real.log (Y : ℝ) := by
            rw [← Real.rpow_add hYp, ← Real.rpow_sub hYp]; norm_num
    dsimp [E_res]
    nlinarith only [hDexp, ht1, ht2, ht3]
  have htarget_lo : (1 / 3600 : ℝ) * (Y : ℝ) ^ (19955 / 10000 : ℝ) ≤
      (h : ℝ) ^ 2 * (Y : ℝ) ^ (1 - 1 / 400 : ℝ) := by
    have hh2 : (1 / 3600 : ℝ) * (Y : ℝ) ^ (998 / 1000 : ℝ) ≤ (h : ℝ) ^ 2 := by
      have hp := pow_le_pow_left₀ (by positivity) hh_lo 2
      rw [mul_pow, ← Real.rpow_mul_natCast hYp.le] at hp; norm_num at hp ⊢; exact hp
    calc
      (1 / 3600 : ℝ) * (Y : ℝ) ^ (19955 / 10000 : ℝ)
        = ((1 / 3600 : ℝ) * (Y : ℝ) ^ (998 / 1000 : ℝ)) * (Y : ℝ) ^ (1 - 1 / 400 : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add hYp]; norm_num
      _ ≤ (h : ℝ) ^ 2 * (Y : ℝ) ^ (1 - 1 / 400 : ℝ) :=
          mul_le_mul_of_nonneg_right hh2 (by positivity)
  have hYbig_gap : (3600 : ℝ) * (Y : ℝ) ^ (199 / 100 : ℝ) ≤ (Y : ℝ) ^ (19955 / 10000 : ℝ) := by
    have h1200 : (1000000 : ℝ) ≤ (Y : ℝ) ^ (1 / 1200 : ℝ) := by
      have : (Y : ℝ) ^ (1 / 300 : ℝ) = (Y : ℝ) ^ (1 / 1200 : ℝ) * (Y : ℝ) ^ (1 / 400 : ℝ) := by
        rw [← Real.rpow_add hYp]; norm_num
      rw [this] at hpow1
      exact le_of_mul_le_mul_right hpow1 (Real.rpow_pos_of_pos hYp _)
    have h55 : (3600 : ℝ) ≤ (Y : ℝ) ^ (55 / 10000 : ℝ) :=
      (by norm_num : (3600 : ℝ) ≤ 1000000).trans
        (h1200.trans (Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)))
    calc
      3600 * (Y : ℝ) ^ (199 / 100 : ℝ)
        ≤ (Y : ℝ) ^ (55 / 10000 : ℝ) * (Y : ℝ) ^ (199 / 100 : ℝ) := mul_le_mul_of_nonneg_right h55 (by positivity)
      _ = (Y : ℝ) ^ (19955 / 10000 : ℝ) := by rw [← Real.rpow_add hYp]; norm_num
  have hF_le : (F.card : ℝ) ≤ (Y : ℝ) ^ (1 / 2000 : ℝ) :=
    (Nat.cast_le.mpr (hFcard.trans hqQ)).trans hQ_le
  -- Bound Term 1
  have hT1 : (F.card : ℝ) * ((Y : ℝ) * E_res ^ 2) ≤ (16 * D_exp ^ 2) * (h : ℝ) ^ 2 * (Y : ℝ) ^ (1 - 1 / 400 : ℝ) := by
    have hE2 : E_res ^ 2 ≤ (16 * D_exp ^ 2) * (Y : ℝ) ^ (5 / 6 + 1 / 500 + 2 / 40000 : ℝ) := by
      have h1 := pow_le_pow_left₀ hEres_nn (hEres_le.trans (mul_le_mul_of_nonneg_left hlogY_le (by positivity))) 2
      refine h1.trans_eq ?_
      rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast hYp.le, ← Real.rpow_mul_natCast hYp.le,
        mul_assoc ((4 * D_exp) ^ 2), ← Real.rpow_add hYp]
      ring_nf
    calc
      (F.card : ℝ) * ((Y : ℝ) * E_res ^ 2)
        ≤ (Y : ℝ) ^ (1 / 2000 : ℝ) * ((Y : ℝ) * ((16 * D_exp ^ 2) * (Y : ℝ) ^ (5 / 6 + 1 / 500 + 2 / 40000 : ℝ))) := by
          gcongr
      _ = (16 * D_exp ^ 2) * ((Y : ℝ) ^ (1 / 2000 : ℝ) * (Y : ℝ) * (Y : ℝ) ^ (5 / 6 + 1 / 500 + 2 / 40000 : ℝ)) := by ring
      _ = (16 * D_exp ^ 2) * (Y : ℝ) ^ (1 / 2000 + 1 + 5 / 6 + 1 / 500 + 2 / 40000 : ℝ) := by
          congr 1
          conv_lhs => rw [mul_assoc, mul_comm (Y : ℝ), ← mul_assoc]
          rw [← Real.rpow_add hYp]
          conv_lhs => rhs; rw [← Real.rpow_one (Y : ℝ)]
          rw [← Real.rpow_add hYp]; ring_nf
      _ ≤ (16 * D_exp ^ 2) * (Y : ℝ) ^ (199 / 100 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)) (by positivity)
      _ ≤ (16 * D_exp ^ 2) * ((h : ℝ) ^ 2 * (Y : ℝ) ^ (1 - 1 / 400 : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith only [hYbig_gap, htarget_lo]) (by positivity)
      _ = _ := by ring
  -- Near-1 zero count over `F`: `∑ ψ ∈ F, (nearChar Y ψ).card ≤ C1 * Y^(18/1000)`
  have hN_sum : (∑ ψ ∈ F, ((nearChar Y ψ).card : ℝ)) ≤ C1 * (Y : ℝ) ^ (18 / 1000 : ℝ) := by
    have hle_cnt : (∑ ψ ∈ F, ((nearChar Y ψ).card : ℝ)) ≤
        ∑ ψ ∈ F, ((OAI.Ostmann.V1 ψ).count (1 - δ_gap) (T_near Y) : ℝ) :=
      Finset.sum_le_sum fun ψ _ => by
        exact_mod_cast Finset.card_le_card fun i hi => by
          obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hi
          exact Finset.mem_filter.mpr ⟨h1, h2.le⟩
    have hcnt := hDens (lowQ Y) hQ1 (T_near Y) (1 - δ_gap) hTnear_ge2
      (by unfold δ_gap; norm_num) (by unfold δ_gap; norm_num) F hF
    have hlogQT : Real.log ((lowQ Y : ℝ) * T_near Y) ≤ (Y : ℝ) ^ (1 / 40000 : ℝ) := by
      have h1 : Real.log ((lowQ Y : ℝ) * T_near Y) ≤ 2 * Real.log (Y : ℝ) := by
        have hle : (lowQ Y : ℝ) * T_near Y ≤ (Y : ℝ) ^ 2 := by
          unfold T_near
          calc _ ≤ (Y : ℝ) ^ (1 / 2000 : ℝ) * (Y : ℝ) ^ (55 / 100 : ℝ) := by gcongr
            _ = (Y : ℝ) ^ (1101 / 2000 : ℝ) := by rw [← Real.rpow_add hYp]; norm_num
            _ ≤ (Y : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
            _ = (Y : ℝ) ^ 2 := Real.rpow_ofNat _ 2
        simpa [Real.log_pow] using Real.log_le_log (by positivity) hle
      exact h1.trans hlog
    have hlog0 : 0 ≤ Real.log ((lowQ Y : ℝ) * T_near Y) :=
      Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hQ1) (by linarith))
    have hQT : ((lowQ Y : ℝ) ^ 2 * T_near Y) ^ (3 * (1 - (1 - δ_gap))) ≤ (Y : ℝ) ^ (1653 / 100000 : ℝ) := by
      have hbase : (lowQ Y : ℝ) ^ 2 * T_near Y ≤ (Y : ℝ) ^ (551 / 1000 : ℝ) := by
        unfold T_near
        calc _ ≤ ((Y : ℝ) ^ (1 / 2000 : ℝ)) ^ 2 * (Y : ℝ) ^ (55 / 100 : ℝ) := by gcongr
          _ = (Y : ℝ) ^ (1 / 1000 : ℝ) * (Y : ℝ) ^ (55 / 100 : ℝ) := by rw [← Real.rpow_mul_natCast hYp.le]; norm_num
          _ = (Y : ℝ) ^ (551 / 1000 : ℝ) := by rw [← Real.rpow_add hYp]; norm_num
      rw [show (3 : ℝ) * (1 - (1 - δ_gap)) = 3 / 100 by unfold δ_gap; ring]
      calc _ ≤ ((Y : ℝ) ^ (551 / 1000 : ℝ)) ^ (3 / 100 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hbase (by norm_num)
        _ = (Y : ℝ) ^ (1653 / 100000 : ℝ) := by rw [← Real.rpow_mul hYp.le]; norm_num
    refine hle_cnt.trans (hcnt.trans ?_)
    have hlp13 : (Real.log ((lowQ Y : ℝ) * T_near Y)) ^ 13 ≤ (Y : ℝ) ^ (13 / 40000 : ℝ) := by
      calc _ ≤ ((Y : ℝ) ^ (1 / 40000 : ℝ)) ^ 13 := pow_le_pow_left₀ hlog0 hlogQT 13
        _ = (Y : ℝ) ^ (13 / 40000 : ℝ) := by rw [← Real.rpow_mul_natCast hYp.le]; norm_num
    calc
      C1 * ((lowQ Y : ℝ) ^ 2 * T_near Y) ^ (3 * (1 - (1 - δ_gap))) * (Real.log ((lowQ Y : ℝ) * T_near Y)) ^ 13
        ≤ C1 * (Y : ℝ) ^ (1653 / 100000 : ℝ) * (Y : ℝ) ^ (13 / 40000 : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hQT hC1.le) hlp13 (pow_nonneg hlog0 13) (by positivity)
      _ = C1 * (Y : ℝ) ^ (1653 / 100000 + 13 / 40000 : ℝ) := by rw [mul_assoc, ← Real.rpow_add hYp]
      _ ≤ C1 * (Y : ℝ) ^ (18 / 1000 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)) hC1.le
  have hN_sq : (∑ ψ ∈ F, ((nearChar Y ψ).card : ℝ) ^ 2) ≤ C1 ^ 2 * (Y : ℝ) ^ (36 / 1000 : ℝ) := by
    have h1 : (∑ ψ ∈ F, ((nearChar Y ψ).card : ℝ) ^ 2) ≤ (∑ ψ ∈ F, ((nearChar Y ψ).card : ℝ)) ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => Nat.cast_nonneg _
    refine h1.trans ((pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) hN_sum 2).trans_eq ?_)
    rw [mul_pow, ← Real.rpow_mul_natCast hYp.le]; norm_num
  -- Bound Term 2 & Term 3
  have hT2 : (∑ ψ ∈ F, (Y : ℝ) * (2 * δ_sm * ((nearChar Y ψ).card : ℝ)) ^ 2) ≤
      (4 * C1 ^ 2) * (h : ℝ) ^ 2 * (Y : ℝ) ^ (1 - 1 / 400 : ℝ) := by
    have heq : (∑ ψ ∈ F, (Y : ℝ) * (2 * δ_sm * ((nearChar Y ψ).card : ℝ)) ^ 2) =
        4 * (Y : ℝ) * δ_sm ^ 2 * (∑ ψ ∈ F, ((nearChar Y ψ).card : ℝ) ^ 2) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [heq]
    calc
      4 * (Y : ℝ) * δ_sm ^ 2 * (∑ ψ ∈ F, ((nearChar Y ψ).card : ℝ) ^ 2)
        ≤ 4 * (Y : ℝ) * (Y : ℝ) ^ (1 / 6 : ℝ) * (C1 ^ 2 * (Y : ℝ) ^ (36 / 1000 : ℝ)) := by
          have hd2 : δ_sm ^ 2 = (Y : ℝ) ^ (1 / 6 : ℝ) := by
            dsimp [δ_sm]; rw [← Real.rpow_mul_natCast hYp.le]; norm_num
          rw [hd2]; gcongr
      _ = (4 * C1 ^ 2) * ((Y : ℝ) * (Y : ℝ) ^ (1 / 6 : ℝ) * (Y : ℝ) ^ (36 / 1000 : ℝ)) := by ring
      _ = (4 * C1 ^ 2) * (Y : ℝ) ^ (1 + 1 / 6 + 36 / 1000 : ℝ) := by
          congr 1
          conv_lhs => lhs; lhs; rw [← Real.rpow_one (Y : ℝ)]
          rw [← Real.rpow_add hYp, ← Real.rpow_add hYp]
      _ ≤ (4 * C1 ^ 2) * (Y : ℝ) ^ (199 / 100 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)) (by positivity)
      _ ≤ (4 * C1 ^ 2) * ((h : ℝ) ^ 2 * (Y : ℝ) ^ (1 - 1 / 400 : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith only [hYbig_gap, htarget_lo]) (by positivity)
      _ = _ := by ring
  have hT3 : (∑ ψ ∈ F, (Y : ℝ) * (2 * ((nearChar Y ψ).card : ℝ)) ^ 2) ≤
      (4 * C1 ^ 2) * (h : ℝ) ^ 2 * (Y : ℝ) ^ (1 - 1 / 400 : ℝ) := by
    refine (Finset.sum_le_sum fun ψ _ => ?_).trans hT2
    have hd1 : 1 ≤ δ_sm ^ 2 := one_le_pow₀ hδ_ge1
    have hnn : 0 ≤ (Y : ℝ) * (2 * ((nearChar Y ψ).card : ℝ)) ^ 2 := by positivity
    calc (Y : ℝ) * (2 * ((nearChar Y ψ).card : ℝ)) ^ 2
        ≤ (Y : ℝ) * (2 * ((nearChar Y ψ).card : ℝ)) ^ 2 * δ_sm ^ 2 := le_mul_of_one_le_right hnn hd1
      _ = (Y : ℝ) * (2 * δ_sm * ((nearChar Y ψ).card : ℝ)) ^ 2 := by ring
  -- Bound Term 4 (bulk zeros on `[Y/2, Y]` + `[Y, 2Y]`)
  have hT4 : (∑ ψ ∈ F, ∫ u in ((Y : ℝ) / 2)..((2 * Y : ℕ) : ℝ),
        ‖∑ i ∈ S_bulk ψ, V1e.Ve u (h : ℝ) ((OAI.Ostmann.V1 ψ).zeros i)‖ ^ 2) ≤
      (2 * C_bulk) * (h : ℝ) ^ 2 * (Y : ℝ) ^ (1 - 1 / 400 : ℝ) := by
    have hsplit_int (ψ : OAI.Ostmann.PrimitiveComplexCharacter) :
        (∫ u in ((Y : ℝ) / 2)..((2 * Y : ℕ) : ℝ), ‖∑ i ∈ S_bulk ψ, V1e.Ve u (h : ℝ) ((OAI.Ostmann.V1 ψ).zeros i)‖ ^ 2) =
          (∫ u in ((Y : ℝ) / 2)..(2 * ((Y : ℝ) / 2)), ‖∑ i ∈ S_bulk ψ, V1e.Ve u (h : ℝ) ((OAI.Ostmann.V1 ψ).zeros i)‖ ^ 2) +
          (∫ u in (Y : ℝ)..(2 * (Y : ℝ)), ‖∑ i ∈ S_bulk ψ, V1e.Ve u (h : ℝ) ((OAI.Ostmann.V1 ψ).zeros i)‖ ^ 2) := by
      have h1 := V6b.V6e (S_bulk ψ) (OAI.Ostmann.V1 ψ).zeros ((Y : ℝ) / 2) (h : ℝ) (by positivity) hh_pos.le hh_le_Y2
      have h2 := V6b.V6e (S_bulk ψ) (OAI.Ostmann.V1 ψ).zeros (Y : ℝ) (h : ℝ) hYp hh_pos.le hh_le_Y
      have hhalf : 2 * ((Y : ℝ) / 2) = (Y : ℝ) := by ring
      rw [hhalf] at h1
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        ((h1.norm.pow 2).intervalIntegrable_of_Icc (μ := volume) (by linarith))
        ((h2.norm.pow 2).intervalIntegrable_of_Icc (μ := volume) (by linarith))
      have h2Y : ((2 * Y : ℕ) : ℝ) = 2 * (Y : ℝ) := by push_cast; rfl
      rw [hhalf, h2Y]; exact hadj.symm
    simp_rw [hsplit_int, Finset.sum_add_distrib]
    have hb1 := hBulk (lowQ Y) hQ1 K ((Y : ℝ) / 2) (h : ℝ) hY2_exp hh_pos hh_le_Y2 hscale_Y2 hlog_Y2 F hF
    have hb2 := hBulk (lowQ Y) hQ1 K (Y : ℝ) (h : ℝ) hY_exp hh_pos hh_le_Y hscale_Y hlog_Y F hF
    have hhalf_pow : ((Y : ℝ) / 2) * (Real.log ((Y : ℝ) / 2)) ^ 20 * ((Y : ℝ) / 2) ^ (-1 / 300 : ℝ) ≤
        (Y : ℝ) * (Real.log (Y : ℝ)) ^ 20 * (Y : ℝ) ^ (-1 / 300 : ℝ) := by
      have hlog_le : Real.log ((Y : ℝ) / 2) ≤ Real.log (Y : ℝ) :=
        Real.log_le_log (by positivity) (by linarith)
      have hlog0 : 0 ≤ Real.log ((Y : ℝ) / 2) :=
        Real.log_nonneg (by linarith [show (4000000 : ℝ) ≤ Y by exact_mod_cast hY])
      have hpow299 : ((Y : ℝ) / 2) * ((Y : ℝ) / 2) ^ (-1 / 300 : ℝ) ≤ (Y : ℝ) * (Y : ℝ) ^ (-1 / 300 : ℝ) := by
        have h1 : ((Y : ℝ) / 2) * ((Y : ℝ) / 2) ^ (-1 / 300 : ℝ) = ((Y : ℝ) / 2) ^ (299 / 300 : ℝ) := by
          conv_lhs => lhs; rw [← Real.rpow_one ((Y : ℝ) / 2)]
          rw [← Real.rpow_add (by positivity)]; norm_num
        have h2 : (Y : ℝ) * (Y : ℝ) ^ (-1 / 300 : ℝ) = (Y : ℝ) ^ (299 / 300 : ℝ) := by
          conv_lhs => lhs; rw [← Real.rpow_one (Y : ℝ)]
          rw [← Real.rpow_add hYp]; norm_num
        rw [h1, h2]
        exact Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      calc
        ((Y : ℝ) / 2) * (Real.log ((Y : ℝ) / 2)) ^ 20 * ((Y : ℝ) / 2) ^ (-1 / 300 : ℝ)
          = ((Y : ℝ) / 2) * ((Y : ℝ) / 2) ^ (-1 / 300 : ℝ) * (Real.log ((Y : ℝ) / 2)) ^ 20 := by ring
        _ ≤ (Y : ℝ) * (Y : ℝ) ^ (-1 / 300 : ℝ) * (Real.log (Y : ℝ)) ^ 20 :=
            mul_le_mul hpow299 (pow_le_pow_left₀ hlog0 hlog_le 20) (by positivity) (by positivity)
        _ = (Y : ℝ) * (Real.log (Y : ℝ)) ^ 20 * (Y : ℝ) ^ (-1 / 300 : ℝ) := by ring
    have hlog_save : (Y : ℝ) * (Real.log (Y : ℝ)) ^ 20 * (Y : ℝ) ^ (-1 / 300 : ℝ) ≤
        (Y : ℝ) ^ (1 - 1 / 400 : ℝ) := by
      have hlog0 : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg hY1
      have hl20 : (Real.log (Y : ℝ)) ^ 20 ≤ (Y : ℝ) ^ (1 / 2000 : ℝ) := by
        calc _ ≤ ((Y : ℝ) ^ (1 / 40000 : ℝ)) ^ 20 := pow_le_pow_left₀ hlog0 hlogY_le 20
          _ = (Y : ℝ) ^ (1 / 2000 : ℝ) := by rw [← Real.rpow_mul_natCast hYp.le]; norm_num
      calc
        (Y : ℝ) * (Real.log (Y : ℝ)) ^ 20 * (Y : ℝ) ^ (-1 / 300 : ℝ)
          ≤ (Y : ℝ) * (Y : ℝ) ^ (1 / 2000 : ℝ) * (Y : ℝ) ^ (-1 / 300 : ℝ) := by gcongr
        _ = (Y : ℝ) ^ (1 + 1 / 2000 + (-1 / 300) : ℝ) := by
            conv_lhs => lhs; lhs; rw [← Real.rpow_one (Y : ℝ)]
            rw [← Real.rpow_add hYp, ← Real.rpow_add hYp]
        _ ≤ (Y : ℝ) ^ (1 - 1 / 400 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
    have h1' : C_bulk * (h : ℝ) ^ 2 * ((Y : ℝ) / 2) * (Real.log ((Y : ℝ) / 2)) ^ 20 * ((Y : ℝ) / 2) ^ (-1 / 300 : ℝ) ≤
        C_bulk * (h : ℝ) ^ 2 * (Y : ℝ) ^ (1 - 1 / 400 : ℝ) := by
      have : C_bulk * (h : ℝ) ^ 2 * ((Y : ℝ) / 2) * (Real.log ((Y : ℝ) / 2)) ^ 20 * ((Y : ℝ) / 2) ^ (-1 / 300 : ℝ) =
          (C_bulk * (h : ℝ) ^ 2) * (((Y : ℝ) / 2) * (Real.log ((Y : ℝ) / 2)) ^ 20 * ((Y : ℝ) / 2) ^ (-1 / 300 : ℝ)) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left (hhalf_pow.trans hlog_save) (by positivity)
    have h2' : C_bulk * (h : ℝ) ^ 2 * (Y : ℝ) * (Real.log (Y : ℝ)) ^ 20 * (Y : ℝ) ^ (-1 / 300 : ℝ) ≤
        C_bulk * (h : ℝ) ^ 2 * (Y : ℝ) ^ (1 - 1 / 400 : ℝ) := by
      have : C_bulk * (h : ℝ) ^ 2 * (Y : ℝ) * (Real.log (Y : ℝ)) ^ 20 * (Y : ℝ) ^ (-1 / 300 : ℝ) =
          (C_bulk * (h : ℝ) ^ 2) * ((Y : ℝ) * (Real.log (Y : ℝ)) ^ 20 * (Y : ℝ) ^ (-1 / 300 : ℝ)) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hlog_save (by positivity)
    linarith only [hb1, hb2, h1', h2']
  -- Bound Term 5 (high-ordinate near-1 zeros on `[Y/2, Y]` + `[Y, 2Y]`)
  have hT5 : (∑ ψ ∈ F, ∫ u in ((Y : ℝ) / 2)..((2 * Y : ℕ) : ℝ),
        ‖∑ i ∈ S_hi ψ, V1e.Ve u (h : ℝ) ((OAI.Ostmann.V1 ψ).zeros i)‖ ^ 2) ≤
      (2 * C_hi) * (h : ℝ) ^ 2 * (Y : ℝ) ^ (1 - 1 / 400 : ℝ) := by
    have hsplit_int (ψ : OAI.Ostmann.PrimitiveComplexCharacter) :
        (∫ u in ((Y : ℝ) / 2)..((2 * Y : ℕ) : ℝ), ‖∑ i ∈ S_hi ψ, V1e.Ve u (h : ℝ) ((OAI.Ostmann.V1 ψ).zeros i)‖ ^ 2) =
          (∫ u in ((Y : ℝ) / 2)..(2 * ((Y : ℝ) / 2)), ‖∑ i ∈ S_hi ψ, V1e.Ve u (h : ℝ) ((OAI.Ostmann.V1 ψ).zeros i)‖ ^ 2) +
          (∫ u in (Y : ℝ)..(2 * (Y : ℝ)), ‖∑ i ∈ S_hi ψ, V1e.Ve u (h : ℝ) ((OAI.Ostmann.V1 ψ).zeros i)‖ ^ 2) := by
      have h1 := V6b.V6e (S_hi ψ) (OAI.Ostmann.V1 ψ).zeros ((Y : ℝ) / 2) (h : ℝ) (by positivity) hh_pos.le hh_le_Y2
      have h2 := V6b.V6e (S_hi ψ) (OAI.Ostmann.V1 ψ).zeros (Y : ℝ) (h : ℝ) hYp hh_pos.le hh_le_Y
      have hhalf : 2 * ((Y : ℝ) / 2) = (Y : ℝ) := by ring
      rw [hhalf] at h1
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        ((h1.norm.pow 2).intervalIntegrable_of_Icc (μ := volume) (by linarith))
        ((h2.norm.pow 2).intervalIntegrable_of_Icc (μ := volume) (by linarith))
      have h2Y : ((2 * Y : ℕ) : ℝ) = 2 * (Y : ℝ) := by push_cast; rfl
      rw [hhalf, h2Y]; exact hadj.symm
    simp_rw [hsplit_int, Finset.sum_add_distrib]
    have hh1 := hHi (lowQ Y) hQ1 K ((Y : ℝ) / 2) (h : ℝ) (T_near Y) hY2_exp hTnear_ge2 hh_pos hh_le_Y2 hlog_Y2 F hF
    have hh2 := hHi (lowQ Y) hQ1 K (Y : ℝ) (h : ℝ) (T_near Y) hY_exp hTnear_ge2 hh_pos hh_le_Y hlog_Y F hF
    have hmono : ((Y : ℝ) / 2) ^ 3 * (lowQ Y : ℝ) ^ (6 / 100 : ℝ) * (T_near Y) ^ (-197 / 100 : ℝ) *
          (Real.log ((Y : ℝ) / 2)) ^ 17 ≤
        (Y : ℝ) ^ 3 * (lowQ Y : ℝ) ^ (6 / 100 : ℝ) * (T_near Y) ^ (-197 / 100 : ℝ) * (Real.log (Y : ℝ)) ^ 17 := by
      have hlog0 : 0 ≤ Real.log ((Y : ℝ) / 2) :=
        Real.log_nonneg (by linarith [show (4000000 : ℝ) ≤ Y by exact_mod_cast hY])
      have hlog_le : Real.log ((Y : ℝ) / 2) ≤ Real.log (Y : ℝ) := Real.log_le_log (by positivity) (by linarith)
      have hY2le : (Y : ℝ) / 2 ≤ (Y : ℝ) := by linarith
      gcongr
    have hhi_dom : (Y : ℝ) ^ 3 * (lowQ Y : ℝ) ^ (6 / 100 : ℝ) * (T_near Y) ^ (-197 / 100 : ℝ) *
          (Real.log (Y : ℝ)) ^ 17 ≤ (h : ℝ) ^ 2 * (Y : ℝ) ^ (1 - 1 / 400 : ℝ) := by
      have hQ6 : (lowQ Y : ℝ) ^ (6 / 100 : ℝ) ≤ (Y : ℝ) ^ (3 / 100000 : ℝ) := by
        calc _ ≤ ((Y : ℝ) ^ (1 / 2000 : ℝ)) ^ (6 / 100 : ℝ) := Real.rpow_le_rpow (by positivity) hQ_le (by norm_num)
          _ = (Y : ℝ) ^ (3 / 100000 : ℝ) := by rw [← Real.rpow_mul hYp.le]; norm_num
      have hT197 : (T_near Y) ^ (-197 / 100 : ℝ) = (Y : ℝ) ^ (-10835 / 10000 : ℝ) := by
        unfold T_near; rw [← Real.rpow_mul hYp.le]; norm_num
      have hl17 : (Real.log (Y : ℝ)) ^ 17 ≤ (Y : ℝ) ^ (17 / 40000 : ℝ) := by
        have hlog0 : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg hY1
        calc _ ≤ ((Y : ℝ) ^ (1 / 40000 : ℝ)) ^ 17 := pow_le_pow_left₀ hlog0 hlogY_le 17
          _ = (Y : ℝ) ^ (17 / 40000 : ℝ) := by rw [← Real.rpow_mul_natCast hYp.le]; norm_num
      calc
        (Y : ℝ) ^ 3 * (lowQ Y : ℝ) ^ (6 / 100 : ℝ) * (T_near Y) ^ (-197 / 100 : ℝ) * (Real.log (Y : ℝ)) ^ 17
          ≤ (Y : ℝ) ^ 3 * (Y : ℝ) ^ (3 / 100000 : ℝ) * (Y : ℝ) ^ (-10835 / 10000 : ℝ) * (Y : ℝ) ^ (17 / 40000 : ℝ) := by
            rw [hT197]
            have hlog0 : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg hY1
            have hnn17 : 0 ≤ (Real.log (Y : ℝ)) ^ 17 := pow_nonneg hlog0 17
            gcongr
        _ = (Y : ℝ) ^ (3 + 3 / 100000 + (-10835 / 10000) + 17 / 40000 : ℝ) := by
            rw [← Real.rpow_ofNat (Y : ℝ) 3, ← Real.rpow_add hYp, ← Real.rpow_add hYp, ← Real.rpow_add hYp]
        _ ≤ (Y : ℝ) ^ (199 / 100 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
        _ ≤ (h : ℝ) ^ 2 * (Y : ℝ) ^ (1 - 1 / 400 : ℝ) := by linarith only [hYbig_gap, htarget_lo]
    have hh1' : C_hi * ((Y : ℝ) / 2) ^ 3 * (lowQ Y : ℝ) ^ (6 / 100 : ℝ) * (T_near Y) ^ (-197 / 100 : ℝ) *
          (Real.log ((Y : ℝ) / 2)) ^ 17 ≤ C_hi * (h : ℝ) ^ 2 * (Y : ℝ) ^ (1 - 1 / 400 : ℝ) := by
      have : C_hi * ((Y : ℝ) / 2) ^ 3 * (lowQ Y : ℝ) ^ (6 / 100 : ℝ) * (T_near Y) ^ (-197 / 100 : ℝ) *
            (Real.log ((Y : ℝ) / 2)) ^ 17 =
          C_hi * (((Y : ℝ) / 2) ^ 3 * (lowQ Y : ℝ) ^ (6 / 100 : ℝ) * (T_near Y) ^ (-197 / 100 : ℝ) *
            (Real.log ((Y : ℝ) / 2)) ^ 17) := by ring
      rw [this]
      exact (mul_le_mul_of_nonneg_left (hmono.trans hhi_dom) hChi.le).trans_eq (by ring)
    have hh2' : C_hi * (Y : ℝ) ^ 3 * (lowQ Y : ℝ) ^ (6 / 100 : ℝ) * (T_near Y) ^ (-197 / 100 : ℝ) *
          (Real.log (Y : ℝ)) ^ 17 ≤ C_hi * (h : ℝ) ^ 2 * (Y : ℝ) ^ (1 - 1 / 400 : ℝ) := by
      have : C_hi * (Y : ℝ) ^ 3 * (lowQ Y : ℝ) ^ (6 / 100 : ℝ) * (T_near Y) ^ (-197 / 100 : ℝ) *
            (Real.log (Y : ℝ)) ^ 17 =
          C_hi * ((Y : ℝ) ^ 3 * (lowQ Y : ℝ) ^ (6 / 100 : ℝ) * (T_near Y) ^ (-197 / 100 : ℝ) *
            (Real.log (Y : ℝ)) ^ 17) := by ring
      rw [this]
      exact (mul_le_mul_of_nonneg_left hhi_dom hChi.le).trans_eq (by ring)
    linarith only [hh1, hh2, hh1', hh2']
  -- Assemble all 5 totals!
  calc
    (∑ ψ ∈ F, ∑ m ∈ Finset.Ico Y (2 * Y),
        ‖V7e.V4q ψ h (m : ℝ) + ∑ i ∈ nearChar Y ψ, V1e.Ve (m : ℝ) (h : ℝ) ((OAI.Ostmann.V1 ψ).zeros i)‖ ^ 2)
      ≤ ∑ ψ ∈ F, 5 * ((Y : ℝ) * E_res ^ 2 +
          (Y : ℝ) * (2 * δ_sm * ((nearChar Y ψ).card : ℝ)) ^ 2 +
          (Y : ℝ) * (2 * ((nearChar Y ψ).card : ℝ)) ^ 2 +
          (∫ u in ((Y : ℝ) / 2)..((2 * Y : ℕ) : ℝ), ‖∑ i ∈ S_bulk ψ, V1e.Ve u (h : ℝ) ((OAI.Ostmann.V1 ψ).zeros i)‖ ^ 2) +
          (∫ u in ((Y : ℝ) / 2)..((2 * Y : ℕ) : ℝ), ‖∑ i ∈ S_hi ψ, V1e.Ve u (h : ℝ) ((OAI.Ostmann.V1 ψ).zeros i)‖ ^ 2)) :=
        Finset.sum_le_sum hchar_sum
    _ = 5 * ((F.card : ℝ) * ((Y : ℝ) * E_res ^ 2) +
          (∑ ψ ∈ F, (Y : ℝ) * (2 * δ_sm * ((nearChar Y ψ).card : ℝ)) ^ 2) +
          (∑ ψ ∈ F, (Y : ℝ) * (2 * ((nearChar Y ψ).card : ℝ)) ^ 2) +
          (∑ ψ ∈ F, ∫ u in ((Y : ℝ) / 2)..((2 * Y : ℕ) : ℝ), ‖∑ i ∈ S_bulk ψ, V1e.Ve u (h : ℝ) ((OAI.Ostmann.V1 ψ).zeros i)‖ ^ 2) +
          (∑ ψ ∈ F, ∫ u in ((Y : ℝ) / 2)..((2 * Y : ℕ) : ℝ), ‖∑ i ∈ S_hi ψ, V1e.Ve u (h : ℝ) ((OAI.Ostmann.V1 ψ).zeros i)‖ ^ 2)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ C_out * (h : ℝ) ^ 2 * (Y : ℝ) ^ (1 - 1 / 400 : ℝ) := by
        dsimp [C_out]
        have hnn : 0 ≤ (h : ℝ) ^ 2 * (Y : ℝ) ^ (1 - 1 / 400 : ℝ) := by positivity
        linarith only [hT1, hT2, hT3, hT4, hT5, hnn]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
/-- Discrete short-window `L²` power saving for the principal (zeta) zero sum. -/
private theorem eventually_zeta_short_window_L2 :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y : ℕ in atTop,
      (∑ m ∈ Finset.Ico Y (2 * Y),
        ‖V7e.V42 (shiftH Y) (m : ℝ) +
          ∑ c ∈ nearZeta Y, V1e.Ve (m : ℝ) (shiftH Y : ℝ) c.val.1‖ ^ 2) ≤
        C * (shiftH Y : ℝ) ^ 2 * (Y : ℝ) ^ (1 - 1 / 400 : ℝ) := by
  obtain ⟨D_exp, hDexp, hV10s⟩ := V86.V10s
  obtain ⟨C_bulk, hCbulk, hBulk⟩ := bulk_zeta_zero_L2
  obtain ⟨C_hi, hChi, hHi⟩ := high_near_zeta_zero_L2
  obtain ⟨C2, hC2, hDens⟩ := GoldbachPrincipalDensityThree.principal_density_three
  let C_out : ℝ := 5 * (16 * D_exp ^ 2 + 4 * C2 ^ 2 + 4 * C2 ^ 2 + 2 * C_bulk + 2 * C_hi + 1)
  refine ⟨C_out, by positivity, ?_⟩
  filter_upwards [shiftH_bounds,
      eventually_log_le_rpow (c := 2) (a := (1 / 40000 : ℝ)) (by norm_num) (by norm_num),
      eventually_pow_le_rpow (c := 1000000) (a := (1 / 400 : ℝ)) (b := (1 / 300 : ℝ)) (by norm_num) (by norm_num),
      eventually_pow_le_rpow (c := 1000000) (a := (99 / 100 : ℝ)) (b := (1 : ℝ)) (by norm_num) (by norm_num),
      eventually_ge_atTop (4000000 : ℕ)] with Y hsh hlog hpow1 hpow2 hY
  have hYp : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  have hY1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (by omega : 1 ≤ Y)
  have hY2_exp : Real.exp 1 ≤ (Y : ℝ) / 2 := by
    have he := Real.exp_one_lt_d9; linarith [show (4000000 : ℝ) ≤ (Y : ℝ) by exact_mod_cast hY]
  have hY_exp : Real.exp 1 ≤ (Y : ℝ) := by linarith
  let h := shiftH Y
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hsh.1
  have hh_lo : (1 / 60 : ℝ) * (Y : ℝ) ^ (499 / 1000 : ℝ) ≤ (h : ℝ) := hsh.2.1
  have hh_le_Y2 : (h : ℝ) ≤ (Y : ℝ) / 2 := by
    have h1 : h ≤ Y / 32 := hsh.2.2.2.2.le
    have h2 : 32 * h ≤ Y := by
      have := (Nat.le_div_iff_mul_le (by norm_num : 0 < 32)).mp h1; omega
    have h2R : 32 * (h : ℝ) ≤ (Y : ℝ) := by exact_mod_cast h2
    linarith
  have hh_le_Y : (h : ℝ) ≤ (Y : ℝ) := by linarith
  let δ_sm : ℝ := (Y : ℝ) ^ (1 / 12 : ℝ)
  have hδ_ge1 : 1 ≤ δ_sm := Real.one_le_rpow hY1 (by norm_num)
  have hδ_pos : 0 < δ_sm := by linarith
  have hδ_le : δ_sm ≤ (Y : ℝ) / 2 := by
    have h1 : δ_sm ≤ (Y : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
    have h2 : (Y : ℝ) ^ (1 / 2 : ℝ) ≤ (Y : ℝ) / 2 := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.sqrt_le_iff).mpr ⟨by positivity, by nlinarith [show (4000000 : ℝ) ≤ (Y : ℝ) by exact_mod_cast hY]⟩
    linarith
  let K : ℕ := Nat.log 2 ⌈(Y : ℝ) ^ (3 / 2 : ℝ)⌉₊
  let U : ℝ := (2 : ℝ) ^ (K + 1)
  have hU_lo : (Y : ℝ) ^ (3 / 2 : ℝ) ≤ U := by
    have h1 : (Y : ℝ) ^ (3 / 2 : ℝ) ≤ (⌈(Y : ℝ) ^ (3 / 2 : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ⌈(Y : ℝ) ^ (3 / 2 : ℝ)⌉₊ < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have h2R : (⌈(Y : ℝ) ^ (3 / 2 : ℝ)⌉₊ : ℝ) < U := by unfold U; exact_mod_cast h2
    linarith
  have hU_hi : U ≤ 4 * (Y : ℝ) ^ (3 / 2 : ℝ) := by
    have hceil_pos : ⌈(Y : ℝ) ^ (3 / 2 : ℝ)⌉₊ ≠ 0 := by
      intro hz; have := Nat.le_ceil ((Y : ℝ) ^ (3 / 2 : ℝ)); rw [hz] at this; norm_num at this
      linarith [Real.one_le_rpow hY1 (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    have h1R : (2 : ℝ) ^ K ≤ (⌈(Y : ℝ) ^ (3 / 2 : ℝ)⌉₊ : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hceil_pos
    have h2 : (⌈(Y : ℝ) ^ (3 / 2 : ℝ)⌉₊ : ℝ) < (Y : ℝ) ^ (3 / 2 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hY32 : (1 : ℝ) ≤ (Y : ℝ) ^ (3 / 2 : ℝ) := Real.one_le_rpow hY1 (by norm_num)
    have : U = 2 * (2 : ℝ) ^ K := by dsimp [U]; rw [pow_succ]; ring
    linarith
  have hU2 : 2 ≤ U := le_trans (by
    have h1 : (2 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (by omega : 2 ≤ Y)
    have h2 : (Y : ℝ) ≤ (Y : ℝ) ^ (3 / 2 : ℝ) := by
      conv_lhs => rw [← Real.rpow_one (Y : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
    linarith) hU_lo
  have hTnear_le_U : T_near Y ≤ U :=
    (Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num : (55 / 100 : ℝ) ≤ 3 / 2)).trans hU_lo
  have hTnear_ge2 : 2 ≤ T_near Y := by
    unfold T_near
    have h4 : (2 : ℝ) ≤ (Y : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.le_sqrt_of_sq_le (by exact_mod_cast (by omega : 4 ≤ Y))
    exact h4.trans (Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num))
  have hlog_Y2 : Real.log U ≤ 2 * Real.log ((Y : ℝ) / 2) := by
    have hprod : U ≤ ((Y : ℝ) / 2) ^ 2 := by
      have h16 : (16 : ℝ) ≤ (Y : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]; exact Real.le_sqrt_of_sq_le (by exact_mod_cast (by omega : 256 ≤ Y))
      have h2 : 16 * (Y : ℝ) ^ (3 / 2 : ℝ) ≤ (Y : ℝ) ^ 2 := by
        calc 16 * (Y : ℝ) ^ (3 / 2 : ℝ) ≤ (Y : ℝ) ^ (1 / 2 : ℝ) * (Y : ℝ) ^ (3 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_right h16 (by positivity)
          _ = (Y : ℝ) ^ (2 : ℝ) := by rw [← Real.rpow_add hYp]; norm_num
          _ = (Y : ℝ) ^ 2 := Real.rpow_ofNat _ 2
      linarith
    simpa [Real.log_pow] using Real.log_le_log (by positivity) hprod
  have hlog_Y : Real.log U ≤ 2 * Real.log (Y : ℝ) :=
    hlog_Y2.trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by linarith)) (by norm_num))
  have h1200 : (1000000 : ℝ) ≤ (Y : ℝ) ^ (1 / 1200 : ℝ) := by
    have : (Y : ℝ) ^ (1 / 300 : ℝ) = (Y : ℝ) ^ (1 / 1200 : ℝ) * (Y : ℝ) ^ (1 / 400 : ℝ) := by
      rw [← Real.rpow_add hYp]; norm_num
    rw [this] at hpow1
    exact le_of_mul_le_mul_right hpow1 (Real.rpow_pos_of_pos hYp _)
  have hscale_Y2 : 1 / ((h : ℝ) / ((Y : ℝ) / 2)) ≤ ((Y : ℝ) / 2) ^ (5 / 9 : ℝ) := by
    have hquot : 1 / ((h : ℝ) / ((Y : ℝ) / 2)) ≤ 30 * (Y : ℝ) ^ (501 / 1000 : ℝ) := by
      rw [one_div_div, div_le_iff₀ hh_pos]
      calc (Y : ℝ) / 2 = (30 * (Y : ℝ) ^ (501 / 1000 : ℝ)) * ((1 / 60 : ℝ) * (Y : ℝ) ^ (499 / 1000 : ℝ)) := by
            have : (Y : ℝ) ^ (501 / 1000 : ℝ) * (Y : ℝ) ^ (499 / 1000 : ℝ) = (Y : ℝ) := by
              rw [← Real.rpow_add hYp]; norm_num
            linear_combination (1 / 2 : ℝ) * this.symm
        _ ≤ (30 * (Y : ℝ) ^ (501 / 1000 : ℝ)) * (h : ℝ) := mul_le_mul_of_nonneg_left hh_lo (by positivity)
    refine hquot.trans ?_
    have hhalf : (1 / 2 : ℝ) * (Y : ℝ) ^ (5 / 9 : ℝ) ≤ ((Y : ℝ) / 2) ^ (5 / 9 : ℝ) := by
      conv_rhs => rw [div_eq_mul_inv, Real.mul_rpow hYp.le (by positivity), mul_comm]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [← Real.rpow_neg_one, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      simpa [Real.rpow_neg_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-1 : ℝ) ≤ (-1 : ℝ) * (5 / 9 : ℝ))
    have h60 : 60 * (Y : ℝ) ^ (501 / 1000 : ℝ) ≤ (Y : ℝ) ^ (5 / 9 : ℝ) := by
      have hgap : (60 : ℝ) ≤ (Y : ℝ) ^ (1 / 20 : ℝ) :=
        (by norm_num : (60 : ℝ) ≤ 1000000).trans (h1200.trans (Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)))
      calc 60 * (Y : ℝ) ^ (501 / 1000 : ℝ)
          ≤ (Y : ℝ) ^ (1 / 20 : ℝ) * (Y : ℝ) ^ (501 / 1000 : ℝ) := mul_le_mul_of_nonneg_right hgap (by positivity)
        _ = (Y : ℝ) ^ (551 / 1000 : ℝ) := by rw [← Real.rpow_add hYp]; norm_num
        _ ≤ (Y : ℝ) ^ (5 / 9 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
    linarith
  have hscale_Y : 1 / ((h : ℝ) / (Y : ℝ)) ≤ (Y : ℝ) ^ (5 / 9 : ℝ) := by
    rw [one_div_div, div_le_iff₀ hh_pos]
    have h60 : 60 * (Y : ℝ) ^ (501 / 1000 : ℝ) ≤ (Y : ℝ) ^ (5 / 9 : ℝ) := by
      have hgap : (60 : ℝ) ≤ (Y : ℝ) ^ (1 / 20 : ℝ) :=
        (by norm_num : (60 : ℝ) ≤ 1000000).trans (h1200.trans (Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)))
      calc 60 * (Y : ℝ) ^ (501 / 1000 : ℝ)
          ≤ (Y : ℝ) ^ (1 / 20 : ℝ) * (Y : ℝ) ^ (501 / 1000 : ℝ) := mul_le_mul_of_nonneg_right hgap (by positivity)
        _ = (Y : ℝ) ^ (551 / 1000 : ℝ) := by rw [← Real.rpow_add hYp]; norm_num
        _ ≤ (Y : ℝ) ^ (5 / 9 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
    calc (Y : ℝ) = (60 * (Y : ℝ) ^ (501 / 1000 : ℝ)) * ((1 / 60 : ℝ) * (Y : ℝ) ^ (499 / 1000 : ℝ)) := by
          have : (Y : ℝ) ^ (501 / 1000 : ℝ) * (Y : ℝ) ^ (499 / 1000 : ℝ) = (Y : ℝ) := by
            rw [← Real.rpow_add hYp]; norm_num
          linear_combination this.symm
      _ ≤ (Y : ℝ) ^ (5 / 9 : ℝ) * (h : ℝ) := mul_le_mul h60 hh_lo (by positivity) (by positivity)
  let S_bulk := (Vx.V3b U).filter (fun c => c.val.1.re ≤ 1 - δ_gap)
  let S_hi := (Vx.V3b U).filter (fun c => 1 - δ_gap < c.val.1.re ∧ T_near Y < |c.val.1.im|)
  have hsplit_V3b (u : ℝ) :
      (∑ c ∈ Vx.V3b U, V1e.Ve u (h : ℝ) c.val.1) =
        (∑ c ∈ nearZeta Y, V1e.Ve u (h : ℝ) c.val.1) +
        (∑ c ∈ S_bulk, V1e.Ve u (h : ℝ) c.val.1) +
        (∑ c ∈ S_hi, V1e.Ve u (h : ℝ) c.val.1) := by
    have hdisj1 : Disjoint (nearZeta Y) S_bulk := by
      rw [Finset.disjoint_left]; intro c h1 h2
      linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
    have hdisj2 : Disjoint (nearZeta Y ∪ S_bulk) S_hi := by
      rw [Finset.disjoint_left]; intro c h1 h2
      obtain ⟨_, hre, him⟩ := Finset.mem_filter.mp h2
      rcases Finset.mem_union.mp h1 with ha | hb
      · linarith [(Vx.V5l (T_near Y) c).mp (Finset.mem_filter.mp ha).1]
      · linarith [(Finset.mem_filter.mp hb).2]
    have hunion : Vx.V3b U = (nearZeta Y ∪ S_bulk) ∪ S_hi := by
      ext c
      simp only [Finset.mem_union, nearZeta, S_bulk, S_hi, Finset.mem_filter]
      constructor
      · intro hc
        by_cases hre : c.val.1.re ≤ 1 - δ_gap
        · exact Or.inl (Or.inr ⟨hc, hre⟩)
        · push Not at hre
          by_cases him : |c.val.1.im| ≤ T_near Y
          · exact Or.inl (Or.inl ⟨(Vx.V5l _ c).mpr him, hre⟩)
          · push Not at him; exact Or.inr ⟨hc, hre, him⟩
      · rintro ((⟨h1, _⟩ | ⟨h1, _⟩) | ⟨h1, _, _⟩)
        · exact (Vx.V5l U c).mpr (((Vx.V5l (T_near Y) c).mp h1).trans hTnear_le_U)
        · exact h1
        · exact h1
    rw [hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
  let E_res : ℝ := D_exp * (δ_sm * Real.log (Y : ℝ) + Real.sqrt (Y : ℝ) * Real.log (Y : ℝ) / δ_sm +
    (Y : ℝ) ^ 2 * Real.log U / (δ_sm * U))
  have hEres_nn : 0 ≤ E_res := by
    dsimp [E_res]
    have : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg hY1
    have : 0 ≤ Real.log U := Real.log_nonneg (by linarith)
    positivity
  let f_near (u : ℝ) : ℂ := ∑ c ∈ nearZeta Y, V1e.Ve u (h : ℝ) c.val.1
  let f_bulk (u : ℝ) : ℂ := ∑ c ∈ S_bulk, V1e.Ve u (h : ℝ) c.val.1
  let f_hi (u : ℝ) : ℂ := ∑ c ∈ S_hi, V1e.Ve u (h : ℝ) c.val.1
  have hc_base (S : Finset Vx.V1o) : ContinuousOn (fun u => ∑ c ∈ S, V1e.Ve u (h : ℝ) c.val.1)
      (Set.Icc ((Y : ℝ) / 2) (2 * (Y : ℝ))) := by
    have h1 := V6b.V6e S (fun c => c.val.1) ((Y : ℝ) / 2) (h : ℝ) (by positivity) hh_pos.le hh_le_Y2
    have h2 := V6b.V6e S (fun c => c.val.1) (Y : ℝ) (h : ℝ) hYp hh_pos.le hh_le_Y
    have hunion : Set.Icc ((Y : ℝ) / 2) (2 * (Y : ℝ)) =
        Set.Icc ((Y : ℝ) / 2) (2 * ((Y : ℝ) / 2)) ∪ Set.Icc (Y : ℝ) (2 * (Y : ℝ)) := by
      ext u; simp only [Set.mem_Icc, Set.mem_union]; constructor <;> intro hu
      · rcases le_total u (Y : ℝ) with hle | hge
        · left; exact ⟨hu.1, by linarith⟩
        · right; exact ⟨hge, hu.2⟩
      · rcases hu with h' | h' <;> exact ⟨by linarith [h'.1], by linarith [h'.2]⟩
    rw [hunion]
    exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
  have hc_near := (hc_base (nearZeta Y)).mono (Set.Icc_subset_Icc (by linarith) le_rfl :
    Set.Icc ((Y : ℝ) - δ_sm) (2 * (Y : ℝ)) ⊆ Set.Icc ((Y : ℝ) / 2) (2 * (Y : ℝ)))
  have hc_bulk := (hc_base S_bulk).mono (Set.Icc_subset_Icc (by linarith) le_rfl :
    Set.Icc ((Y : ℝ) - δ_sm) (2 * (Y : ℝ)) ⊆ Set.Icc ((Y : ℝ) / 2) (2 * (Y : ℝ)))
  have hc_hi := (hc_base S_hi).mono (Set.Icc_subset_Icc (by linarith) le_rfl :
    Set.Icc ((Y : ℝ) - δ_sm) (2 * (Y : ℝ)) ⊆ Set.Icc ((Y : ℝ) / 2) (2 * (Y : ℝ)))
  have hc_V3q_bulk : ContinuousOn (fun y => ‖V6i.V3q f_bulk δ_sm y‖ ^ 2) (Set.Icc (Y : ℝ) (2 * (Y : ℝ))) :=
    (V3q_continuousOn hYp.le hδ_pos hc_bulk).norm.pow 2
  have hc_V3q_hi : ContinuousOn (fun y => ‖V6i.V3q f_hi δ_sm y‖ ^ 2) (Set.Icc (Y : ℝ) (2 * (Y : ℝ))) :=
    (V3q_continuousOn hYp.le hδ_pos hc_hi).norm.pow 2
  have hm_bound (m : ℕ) (hm : m ∈ Finset.Ico Y (2 * Y)) :
      ‖V7e.V42 h (m : ℝ) + f_near (m : ℝ)‖ ^ 2 ≤
        5 * (E_res ^ 2 + (2 * δ_sm * ((nearZeta Y).card : ℝ)) ^ 2 +
          (2 * ((nearZeta Y).card : ℝ)) ^ 2 +
          (∫ y in (m : ℝ)..((m + 1 : ℕ) : ℝ), ‖V6i.V3q f_bulk δ_sm y‖ ^ 2) +
          (∫ y in (m : ℝ)..((m + 1 : ℕ) : ℝ), ‖V6i.V3q f_hi δ_sm y‖ ^ 2)) := by
    have hmm := Finset.mem_Ico.mp hm
    have hm_le : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
    have hsub_m : Set.Icc (m : ℝ) ((m + 1 : ℕ) : ℝ) ⊆ Set.Icc (Y : ℝ) (2 * (Y : ℝ)) := fun y hy =>
      ⟨(by exact_mod_cast hmm.1 : (Y : ℝ) ≤ m).trans hy.1,
       hy.2.trans (by exact_mod_cast (by omega : m + 1 ≤ 2 * Y))⟩
    have hpt : ∀ y ∈ Set.Ioo (m : ℝ) ((m + 1 : ℕ) : ℝ),
        ‖V7e.V42 h (m : ℝ) + f_near (m : ℝ)‖ ^ 2 ≤
          5 * (E_res ^ 2 + (2 * δ_sm * ((nearZeta Y).card : ℝ)) ^ 2 +
            (2 * ((nearZeta Y).card : ℝ)) ^ 2 +
            ‖V6i.V3q f_bulk δ_sm y‖ ^ 2 + ‖V6i.V3q f_hi δ_sm y‖ ^ 2) := by
      intro y hy
      have hyI : y ∈ Set.Icc (Y : ℝ) (2 * (Y : ℝ)) := hsub_m ⟨hy.1.le, hy.2.le⟩
      have hfl : ⌊y⌋₊ = m := Nat.floor_eq_iff (le_trans hYp.le hyI.1) |>.mpr
        ⟨hy.1.le, by push_cast at hy; exact hy.2⟩
      have hV4_eq : V7e.V42 h (m : ℝ) = V7e.V42 h y := by
        unfold V7e.V42 V2h.V9a; rw [hfl, Nat.floor_natCast]
      have hsub_y : Set.Icc (y - δ_sm) y ⊆ Set.Icc ((Y : ℝ) - δ_sm) (2 * (Y : ℝ)) :=
        Set.Icc_subset_Icc (by linarith [hyI.1]) hyI.2
      have hint_n : IntervalIntegrable f_near volume (y - δ_sm) y :=
        (hc_near.mono hsub_y).intervalIntegrable_of_Icc (by linarith)
      have hint_b : IntervalIntegrable f_bulk volume (y - δ_sm) y :=
        (hc_bulk.mono hsub_y).intervalIntegrable_of_Icc (by linarith)
      have hint_h : IntervalIntegrable f_hi volume (y - δ_sm) y :=
        (hc_hi.mono hsub_y).intervalIntegrable_of_Icc (by linarith)
      have hV3_split : V6i.V3q (fun u => ∑ c ∈ Vx.V3b U, V1e.Ve u (h : ℝ) c.val.1) δ_sm y =
          V6i.V3q f_near δ_sm y + V6i.V3q f_bulk δ_sm y + V6i.V3q f_hi δ_sm y := by
        have heq : (fun u => ∑ c ∈ Vx.V3b U, V1e.Ve u (h : ℝ) c.val.1) =
            fun u => (f_near u + f_bulk u) + f_hi u := funext fun u => hsplit_V3b u
        rw [heq, V3q_add (hint_n.add hint_b) hint_h, V3q_add hint_n hint_b]
      have hdecomp : V7e.V42 h (m : ℝ) + f_near (m : ℝ) =
          (V7e.V42 h y + V6i.V3q (fun u => ∑ c ∈ Vx.V3b U, V1e.Ve u (h : ℝ) c.val.1) δ_sm y) +
          (f_near y - V6i.V3q f_near δ_sm y) +
          (f_near (m : ℝ) - f_near y) +
          (-V6i.V3q f_bulk δ_sm y) + (-V6i.V3q f_hi δ_sm y) := by
        rw [hV4_eq, hV3_split]; ring
      rw [hdecomp]
      refine (norm_sum_five_sq_le _ _ _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      have ht1 : ‖V7e.V42 h y + V6i.V3q (fun u => ∑ c ∈ Vx.V3b U, V1e.Ve u (h : ℝ) c.val.1) δ_sm y‖ ≤ E_res :=
        hV10s (Y : ℝ) y δ_sm U h (by exact_mod_cast (by omega : 4 ≤ Y)) hyI hh_le_Y hδ_ge1 hδ_le hU2
      have ht2 : ‖f_near y - V6i.V3q f_near δ_sm y‖ ≤ 2 * δ_sm * ((nearZeta Y).card : ℝ) := by
        rw [norm_sub_rev]
        refine V3q_sub_norm_le hδ_pos (by positivity) (hc_near.mono hsub_y) fun u hu => ?_
        dsimp [f_near]; rw [← Finset.sum_sub_distrib]
        refine (norm_sum_le _ _).trans ?_
        calc
          _ ≤ ∑ _c ∈ nearZeta Y, 2 * δ_sm := Finset.sum_le_sum fun c _ => by
            have hne : c.val.1 ≠ 0 := by intro hz; have := c.property.1.1; rw [hz] at this; simp at this
            have hu1 : 1 ≤ u := le_trans (by linarith [show (4000000 : ℝ) ≤ Y by exact_mod_cast hY]) (hsub_y hu).1
            have hy1 : 1 ≤ y := hY1.trans hyI.1
            refine (Ve_lip hu1 hy1 hh_pos.le c.property.1.2.1.le hne).trans ?_
            have : |u - y| ≤ δ_sm := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
            linarith
          _ = 2 * δ_sm * ((nearZeta Y).card : ℝ) := by simp [mul_comm]
      have ht3 : ‖f_near (m : ℝ) - f_near y‖ ≤ 2 * ((nearZeta Y).card : ℝ) := by
        dsimp [f_near]; rw [← Finset.sum_sub_distrib]
        refine (norm_sum_le _ _).trans ?_
        calc
          _ ≤ ∑ _c ∈ nearZeta Y, (2 : ℝ) := Finset.sum_le_sum fun c _ => by
            have hne : c.val.1 ≠ 0 := by intro hz; have := c.property.1.1; rw [hz] at this; simp at this
            have hm1 : (1 : ℝ) ≤ (m : ℝ) := hY1.trans (by exact_mod_cast hmm.1)
            have hy1 : (1 : ℝ) ≤ y := hY1.trans hyI.1
            refine (Ve_lip hm1 hy1 hh_pos.le c.property.1.2.1.le hne).trans ?_
            have : |(m : ℝ) - y| ≤ 1 := by
              push_cast at hy; exact abs_le.mpr ⟨by linarith [hy.2], by linarith [hy.1]⟩
            linarith
          _ = 2 * ((nearZeta Y).card : ℝ) := by simp [mul_comm]
      simp only [norm_neg]
      have hs1 := pow_le_pow_left₀ (norm_nonneg _) ht1 2
      have hs2 := pow_le_pow_left₀ (norm_nonneg _) ht2 2
      have hs3 := pow_le_pow_left₀ (norm_nonneg _) ht3 2
      linarith only [hs1, hs2, hs3]
    have hlen1 : ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 := by push_cast; ring
    have hconst_int : (∫ _y in (m : ℝ)..((m + 1 : ℕ) : ℝ),
        ‖V7e.V42 h (m : ℝ) + f_near (m : ℝ)‖ ^ 2) = ‖V7e.V42 h (m : ℝ) + f_near (m : ℝ)‖ ^ 2 := by
      rw [intervalIntegral.integral_const, smul_eq_mul, hlen1, one_mul]
    have hib : IntervalIntegrable (fun y => ‖V6i.V3q f_bulk δ_sm y‖ ^ 2) volume (m : ℝ) ((m + 1 : ℕ) : ℝ) :=
      (hc_V3q_bulk.mono hsub_m).intervalIntegrable_of_Icc hm_le
    have hih : IntervalIntegrable (fun y => ‖V6i.V3q f_hi δ_sm y‖ ^ 2) volume (m : ℝ) ((m + 1 : ℕ) : ℝ) :=
      (hc_V3q_hi.mono hsub_m).intervalIntegrable_of_Icc hm_le
    have hrhs_int : (∫ y in (m : ℝ)..((m + 1 : ℕ) : ℝ),
          5 * (E_res ^ 2 + (2 * δ_sm * ((nearZeta Y).card : ℝ)) ^ 2 +
            (2 * ((nearZeta Y).card : ℝ)) ^ 2 +
            ‖V6i.V3q f_bulk δ_sm y‖ ^ 2 + ‖V6i.V3q f_hi δ_sm y‖ ^ 2)) =
        5 * (E_res ^ 2 + (2 * δ_sm * ((nearZeta Y).card : ℝ)) ^ 2 +
          (2 * ((nearZeta Y).card : ℝ)) ^ 2 +
          (∫ y in (m : ℝ)..((m + 1 : ℕ) : ℝ), ‖V6i.V3q f_bulk δ_sm y‖ ^ 2) +
          (∫ y in (m : ℝ)..((m + 1 : ℕ) : ℝ), ‖V6i.V3q f_hi δ_sm y‖ ^ 2)) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (intervalIntegrable_const.add hib) hih,
        intervalIntegral.integral_add intervalIntegrable_const hib,
        intervalIntegral.integral_const, smul_eq_mul, hlen1, one_mul]
    rw [← hconst_int, ← hrhs_int]
    apply intervalIntegral.integral_mono_ae_restrict hm_le intervalIntegrable_const
      (((intervalIntegrable_const.add hib).add hih).const_mul 5)
    have hae : ∀ᵐ y ∂volume.restrict (Set.Icc (m : ℝ) ((m + 1 : ℕ) : ℝ)),
        y ∈ Set.Ioo (m : ℝ) ((m + 1 : ℕ) : ℝ) := by
      rw [ae_restrict_iff' measurableSet_Icc]
      have hdiff_s : Set.Icc (m : ℝ) ((m + 1 : ℕ) : ℝ) \ Set.Ioo (m : ℝ) ((m + 1 : ℕ) : ℝ) ⊆
          {(m : ℝ)} ∪ {((m + 1 : ℕ) : ℝ)} := by
        intro y hy
        rcases hy with ⟨⟨h1, h2⟩, hnot⟩
        by_cases hlm : y = (m : ℝ)
        · exact Or.inl hlm
        · refine Or.inr ?_
          by_contra hne
          exact hnot ⟨lt_of_le_of_ne h1 (Ne.symm hlm), lt_of_le_of_ne h2 hne⟩
      have hzero : volume (Set.Icc (m : ℝ) ((m + 1 : ℕ) : ℝ) \ Set.Ioo (m : ℝ) ((m + 1 : ℕ) : ℝ)) = 0 :=
        measure_mono_null hdiff_s (measure_union_null Real.volume_singleton Real.volume_singleton)
      filter_upwards [compl_mem_ae_iff.mpr hzero] with y hy hyIcc
      by_contra hnot; exact hy ⟨hyIcc, hnot⟩
    filter_upwards [hae] with y hy
    exact hpt y hy
  have hsum_adj (g : ℝ → ℝ) (hg_cont : ContinuousOn g (Set.Icc (Y : ℝ) (2 * (Y : ℝ)))) :
      (∑ m ∈ Finset.Ico Y (2 * Y), ∫ y in (m : ℝ)..((m + 1 : ℕ) : ℝ), g y) =
        ∫ y in (Y : ℝ)..(2 * (Y : ℝ)), g y := by
    have hbi : (∑ m ∈ Finset.Ico Y (2 * Y), ∫ y in (m : ℝ)..((m + 1 : ℕ) : ℝ), g y) =
        ∑ j ∈ Finset.range Y, ∫ y in (((Y + j : ℕ) : ℝ))..(((Y + (j + 1) : ℕ) : ℝ)), g y := by
      refine Finset.sum_bij (fun m _ => m - Y) ?_ ?_ ?_ ?_
      · intro m hm; have := Finset.mem_Ico.mp hm; exact Finset.mem_range.mpr (by omega)
      · intro m₁ h₁ m₂ h₂ heq
        have := Finset.mem_Ico.mp h₁; have := Finset.mem_Ico.mp h₂; omega
      · intro j hj; exact ⟨Y + j, Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, by omega⟩
      · intro m hm
        have := Finset.mem_Ico.mp hm
        have h1 : Y + (m - Y) = m := by omega
        have h2 : Y + (m - Y + 1) = m + 1 := by omega
        rw [h1, h2]
    rw [hbi]
    have hadj := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (f := g) (a := fun j => ((Y + j : ℕ) : ℝ)) (n := Y) (by
        intro j hj
        exact (hg_cont.mono (Set.Icc_subset_Icc
          (by exact_mod_cast (by omega : Y ≤ Y + j))
          (by exact_mod_cast (by omega : Y + (j + 1) ≤ 2 * Y)))).intervalIntegrable_of_Icc
          (by exact_mod_cast (by omega : Y + j ≤ Y + (j + 1))))
    have h2Y : ((Y + Y : ℕ) : ℝ) = 2 * (Y : ℝ) := by push_cast; ring
    simpa only [add_zero, h2Y] using hadj
  have hV1qh_mono (f : ℝ → ℂ) (hf_base : ContinuousOn f (Set.Icc ((Y : ℝ) / 2) (2 * (Y : ℝ)))) :
      (∫ y in (Y : ℝ)..(2 * (Y : ℝ)), ‖V6i.V3q f δ_sm y‖ ^ 2) ≤
        (∫ u in ((Y : ℝ) / 2)..(2 * ((Y : ℝ) / 2)), ‖f u‖ ^ 2) +
        (∫ u in (Y : ℝ)..(2 * (Y : ℝ)), ‖f u‖ ^ 2) := by
    have hf_sm := hf_base.mono (Set.Icc_subset_Icc (by linarith) le_rfl :
      Set.Icc ((Y : ℝ) - δ_sm) (2 * (Y : ℝ)) ⊆ Set.Icc ((Y : ℝ) / 2) (2 * (Y : ℝ)))
    refine (V6i.V1qh f (Y : ℝ) δ_sm hYp.le hδ_pos hf_sm).trans ?_
    have hi_base : IntervalIntegrable (fun u => ‖f u‖ ^ 2) volume ((Y : ℝ) / 2) (2 * (Y : ℝ)) :=
      (hf_base.norm.pow 2).intervalIntegrable_of_Icc (by linarith)
    have hstep := intervalIntegral.integral_mono_interval
      (by linarith [hδ_le] : (Y : ℝ) / 2 ≤ (Y : ℝ) - δ_sm)
      (by linarith [hYp, hδ_le] : (Y : ℝ) - δ_sm ≤ 2 * (Y : ℝ))
      (le_rfl : 2 * (Y : ℝ) ≤ 2 * (Y : ℝ))
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      hi_base
    refine hstep.trans_eq ?_
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (((hf_base.mono (Set.Icc_subset_Icc le_rfl (by linarith))).norm.pow 2).intervalIntegrable_of_Icc (μ := volume) (by linarith : (Y : ℝ) / 2 ≤ Y))
      (((hf_base.mono (Set.Icc_subset_Icc (by linarith) le_rfl)).norm.pow 2).intervalIntegrable_of_Icc (μ := volume) (by linarith : (Y : ℝ) ≤ 2 * Y))
    have hhalf : 2 * ((Y : ℝ) / 2) = (Y : ℝ) := by ring
    rw [hhalf]; exact hadj.symm
  have hlogY_le : Real.log (Y : ℝ) ≤ (Y : ℝ) ^ (1 / 40000 : ℝ) := by linarith [hlog, Real.log_nonneg hY1]
  have htarget_lo : (1 / 3600 : ℝ) * (Y : ℝ) ^ (19955 / 10000 : ℝ) ≤
      (h : ℝ) ^ 2 * (Y : ℝ) ^ (1 - 1 / 400 : ℝ) := by
    have hh2 : (1 / 3600 : ℝ) * (Y : ℝ) ^ (998 / 1000 : ℝ) ≤ (h : ℝ) ^ 2 := by
      have hp := pow_le_pow_left₀ (by positivity) hh_lo 2
      rw [mul_pow, ← Real.rpow_mul_natCast hYp.le] at hp; norm_num at hp ⊢; exact hp
    calc
      (1 / 3600 : ℝ) * (Y : ℝ) ^ (19955 / 10000 : ℝ)
        = ((1 / 3600 : ℝ) * (Y : ℝ) ^ (998 / 1000 : ℝ)) * (Y : ℝ) ^ (1 - 1 / 400 : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add hYp]; norm_num
      _ ≤ (h : ℝ) ^ 2 * (Y : ℝ) ^ (1 - 1 / 400 : ℝ) := mul_le_mul_of_nonneg_right hh2 (by positivity)
  have hYbig_gap : (3600 : ℝ) * (Y : ℝ) ^ (199 / 100 : ℝ) ≤ (Y : ℝ) ^ (19955 / 10000 : ℝ) := by
    have h55 : (3600 : ℝ) ≤ (Y : ℝ) ^ (55 / 10000 : ℝ) :=
      (by norm_num : (3600 : ℝ) ≤ 1000000).trans
        (h1200.trans (Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)))
    calc 3600 * (Y : ℝ) ^ (199 / 100 : ℝ)
        ≤ (Y : ℝ) ^ (55 / 10000 : ℝ) * (Y : ℝ) ^ (199 / 100 : ℝ) := mul_le_mul_of_nonneg_right h55 (by positivity)
      _ = (Y : ℝ) ^ (19955 / 10000 : ℝ) := by rw [← Real.rpow_add hYp]; norm_num
  have hEres_le : E_res ≤ 4 * D_exp * (Y : ℝ) ^ (5 / 12 : ℝ) * Real.log (Y : ℝ) := by
    have hlogY0 : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg hY1
    have ht1 : δ_sm * Real.log (Y : ℝ) ≤ (Y : ℝ) ^ (5 / 12 : ℝ) * Real.log (Y : ℝ) :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)) hlogY0
    have ht2 : Real.sqrt (Y : ℝ) * Real.log (Y : ℝ) / δ_sm = (Y : ℝ) ^ (5 / 12 : ℝ) * Real.log (Y : ℝ) := by
      rw [Real.sqrt_eq_rpow, mul_div_right_comm]
      have hsub : (Y : ℝ) ^ (1 / 2 : ℝ) / δ_sm = (Y : ℝ) ^ (5 / 12 : ℝ) := by
        dsimp [δ_sm]; rw [← Real.rpow_sub hYp]; norm_num
      rw [hsub]
    have ht3 : (Y : ℝ) ^ 2 * Real.log U / (δ_sm * U) ≤ 2 * (Y : ℝ) ^ (5 / 12 : ℝ) * Real.log (Y : ℝ) := by
      have hden : (Y : ℝ) ^ (19 / 12 : ℝ) ≤ δ_sm * U := by
        calc (Y : ℝ) ^ (19 / 12 : ℝ) = (Y : ℝ) ^ (1 / 12 : ℝ) * (Y : ℝ) ^ (3 / 2 : ℝ) := by
              rw [← Real.rpow_add hYp]; norm_num
          _ ≤ δ_sm * U := mul_le_mul_of_nonneg_left hU_lo hδ_pos.le
      calc
        (Y : ℝ) ^ 2 * Real.log U / (δ_sm * U)
          ≤ ((Y : ℝ) ^ 2 * (2 * Real.log (Y : ℝ))) / (Y : ℝ) ^ (19 / 12 : ℝ) := by
            have hlogU0 : 0 ≤ Real.log U := Real.log_nonneg (by linarith)
            exact div_le_div₀ (by positivity) (by gcongr) (by positivity) hden
        _ = 2 * ((Y : ℝ) ^ (2 : ℝ) / (Y : ℝ) ^ (19 / 12 : ℝ)) * Real.log (Y : ℝ) := by rw [Real.rpow_ofNat]; ring
        _ = 2 * (Y : ℝ) ^ (5 / 12 : ℝ) * Real.log (Y : ℝ) := by rw [← Real.rpow_sub hYp]; norm_num
    dsimp [E_res]
    nlinarith only [hDexp, ht1, ht2, ht3]
  have hT1 : (Y : ℝ) * E_res ^ 2 ≤ (16 * D_exp ^ 2) * (h : ℝ) ^ 2 * (Y : ℝ) ^ (1 - 1 / 400 : ℝ) := by
    have hE2 : E_res ^ 2 ≤ (16 * D_exp ^ 2) * (Y : ℝ) ^ (5 / 6 + 2 / 40000 : ℝ) := by
      have h1 := pow_le_pow_left₀ hEres_nn (hEres_le.trans (mul_le_mul_of_nonneg_left hlogY_le (by positivity))) 2
      refine h1.trans_eq ?_
      rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast hYp.le, ← Real.rpow_mul_natCast hYp.le,
        mul_assoc ((4 * D_exp) ^ 2), ← Real.rpow_add hYp]
      ring_nf
    calc
      (Y : ℝ) * E_res ^ 2 ≤ (Y : ℝ) * ((16 * D_exp ^ 2) * (Y : ℝ) ^ (5 / 6 + 2 / 40000 : ℝ)) := by gcongr
      _ = (16 * D_exp ^ 2) * (Y : ℝ) ^ (1 + 5 / 6 + 2 / 40000 : ℝ) := by
          rw [mul_left_comm]
          congr 1
          conv_lhs => lhs; rw [← Real.rpow_one (Y : ℝ)]
          rw [← Real.rpow_add hYp]; ring_nf
      _ ≤ (16 * D_exp ^ 2) * (Y : ℝ) ^ (199 / 100 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)) (by positivity)
      _ ≤ (16 * D_exp ^ 2) * ((h : ℝ) ^ 2 * (Y : ℝ) ^ (1 - 1 / 400 : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith only [hYbig_gap, htarget_lo]) (by positivity)
      _ = _ := by ring
  have hZ_cnt : ((nearZeta Y).card : ℝ) ≤ C2 * (Y : ℝ) ^ (18 / 1000 : ℝ) := by
    have h1 := hDens (T_near Y) (1 - δ_gap) hTnear_ge2 (by unfold δ_gap; norm_num)
      (by unfold δ_gap; norm_num) (nearZeta Y)
      (fun c hc => (Finset.mem_filter.mp hc).2.le)
      (fun c hc => (Vx.V5l (T_near Y) c).mp (Finset.mem_filter.mp hc).1)
    have hlogT : Real.log (T_near Y) ≤ (Y : ℝ) ^ (1 / 40000 : ℝ) := by
      have hle : T_near Y ≤ (Y : ℝ) := by
        unfold T_near; exact Real.rpow_le_self_of_one_le hY1 (by norm_num)
      exact (Real.log_le_log (by linarith) hle).trans hlogY_le
    have hlog0 : 0 ≤ Real.log (T_near Y) := Real.log_nonneg (by linarith)
    have hlp13 : (Real.log (T_near Y)) ^ 13 ≤ (Y : ℝ) ^ (13 / 40000 : ℝ) := by
      calc _ ≤ ((Y : ℝ) ^ (1 / 40000 : ℝ)) ^ 13 := pow_le_pow_left₀ hlog0 hlogT 13
        _ = (Y : ℝ) ^ (13 / 40000 : ℝ) := by rw [← Real.rpow_mul_natCast hYp.le]; norm_num
    have hpow : (T_near Y) ^ (3 * (1 - (1 - δ_gap))) = (Y : ℝ) ^ (33 / 2000 : ℝ) := by
      unfold T_near δ_gap; rw [← Real.rpow_mul hYp.le]; norm_num
    rw [hpow] at h1
    refine h1.trans ?_
    calc
      C2 * (Y : ℝ) ^ (33 / 2000 : ℝ) * (Real.log (T_near Y)) ^ 13
        ≤ C2 * (Y : ℝ) ^ (33 / 2000 : ℝ) * (Y : ℝ) ^ (13 / 40000 : ℝ) :=
          mul_le_mul_of_nonneg_left hlp13 (by positivity)
      _ = C2 * (Y : ℝ) ^ (33 / 2000 + 13 / 40000 : ℝ) := by rw [mul_assoc, ← Real.rpow_add hYp]
      _ ≤ C2 * (Y : ℝ) ^ (18 / 1000 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)) hC2.le
  have hT2 : (Y : ℝ) * (2 * δ_sm * ((nearZeta Y).card : ℝ)) ^ 2 ≤
      (4 * C2 ^ 2) * (h : ℝ) ^ 2 * (Y : ℝ) ^ (1 - 1 / 400 : ℝ) := by
    have hz2 : ((nearZeta Y).card : ℝ) ^ 2 ≤ C2 ^ 2 * (Y : ℝ) ^ (36 / 1000 : ℝ) := by
      refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hZ_cnt 2).trans_eq ?_
      rw [mul_pow, ← Real.rpow_mul_natCast hYp.le]; norm_num
    have hd2 : δ_sm ^ 2 = (Y : ℝ) ^ (1 / 6 : ℝ) := by
      dsimp [δ_sm]; rw [← Real.rpow_mul_natCast hYp.le]; norm_num
    calc
      (Y : ℝ) * (2 * δ_sm * ((nearZeta Y).card : ℝ)) ^ 2
        = 4 * (Y : ℝ) * δ_sm ^ 2 * ((nearZeta Y).card : ℝ) ^ 2 := by ring
      _ ≤ 4 * (Y : ℝ) * (Y : ℝ) ^ (1 / 6 : ℝ) * (C2 ^ 2 * (Y : ℝ) ^ (36 / 1000 : ℝ)) := by
          rw [hd2]; gcongr
      _ = (4 * C2 ^ 2) * (Y : ℝ) ^ (1 + 1 / 6 + 36 / 1000 : ℝ) := by
          have : (Y : ℝ) * (Y : ℝ) ^ (1 / 6 : ℝ) * (Y : ℝ) ^ (36 / 1000 : ℝ) =
              (Y : ℝ) ^ (1 + 1 / 6 + 36 / 1000 : ℝ) := by
            conv_lhs => lhs; lhs; rw [← Real.rpow_one (Y : ℝ)]
            rw [← Real.rpow_add hYp, ← Real.rpow_add hYp]
          linear_combination (4 * C2 ^ 2) * this
      _ ≤ (4 * C2 ^ 2) * (Y : ℝ) ^ (199 / 100 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)) (by positivity)
      _ ≤ (4 * C2 ^ 2) * ((h : ℝ) ^ 2 * (Y : ℝ) ^ (1 - 1 / 400 : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith only [hYbig_gap, htarget_lo]) (by positivity)
      _ = _ := by ring
  have hT3 : (Y : ℝ) * (2 * ((nearZeta Y).card : ℝ)) ^ 2 ≤
      (4 * C2 ^ 2) * (h : ℝ) ^ 2 * (Y : ℝ) ^ (1 - 1 / 400 : ℝ) := by
    refine le_trans ?_ hT2
    have hd1 : 1 ≤ δ_sm ^ 2 := one_le_pow₀ hδ_ge1
    calc (Y : ℝ) * (2 * ((nearZeta Y).card : ℝ)) ^ 2
        ≤ (Y : ℝ) * (2 * ((nearZeta Y).card : ℝ)) ^ 2 * δ_sm ^ 2 := le_mul_of_one_le_right (by positivity) hd1
      _ = (Y : ℝ) * (2 * δ_sm * ((nearZeta Y).card : ℝ)) ^ 2 := by ring
  have hT4 : (∫ y in (Y : ℝ)..(2 * (Y : ℝ)), ‖V6i.V3q f_bulk δ_sm y‖ ^ 2) ≤
      (2 * C_bulk) * (h : ℝ) ^ 2 * (Y : ℝ) ^ (1 - 1 / 400 : ℝ) := by
    refine (hV1qh_mono f_bulk (hc_base S_bulk)).trans ?_
    have hb1 := hBulk K ((Y : ℝ) / 2) (h : ℝ) hY2_exp hh_pos hh_le_Y2 hscale_Y2 hlog_Y2
    have hb2 := hBulk K (Y : ℝ) (h : ℝ) hY_exp hh_pos hh_le_Y hscale_Y hlog_Y
    have hlog_save : (Y : ℝ) * (Real.log (Y : ℝ)) ^ 20 * (Y : ℝ) ^ (-1 / 300 : ℝ) ≤ (Y : ℝ) ^ (1 - 1 / 400 : ℝ) := by
      have hlog0 : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg hY1
      have hl20 : (Real.log (Y : ℝ)) ^ 20 ≤ (Y : ℝ) ^ (1 / 2000 : ℝ) := by
        calc _ ≤ ((Y : ℝ) ^ (1 / 40000 : ℝ)) ^ 20 := pow_le_pow_left₀ hlog0 hlogY_le 20
          _ = (Y : ℝ) ^ (1 / 2000 : ℝ) := by rw [← Real.rpow_mul_natCast hYp.le]; norm_num
      calc (Y : ℝ) * (Real.log (Y : ℝ)) ^ 20 * (Y : ℝ) ^ (-1 / 300 : ℝ)
          ≤ (Y : ℝ) * (Y : ℝ) ^ (1 / 2000 : ℝ) * (Y : ℝ) ^ (-1 / 300 : ℝ) := by gcongr
        _ = (Y : ℝ) ^ (1 + 1 / 2000 + (-1 / 300) : ℝ) := by
            conv_lhs => lhs; lhs; rw [← Real.rpow_one (Y : ℝ)]
            rw [← Real.rpow_add hYp, ← Real.rpow_add hYp]
        _ ≤ (Y : ℝ) ^ (1 - 1 / 400 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
    have hhalf_pow : ((Y : ℝ) / 2) * (Real.log ((Y : ℝ) / 2)) ^ 20 * ((Y : ℝ) / 2) ^ (-1 / 300 : ℝ) ≤
        (Y : ℝ) * (Real.log (Y : ℝ)) ^ 20 * (Y : ℝ) ^ (-1 / 300 : ℝ) := by
      have hlog0 : 0 ≤ Real.log ((Y : ℝ) / 2) :=
        Real.log_nonneg (by linarith [show (4000000 : ℝ) ≤ Y by exact_mod_cast hY])
      have hlog_le : Real.log ((Y : ℝ) / 2) ≤ Real.log (Y : ℝ) := Real.log_le_log (by positivity) (by linarith)
      have hpow299 : ((Y : ℝ) / 2) * ((Y : ℝ) / 2) ^ (-1 / 300 : ℝ) ≤ (Y : ℝ) * (Y : ℝ) ^ (-1 / 300 : ℝ) := by
        have h1 : ((Y : ℝ) / 2) * ((Y : ℝ) / 2) ^ (-1 / 300 : ℝ) = ((Y : ℝ) / 2) ^ (299 / 300 : ℝ) := by
          conv_lhs => lhs; rw [← Real.rpow_one ((Y : ℝ) / 2)]
          rw [← Real.rpow_add (by positivity)]; norm_num
        have h2 : (Y : ℝ) * (Y : ℝ) ^ (-1 / 300 : ℝ) = (Y : ℝ) ^ (299 / 300 : ℝ) := by
          conv_lhs => lhs; rw [← Real.rpow_one (Y : ℝ)]
          rw [← Real.rpow_add hYp]; norm_num
        rw [h1, h2]; exact Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      calc ((Y : ℝ) / 2) * (Real.log ((Y : ℝ) / 2)) ^ 20 * ((Y : ℝ) / 2) ^ (-1 / 300 : ℝ)
          = ((Y : ℝ) / 2) * ((Y : ℝ) / 2) ^ (-1 / 300 : ℝ) * (Real.log ((Y : ℝ) / 2)) ^ 20 := by ring
        _ ≤ (Y : ℝ) * (Y : ℝ) ^ (-1 / 300 : ℝ) * (Real.log (Y : ℝ)) ^ 20 :=
            mul_le_mul hpow299 (pow_le_pow_left₀ hlog0 hlog_le 20) (by positivity) (by positivity)
        _ = (Y : ℝ) * (Real.log (Y : ℝ)) ^ 20 * (Y : ℝ) ^ (-1 / 300 : ℝ) := by ring
    have h1' : C_bulk * (h : ℝ) ^ 2 * ((Y : ℝ) / 2) * (Real.log ((Y : ℝ) / 2)) ^ 20 * ((Y : ℝ) / 2) ^ (-1 / 300 : ℝ) ≤
        C_bulk * (h : ℝ) ^ 2 * (Y : ℝ) ^ (1 - 1 / 400 : ℝ) := by
      have : C_bulk * (h : ℝ) ^ 2 * ((Y : ℝ) / 2) * (Real.log ((Y : ℝ) / 2)) ^ 20 * ((Y : ℝ) / 2) ^ (-1 / 300 : ℝ) =
          (C_bulk * (h : ℝ) ^ 2) * (((Y : ℝ) / 2) * (Real.log ((Y : ℝ) / 2)) ^ 20 * ((Y : ℝ) / 2) ^ (-1 / 300 : ℝ)) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left (hhalf_pow.trans hlog_save) (by positivity)
    have h2' : C_bulk * (h : ℝ) ^ 2 * (Y : ℝ) * (Real.log (Y : ℝ)) ^ 20 * (Y : ℝ) ^ (-1 / 300 : ℝ) ≤
        C_bulk * (h : ℝ) ^ 2 * (Y : ℝ) ^ (1 - 1 / 400 : ℝ) := by
      have : C_bulk * (h : ℝ) ^ 2 * (Y : ℝ) * (Real.log (Y : ℝ)) ^ 20 * (Y : ℝ) ^ (-1 / 300 : ℝ) =
          (C_bulk * (h : ℝ) ^ 2) * ((Y : ℝ) * (Real.log (Y : ℝ)) ^ 20 * (Y : ℝ) ^ (-1 / 300 : ℝ)) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left hlog_save (by positivity)
    linarith only [hb1, hb2, h1', h2']
  have hT5 : (∫ y in (Y : ℝ)..(2 * (Y : ℝ)), ‖V6i.V3q f_hi δ_sm y‖ ^ 2) ≤
      (2 * C_hi) * (h : ℝ) ^ 2 * (Y : ℝ) ^ (1 - 1 / 400 : ℝ) := by
    refine (hV1qh_mono f_hi (hc_base S_hi)).trans ?_
    have hh1 := hHi K ((Y : ℝ) / 2) (h : ℝ) (T_near Y) hY2_exp hTnear_ge2 hh_pos hh_le_Y2 hlog_Y2
    have hh2 := hHi K (Y : ℝ) (h : ℝ) (T_near Y) hY_exp hTnear_ge2 hh_pos hh_le_Y hlog_Y
    have hmono : ((Y : ℝ) / 2) ^ 3 * (T_near Y) ^ (-197 / 100 : ℝ) * (Real.log ((Y : ℝ) / 2)) ^ 17 ≤
        (Y : ℝ) ^ 3 * (T_near Y) ^ (-197 / 100 : ℝ) * (Real.log (Y : ℝ)) ^ 17 := by
      have hlog0 : 0 ≤ Real.log ((Y : ℝ) / 2) :=
        Real.log_nonneg (by linarith [show (4000000 : ℝ) ≤ Y by exact_mod_cast hY])
      have hlog_le : Real.log ((Y : ℝ) / 2) ≤ Real.log (Y : ℝ) := Real.log_le_log (by positivity) (by linarith)
      have hY2le : (Y : ℝ) / 2 ≤ (Y : ℝ) := by linarith
      gcongr
    have hhi_dom : (Y : ℝ) ^ 3 * (T_near Y) ^ (-197 / 100 : ℝ) * (Real.log (Y : ℝ)) ^ 17 ≤
        (h : ℝ) ^ 2 * (Y : ℝ) ^ (1 - 1 / 400 : ℝ) := by
      have hT197 : (T_near Y) ^ (-197 / 100 : ℝ) = (Y : ℝ) ^ (-10835 / 10000 : ℝ) := by
        unfold T_near; rw [← Real.rpow_mul hYp.le]; norm_num
      have hl17 : (Real.log (Y : ℝ)) ^ 17 ≤ (Y : ℝ) ^ (17 / 40000 : ℝ) := by
        have hlog0 : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg hY1
        calc _ ≤ ((Y : ℝ) ^ (1 / 40000 : ℝ)) ^ 17 := pow_le_pow_left₀ hlog0 hlogY_le 17
          _ = (Y : ℝ) ^ (17 / 40000 : ℝ) := by rw [← Real.rpow_mul_natCast hYp.le]; norm_num
      calc
        (Y : ℝ) ^ 3 * (T_near Y) ^ (-197 / 100 : ℝ) * (Real.log (Y : ℝ)) ^ 17
          ≤ (Y : ℝ) ^ 3 * (Y : ℝ) ^ (-10835 / 10000 : ℝ) * (Y : ℝ) ^ (17 / 40000 : ℝ) := by
            rw [hT197]; exact mul_le_mul_of_nonneg_left hl17 (by positivity)
        _ = (Y : ℝ) ^ (3 + (-10835 / 10000) + 17 / 40000 : ℝ) := by
            rw [← Real.rpow_ofNat (Y : ℝ) 3, ← Real.rpow_add hYp, ← Real.rpow_add hYp]
        _ ≤ (Y : ℝ) ^ (199 / 100 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
        _ ≤ (h : ℝ) ^ 2 * (Y : ℝ) ^ (1 - 1 / 400 : ℝ) := by linarith only [hYbig_gap, htarget_lo]
    have hh1' : C_hi * ((Y : ℝ) / 2) ^ 3 * (T_near Y) ^ (-197 / 100 : ℝ) * (Real.log ((Y : ℝ) / 2)) ^ 17 ≤
        C_hi * (h : ℝ) ^ 2 * (Y : ℝ) ^ (1 - 1 / 400 : ℝ) := by
      have : C_hi * ((Y : ℝ) / 2) ^ 3 * (T_near Y) ^ (-197 / 100 : ℝ) * (Real.log ((Y : ℝ) / 2)) ^ 17 =
          C_hi * (((Y : ℝ) / 2) ^ 3 * (T_near Y) ^ (-197 / 100 : ℝ) * (Real.log ((Y : ℝ) / 2)) ^ 17) := by ring
      rw [this]; exact (mul_le_mul_of_nonneg_left (hmono.trans hhi_dom) hChi.le).trans_eq (by ring)
    have hh2' : C_hi * (Y : ℝ) ^ 3 * (T_near Y) ^ (-197 / 100 : ℝ) * (Real.log (Y : ℝ)) ^ 17 ≤
        C_hi * (h : ℝ) ^ 2 * (Y : ℝ) ^ (1 - 1 / 400 : ℝ) := by
      have : C_hi * (Y : ℝ) ^ 3 * (T_near Y) ^ (-197 / 100 : ℝ) * (Real.log (Y : ℝ)) ^ 17 =
          C_hi * ((Y : ℝ) ^ 3 * (T_near Y) ^ (-197 / 100 : ℝ) * (Real.log (Y : ℝ)) ^ 17) := by ring
      rw [this]; exact (mul_le_mul_of_nonneg_left hhi_dom hChi.le).trans_eq (by ring)
    linarith only [hh1, hh2, hh1', hh2']
  have hcard_Y : ((Finset.Ico Y (2 * Y)).card : ℝ) = (Y : ℝ) := by
    rw [Nat.card_Ico, show 2 * Y - Y = Y by omega]
  calc
    (∑ m ∈ Finset.Ico Y (2 * Y), ‖V7e.V42 h (m : ℝ) + f_near (m : ℝ)‖ ^ 2)
      ≤ ∑ m ∈ Finset.Ico Y (2 * Y), 5 * (E_res ^ 2 + (2 * δ_sm * ((nearZeta Y).card : ℝ)) ^ 2 +
          (2 * ((nearZeta Y).card : ℝ)) ^ 2 +
          (∫ y in (m : ℝ)..((m + 1 : ℕ) : ℝ), ‖V6i.V3q f_bulk δ_sm y‖ ^ 2) +
          (∫ y in (m : ℝ)..((m + 1 : ℕ) : ℝ), ‖V6i.V3q f_hi δ_sm y‖ ^ 2)) :=
        Finset.sum_le_sum hm_bound
    _ = 5 * ((Y : ℝ) * E_res ^ 2 +
          (Y : ℝ) * (2 * δ_sm * ((nearZeta Y).card : ℝ)) ^ 2 +
          (Y : ℝ) * (2 * ((nearZeta Y).card : ℝ)) ^ 2 +
          (∫ y in (Y : ℝ)..(2 * (Y : ℝ)), ‖V6i.V3q f_bulk δ_sm y‖ ^ 2) +
          (∫ y in (Y : ℝ)..(2 * (Y : ℝ)), ‖V6i.V3q f_hi δ_sm y‖ ^ 2)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_const, Finset.sum_const, Finset.sum_const,
          nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, hcard_Y,
          hsum_adj _ hc_V3q_bulk, hsum_adj _ hc_V3q_hi]
    _ ≤ C_out * (h : ℝ) ^ 2 * (Y : ℝ) ^ (1 - 1 / 400 : ℝ) := by
        dsimp [C_out]
        have hnn : 0 ≤ (h : ℝ) ^ 2 * (Y : ℝ) ^ (1 - 1 / 400 : ℝ) := by positivity
        linarith only [hT1, hT2, hT3, hT4, hT5, hnn]


/-! #### Part 4B.5: Low-arc `L²` remainder power saving and masked window Bessel -/

private lemma wave_nat_div_eq_stdAddChar {q : ℕ} [NeZero q] (a k : ℕ) :
    wave ((k : ℝ) * ((a : ℝ) / q)) = ZMod.stdAddChar ((a : ZMod q) * (k : ZMod q)) := by
  have h1 : ZMod.stdAddChar ((a : ZMod q) * (k : ZMod q)) =
      Complex.exp (2 * (Real.pi : ℂ) * I * ((a * k : ℕ) : ℤ) / (q : ℂ)) := by
    have hc := ZMod.stdAddChar_coe (N := q) ((a * k : ℕ) : ℤ)
    have hcast : ((((a * k : ℕ) : ℤ) : ZMod q)) = (a : ZMod q) * (k : ZMod q) := by
      push_cast; rfl
    rw [hcast] at hc
    exact hc
  rw [h1]
  unfold wave
  congr 1
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  push_cast
  field_simp [hq]

private lemma primeSeries_periodic [GoldbachMajorCutoff] (Y : ℕ) (t : ℝ) :
    primeSeries Y (1 + t) = primeSeries Y t := by
  unfold primeSeries GoldbachPolynomialMinor205.series
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  change GoldbachFourthMoment.phase ((k : ℝ) * (1 + t)) = GoldbachFourthMoment.phase ((k : ℝ) * t)
  rw [mul_add, mul_one, GoldbachFourthMoment.phase_add]
  have hk : GoldbachFourthMoment.phase (k : ℝ) = 1 := by
    unfold GoldbachFourthMoment.phase
    have h : (((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * I) = (k : ℂ) * (2 * (Real.pi : ℂ) * I) := by
      push_cast; ring
    rw [h]
    simpa only [Int.cast_natCast] using Complex.exp_int_mul_two_pi_mul_I (k : ℤ)
  rw [hk, one_mul]

private lemma S_near_arc_eq_zmod_val {Y q : ℕ} [NeZero q] (a : ℕ) (β : ℝ) :
    S_near_arc Y q a β = S_near_arc Y q (a : ZMod q).val β := by
  have hq : q ≠ 0 := NeZero.ne q
  unfold S_near_arc
  simp only [hq, ↓reduceDIte, ZMod.natCast_zmod_val]

private lemma primeSeries_div_eq_zmod_val [GoldbachMajorCutoff] {Y q : ℕ} [NeZero q]
    (a : ℕ) (haq : a ≤ q) (β : ℝ) :
    primeSeries Y ((a : ℝ) / q + β) = primeSeries Y ((((a : ZMod q).val : ℕ) : ℝ) / q + β) := by
  have hq : 0 < q := NeZero.pos q
  by_cases hlt : a < q
  · have hval : (a : ZMod q).val = a := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    rw [hval]
  · have heq : a = q := by omega
    subst a
    have hval : (q : ZMod q).val = 0 := by simp
    rw [hval, Nat.cast_zero, zero_div, zero_add, div_self (by exact_mod_cast hq.ne')]
    exact primeSeries_periodic Y β

private noncomputable def modeResDisc (Y q : ℕ) [NeZero q] (r : ZMod q) (β : ℝ) : ℂ :=
  if IsUnit r then
    (1 / (q.totient : ℂ)) * (
      wDisc Y 1 β -
      (∑ c ∈ nearZeta Y, wDisc Y c.val.1 β) -
      ∑ χ : DirichletCharacter ℂ q,
        if hχ : χ ≠ 1 then
          χ⁻¹ r * ∑ i ∈ nearChar Y (V7e.Vni χ hχ),
            wDisc Y ((OAI.Ostmann.V1 (V7e.Vni χ hχ)).zeros i) β
        else 0)
  else 0

private noncomputable def S_disc_arc (Y q : ℕ) [NeZero q] (a : ZMod q) (β : ℝ) : ℂ :=
  ∑ r : ZMod q, modeResDisc Y q r β * ZMod.stdAddChar (a * r)

private noncomputable def lamRes (Y q : ℕ) [NeZero q] (r : ZMod q) (β : ℝ) : ℂ :=
  if IsUnit r then
    ∑ k ∈ Finset.Ioc Y (2 * Y - 1),
      if (k : ZMod q) = r then
        (scaledWeight (Y : ℝ) (k : ℝ) : ℂ) * (ArithmeticFunction.vonMangoldt k : ℂ) * wave ((k : ℝ) * β)
      else 0
  else 0

private noncomputable def S_lam_arc (Y q : ℕ) [NeZero q] (a : ZMod q) (β : ℝ) : ℂ :=
  ∑ r : ZMod q, lamRes Y q r β * ZMod.stdAddChar (a * r)

private noncomputable def diffCoeff (Y q : ℕ) [NeZero q] (r : ZMod q) (k : ℕ) : ℂ :=
  (if (k : ZMod q) = r then (ArithmeticFunction.vonMangoldt k : ℂ) else 0) -
  (1 / (q.totient : ℂ)) * (
    V1e.Ve ((k - 1 : ℕ) : ℝ) 1 1 -
    (∑ c ∈ nearZeta Y, V1e.Ve ((k - 1 : ℕ) : ℝ) 1 c.val.1) -
    ∑ χ : DirichletCharacter ℂ q,
      if hχ : χ ≠ 1 then
        χ⁻¹ r * ∑ i ∈ nearChar Y (V7e.Vni χ hχ),
          V1e.Ve ((k - 1 : ℕ) : ℝ) 1 ((OAI.Ostmann.V1 (V7e.Vni χ hχ)).zeros i)
      else 0)

private noncomputable def weightedDiff (Y q : ℕ) [NeZero q] (r : ZMod q) (k : ℕ) : ℂ :=
  if IsUnit r then (scaledWeight (Y : ℝ) (k : ℝ) : ℂ) * diffCoeff Y q r k else 0

private lemma wDisc_continuous (Y : ℕ) (s : ℂ) : Continuous (wDisc Y s) := by
  unfold wDisc wave
  exact continuous_finsetSum _ fun k _ => by fun_prop

private lemma modeResDisc_continuous (Y q : ℕ) [NeZero q] (r : ZMod q) :
    Continuous (modeResDisc Y q r) := by
  unfold modeResDisc
  split_ifs
  · refine continuous_const.mul ((wDisc_continuous Y 1).sub
      (continuous_finsetSum _ fun c _ => wDisc_continuous Y c.val.1) |>.sub ?_)
    refine continuous_finsetSum _ fun χ _ => ?_
    split_ifs
    · exact continuous_const.mul (continuous_finsetSum _ fun i _ => wDisc_continuous Y _)
    · exact continuous_const
  · exact continuous_const

private lemma S_disc_arc_continuous (Y q : ℕ) [NeZero q] (a : ZMod q) :
    Continuous (S_disc_arc Y q a) :=
  continuous_finsetSum _ fun r _ => (modeResDisc_continuous Y q r).mul continuous_const

private lemma lamRes_continuous (Y q : ℕ) [NeZero q] (r : ZMod q) :
    Continuous (lamRes Y q r) := by
  unfold lamRes wave
  split_ifs
  · exact continuous_finsetSum _ fun k _ => by split_ifs <;> fun_prop
  · exact continuous_const

private lemma S_lam_arc_continuous (Y q : ℕ) [NeZero q] (a : ZMod q) :
    Continuous (S_lam_arc Y q a) :=
  continuous_finsetSum _ fun r _ => (lamRes_continuous Y q r).mul continuous_const

private lemma S_lam_arc_eq_sum {Y q : ℕ} [NeZero q] (a : ZMod q) (β : ℝ) :
    S_lam_arc Y q a β =
      ∑ k ∈ Finset.Ioc Y (2 * Y - 1),
        if IsUnit (k : ZMod q) then
          (scaledWeight (Y : ℝ) (k : ℝ) : ℂ) * (ArithmeticFunction.vonMangoldt k : ℂ) *
            wave ((k : ℝ) * ((a.val : ℝ) / q + β))
        else 0 := by
  unfold S_lam_arc lamRes
  have h1 : (∑ r : ZMod q, (if IsUnit r then
        ∑ k ∈ Finset.Ioc Y (2 * Y - 1),
          if (k : ZMod q) = r then
            (scaledWeight (Y : ℝ) (k : ℝ) : ℂ) * (ArithmeticFunction.vonMangoldt k : ℂ) * wave ((k : ℝ) * β)
          else 0
        else 0) * ZMod.stdAddChar (a * r)) =
      ∑ r : ZMod q, ∑ k ∈ Finset.Ioc Y (2 * Y - 1),
        if IsUnit r ∧ (k : ZMod q) = r then
          (scaledWeight (Y : ℝ) (k : ℝ) : ℂ) * (ArithmeticFunction.vonMangoldt k : ℂ) *
            wave ((k : ℝ) * β) * ZMod.stdAddChar (a * r)
        else 0 := by
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : IsUnit r
    · simp only [hr, ite_true, true_and, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> simp
    · simp [hr]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single (k : ZMod q)]
  · by_cases hk : IsUnit (k : ZMod q)
    · simp only [hk, and_self, ite_true]
      have hw : wave ((k : ℝ) * ((a.val : ℝ) / q + β)) =
          wave ((k : ℝ) * β) * ZMod.stdAddChar (a * (k : ZMod q)) := by
        change GoldbachFourthMoment.phase ((k : ℝ) * ((a.val : ℝ) / q + β)) = _
        rw [mul_add, GoldbachFourthMoment.phase_add]
        have hq := wave_nat_div_eq_stdAddChar (q := q) a.val k
        rw [ZMod.natCast_zmod_val] at hq
        change wave ((k : ℝ) * ((a.val : ℝ) / q)) * wave ((k : ℝ) * β) = _
        rw [hq, mul_comm]
      rw [hw]; ring
    · simp [hk]
  · intro r _ hne
    have : ¬ (IsUnit r ∧ (k : ZMod q) = r) := fun h => hne h.2.symm
    simp [this]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

private lemma norm_primeSeries_sub_S_lam_arc_le [GoldbachMajorCutoff]
    {Y q : ℕ} [NeZero q] (hY : 2 ≤ Y) (hqY : q < Y) (a : ZMod q) (β : ℝ) :
    ‖primeSeries Y ((a.val : ℝ) / q + β) - S_lam_arc Y q a β‖ ≤
      2 * Real.sqrt ((2 * Y : ℕ) : ℝ) * Real.log ((2 * Y : ℕ) : ℝ) := by
  rw [primeSeries_eq_block (by omega : 0 < Y), S_lam_arc_eq_sum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hterm (k : ℕ) (hk : k ∈ Finset.Ioc Y (2 * Y - 1)) :
      ‖(scaledWeight (Y : ℝ) (k : ℝ) : ℂ) * ((GoldbachMovingWindows.primeLog k : ℂ) *
          wave ((k : ℝ) * ((a.val : ℝ) / q + β))) -
        (if IsUnit (k : ZMod q) then
          (scaledWeight (Y : ℝ) (k : ℝ) : ℂ) * (ArithmeticFunction.vonMangoldt k : ℂ) *
            wave ((k : ℝ) * ((a.val : ℝ) / q + β))
        else 0)‖ ≤ V5d.V7j k := by
    have hkm := Finset.mem_Ioc.mp hk
    have hw_range := weight_range ((k : ℝ) / (Y : ℝ))
    have hw_norm : ‖(scaledWeight (Y : ℝ) (k : ℝ) : ℂ)‖ ≤ 1 := by
      unfold scaledWeight
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw_range.1]; exact hw_range.2
    have hwave : ‖wave ((k : ℝ) * ((a.val : ℝ) / q + β))‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    by_cases hp : Nat.Prime k
    · have hcop : k.Coprime q := by
        rw [Nat.Prime.coprime_iff_not_dvd hp]
        intro hdvd
        have hle := Nat.le_of_dvd (NeZero.pos q) hdvd
        omega
      have hu : IsUnit (k : ZMod q) := (ZMod.isUnit_iff_coprime k q).mpr hcop
      have hpl : GoldbachMovingWindows.primeLog k = ArithmeticFunction.vonMangoldt k := by
        simp [GoldbachMovingWindows.primeLog, hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
      rw [if_pos hu, hpl]
      have h0 : (scaledWeight (Y : ℝ) (k : ℝ) : ℂ) * ((ArithmeticFunction.vonMangoldt k : ℂ) *
          wave ((k : ℝ) * ((a.val : ℝ) / q + β))) -
          (scaledWeight (Y : ℝ) (k : ℝ) : ℂ) * (ArithmeticFunction.vonMangoldt k : ℂ) *
          wave ((k : ℝ) * ((a.val : ℝ) / q + β)) = 0 := by ring
      rw [h0, norm_zero]
      exact V5d.Vkh k
    · have hpl : GoldbachMovingWindows.primeLog k = 0 := by simp [GoldbachMovingWindows.primeLog, hp]
      have hV7 : V5d.V7j k = ArithmeticFunction.vonMangoldt k := by
        simp [V5d.V7j, V31.Vb2, hp]
      rw [hpl, Complex.ofReal_zero, zero_mul, mul_zero, zero_sub, norm_neg, hV7]
      split_ifs
      · rw [norm_mul, norm_mul, hwave, mul_one]
        have hvm : ‖(ArithmeticFunction.vonMangoldt k : ℂ)‖ = ArithmeticFunction.vonMangoldt k := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        rw [hvm]
        exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg hw_norm
      · rw [norm_zero]; exact ArithmeticFunction.vonMangoldt_nonneg
  calc
    _ ≤ ∑ k ∈ Finset.Ioc Y (2 * Y - 1), V5d.V7j k := Finset.sum_le_sum hterm
    _ ≤ 2 * Real.sqrt ((2 * Y : ℕ) : ℝ) * Real.log ((2 * Y : ℕ) : ℝ) :=
      V5d.V1cp (2 * Y) (by omega) (Finset.Ioc Y (2 * Y - 1)) fun k hk =>
        Finset.mem_range.mpr (by have := (Finset.mem_Ioc.mp hk).2; omega)

set_option maxHeartbeats 800000 in
private lemma lamRes_sub_modeResDisc_eq_poly [GoldbachMajorCutoff] {Y q : ℕ} [NeZero q] (hY : 1 ≤ Y)
    (r : ZMod q) (β : ℝ) :
    lamRes Y q r β - modeResDisc Y q r β =
      GoldbachWindow.poly (2 * Y) (weightedDiff Y q r) β := by
  by_cases hr : IsUnit r
  · unfold lamRes modeResDisc GoldbachWindow.poly weightedDiff
    simp only [hr, ite_true]
    have hsub : Finset.Ioc Y (2 * Y - 1) ⊆ Finset.range (2 * Y) := fun k hk =>
      Finset.mem_range.mpr (by have := Finset.mem_Ioc.mp hk; omega)
    have hzero : ∀ k ∈ Finset.range (2 * Y), k ∉ Finset.Ioc Y (2 * Y - 1) →
        (scaledWeight (Y : ℝ) (k : ℝ) : ℂ) * diffCoeff Y q r k *
          GoldbachFourthMoment.phase ((k : ℝ) * β) = 0 := by
      intro k hk hnot
      have hkle : k ≤ Y := by
        have hlt := Finset.mem_range.mp hk
        simp only [Finset.mem_Ioc] at hnot
        omega
      have hw0 : scaledWeight (Y : ℝ) (k : ℝ) = 0 := by
        unfold scaledWeight
        exact GoldbachSmoothWindow.weight_zero (Or.inl (by
          have hYp : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
          rw [div_le_iff₀ hYp]; have hkR : (k : ℝ) ≤ (Y : ℝ) := (by exact_mod_cast hkle); linarith))
      simp [hw0]
    rw [← Finset.sum_subset hsub hzero]
    have hphase (k : ℕ) : GoldbachFourthMoment.phase ((k : ℝ) * β) = wave ((k : ℝ) * β) := rfl
    simp_rw [hphase]
    have hsplit : (∑ k ∈ Finset.Ioc Y (2 * Y - 1),
          (scaledWeight (Y : ℝ) (k : ℝ) : ℂ) * diffCoeff Y q r k * wave ((k : ℝ) * β)) =
        (∑ k ∈ Finset.Ioc Y (2 * Y - 1),
          (scaledWeight (Y : ℝ) (k : ℝ) : ℂ) *
            (if (k : ZMod q) = r then (ArithmeticFunction.vonMangoldt k : ℂ) else 0) * wave ((k : ℝ) * β)) -
        (∑ k ∈ Finset.Ioc Y (2 * Y - 1),
          (scaledWeight (Y : ℝ) (k : ℝ) : ℂ) *
            ((1 / (q.totient : ℂ)) * (V1e.Ve ((k - 1 : ℕ) : ℝ) 1 1 -
              (∑ c ∈ nearZeta Y, V1e.Ve ((k - 1 : ℕ) : ℝ) 1 c.val.1) -
              ∑ χ : DirichletCharacter ℂ q,
                if hχ : χ ≠ 1 then χ⁻¹ r * ∑ i ∈ nearChar Y (V7e.Vni χ hχ),
                  V1e.Ve ((k - 1 : ℕ) : ℝ) 1 ((OAI.Ostmann.V1 (V7e.Vni χ hχ)).zeros i) else 0)) *
            wave ((k : ℝ) * β)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold diffCoeff; ring
    rw [hsplit]
    have hA : (∑ k ∈ Finset.Ioc Y (2 * Y - 1),
          (scaledWeight (Y : ℝ) (k : ℝ) : ℂ) *
            (if (k : ZMod q) = r then (ArithmeticFunction.vonMangoldt k : ℂ) else 0) *
            wave ((k : ℝ) * β)) =
        ∑ k ∈ Finset.Ioc Y (2 * Y - 1),
          if (k : ZMod q) = r then
            (scaledWeight (Y : ℝ) (k : ℝ) : ℂ) * (ArithmeticFunction.vonMangoldt k : ℂ) * wave ((k : ℝ) * β)
          else 0 := Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
    have hB : (∑ k ∈ Finset.Ioc Y (2 * Y - 1),
          (scaledWeight (Y : ℝ) (k : ℝ) : ℂ) *
            ((1 / (q.totient : ℂ)) * (V1e.Ve ((k - 1 : ℕ) : ℝ) 1 1 -
              (∑ c ∈ nearZeta Y, V1e.Ve ((k - 1 : ℕ) : ℝ) 1 c.val.1) -
              ∑ χ : DirichletCharacter ℂ q,
                if hχ : χ ≠ 1 then χ⁻¹ r * ∑ i ∈ nearChar Y (V7e.Vni χ hχ),
                  V1e.Ve ((k - 1 : ℕ) : ℝ) 1 ((OAI.Ostmann.V1 (V7e.Vni χ hχ)).zeros i) else 0)) *
            wave ((k : ℝ) * β)) =
        (1 / (q.totient : ℂ)) * (wDisc Y 1 β -
          (∑ c ∈ nearZeta Y, wDisc Y c.val.1 β) -
          ∑ χ : DirichletCharacter ℂ q,
            if hχ : χ ≠ 1 then χ⁻¹ r * ∑ i ∈ nearChar Y (V7e.Vni χ hχ),
              wDisc Y ((OAI.Ostmann.V1 (V7e.Vni χ hχ)).zeros i) β else 0) := by
      have hpull : ∀ k : ℕ,
          (scaledWeight (Y : ℝ) (k : ℝ) : ℂ) *
            ((1 / (q.totient : ℂ)) * (V1e.Ve ((k - 1 : ℕ) : ℝ) 1 1 -
              (∑ c ∈ nearZeta Y, V1e.Ve ((k - 1 : ℕ) : ℝ) 1 c.val.1) -
              ∑ χ : DirichletCharacter ℂ q,
                if hχ : χ ≠ 1 then χ⁻¹ r * ∑ i ∈ nearChar Y (V7e.Vni χ hχ),
                  V1e.Ve ((k - 1 : ℕ) : ℝ) 1 ((OAI.Ostmann.V1 (V7e.Vni χ hχ)).zeros i) else 0)) *
            wave ((k : ℝ) * β) =
          (1 / (q.totient : ℂ)) * (
            (scaledWeight (Y : ℝ) (k : ℝ) : ℂ) * V1e.Ve ((k - 1 : ℕ) : ℝ) 1 1 * wave ((k : ℝ) * β) -
            (∑ c ∈ nearZeta Y, (scaledWeight (Y : ℝ) (k : ℝ) : ℂ) * V1e.Ve ((k - 1 : ℕ) : ℝ) 1 c.val.1 * wave ((k : ℝ) * β)) -
            (∑ χ : DirichletCharacter ℂ q,
              if hχ : χ ≠ 1 then χ⁻¹ r * ∑ i ∈ nearChar Y (V7e.Vni χ hχ),
                (scaledWeight (Y : ℝ) (k : ℝ) : ℂ) * V1e.Ve ((k - 1 : ℕ) : ℝ) 1 ((OAI.Ostmann.V1 (V7e.Vni χ hχ)).zeros i) * wave ((k : ℝ) * β)
              else 0)) := by
        intro k
        have h1 : (scaledWeight (Y : ℝ) (k : ℝ) : ℂ) * (∑ c ∈ nearZeta Y, V1e.Ve ((k - 1 : ℕ) : ℝ) 1 c.val.1) * wave ((k : ℝ) * β) =
            ∑ c ∈ nearZeta Y, (scaledWeight (Y : ℝ) (k : ℝ) : ℂ) * V1e.Ve ((k - 1 : ℕ) : ℝ) 1 c.val.1 * wave ((k : ℝ) * β) := by
          rw [Finset.mul_sum, Finset.sum_mul]
        have h2 : (scaledWeight (Y : ℝ) (k : ℝ) : ℂ) * (∑ χ : DirichletCharacter ℂ q,
              if hχ : χ ≠ 1 then χ⁻¹ r * ∑ i ∈ nearChar Y (V7e.Vni χ hχ),
                V1e.Ve ((k - 1 : ℕ) : ℝ) 1 ((OAI.Ostmann.V1 (V7e.Vni χ hχ)).zeros i) else 0) * wave ((k : ℝ) * β) =
            ∑ χ : DirichletCharacter ℂ q,
              if hχ : χ ≠ 1 then χ⁻¹ r * ∑ i ∈ nearChar Y (V7e.Vni χ hχ),
                (scaledWeight (Y : ℝ) (k : ℝ) : ℂ) * V1e.Ve ((k - 1 : ℕ) : ℝ) 1 ((OAI.Ostmann.V1 (V7e.Vni χ hχ)).zeros i) * wave ((k : ℝ) * β)
              else 0 := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun χ _ => ?_
          by_cases hχ : χ ≠ 1
          · simp only [dif_pos hχ]
            rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by ring
          · simp only [dif_neg hχ, mul_zero, zero_mul]
        linear_combination -(1 / (q.totient : ℂ)) * h1 - (1 / (q.totient : ℂ)) * h2
      simp_rw [hpull, ← Finset.mul_sum, Finset.sum_sub_distrib]
      congr 1; congr 1
      · congr 1
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => by unfold wDisc; rfl
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun χ _ => ?_
        by_cases hχ : χ ≠ 1
        · simp only [dif_pos hχ, ← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => by unfold wDisc; rfl
        · simp only [dif_neg hχ, Finset.sum_const_zero]
    rw [hA, hB]
  · unfold lamRes modeResDisc GoldbachWindow.poly weightedDiff
    simp [hr]

private lemma norm_modeResDisc_sub_modeRes_le [GoldbachMajorCutoff]
    {K : ℝ} (hK : 0 ≤ K)
    (hDisc : ∀ Y : ℕ, 2 ≤ Y → ∀ s : ℂ, s.re ≤ 1 → s ≠ 0 → ∀ β : ℝ,
      ‖wHat Y s β - wDisc Y s β‖ ≤ K + 2 * Real.pi * (Y : ℝ) * |β|)
    {Y q : ℕ} [NeZero q] (hY : 2 ≤ Y) (r : ZMod q) (β : ℝ) :
    ‖modeResDisc Y q r β - modeRes Y q r β‖ ≤
      (1 / (q.totient : ℝ)) *
        ((1 : ℝ) + ((nearZeta Y).card : ℝ) +
          ∑ χ : DirichletCharacter ℂ q,
            if hχ : χ ≠ 1 then ((nearChar Y (V7e.Vni χ hχ)).card : ℝ) else 0) *
        (K + 2 * Real.pi * (Y : ℝ) * |β|) := by
  have hφp : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  let B : ℝ := K + 2 * Real.pi * (Y : ℝ) * |β|
  have hB : 0 ≤ B := by dsimp [B]; positivity
  by_cases hr : IsUnit r
  · unfold modeResDisc modeRes
    simp only [hr, ite_true, ← mul_sub]
    rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
    have hinner :
        ‖(wDisc Y 1 β - ∑ c ∈ nearZeta Y, wDisc Y c.val.1 β -
            ∑ χ : DirichletCharacter ℂ q,
              if hχ : χ ≠ 1 then χ⁻¹ r * ∑ i ∈ nearChar Y (V7e.Vni χ hχ),
                wDisc Y ((OAI.Ostmann.V1 (V7e.Vni χ hχ)).zeros i) β else 0) -
          (wHat Y 1 β - ∑ c ∈ nearZeta Y, wHat Y c.val.1 β -
            ∑ χ : DirichletCharacter ℂ q,
              if hχ : χ ≠ 1 then χ⁻¹ r * ∑ i ∈ nearChar Y (V7e.Vni χ hχ),
                wHat Y ((OAI.Ostmann.V1 (V7e.Vni χ hχ)).zeros i) β else 0)‖ ≤
        ((1 : ℝ) + ((nearZeta Y).card : ℝ) +
          ∑ χ : DirichletCharacter ℂ q,
            if hχ : χ ≠ 1 then ((nearChar Y (V7e.Vni χ hχ)).card : ℝ) else 0) * B := by
      have hrearr :
          (wDisc Y 1 β - ∑ c ∈ nearZeta Y, wDisc Y c.val.1 β -
            ∑ χ : DirichletCharacter ℂ q,
              if hχ : χ ≠ 1 then χ⁻¹ r * ∑ i ∈ nearChar Y (V7e.Vni χ hχ),
                wDisc Y ((OAI.Ostmann.V1 (V7e.Vni χ hχ)).zeros i) β else 0) -
          (wHat Y 1 β - ∑ c ∈ nearZeta Y, wHat Y c.val.1 β -
            ∑ χ : DirichletCharacter ℂ q,
              if hχ : χ ≠ 1 then χ⁻¹ r * ∑ i ∈ nearChar Y (V7e.Vni χ hχ),
                wHat Y ((OAI.Ostmann.V1 (V7e.Vni χ hχ)).zeros i) β else 0) =
          (wDisc Y 1 β - wHat Y 1 β) +
          (∑ c ∈ nearZeta Y, (wHat Y c.val.1 β - wDisc Y c.val.1 β)) +
          (∑ χ : DirichletCharacter ℂ q,
            if hχ : χ ≠ 1 then χ⁻¹ r * ∑ i ∈ nearChar Y (V7e.Vni χ hχ),
              (wHat Y ((OAI.Ostmann.V1 (V7e.Vni χ hχ)).zeros i) β -
               wDisc Y ((OAI.Ostmann.V1 (V7e.Vni χ hχ)).zeros i) β) else 0) := by
        have h2 : (∑ c ∈ nearZeta Y, wHat Y c.val.1 β) - (∑ c ∈ nearZeta Y, wDisc Y c.val.1 β) =
            ∑ c ∈ nearZeta Y, (wHat Y c.val.1 β - wDisc Y c.val.1 β) :=
          (Finset.sum_sub_distrib _ _).symm
        have h3 : (∑ χ : DirichletCharacter ℂ q,
              if hχ : χ ≠ 1 then χ⁻¹ r * ∑ i ∈ nearChar Y (V7e.Vni χ hχ),
                wHat Y ((OAI.Ostmann.V1 (V7e.Vni χ hχ)).zeros i) β else 0) -
            (∑ χ : DirichletCharacter ℂ q,
              if hχ : χ ≠ 1 then χ⁻¹ r * ∑ i ∈ nearChar Y (V7e.Vni χ hχ),
                wDisc Y ((OAI.Ostmann.V1 (V7e.Vni χ hχ)).zeros i) β else 0) =
            ∑ χ : DirichletCharacter ℂ q,
              if hχ : χ ≠ 1 then χ⁻¹ r * ∑ i ∈ nearChar Y (V7e.Vni χ hχ),
                (wHat Y ((OAI.Ostmann.V1 (V7e.Vni χ hχ)).zeros i) β -
                 wDisc Y ((OAI.Ostmann.V1 (V7e.Vni χ hχ)).zeros i) β) else 0 := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun χ _ => ?_
          by_cases hχ : χ ≠ 1
          · simp only [dif_pos hχ, ← mul_sub, ← Finset.sum_sub_distrib]
          · simp only [dif_neg hχ, sub_self]
        rw [← h2, ← h3]; ring
      rw [hrearr]
      have ht1 : ‖wDisc Y 1 β - wHat Y 1 β‖ ≤ B := by
        rw [norm_sub_rev]; exact hDisc Y hY 1 (by simp) one_ne_zero β
      have ht2 : ‖∑ c ∈ nearZeta Y, (wHat Y c.val.1 β - wDisc Y c.val.1 β)‖ ≤
          ((nearZeta Y).card : ℝ) * B := by
        refine (norm_sum_le _ _).trans ?_
        calc
          _ ≤ ∑ _c ∈ nearZeta Y, B := Finset.sum_le_sum fun c _ => by
            have hne : c.val.1 ≠ 0 := by
              intro hz; have := c.property.1.1; rw [hz] at this; simp at this
            exact hDisc Y hY c.val.1 c.property.1.2.1.le hne β
          _ = ((nearZeta Y).card : ℝ) * B := by simp
      have ht3 : ‖∑ χ : DirichletCharacter ℂ q,
            if hχ : χ ≠ 1 then χ⁻¹ r * ∑ i ∈ nearChar Y (V7e.Vni χ hχ),
              (wHat Y ((OAI.Ostmann.V1 (V7e.Vni χ hχ)).zeros i) β -
               wDisc Y ((OAI.Ostmann.V1 (V7e.Vni χ hχ)).zeros i) β) else 0‖ ≤
          (∑ χ : DirichletCharacter ℂ q,
            if hχ : χ ≠ 1 then ((nearChar Y (V7e.Vni χ hχ)).card : ℝ) else 0) * B := by
        rw [Finset.sum_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ _ => ?_)
        by_cases hχ : χ ≠ 1
        · simp only [dif_pos hχ, norm_mul]
          have hχ1 : ‖χ⁻¹ r‖ ≤ 1 := (χ⁻¹).norm_le_one r
          refine (mul_le_of_le_one_left (norm_nonneg _) hχ1).trans ((norm_sum_le _ _).trans ?_)
          calc
            _ ≤ ∑ _i ∈ nearChar Y (V7e.Vni χ hχ), B := Finset.sum_le_sum fun i _ => by
              have hst := (OAI.Ostmann.V1 (V7e.Vni χ hχ)).in_strip i
              have hne : (OAI.Ostmann.V1 (V7e.Vni χ hχ)).zeros i ≠ 0 := by
                intro hz; have := hst.1; rw [hz] at this; simp at this
              exact hDisc Y hY _ hst.2.le hne β
            _ = ((nearChar Y (V7e.Vni χ hχ)).card : ℝ) * B := by simp
        · simp only [dif_neg hχ, norm_zero, zero_mul, le_refl]
      have htri : ‖(wDisc Y 1 β - wHat Y 1 β) +
            (∑ c ∈ nearZeta Y, (wHat Y c.val.1 β - wDisc Y c.val.1 β)) +
            (∑ χ : DirichletCharacter ℂ q,
              if hχ : χ ≠ 1 then χ⁻¹ r * ∑ i ∈ nearChar Y (V7e.Vni χ hχ),
                (wHat Y ((OAI.Ostmann.V1 (V7e.Vni χ hχ)).zeros i) β -
                 wDisc Y ((OAI.Ostmann.V1 (V7e.Vni χ hχ)).zeros i) β) else 0)‖ ≤
          ‖wDisc Y 1 β - wHat Y 1 β‖ +
          ‖∑ c ∈ nearZeta Y, (wHat Y c.val.1 β - wDisc Y c.val.1 β)‖ +
          ‖∑ χ : DirichletCharacter ℂ q,
            if hχ : χ ≠ 1 then χ⁻¹ r * ∑ i ∈ nearChar Y (V7e.Vni χ hχ),
              (wHat Y ((OAI.Ostmann.V1 (V7e.Vni χ hχ)).zeros i) β -
               wDisc Y ((OAI.Ostmann.V1 (V7e.Vni χ hχ)).zeros i) β) else 0‖ := by
        linarith [norm_add_le ((wDisc Y 1 β - wHat Y 1 β) +
          ∑ c ∈ nearZeta Y, (wHat Y c.val.1 β - wDisc Y c.val.1 β))
          (∑ χ : DirichletCharacter ℂ q,
            if hχ : χ ≠ 1 then χ⁻¹ r * ∑ i ∈ nearChar Y (V7e.Vni χ hχ),
              (wHat Y ((OAI.Ostmann.V1 (V7e.Vni χ hχ)).zeros i) β -
               wDisc Y ((OAI.Ostmann.V1 (V7e.Vni χ hχ)).zeros i) β) else 0),
          norm_add_le (wDisc Y 1 β - wHat Y 1 β)
            (∑ c ∈ nearZeta Y, (wHat Y c.val.1 β - wDisc Y c.val.1 β))]
      linarith only [htri, ht1, ht2, ht3]
    calc
      (1 / (q.totient : ℝ)) * _ ≤ (1 / (q.totient : ℝ)) * _ :=
        mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = _ := by ring
  · unfold modeResDisc modeRes
    simp only [hr, ite_false, sub_self, norm_zero]
    have hsnn : 0 ≤ ∑ χ : DirichletCharacter ℂ q,
        if hχ : χ ≠ 1 then ((nearChar Y (V7e.Vni χ hχ)).card : ℝ) else 0 :=
      Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
    exact mul_nonneg (mul_nonneg (by positivity) (by positivity)) hB

private lemma char_eval_diffCoeff_sum {Y q : ℕ} [NeZero q] (m' h : ℕ)
    (χ : DirichletCharacter ℂ q) :
    (∑ r : ZMod q, (if IsUnit r then ∑ k ∈ Finset.Ioc m' (m' + h), diffCoeff Y q r k else 0) * χ r) =
      Vel.Vco (Finset.Ioc m' (m' + h)) (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) χ -
      (if χ = 1 then (h : ℂ) else 0) +
      (if χ = 1 then ∑ c ∈ nearZeta Y, V1e.Ve (m' : ℝ) (h : ℝ) c.val.1 else 0) +
      (if hχ : χ ≠ 1 then ∑ i ∈ nearChar Y (V7e.Vni χ hχ),
        V1e.Ve (m' : ℝ) (h : ℝ) ((OAI.Ostmann.V1 (V7e.Vni χ hχ)).zeros i) else 0) := by
  have hφne : (q.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  have hVe1 : V1e.Ve (m' : ℝ) (h : ℝ) 1 = (h : ℂ) := by
    unfold V1e.Ve
    simp only [Complex.cpow_one, div_one]
    push_cast; ring
  have hsplit_r (r : ZMod q) :
      (if IsUnit r then ∑ k ∈ Finset.Ioc m' (m' + h), diffCoeff Y q r k else 0) * χ r =
      (if IsUnit r then (∑ k ∈ Finset.Ioc m' (m' + h),
        if (k : ZMod q) = r then (ArithmeticFunction.vonMangoldt k : ℂ) else 0) * χ r else 0) -
      (1 / (q.totient : ℂ)) * (if IsUnit r then χ r else 0) * (h : ℂ) +
      (1 / (q.totient : ℂ)) * (if IsUnit r then χ r else 0) *
        (∑ c ∈ nearZeta Y, V1e.Ve (m' : ℝ) (h : ℝ) c.val.1) +
      (1 / (q.totient : ℂ)) * (∑ ψ : DirichletCharacter ℂ q,
        if hψ : ψ ≠ 1 then (if IsUnit r then ψ⁻¹ r * χ r else 0) *
          (∑ i ∈ nearChar Y (V7e.Vni ψ hψ),
            V1e.Ve (m' : ℝ) (h : ℝ) ((OAI.Ostmann.V1 (V7e.Vni ψ hψ)).zeros i))
        else 0) := by
    by_cases hr : IsUnit r
    · simp only [hr, ite_true]
      unfold diffCoeff
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [sum_Ve_step m' h (s := 1), hVe1]
      have hz : (∑ k ∈ Finset.Ioc m' (m' + h), ∑ c ∈ nearZeta Y, V1e.Ve ((k - 1 : ℕ) : ℝ) 1 c.val.1) =
          ∑ c ∈ nearZeta Y, V1e.Ve (m' : ℝ) (h : ℝ) c.val.1 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ => sum_Ve_step m' h
      have hc : (∑ k ∈ Finset.Ioc m' (m' + h), ∑ ψ : DirichletCharacter ℂ q,
            if hψ : ψ ≠ 1 then ψ⁻¹ r * ∑ i ∈ nearChar Y (V7e.Vni ψ hψ),
              V1e.Ve ((k - 1 : ℕ) : ℝ) 1 ((OAI.Ostmann.V1 (V7e.Vni ψ hψ)).zeros i) else 0) =
          ∑ ψ : DirichletCharacter ℂ q,
            if hψ : ψ ≠ 1 then ψ⁻¹ r * ∑ i ∈ nearChar Y (V7e.Vni ψ hψ),
              V1e.Ve (m' : ℝ) (h : ℝ) ((OAI.Ostmann.V1 (V7e.Vni ψ hψ)).zeros i) else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ψ _ => ?_
        by_cases hψ : ψ ≠ 1
        · simp only [dif_pos hψ, ← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => sum_Ve_step m' h
        · simp only [dif_neg hψ, Finset.sum_const_zero]
      rw [hz, hc]
      have hψmul : (∑ ψ : DirichletCharacter ℂ q,
            if hψ : ψ ≠ 1 then ψ⁻¹ r * ∑ i ∈ nearChar Y (V7e.Vni ψ hψ),
              V1e.Ve (m' : ℝ) (h : ℝ) ((OAI.Ostmann.V1 (V7e.Vni ψ hψ)).zeros i) else 0) * χ r =
          ∑ ψ : DirichletCharacter ℂ q,
            if hψ : ψ ≠ 1 then (ψ⁻¹ r * χ r) * ∑ i ∈ nearChar Y (V7e.Vni ψ hψ),
              V1e.Ve (m' : ℝ) (h : ℝ) ((OAI.Ostmann.V1 (V7e.Vni ψ hψ)).zeros i) else 0 := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun ψ _ => ?_
        by_cases hψ : ψ ≠ 1
        · simp only [dif_pos hψ]; ring
        · simp only [dif_neg hψ, zero_mul]
      linear_combination (1 / (q.totient : ℂ)) * hψmul
    · simp [hr]
  simp_rw [hsplit_r]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hp1 : (∑ r : ZMod q, if IsUnit r then
        (∑ k ∈ Finset.Ioc m' (m' + h),
          if (k : ZMod q) = r then (ArithmeticFunction.vonMangoldt k : ℂ) else 0) * χ r else 0) =
      Vel.Vco (Finset.Ioc m' (m' + h)) (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) χ := by
    have h1 : (∑ r : ZMod q, if IsUnit r then
          (∑ k ∈ Finset.Ioc m' (m' + h),
            if (k : ZMod q) = r then (ArithmeticFunction.vonMangoldt k : ℂ) else 0) * χ r else 0) =
        ∑ r : ZMod q, ∑ k ∈ Finset.Ioc m' (m' + h),
          if IsUnit r ∧ (k : ZMod q) = r then (ArithmeticFunction.vonMangoldt k : ℂ) * χ r else 0 := by
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hr : IsUnit r
      · simp only [hr, ite_true, true_and, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs <;> simp
      · simp [hr]
    rw [h1, Finset.sum_comm]
    unfold Vel.Vco
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single (k : ZMod q)]
    · by_cases hk : IsUnit (k : ZMod q)
      · simp [hk]
      · simp [hk, MulChar.map_nonunit χ hk]
    · intro r _ hne
      have : ¬ (IsUnit r ∧ (k : ZMod q) = r) := fun h => hne h.2.symm
      simp [this]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hp2 : (∑ r : ZMod q, (1 / (q.totient : ℂ)) * (if IsUnit r then χ r else 0) * (h : ℂ)) =
      if χ = 1 then (h : ℂ) else 0 := by
    have h1 : (∑ r : ZMod q, (1 / (q.totient : ℂ)) * (if IsUnit r then χ r else 0) * (h : ℂ)) =
        (1 / (q.totient : ℂ)) * (∑ r : ZMod q, if IsUnit r then χ r else 0) * (h : ℂ) := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    rw [h1, sum_units_mul_char χ]
    by_cases hχ : χ = 1
    · simp only [hχ, ite_true]; field_simp [hφne]
    · simp [hχ]
  have hp3 : (∑ r : ZMod q, (1 / (q.totient : ℂ)) * (if IsUnit r then χ r else 0) *
        (∑ c ∈ nearZeta Y, V1e.Ve (m' : ℝ) (h : ℝ) c.val.1)) =
      if χ = 1 then ∑ c ∈ nearZeta Y, V1e.Ve (m' : ℝ) (h : ℝ) c.val.1 else 0 := by
    have h1 : (∑ r : ZMod q, (1 / (q.totient : ℂ)) * (if IsUnit r then χ r else 0) *
          (∑ c ∈ nearZeta Y, V1e.Ve (m' : ℝ) (h : ℝ) c.val.1)) =
        (1 / (q.totient : ℂ)) * (∑ r : ZMod q, if IsUnit r then χ r else 0) *
          (∑ c ∈ nearZeta Y, V1e.Ve (m' : ℝ) (h : ℝ) c.val.1) := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    rw [h1, sum_units_mul_char χ]
    by_cases hχ : χ = 1
    · simp only [hχ, ite_true]; field_simp [hφne]
    · simp [hχ]
  have hp4 : (∑ r : ZMod q, (1 / (q.totient : ℂ)) * (∑ ψ : DirichletCharacter ℂ q,
        if hψ : ψ ≠ 1 then (if IsUnit r then ψ⁻¹ r * χ r else 0) *
          (∑ i ∈ nearChar Y (V7e.Vni ψ hψ),
            V1e.Ve (m' : ℝ) (h : ℝ) ((OAI.Ostmann.V1 (V7e.Vni ψ hψ)).zeros i))
        else 0)) =
      if hχ : χ ≠ 1 then ∑ i ∈ nearChar Y (V7e.Vni χ hχ),
        V1e.Ve (m' : ℝ) (h : ℝ) ((OAI.Ostmann.V1 (V7e.Vni χ hχ)).zeros i) else 0 := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hinner (ψ : DirichletCharacter ℂ q) :
        (∑ r : ZMod q, if hψ : ψ ≠ 1 then (if IsUnit r then ψ⁻¹ r * χ r else 0) *
            (∑ i ∈ nearChar Y (V7e.Vni ψ hψ),
              V1e.Ve (m' : ℝ) (h : ℝ) ((OAI.Ostmann.V1 (V7e.Vni ψ hψ)).zeros i)) else 0) =
          if hψ : ψ ≠ 1 then (if ψ = χ then (q.totient : ℂ) else 0) *
            (∑ i ∈ nearChar Y (V7e.Vni ψ hψ),
              V1e.Ve (m' : ℝ) (h : ℝ) ((OAI.Ostmann.V1 (V7e.Vni ψ hψ)).zeros i)) else 0 := by
      by_cases hψ : ψ ≠ 1
      · simp only [dif_pos hψ, ← Finset.sum_mul, sum_units_char_inv_mul_char]
      · simp only [dif_neg hψ, Finset.sum_const_zero]
    simp_rw [hinner]
    rw [Finset.sum_eq_single χ]
    · by_cases hχ : χ ≠ 1
      · simp only [dif_pos hχ, ite_true]
        rw [one_div, ← mul_assoc, inv_mul_cancel₀ hφne, one_mul]
      · simp only [dif_neg hχ, mul_zero]
    · intro ψ _ hne
      by_cases hψ : ψ ≠ 1
      · simp only [dif_pos hψ, if_neg hne, zero_mul]
      · simp only [dif_neg hψ]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  rw [hp1, hp2, hp3, hp4]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
private theorem eventually_pieceB_q_bound [GoldbachMajorCutoff] :
    ∃ C_B : ℝ, 0 < C_B ∧ ∀ᶠ Y : ℕ in atTop, ∀ (q : ℕ) [NeZero q], q ≤ lowQ Y →
      (∑ a : ZMod q, ∫ β in (-lowRad Y)..(lowRad Y),
        ‖S_lam_arc Y q a β - S_disc_arc Y q a β‖ ^ 2) ≤
        C_B * (q : ℝ) * (Y : ℝ) ^ (1 - 1 / 400 : ℝ) := by
  obtain ⟨K_lip, hKlip, hLip⟩ := scaledWeight_lip
  obtain ⟨C_nz, hCnz, hNZ⟩ := eventually_near_zero_count
  obtain ⟨C_ch, hCch, hChar⟩ := eventually_char_short_window_L2
  obtain ⟨C_zt, hCzt, hZeta⟩ := eventually_zeta_short_window_L2
  let C_B : ℝ := 16 * (C_zt + C_ch + 1) + 16 * K_lip ^ 2 * (1 + C_nz) ^ 2 + 64
  refine ⟨C_B, by positivity, ?_⟩
  filter_upwards [shiftH_bounds, eventually_powScale_bounds, hNZ, hChar, hZeta,
      eventually_log_le_rpow (c := 2) (a := (1 / 40000 : ℝ)) (by norm_num) (by norm_num),
      eventually_pow_le_rpow (c := 1000000) (a := (1 / 400 : ℝ)) (b := (1 / 300 : ℝ)) (by norm_num) (by norm_num),
      eventually_ge_atTop (4000000 : ℕ)] with Y hsh hgpow hnz hch hzt hlog hpow1 hY
  intro q _ hqQ
  have hYp : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  have hY1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (by omega : 1 ≤ Y)
  have hq1 : 1 ≤ q := NeZero.pos q
  have hqp : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hQ_le : (lowQ Y : ℝ) ≤ (Y : ℝ) ^ (1 / 2000 : ℝ) := by
    unfold lowQ
    calc
      ((powScale Y ^ 1000 : ℕ) : ℝ) = (powScale Y : ℝ) ^ 1000 := by push_cast; rfl
      _ ≤ ((Y : ℝ) ^ (1 / 2000000 : ℝ)) ^ 1000 := pow_le_pow_left₀ (by positivity) hgpow.2.1 1000
      _ = (Y : ℝ) ^ (1 / 2000 : ℝ) := by rw [← Real.rpow_mul_natCast hYp.le]; norm_num
  have hq_le : (q : ℝ) ≤ (Y : ℝ) ^ (1 / 2000 : ℝ) := (Nat.cast_le.mpr hqQ).trans hQ_le
  let h := shiftH Y
  have hh_pos : 0 < h := hsh.1
  have hh_posR : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh_pos
  have hh_lo : (1 / 60 : ℝ) * (Y : ℝ) ^ (499 / 1000 : ℝ) ≤ (h : ℝ) := hsh.2.1
  have hh_hi : (h : ℝ) ≤ (Y : ℝ) ^ (1 / 2 : ℝ) := hsh.2.2.1
  have hwidth : 6 * (h : ℝ) * lowRad Y ≤ 1 := hsh.2.2.2.1
  have hh32 : h < Y / 32 := hsh.2.2.2.2
  have hR_nn : 0 ≤ lowRad Y := by unfold lowRad; positivity
  have hφ_pos : 0 < q.totient := Nat.totient_pos.mpr hq1
  have hφR_pos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast hφ_pos
  have hφ_ge1 : (1 : ℝ) ≤ (q.totient : ℝ) := by exact_mod_cast hφ_pos
  -- Step 1: `additive_energy` turns `∑_a ∫ ‖S_lam - S_disc‖^2` into `q * ∑_{r unit} ∫ ‖poly‖^2`
  have hstep1 : (∑ a : ZMod q, ∫ β in (-lowRad Y)..(lowRad Y),
        ‖S_lam_arc Y q a β - S_disc_arc Y q a β‖ ^ 2) =
      (q : ℝ) * ∑ r ∈ (Finset.univ : Finset (ZMod q)).filter IsUnit,
        ∫ β in (-lowRad Y)..(lowRad Y),
          ‖GoldbachWindow.poly (2 * Y) (weightedDiff Y q r) β‖ ^ 2 := by
    have hcont_a (a : ZMod q) : Continuous (fun β => ‖S_lam_arc Y q a β - S_disc_arc Y q a β‖ ^ 2) :=
      ((S_lam_arc_continuous Y q a).sub (S_disc_arc_continuous Y q a)).norm.pow 2
    have hcont_r (r : ZMod q) : Continuous (fun β => ‖GoldbachWindow.poly (2 * Y) (weightedDiff Y q r) β‖ ^ 2) := by
      unfold GoldbachWindow.poly GoldbachFourthMoment.phase
      exact (continuous_finsetSum _ fun k _ => by fun_prop).norm.pow 2
    rw [← intervalIntegral.integral_finsetSum (fun a _ => (hcont_a a).intervalIntegrable _ _)]
    have hpt (β : ℝ) : (∑ a : ZMod q, ‖S_lam_arc Y q a β - S_disc_arc Y q a β‖ ^ 2) =
        (q : ℝ) * ∑ r ∈ (Finset.univ : Finset (ZMod q)).filter IsUnit,
          ‖GoldbachWindow.poly (2 * Y) (weightedDiff Y q r) β‖ ^ 2 := by
      have hsub (a : ZMod q) : S_lam_arc Y q a β - S_disc_arc Y q a β =
          ∑ r : ZMod q, (GoldbachWindow.poly (2 * Y) (weightedDiff Y q r) β) * ZMod.stdAddChar (a * r) := by
        unfold S_lam_arc S_disc_arc
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← sub_mul, lamRes_sub_modeResDisc_eq_poly (by omega : 1 ≤ Y)]
      simp_rw [hsub]
      rw [additive_energy]
      congr 1
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hr : IsUnit r
      · simp [hr]
      · simp [hr, GoldbachWindow.poly, weightedDiff]
    simp_rw [hpt]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum (fun r _ => (hcont_r r).intervalIntegrable _ _)]
  -- Step 2: `low_frequency_le` on each unit `r`, then reindex `m ∈ range (2*Y + h)`
  have hlow_r (r : ZMod q) (hr : IsUnit r) :
      (∫ β in (-lowRad Y)..(lowRad Y), ‖GoldbachWindow.poly (2 * Y) (weightedDiff Y q r) β‖ ^ 2) ≤
        (4 / (h : ℝ) ^ 2) * ∑ m' ∈ Finset.Ico (Y + 1 - h) (2 * Y),
          ‖∑ k ∈ Finset.Ioc m' (m' + h), (scaledWeight (Y : ℝ) (k : ℝ) : ℂ) * diffCoeff Y q r k‖ ^ 2 := by
    have hlf := GoldbachWindow.low_frequency_le (2 * Y) h (weightedDiff Y q r) (lowRad Y)
      hh_pos hR_nn hwidth
    have hdiv : (∫ β in (-lowRad Y)..(lowRad Y), ‖GoldbachWindow.poly (2 * Y) (weightedDiff Y q r) β‖ ^ 2) ≤
        (4 / (h : ℝ) ^ 2) * ∑ m ∈ Finset.range (2 * Y + h),
          ‖GoldbachWindow.moving (2 * Y) h (weightedDiff Y q r) m‖ ^ 2 := by
      have hpos : (0 : ℝ) < (h : ℝ) ^ 2 / 4 := by positivity
      have := (le_div_iff₀' hpos).mpr hlf
      convert this using 1
      field_simp [hh_posR.ne']
    refine hdiv.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hsub_m : Finset.Ico (Y + 1) (2 * Y + h) ⊆ Finset.range (2 * Y + h) := fun m hm =>
      Finset.mem_range.mpr (Finset.mem_Ico.mp hm).2
    have hzero_m : ∀ m ∈ Finset.range (2 * Y + h), m ∉ Finset.Ico (Y + 1) (2 * Y + h) →
        ‖GoldbachWindow.moving (2 * Y) h (weightedDiff Y q r) m‖ ^ 2 = 0 := by
      intro m hm hnot
      have hmle : m ≤ Y := by
        have hlt := Finset.mem_range.mp hm
        simp only [Finset.mem_Ico] at hnot
        omega
      rw [GoldbachWindow.moving_eq_sum]
      have hz : (∑ k ∈ (Finset.range (2 * Y)).filter (fun k => m + 1 - h ≤ k ∧ k ≤ m),
            weightedDiff Y q r k) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hkle : k ≤ Y := (Finset.mem_filter.mp hk).2.2.trans hmle
        have hw0 : scaledWeight (Y : ℝ) (k : ℝ) = 0 := by
          unfold scaledWeight
          apply GoldbachSmoothWindow.weight_zero (Or.inl ?_)
          rw [div_le_iff₀ hYp]; have hkR : (k : ℝ) ≤ (Y : ℝ) := (by exact_mod_cast hkle); linarith
        simp [weightedDiff, hr, hw0]
      rw [hz, norm_zero, zero_pow two_ne_zero]
    rw [← Finset.sum_subset hsub_m hzero_m]
    refine (Finset.sum_bij (fun m _ => m - h) ?_ ?_ ?_ ?_).le
    · intro m hm; have := Finset.mem_Ico.mp hm; exact Finset.mem_Ico.mpr (by omega)
    · intro m₁ h₁ m₂ h₂ heq
      have := Finset.mem_Ico.mp h₁; have := Finset.mem_Ico.mp h₂; omega
    · intro m' hm'
      have := Finset.mem_Ico.mp hm'
      exact ⟨m' + h, Finset.mem_Ico.mpr (by omega), by omega⟩
    · intro m hm
      have hmm := Finset.mem_Ico.mp hm
      rw [GoldbachWindow.moving_eq_sum]
      congr 2
      have heq_f : (Finset.range (2 * Y)).filter (fun k => m + 1 - h ≤ k ∧ k ≤ m) =
          (Finset.Ioc (m - h) ((m - h) + h)).filter (fun k => k < 2 * Y) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]; omega
      rw [heq_f]
      simp only [weightedDiff, hr, ite_true]
      exact Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnot => by
        have hge : 2 * Y ≤ k := by simp only [Finset.mem_filter, hk, true_and] at hnot; omega
        have hw0 : scaledWeight (Y : ℝ) (k : ℝ) = 0 := by
          unfold scaledWeight
          apply GoldbachSmoothWindow.weight_zero (Or.inr ?_)
          rw [le_div_iff₀ hYp]; have hkR : (2 * Y : ℝ) ≤ (k : ℝ) := by exact_mod_cast hge
          linarith
        simp [hw0]
  -- Step 3: Peel off `scaledWeight Y m'` and bound Lipschitz error + main term
  let M_near : ℝ := (1 : ℝ) + ((nearZeta Y).card : ℝ) +
    ∑ χ : DirichletCharacter ℂ q,
      if hχ : χ ≠ 1 then ((nearChar Y (V7e.Vni χ hχ)).card : ℝ) else 0
  have hMnear_le : M_near ≤ C_nz * (Y : ℝ) ^ (17 / 1000 : ℝ) := hnz q hqQ
  have hlog3Y : Real.log ((3 * Y : ℕ) : ℝ) ≤ (Y : ℝ) ^ (1 / 40000 : ℝ) := by
    have hle : ((3 * Y : ℕ) : ℝ) ≤ (Y : ℝ) ^ 2 := by
      have : 3 * Y ≤ Y * Y := Nat.mul_le_mul_right Y (by omega)
      have hR : ((3 * Y : ℕ) : ℝ) ≤ (Y : ℝ) * (Y : ℝ) := by exact_mod_cast this
      linarith [sq (Y : ℝ)]
    have h1 := Real.log_le_log (by positivity) hle
    rw [Real.log_pow] at h1
    exact h1.trans (by simpa only [Nat.cast_ofNat] using hlog)
  have hpeel (r : ZMod q) (hr : IsUnit r) (m' : ℕ) (hm' : m' ∈ Finset.Ico (Y + 1 - h) (2 * Y)) :
      ‖∑ k ∈ Finset.Ioc m' (m' + h), (scaledWeight (Y : ℝ) (k : ℝ) : ℂ) * diffCoeff Y q r k‖ ^ 2 ≤
        2 * (if m' ∈ Finset.Ico Y (2 * Y) then
          ‖∑ k ∈ Finset.Ioc m' (m' + h), diffCoeff Y q r k‖ ^ 2 else 0) +
        2 * (K_lip * (Real.log ((3 * Y : ℕ) : ℝ) + M_near)) ^ 2 := by
    have hm'm := Finset.mem_Ico.mp hm'
    have hdecomp : (∑ k ∈ Finset.Ioc m' (m' + h), (scaledWeight (Y : ℝ) (k : ℝ) : ℂ) * diffCoeff Y q r k) =
        (scaledWeight (Y : ℝ) (m' : ℝ) : ℂ) * (∑ k ∈ Finset.Ioc m' (m' + h), diffCoeff Y q r k) +
        ∑ k ∈ Finset.Ioc m' (m' + h),
          ((scaledWeight (Y : ℝ) (k : ℝ) - scaledWeight (Y : ℝ) (m' : ℝ) : ℝ) : ℂ) * diffCoeff Y q r k := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by push_cast; ring
    rw [hdecomp]
    have hsq : ∀ u v : ℂ, ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := fun u v => by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2
      nlinarith only [h1, sq_nonneg (‖u‖ - ‖v‖)]
    refine (hsq _ _).trans (add_le_add ?_ ?_)
    · apply mul_le_mul_of_nonneg_left _ (by norm_num)
      by_cases hge : Y ≤ m'
      · have hmem : m' ∈ Finset.Ico Y (2 * Y) := Finset.mem_Ico.mpr ⟨hge, hm'm.2⟩
        rw [if_pos hmem, norm_mul, mul_pow]
        have hw1 : ‖(scaledWeight (Y : ℝ) (m' : ℝ) : ℂ)‖ ≤ 1 := by
          obtain ⟨hl, hu⟩ := weight_range ((m' : ℝ) / (Y : ℝ))
          unfold scaledWeight
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl]; exact hu
        have hw2 : ‖(scaledWeight (Y : ℝ) (m' : ℝ) : ℂ)‖ ^ 2 ≤ 1 := by
          nlinarith [norm_nonneg (scaledWeight (Y : ℝ) (m' : ℝ) : ℂ)]
        exact mul_le_of_le_one_left (sq_nonneg _) hw2
      · have hnot : m' ∉ Finset.Ico Y (2 * Y) := fun hm => hge (Finset.mem_Ico.mp hm).1
        rw [if_neg hnot]
        have hw0 : scaledWeight (Y : ℝ) (m' : ℝ) = 0 := by
          unfold scaledWeight
          apply GoldbachSmoothWindow.weight_zero (Or.inl ?_)
          rw [div_le_iff₀ hYp]; have : (m' : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (by omega : m' ≤ Y)
          linarith
        simp [hw0]
    · apply mul_le_mul_of_nonneg_left _ (by norm_num)
      have hlip_sum : ‖∑ k ∈ Finset.Ioc m' (m' + h),
            ((scaledWeight (Y : ℝ) (k : ℝ) - scaledWeight (Y : ℝ) (m' : ℝ) : ℝ) : ℂ) * diffCoeff Y q r k‖ ≤
          K_lip * (Real.log ((3 * Y : ℕ) : ℝ) + M_near) := by
        refine (norm_sum_le _ _).trans ?_
        have hterm (k : ℕ) (hk : k ∈ Finset.Ioc m' (m' + h)) :
            ‖((scaledWeight (Y : ℝ) (k : ℝ) - scaledWeight (Y : ℝ) (m' : ℝ) : ℝ) : ℂ) * diffCoeff Y q r k‖ ≤
              (K_lip * (h : ℝ) / (Y : ℝ)) * (Real.log ((3 * Y : ℕ) : ℝ) + M_near) := by
          have hkm := Finset.mem_Ioc.mp hk
          have hk2 : 2 ≤ k := by omega
          have hk3Y : k ≤ 3 * Y := by omega
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hdist : |(k : ℝ) - (m' : ℝ)| ≤ (h : ℝ) := by
            rw [abs_le]; constructor
            · have : (m' : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkm.1.le
              linarith
            · have : (k : ℝ) ≤ (m' : ℝ) + (h : ℝ) := by exact_mod_cast hkm.2
              linarith
          have hwdiff : |scaledWeight (Y : ℝ) (k : ℝ) - scaledWeight (Y : ℝ) (m' : ℝ)| ≤
              K_lip * (h : ℝ) / (Y : ℝ) := by
            calc |scaledWeight (Y : ℝ) (k : ℝ) - scaledWeight (Y : ℝ) (m' : ℝ)|
                ≤ (K_lip / (Y : ℝ)) * |(k : ℝ) - (m' : ℝ)| := hLip hYp (k : ℝ) (m' : ℝ)
              _ ≤ (K_lip / (Y : ℝ)) * (h : ℝ) := mul_le_mul_of_nonneg_left hdist (by positivity)
              _ = K_lip * (h : ℝ) / (Y : ℝ) := by ring
          have hdiff_le : ‖diffCoeff Y q r k‖ ≤ Real.log ((3 * Y : ℕ) : ℝ) + M_near := by
            unfold diffCoeff
            refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
            · split_ifs
              · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
                refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
                exact Real.log_le_log (by exact_mod_cast (by omega : 0 < k)) (by exact_mod_cast hk3Y)
              · rw [norm_zero]; exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 3 * Y))
            · rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
              have hinv1 : 1 / (q.totient : ℝ) ≤ 1 := div_le_one_of_le₀ hφ_ge1 hφR_pos.le
              refine (mul_le_of_le_one_left (norm_nonneg _) hinv1).trans ?_
              have hv1 : ‖V1e.Ve ((k - 1 : ℕ) : ℝ) 1 1‖ ≤ 1 :=
                Ve_step_norm_le hk2 (by simp) one_ne_zero
              have hv2 : ‖∑ c ∈ nearZeta Y, V1e.Ve ((k - 1 : ℕ) : ℝ) 1 c.val.1‖ ≤ ((nearZeta Y).card : ℝ) := by
                refine (norm_sum_le _ _).trans ?_
                calc _ ≤ ∑ _c ∈ nearZeta Y, (1 : ℝ) := Finset.sum_le_sum fun c _ => by
                      have hne : c.val.1 ≠ 0 := by intro hz; have := c.property.1.1; rw [hz] at this; simp at this
                      exact Ve_step_norm_le hk2 c.property.1.2.1.le hne
                  _ = ((nearZeta Y).card : ℝ) := by simp
              have hv3 : ‖∑ χ : DirichletCharacter ℂ q,
                    if hχ : χ ≠ 1 then χ⁻¹ r * ∑ i ∈ nearChar Y (V7e.Vni χ hχ),
                      V1e.Ve ((k - 1 : ℕ) : ℝ) 1 ((OAI.Ostmann.V1 (V7e.Vni χ hχ)).zeros i) else 0‖ ≤
                  ∑ χ : DirichletCharacter ℂ q,
                    if hχ : χ ≠ 1 then ((nearChar Y (V7e.Vni χ hχ)).card : ℝ) else 0 := by
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ _ => ?_)
                by_cases hχ : χ ≠ 1
                · simp only [dif_pos hχ, norm_mul]
                  refine (mul_le_of_le_one_left (norm_nonneg _) ((χ⁻¹).norm_le_one r)).trans
                    ((norm_sum_le _ _).trans ?_)
                  calc _ ≤ ∑ _i ∈ nearChar Y (V7e.Vni χ hχ), (1 : ℝ) := Finset.sum_le_sum fun i _ => by
                        have hst := (OAI.Ostmann.V1 (V7e.Vni χ hχ)).in_strip i
                        have hne : (OAI.Ostmann.V1 (V7e.Vni χ hχ)).zeros i ≠ 0 := by
                          intro hz; have := hst.1; rw [hz] at this; simp at this
                        exact Ve_step_norm_le hk2 hst.2.le hne
                    _ = ((nearChar Y (V7e.Vni χ hχ)).card : ℝ) := by simp
                · simp only [dif_neg hχ, norm_zero, le_refl]
              have htri : ‖V1e.Ve ((k - 1 : ℕ) : ℝ) 1 1 -
                    (∑ c ∈ nearZeta Y, V1e.Ve ((k - 1 : ℕ) : ℝ) 1 c.val.1) -
                    ∑ χ : DirichletCharacter ℂ q,
                      if hχ : χ ≠ 1 then χ⁻¹ r * ∑ i ∈ nearChar Y (V7e.Vni χ hχ),
                        V1e.Ve ((k - 1 : ℕ) : ℝ) 1 ((OAI.Ostmann.V1 (V7e.Vni χ hχ)).zeros i) else 0‖ ≤
                  ‖V1e.Ve ((k - 1 : ℕ) : ℝ) 1 1‖ +
                  ‖∑ c ∈ nearZeta Y, V1e.Ve ((k - 1 : ℕ) : ℝ) 1 c.val.1‖ +
                  ‖∑ χ : DirichletCharacter ℂ q,
                    if hχ : χ ≠ 1 then χ⁻¹ r * ∑ i ∈ nearChar Y (V7e.Vni χ hχ),
                      V1e.Ve ((k - 1 : ℕ) : ℝ) 1 ((OAI.Ostmann.V1 (V7e.Vni χ hχ)).zeros i) else 0‖ := by
                linarith [norm_sub_le (V1e.Ve ((k - 1 : ℕ) : ℝ) 1 1 -
                  ∑ c ∈ nearZeta Y, V1e.Ve ((k - 1 : ℕ) : ℝ) 1 c.val.1)
                  (∑ χ : DirichletCharacter ℂ q,
                    if hχ : χ ≠ 1 then χ⁻¹ r * ∑ i ∈ nearChar Y (V7e.Vni χ hχ),
                      V1e.Ve ((k - 1 : ℕ) : ℝ) 1 ((OAI.Ostmann.V1 (V7e.Vni χ hχ)).zeros i) else 0),
                  norm_sub_le (V1e.Ve ((k - 1 : ℕ) : ℝ) 1 1)
                    (∑ c ∈ nearZeta Y, V1e.Ve ((k - 1 : ℕ) : ℝ) 1 c.val.1)]
              dsimp [M_near]; linarith only [htri, hv1, hv2, hv3]
          exact mul_le_mul hwdiff hdiff_le (norm_nonneg _) (by positivity)
        have hh2_le_Y : (h : ℝ) ^ 2 ≤ (Y : ℝ) := by
          have hp := pow_le_pow_left₀ hh_posR.le hh_hi 2
          rwa [← Real.rpow_mul_natCast hYp.le, show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one] at hp
        have hnn_log : 0 ≤ Real.log ((3 * Y : ℕ) : ℝ) + M_near := by
          have : 0 ≤ Real.log ((3 * Y : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 3 * Y))
          have : 0 ≤ M_near := add_nonneg (add_nonneg zero_le_one (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
          linarith
        calc
          _ ≤ ∑ _k ∈ Finset.Ioc m' (m' + h),
                (K_lip * (h : ℝ) / (Y : ℝ)) * (Real.log ((3 * Y : ℕ) : ℝ) + M_near) := Finset.sum_le_sum hterm
          _ = ((Finset.Ioc m' (m' + h)).card : ℝ) *
                ((K_lip * (h : ℝ) / (Y : ℝ)) * (Real.log ((3 * Y : ℕ) : ℝ) + M_near)) := by simp
          _ = ((h : ℝ) ^ 2 / (Y : ℝ)) * (K_lip * (Real.log ((3 * Y : ℕ) : ℝ) + M_near)) := by
              rw [Nat.card_Ioc, Nat.add_sub_cancel_left]; ring
          _ ≤ 1 * (K_lip * (Real.log ((3 * Y : ℕ) : ℝ) + M_near)) :=
              mul_le_mul_of_nonneg_right ((div_le_one hYp).mpr hh2_le_Y) (by positivity)
          _ = K_lip * (Real.log ((3 * Y : ℕ) : ℝ) + M_near) := one_mul _
      exact pow_le_pow_left₀ (norm_nonneg _) hlip_sum 2
  -- Step 4: Bound main sum via `multiplicative_energy` + `char_eval_diffCoeff_sum` + `hzt` + `hch` + `Vel.V1qq/V1ne`
  have hmain_sum :
      (∑ r ∈ (Finset.univ : Finset (ZMod q)).filter IsUnit,
        ∑ m' ∈ Finset.Ico Y (2 * Y),
          ‖∑ k ∈ Finset.Ioc m' (m' + h), diffCoeff Y q r k‖ ^ 2) ≤
        (2 * (C_zt + C_ch + 1)) * (h : ℝ) ^ 2 * (Y : ℝ) ^ (1 - 1 / 400 : ℝ) := by
    rw [Finset.sum_comm]
    have hmult (m' : ℕ) :
        (∑ r ∈ (Finset.univ : Finset (ZMod q)).filter IsUnit,
          ‖∑ k ∈ Finset.Ioc m' (m' + h), diffCoeff Y q r k‖ ^ 2) =
        (1 / (q.totient : ℝ)) * ∑ χ : DirichletCharacter ℂ q,
          ‖∑ r : ZMod q, (if IsUnit r then ∑ k ∈ Finset.Ioc m' (m' + h), diffCoeff Y q r k else 0) * χ r‖ ^ 2 := by
      have hm := multiplicative_energy (q := q)
        (fun r => if IsUnit r then ∑ k ∈ Finset.Ioc m' (m' + h), diffCoeff Y q r k else 0)
      have hlhs : (∑ r ∈ (Finset.univ : Finset (ZMod q)).filter IsUnit,
            ‖if IsUnit r then ∑ k ∈ Finset.Ioc m' (m' + h), diffCoeff Y q r k else 0‖ ^ 2) =
          ∑ r ∈ (Finset.univ : Finset (ZMod q)).filter IsUnit,
            ‖∑ k ∈ Finset.Ioc m' (m' + h), diffCoeff Y q r k‖ ^ 2 :=
        Finset.sum_congr rfl fun r hr => by simp [(Finset.mem_filter.mp hr).2]
      rw [hlhs] at hm
      rw [hm]; field_simp [hφR_pos.ne']
    simp_rw [hmult]
    rw [← Finset.mul_sum, Finset.sum_comm]
    -- Split `χ = 1` vs `χ ≠ 1`
    let g_nc (m' : ℕ) : ℝ :=
      ∑ k ∈ (Finset.Ioc m' (m' + h)).filter (fun k => ¬ k.Coprime q), ArithmeticFunction.vonMangoldt k
    have hg_nn (m' : ℕ) : 0 ≤ g_nc m' := Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
    have hchar_split (χ : DirichletCharacter ℂ q) (m' : ℕ) :
        ‖∑ r : ZMod q, (if IsUnit r then ∑ k ∈ Finset.Ioc m' (m' + h), diffCoeff Y q r k else 0) * χ r‖ ^ 2 ≤
          2 * (if hχ : χ = 1 then
              ‖V7e.V42 h (m' : ℝ) + ∑ c ∈ nearZeta Y, V1e.Ve (m' : ℝ) (h : ℝ) c.val.1‖ ^ 2
            else
              ‖V7e.V4q (V7e.Vni χ hχ) h (m' : ℝ) +
                ∑ i ∈ nearChar Y (V7e.Vni χ hχ),
                  V1e.Ve (m' : ℝ) (h : ℝ) ((OAI.Ostmann.V1 (V7e.Vni χ hχ)).zeros i)‖ ^ 2) +
          2 * (g_nc m') ^ 2 := by
      rw [char_eval_diffCoeff_sum m' h χ]
      have hsq : ∀ u v : ℂ, ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := fun u v => by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2
        nlinarith only [h1, sq_nonneg (‖u‖ - ‖v‖)]
      have hV9a : V2h.V9a h (m' : ℝ) = Finset.Ioc m' (m' + h) := by
        unfold V2h.V9a; rw [Nat.floor_natCast]
      have hdiff_nc : ‖Vel.Vco (Finset.Ioc m' (m' + h)) (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) χ -
            Vel.Vco (Finset.Ioc m' (m' + h)) (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) χ.primitiveCharacter‖ ≤
          g_nc m' := by
        have hv := Vel.Vue χ.conductor_dvd_level χ.primitiveCharacter (Finset.Ioc m' (m' + h))
          ArithmeticFunction.vonMangoldt (fun _ => ArithmeticFunction.vonMangoldt_nonneg)
        rwa [χ.changeLevel_primitiveCharacter] at hv
      by_cases hχ : χ = 1
      · subst hχ
        simp only [↓reduceIte, ↓reduceDIte, dif_neg (not_not.mpr rfl), add_zero]
        have hprim := V7e.V1jt (q := q) h (m' : ℝ)
        rw [hV9a] at hprim
        have hV3n : Vel.V3n (Finset.Ioc m' (m' + h)) (fun k => (ArithmeticFunction.vonMangoldt k : ℂ))
            (1 : DirichletCharacter ℂ q) =
            Vel.Vco (Finset.Ioc m' (m' + h)) (fun k => (ArithmeticFunction.vonMangoldt k : ℂ))
              (1 : DirichletCharacter ℂ q) - (h : ℂ) := by
          unfold Vel.V3n; simp [Nat.card_Ioc]
        have heq : Vel.Vco (Finset.Ioc m' (m' + h)) (fun k => (ArithmeticFunction.vonMangoldt k : ℂ))
              (1 : DirichletCharacter ℂ q) - (h : ℂ) +
            ∑ c ∈ nearZeta Y, V1e.Ve (m' : ℝ) (h : ℝ) c.val.1 =
            (V7e.V42 h (m' : ℝ) + ∑ c ∈ nearZeta Y, V1e.Ve (m' : ℝ) (h : ℝ) c.val.1) +
            (Vel.Vco (Finset.Ioc m' (m' + h)) (fun k => (ArithmeticFunction.vonMangoldt k : ℂ))
              (1 : DirichletCharacter ℂ q) -
             Vel.Vco (Finset.Ioc m' (m' + h)) (fun k => (ArithmeticFunction.vonMangoldt k : ℂ))
               (1 : DirichletCharacter ℂ q).primitiveCharacter) := by
          have h1 := Vel.V1eh (1 : DirichletCharacter ℂ q) (Finset.Ioc m' (m' + h))
            (fun k => (ArithmeticFunction.vonMangoldt k : ℂ))
          rw [hV3n, hprim] at h1
          linear_combination h1
        rw [heq]
        have h1 := hsq (V7e.V42 h (m' : ℝ) + ∑ c ∈ nearZeta Y, V1e.Ve (m' : ℝ) (h : ℝ) c.val.1)
          (Vel.Vco (Finset.Ioc m' (m' + h)) (fun k => (ArithmeticFunction.vonMangoldt k : ℂ))
            (1 : DirichletCharacter ℂ q) -
           Vel.Vco (Finset.Ioc m' (m' + h)) (fun k => (ArithmeticFunction.vonMangoldt k : ℂ))
             (1 : DirichletCharacter ℂ q).primitiveCharacter)
        have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdiff_nc 2) (by norm_num : (0 : ℝ) ≤ 2)
        linarith only [h1, h2]
      · simp only [if_neg hχ, dif_pos hχ, dif_neg hχ, sub_zero, add_zero]
        have hprim := V7e.V1ju χ hχ h (m' : ℝ)
        rw [hV9a] at hprim
        have hV3n : Vel.V3n (Finset.Ioc m' (m' + h)) (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) χ =
            Vel.Vco (Finset.Ioc m' (m' + h)) (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) χ := by
          unfold Vel.V3n; simp [hχ]
        have heq : Vel.Vco (Finset.Ioc m' (m' + h)) (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) χ +
            ∑ i ∈ nearChar Y (V7e.Vni χ hχ), V1e.Ve (m' : ℝ) (h : ℝ) ((OAI.Ostmann.V1 (V7e.Vni χ hχ)).zeros i) =
            (V7e.V4q (V7e.Vni χ hχ) h (m' : ℝ) +
              ∑ i ∈ nearChar Y (V7e.Vni χ hχ), V1e.Ve (m' : ℝ) (h : ℝ) ((OAI.Ostmann.V1 (V7e.Vni χ hχ)).zeros i)) +
            (Vel.Vco (Finset.Ioc m' (m' + h)) (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) χ -
             Vel.Vco (Finset.Ioc m' (m' + h)) (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) χ.primitiveCharacter) := by
          have h1 := Vel.V1eh χ (Finset.Ioc m' (m' + h))
            (fun k => (ArithmeticFunction.vonMangoldt k : ℂ))
          rw [hV3n, hprim] at h1
          linear_combination h1
        rw [heq]
        have h1 := hsq (V7e.V4q (V7e.Vni χ hχ) h (m' : ℝ) +
            ∑ i ∈ nearChar Y (V7e.Vni χ hχ), V1e.Ve (m' : ℝ) (h : ℝ) ((OAI.Ostmann.V1 (V7e.Vni χ hχ)).zeros i))
          (Vel.Vco (Finset.Ioc m' (m' + h)) (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) χ -
           Vel.Vco (Finset.Ioc m' (m' + h)) (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) χ.primitiveCharacter)
        have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdiff_nc 2) (by norm_num : (0 : ℝ) ≤ 2)
        linarith only [h1, h2]
    -- Bound `∑_{m' ∈ Ico Y (2*Y)} (g_nc m')^2` via `Vel.V1ne` * `Vel.V1qq`
    have hg_sq : (∑ m' ∈ Finset.Ico Y (2 * Y), (g_nc m') ^ 2) ≤
        (h : ℝ) ^ 2 * (Y : ℝ) ^ (1 - 1 / 400 : ℝ) := by
      have hsup (m' : ℕ) (hm' : m' ∈ Finset.Ico Y (2 * Y)) :
          g_nc m' ≤ Real.log (q : ℝ) + 2 * Real.sqrt ((3 * Y : ℕ) : ℝ) * Real.log ((3 * Y : ℕ) : ℝ) :=
        Vel.V1ne (q := q) (3 * Y) (by omega) (Finset.Ioc m' (m' + h)) fun k hk =>
          Finset.mem_range.mpr (by have := Finset.mem_Ioc.mp hk; have := Finset.mem_Ico.mp hm'; omega)
      have hsum1 : (∑ m' ∈ Finset.Ico Y (2 * Y), g_nc m') ≤
          (h : ℝ) * (Real.log (q : ℝ) + 2 * Real.sqrt ((3 * Y : ℕ) : ℝ) * Real.log ((3 * Y : ℕ) : ℝ)) :=
        Vel.V1qq (q := q) Y h (by omega) (by omega)
      let M_nc : ℝ := Real.log (q : ℝ) + 2 * Real.sqrt ((3 * Y : ℕ) : ℝ) * Real.log ((3 * Y : ℕ) : ℝ)
      have hMnc_le : M_nc ≤ 6 * (Y : ℝ) ^ (1 / 2 : ℝ) * (Y : ℝ) ^ (1 / 40000 : ℝ) := by
        have hlogq : Real.log (q : ℝ) ≤ Real.log ((3 * Y : ℕ) : ℝ) :=
          Real.log_le_log hqp (by
            have hqY : (q : ℝ) ≤ (Y : ℝ) := hq_le.trans (Real.rpow_le_self_of_one_le hY1 (by norm_num))
            have : (Y : ℝ) ≤ ((3 * Y : ℕ) : ℝ) := by exact_mod_cast (by omega : Y ≤ 3 * Y)
            linarith)
        have hsqrt3 : Real.sqrt ((3 * Y : ℕ) : ℝ) ≤ 2 * (Y : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow]
          have : ((3 * Y : ℕ) : ℝ) ≤ 4 * (Y : ℝ) := by exact_mod_cast (by omega : 3 * Y ≤ 4 * Y)
          calc Real.sqrt ((3 * Y : ℕ) : ℝ) ≤ Real.sqrt (4 * (Y : ℝ)) := Real.sqrt_le_sqrt this
            _ = Real.sqrt 4 * Real.sqrt (Y : ℝ) := Real.sqrt_mul (by norm_num) _
            _ = 2 * Real.sqrt (Y : ℝ) := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        have h1_le_sqrt : (1 : ℝ) ≤ (Y : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hY1 (by norm_num)
        have hlog0 : 0 ≤ Real.log ((3 * Y : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 3 * Y))
        dsimp [M_nc]
        calc Real.log (q : ℝ) + 2 * Real.sqrt ((3 * Y : ℕ) : ℝ) * Real.log ((3 * Y : ℕ) : ℝ)
            ≤ 1 * Real.log ((3 * Y : ℕ) : ℝ) + 2 * (2 * (Y : ℝ) ^ (1 / 2 : ℝ)) * Real.log ((3 * Y : ℕ) : ℝ) := by
              nlinarith [hlogq, hsqrt3, hlog0]
          _ ≤ 5 * (Y : ℝ) ^ (1 / 2 : ℝ) * Real.log ((3 * Y : ℕ) : ℝ) := by nlinarith [h1_le_sqrt, hlog0]
          _ ≤ 6 * (Y : ℝ) ^ (1 / 2 : ℝ) * (Y : ℝ) ^ (1 / 40000 : ℝ) := by
              have := mul_le_mul_of_nonneg_left hlog3Y (by positivity : (0 : ℝ) ≤ 5 * (Y : ℝ) ^ (1 / 2 : ℝ))
              nlinarith [Real.rpow_pos_of_pos hYp (1 / 2 : ℝ), Real.rpow_pos_of_pos hYp (1 / 40000 : ℝ)]
      have h1200 : (1000000 : ℝ) ≤ (Y : ℝ) ^ (1 / 1200 : ℝ) := by
        have : (Y : ℝ) ^ (1 / 300 : ℝ) = (Y : ℝ) ^ (1 / 1200 : ℝ) * (Y : ℝ) ^ (1 / 400 : ℝ) := by
          rw [← Real.rpow_add hYp]; norm_num
        rw [this] at hpow1
        exact le_of_mul_le_mul_right hpow1 (Real.rpow_pos_of_pos hYp _)
      have hM_nn : 0 ≤ M_nc := by
        dsimp [M_nc]
        have : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq1)
        have : 0 ≤ Real.log ((3 * Y : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 3 * Y))
        positivity
      calc
        (∑ m' ∈ Finset.Ico Y (2 * Y), (g_nc m') ^ 2)
          ≤ ∑ m' ∈ Finset.Ico Y (2 * Y), M_nc * g_nc m' :=
            Finset.sum_le_sum fun m' hm' => by
              rw [sq]; exact mul_le_mul_of_nonneg_right (hsup m' hm') (hg_nn m')
        _ = M_nc * ∑ m' ∈ Finset.Ico Y (2 * Y), g_nc m' := (Finset.mul_sum _ _ _).symm
        _ ≤ M_nc * ((h : ℝ) * M_nc) := mul_le_mul_of_nonneg_left hsum1 hM_nn
        _ = (h : ℝ) * M_nc ^ 2 := by ring
        _ ≤ (Y : ℝ) ^ (1 / 2 : ℝ) * (6 * (Y : ℝ) ^ (1 / 2 : ℝ) * (Y : ℝ) ^ (1 / 40000 : ℝ)) ^ 2 := by
            exact mul_le_mul hh_hi (pow_le_pow_left₀ hM_nn hMnc_le 2) (sq_nonneg _) (by positivity)
        _ = 36 * (Y : ℝ) ^ (3 / 2 + 1 / 20000 : ℝ) := by
            rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast hYp.le, ← Real.rpow_mul_natCast hYp.le]
            have : (Y : ℝ) ^ (1 / 2 : ℝ) * ((Y : ℝ) ^ ((1 / 2 : ℝ) * (2 : ℕ)) * (Y : ℝ) ^ ((1 / 40000 : ℝ) * (2 : ℕ))) =
                (Y : ℝ) ^ (3 / 2 + 1 / 20000 : ℝ) := by
              rw [← Real.rpow_add hYp, ← Real.rpow_add hYp]; norm_num
            linear_combination 36 * this
        _ ≤ (1 / 3600 : ℝ) * (Y : ℝ) ^ (19955 / 10000 : ℝ) := by
            have hbig : (36 * 3600 : ℝ) ≤ (Y : ℝ) ^ (1 / 1200 : ℝ) :=
              (by norm_num : (36 * 3600 : ℝ) ≤ 1000000).trans h1200
            have hbig2 : (36 * 3600 : ℝ) ≤ (Y : ℝ) ^ (4954 / 10000 : ℝ) :=
              hbig.trans (Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num))
            have hmul := mul_le_mul_of_nonneg_right hbig2 (Real.rpow_nonneg hYp.le (3 / 2 + 1 / 20000 : ℝ))
            rw [← Real.rpow_add hYp] at hmul
            have hexp : (4954 / 10000 : ℝ) + (3 / 2 + 1 / 20000 : ℝ) ≤ 19955 / 10000 := by norm_num
            have hmon := Real.rpow_le_rpow_of_exponent_le hY1 hexp
            linarith only [hmul, hmon]
        _ ≤ (h : ℝ) ^ 2 * (Y : ℝ) ^ (1 - 1 / 400 : ℝ) := by
            have hh2 : (1 / 3600 : ℝ) * (Y : ℝ) ^ (998 / 1000 : ℝ) ≤ (h : ℝ) ^ 2 := by
              have hp := pow_le_pow_left₀ (by positivity) hh_lo 2
              rw [mul_pow, ← Real.rpow_mul_natCast hYp.le] at hp; norm_num at hp ⊢; exact hp
            calc
              (1 / 3600 : ℝ) * (Y : ℝ) ^ (19955 / 10000 : ℝ)
                = ((1 / 3600 : ℝ) * (Y : ℝ) ^ (998 / 1000 : ℝ)) * (Y : ℝ) ^ (1 - 1 / 400 : ℝ) := by
                  rw [mul_assoc, ← Real.rpow_add hYp]; norm_num
              _ ≤ (h : ℝ) ^ 2 * (Y : ℝ) ^ (1 - 1 / 400 : ℝ) :=
                  mul_le_mul_of_nonneg_right hh2 (by positivity)
    -- Bound the `χ ≠ 1` primitive character sum via `hch`
    let S_ne := ((Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1).attach
    let F : Finset OAI.Ostmann.PrimitiveComplexCharacter :=
      S_ne.image (fun x => V7e.Vni x.1 (Finset.mem_erase.mp x.2).1)
    have hF_mod : ∀ ψ ∈ F, ψ.modulus ≤ lowQ Y := by
      intro ψ hψ
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hψ
      exact (V7e.V18g x.1 (Finset.mem_erase.mp x.2).1).trans hqQ
    have hF_card : F.card ≤ q := by
      have hcard_dc : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
        simpa only [Nat.card_eq_fintype_card] using
          DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
      calc F.card ≤ S_ne.card := Finset.card_image_le
        _ = ((Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1).card := Finset.card_attach
        _ ≤ (Finset.univ : Finset (DirichletCharacter ℂ q)).card := Finset.card_le_card (Finset.erase_subset _ _)
        _ = q.totient := hcard_dc
        _ ≤ q := Nat.totient_le q
    have hnonprinc : (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
          ∑ m' ∈ Finset.Ico Y (2 * Y),
            if hχ : χ ≠ 1 then
              ‖V7e.V4q (V7e.Vni χ hχ) h (m' : ℝ) +
                ∑ i ∈ nearChar Y (V7e.Vni χ hχ),
                  V1e.Ve (m' : ℝ) (h : ℝ) ((OAI.Ostmann.V1 (V7e.Vni χ hχ)).zeros i)‖ ^ 2
            else 0) ≤
        C_ch * (h : ℝ) ^ 2 * (Y : ℝ) ^ (1 - 1 / 400 : ℝ) := by
      have hbij : (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
            ∑ m' ∈ Finset.Ico Y (2 * Y),
              if hχ : χ ≠ 1 then
                ‖V7e.V4q (V7e.Vni χ hχ) h (m' : ℝ) +
                  ∑ i ∈ nearChar Y (V7e.Vni χ hχ),
                    V1e.Ve (m' : ℝ) (h : ℝ) ((OAI.Ostmann.V1 (V7e.Vni χ hχ)).zeros i)‖ ^ 2
              else 0) =
          ∑ ψ ∈ F, ∑ m' ∈ Finset.Ico Y (2 * Y),
            ‖V7e.V4q ψ h (m' : ℝ) +
              ∑ i ∈ nearChar Y ψ, V1e.Ve (m' : ℝ) (h : ℝ) ((OAI.Ostmann.V1 ψ).zeros i)‖ ^ 2 := by
        have h1 : (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
              ∑ m' ∈ Finset.Ico Y (2 * Y),
                if hχ : χ ≠ 1 then
                  ‖V7e.V4q (V7e.Vni χ hχ) h (m' : ℝ) +
                    ∑ i ∈ nearChar Y (V7e.Vni χ hχ),
                      V1e.Ve (m' : ℝ) (h : ℝ) ((OAI.Ostmann.V1 (V7e.Vni χ hχ)).zeros i)‖ ^ 2
                else 0) =
            ∑ x ∈ S_ne, ∑ m' ∈ Finset.Ico Y (2 * Y),
              ‖V7e.V4q (V7e.Vni x.1 (Finset.mem_erase.mp x.2).1) h (m' : ℝ) +
                ∑ i ∈ nearChar Y (V7e.Vni x.1 (Finset.mem_erase.mp x.2).1),
                  V1e.Ve (m' : ℝ) (h : ℝ) ((OAI.Ostmann.V1 (V7e.Vni x.1 (Finset.mem_erase.mp x.2).1)).zeros i)‖ ^ 2 := by
          rw [← Finset.sum_attach ((Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1)]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun m' _ => ?_
          simp [(Finset.mem_erase.mp x.2).1]
        rw [h1]
        symm
        refine Finset.sum_image fun x₁ hx₁ x₂ hx₂ heq => ?_
        exact Subtype.ext (Vni_injective x₁.1 x₂.1 (Finset.mem_erase.mp x₁.2).1 (Finset.mem_erase.mp x₂.2).1 heq)
      rw [hbij]
      exact hch q hq1 hqQ F hF_mod hF_card
    have hcard_dc : ((Finset.univ : Finset (DirichletCharacter ℂ q)).card : ℝ) = (q.totient : ℝ) := by
      have : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
        simpa only [Nat.card_eq_fintype_card] using
          DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
      exact_mod_cast this
    calc
      (1 / (q.totient : ℝ)) * ∑ χ : DirichletCharacter ℂ q, ∑ m' ∈ Finset.Ico Y (2 * Y),
            ‖∑ r : ZMod q, (if IsUnit r then ∑ k ∈ Finset.Ioc m' (m' + h), diffCoeff Y q r k else 0) * χ r‖ ^ 2
        ≤ (1 / (q.totient : ℝ)) * ∑ χ : DirichletCharacter ℂ q, ∑ m' ∈ Finset.Ico Y (2 * Y),
            (2 * (if hχ : χ = 1 then
                ‖V7e.V42 h (m' : ℝ) + ∑ c ∈ nearZeta Y, V1e.Ve (m' : ℝ) (h : ℝ) c.val.1‖ ^ 2
              else
                ‖V7e.V4q (V7e.Vni χ hχ) h (m' : ℝ) +
                  ∑ i ∈ nearChar Y (V7e.Vni χ hχ),
                    V1e.Ve (m' : ℝ) (h : ℝ) ((OAI.Ostmann.V1 (V7e.Vni χ hχ)).zeros i)‖ ^ 2) +
              2 * (g_nc m') ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun χ _ => Finset.sum_le_sum fun m' _ => hchar_split χ m')
            (by positivity)
      _ = (2 / (q.totient : ℝ)) * (
            (∑ m' ∈ Finset.Ico Y (2 * Y),
              ‖V7e.V42 h (m' : ℝ) + ∑ c ∈ nearZeta Y, V1e.Ve (m' : ℝ) (h : ℝ) c.val.1‖ ^ 2) +
            (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
              ∑ m' ∈ Finset.Ico Y (2 * Y),
                if hχ : χ ≠ 1 then
                  ‖V7e.V4q (V7e.Vni χ hχ) h (m' : ℝ) +
                    ∑ i ∈ nearChar Y (V7e.Vni χ hχ),
                      V1e.Ve (m' : ℝ) (h : ℝ) ((OAI.Ostmann.V1 (V7e.Vni χ hχ)).zeros i)‖ ^ 2
                else 0)) +
          2 * ∑ m' ∈ Finset.Ico Y (2 * Y), (g_nc m') ^ 2 := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            rw [Finset.sum_const, nsmul_eq_mul, hcard_dc]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : DirichletCharacter ℂ q))]
            simp only [dite_true]
            have herase : (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
                  ∑ m' ∈ Finset.Ico Y (2 * Y),
                    if hχ : χ = 1 then
                      ‖V7e.V42 h (m' : ℝ) + ∑ c ∈ nearZeta Y, V1e.Ve (m' : ℝ) (h : ℝ) c.val.1‖ ^ 2
                    else
                      ‖V7e.V4q (V7e.Vni χ hχ) h (m' : ℝ) +
                        ∑ i ∈ nearChar Y (V7e.Vni χ hχ),
                          V1e.Ve (m' : ℝ) (h : ℝ) ((OAI.Ostmann.V1 (V7e.Vni χ hχ)).zeros i)‖ ^ 2) =
                ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
                  ∑ m' ∈ Finset.Ico Y (2 * Y),
                    if hχ : χ ≠ 1 then
                      ‖V7e.V4q (V7e.Vni χ hχ) h (m' : ℝ) +
                        ∑ i ∈ nearChar Y (V7e.Vni χ hχ),
                          V1e.Ve (m' : ℝ) (h : ℝ) ((OAI.Ostmann.V1 (V7e.Vni χ hχ)).zeros i)‖ ^ 2
                    else 0 := by
              refine Finset.sum_congr rfl fun χ hχ => Finset.sum_congr rfl fun m' _ => ?_
              have hne := (Finset.mem_erase.mp hχ).1
              simp [hne]
            rw [herase]
            field_simp [hφR_pos.ne']
      _ ≤ 2 * (C_zt * (h : ℝ) ^ 2 * (Y : ℝ) ^ (1 - 1 / 400 : ℝ) +
            C_ch * (h : ℝ) ^ 2 * (Y : ℝ) ^ (1 - 1 / 400 : ℝ)) +
          2 * ((h : ℝ) ^ 2 * (Y : ℝ) ^ (1 - 1 / 400 : ℝ)) := by
            have h2div : 2 / (q.totient : ℝ) ≤ 2 := div_le_self (by norm_num) hφ_ge1
            have hnn_sum : 0 ≤ (∑ m' ∈ Finset.Ico Y (2 * Y),
                ‖V7e.V42 h (m' : ℝ) + ∑ c ∈ nearZeta Y, V1e.Ve (m' : ℝ) (h : ℝ) c.val.1‖ ^ 2) +
                (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
                  ∑ m' ∈ Finset.Ico Y (2 * Y),
                    if hχ : χ ≠ 1 then
                      ‖V7e.V4q (V7e.Vni χ hχ) h (m' : ℝ) +
                        ∑ i ∈ nearChar Y (V7e.Vni χ hχ),
                          V1e.Ve (m' : ℝ) (h : ℝ) ((OAI.Ostmann.V1 (V7e.Vni χ hχ)).zeros i)‖ ^ 2
                    else 0) :=
              (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
                (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity))
            have h1 := mul_le_mul h2div (add_le_add hzt hnonprinc) hnn_sum (by norm_num)
            have h2 := mul_le_mul_of_nonneg_left hg_sq (by norm_num : (0 : ℝ) ≤ 2)
            linarith only [h1, h2]
      _ = (2 * (C_zt + C_ch + 1)) * (h : ℝ) ^ 2 * (Y : ℝ) ^ (1 - 1 / 400 : ℝ) := by ring
  -- Step 5: Bound the Lipschitz error total
  have hlip_tot :
      (q : ℝ) * ((4 / (h : ℝ) ^ 2) * ∑ _r ∈ (Finset.univ : Finset (ZMod q)).filter IsUnit,
        ∑ _m' ∈ Finset.Ico (Y + 1 - h) (2 * Y),
          2 * (K_lip * (Real.log ((3 * Y : ℕ) : ℝ) + M_near)) ^ 2) ≤
        (16 * K_lip ^ 2 * (1 + C_nz) ^ 2) * (q : ℝ) * (Y : ℝ) ^ (1 - 1 / 400 : ℝ) := by
    have hcard_u : (((Finset.univ : Finset (ZMod q)).filter IsUnit).card : ℝ) ≤ (q : ℝ) := by
      have hle : ((Finset.univ : Finset (ZMod q)).filter IsUnit).card ≤ Fintype.card (ZMod q) :=
        Finset.card_le_univ _
      rw [ZMod.card] at hle
      exact_mod_cast hle
    have hcard_m : ((Finset.Ico (Y + 1 - h) (2 * Y)).card : ℝ) ≤ 2 * (Y : ℝ) := by
      have : (Finset.Ico (Y + 1 - h) (2 * Y)).card ≤ 2 * Y := by rw [Nat.card_Ico]; omega
      exact_mod_cast this
    have hsum_le : Real.log ((3 * Y : ℕ) : ℝ) + M_near ≤ (1 + C_nz) * (Y : ℝ) ^ (17 / 1000 : ℝ) := by
      have hl : Real.log ((3 * Y : ℕ) : ℝ) ≤ (Y : ℝ) ^ (17 / 1000 : ℝ) :=
        hlog3Y.trans (Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num))
      linarith only [hl, hMnear_le]
    have hnn_lm : 0 ≤ Real.log ((3 * Y : ℕ) : ℝ) + M_near := by
      have : 0 ≤ Real.log ((3 * Y : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 3 * Y))
      have : 0 ≤ M_near := add_nonneg (add_nonneg zero_le_one (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
      linarith
    have hsq_le : (K_lip * (Real.log ((3 * Y : ℕ) : ℝ) + M_near)) ^ 2 ≤
        K_lip ^ 2 * (1 + C_nz) ^ 2 * (Y : ℝ) ^ (34 / 1000 : ℝ) := by
      have hp := pow_le_pow_left₀ (mul_nonneg hKlip hnn_lm)
        (mul_le_mul_of_nonneg_left hsum_le hKlip) 2
      refine hp.trans_eq ?_
      rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast hYp.le]; norm_num; ring
    have hh2_lo : (1 / 3600 : ℝ) * (Y : ℝ) ^ (998 / 1000 : ℝ) ≤ (h : ℝ) ^ 2 := by
      have hp := pow_le_pow_left₀ (by positivity) hh_lo 2
      rw [mul_pow, ← Real.rpow_mul_natCast hYp.le] at hp; norm_num at hp ⊢; exact hp
    have h1200 : (1000000 : ℝ) ≤ (Y : ℝ) ^ (1 / 1200 : ℝ) := by
      have : (Y : ℝ) ^ (1 / 300 : ℝ) = (Y : ℝ) ^ (1 / 1200 : ℝ) * (Y : ℝ) ^ (1 / 400 : ℝ) := by
        rw [← Real.rpow_add hYp]; norm_num
      rw [this] at hpow1
      exact le_of_mul_le_mul_right hpow1 (Real.rpow_pos_of_pos hYp _)
    have hdom : (q : ℝ) * (Y : ℝ) * (Y : ℝ) ^ (34 / 1000 : ℝ) / (h : ℝ) ^ 2 ≤
        (Y : ℝ) ^ (1 - 1 / 400 : ℝ) := by
      rw [div_le_iff₀ (sq_pos_of_pos hh_posR)]
      have hqY : (q : ℝ) * (Y : ℝ) * (Y : ℝ) ^ (34 / 1000 : ℝ) ≤ (Y : ℝ) ^ (10345 / 10000 : ℝ) := by
        calc (q : ℝ) * (Y : ℝ) * (Y : ℝ) ^ (34 / 1000 : ℝ)
            ≤ (Y : ℝ) ^ (1 / 2000 : ℝ) * (Y : ℝ) * (Y : ℝ) ^ (34 / 1000 : ℝ) := by gcongr
          _ = (Y : ℝ) ^ (10345 / 10000 : ℝ) := by
              conv_lhs => lhs; rhs; rw [← Real.rpow_one (Y : ℝ)]
              rw [← Real.rpow_add hYp, ← Real.rpow_add hYp]; norm_num
      have h3600 : (3600 : ℝ) ≤ (Y : ℝ) ^ (961 / 1000 : ℝ) :=
        (by norm_num : (3600 : ℝ) ≤ 1000000).trans
          (h1200.trans (Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)))
      have hmul := mul_le_mul_of_nonneg_right h3600 (Real.rpow_nonneg hYp.le (10345 / 10000 : ℝ))
      rw [← Real.rpow_add hYp] at hmul
      have hpow_le : (Y : ℝ) ^ ((961 / 1000 : ℝ) + 10345 / 10000) ≤ (Y : ℝ) ^ (19955 / 10000 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
      have htarget : (1 / 3600 : ℝ) * (Y : ℝ) ^ (19955 / 10000 : ℝ) ≤ (Y : ℝ) ^ (1 - 1 / 400 : ℝ) * (h : ℝ) ^ 2 := by
        calc (1 / 3600 : ℝ) * (Y : ℝ) ^ (19955 / 10000 : ℝ)
            = (Y : ℝ) ^ (1 - 1 / 400 : ℝ) * ((1 / 3600 : ℝ) * (Y : ℝ) ^ (998 / 1000 : ℝ)) := by
              rw [mul_left_comm, ← Real.rpow_add hYp]; norm_num
          _ ≤ (Y : ℝ) ^ (1 - 1 / 400 : ℝ) * (h : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_left hh2_lo (by positivity)
      linarith only [hqY, hmul, hpow_le, htarget]
    simp only [Finset.sum_const, nsmul_eq_mul]
    calc
      (q : ℝ) * ((4 / (h : ℝ) ^ 2) *
          ((((Finset.univ : Finset (ZMod q)).filter IsUnit).card : ℝ) *
          (((Finset.Ico (Y + 1 - h) (2 * Y)).card : ℝ) *
            (2 * (K_lip * (Real.log ((3 * Y : ℕ) : ℝ) + M_near)) ^ 2))))
        ≤ (q : ℝ) * ((4 / (h : ℝ) ^ 2) * ((q : ℝ) *
            ((2 * (Y : ℝ)) * (2 * (K_lip ^ 2 * (1 + C_nz) ^ 2 * (Y : ℝ) ^ (34 / 1000 : ℝ)))))) := by
          gcongr
      _ = (16 * K_lip ^ 2 * (1 + C_nz) ^ 2) * (q : ℝ) *
            ((q : ℝ) * (Y : ℝ) * (Y : ℝ) ^ (34 / 1000 : ℝ) / (h : ℝ) ^ 2) := by ring
      _ ≤ (16 * K_lip ^ 2 * (1 + C_nz) ^ 2) * (q : ℝ) * (Y : ℝ) ^ (1 - 1 / 400 : ℝ) :=
          mul_le_mul_of_nonneg_left hdom (by positivity)
  -- Step 6: Combine Step 1..5!
  rw [hstep1]
  have hmain_sub (r : ZMod q) :
      (∑ m' ∈ Finset.Ico (Y + 1 - h) (2 * Y),
        if m' ∈ Finset.Ico Y (2 * Y) then ‖∑ k ∈ Finset.Ioc m' (m' + h), diffCoeff Y q r k‖ ^ 2 else 0) =
      ∑ m' ∈ Finset.Ico Y (2 * Y), ‖∑ k ∈ Finset.Ioc m' (m' + h), diffCoeff Y q r k‖ ^ 2 := by
    rw [← Finset.sum_filter]
    congr 1; ext m'; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
  calc
    (q : ℝ) * ∑ r ∈ (Finset.univ : Finset (ZMod q)).filter IsUnit,
        ∫ β in (-lowRad Y)..(lowRad Y), ‖GoldbachWindow.poly (2 * Y) (weightedDiff Y q r) β‖ ^ 2
      ≤ (q : ℝ) * ∑ r ∈ (Finset.univ : Finset (ZMod q)).filter IsUnit,
          ((4 / (h : ℝ) ^ 2) * ∑ m' ∈ Finset.Ico (Y + 1 - h) (2 * Y),
            ‖∑ k ∈ Finset.Ioc m' (m' + h), (scaledWeight (Y : ℝ) (k : ℝ) : ℂ) * diffCoeff Y q r k‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r hr => hlow_r r (Finset.mem_filter.mp hr).2) hqp.le
    _ ≤ (q : ℝ) * ∑ r ∈ (Finset.univ : Finset (ZMod q)).filter IsUnit,
          ((4 / (h : ℝ) ^ 2) * ∑ m' ∈ Finset.Ico (Y + 1 - h) (2 * Y),
            (2 * (if m' ∈ Finset.Ico Y (2 * Y) then
                ‖∑ k ∈ Finset.Ioc m' (m' + h), diffCoeff Y q r k‖ ^ 2 else 0) +
              2 * (K_lip * (Real.log ((3 * Y : ℕ) : ℝ) + M_near)) ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ hqp.le
        refine Finset.sum_le_sum fun r hr => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun m' hm' => hpeel r (Finset.mem_filter.mp hr).2 m' hm') (by positivity)
    _ = (8 * (q : ℝ) / (h : ℝ) ^ 2) *
          (∑ r ∈ (Finset.univ : Finset (ZMod q)).filter IsUnit,
            ∑ m' ∈ Finset.Ico Y (2 * Y), ‖∑ k ∈ Finset.Ioc m' (m' + h), diffCoeff Y q r k‖ ^ 2) +
        (q : ℝ) * ((4 / (h : ℝ) ^ 2) * ∑ _r ∈ (Finset.univ : Finset (ZMod q)).filter IsUnit,
          ∑ _m' ∈ Finset.Ico (Y + 1 - h) (2 * Y),
            2 * (K_lip * (Real.log ((3 * Y : ℕ) : ℝ) + M_near)) ^ 2) := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hmain_sub]
        rw [Finset.sum_add_distrib, mul_add]
        congr 1
        rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
    _ ≤ (8 * (q : ℝ) / (h : ℝ) ^ 2) * ((2 * (C_zt + C_ch + 1)) * (h : ℝ) ^ 2 * (Y : ℝ) ^ (1 - 1 / 400 : ℝ)) +
        (16 * K_lip ^ 2 * (1 + C_nz) ^ 2) * (q : ℝ) * (Y : ℝ) ^ (1 - 1 / 400 : ℝ) :=
        (add_le_add (mul_le_mul_of_nonneg_left hmain_sum (by positivity)) hlip_tot)
    _ = (16 * (C_zt + C_ch + 1) + 16 * K_lip ^ 2 * (1 + C_nz) ^ 2) * (q : ℝ) * (Y : ℝ) ^ (1 - 1 / 400 : ℝ) := by
        field_simp [hh_posR.ne']; ring
    _ ≤ C_B * (q : ℝ) * (Y : ℝ) ^ (1 - 1 / 400 : ℝ) := by
        dsimp [C_B]
        have hnn : 0 ≤ (q : ℝ) * (Y : ℝ) ^ (1 - 1 / 400 : ℝ) := by positivity
        linarith only [hnn]

private lemma card_units_zmod_filter (q : ℕ) [NeZero q] :
    ((Finset.univ : Finset (ZMod q)).filter IsUnit).card = q.totient := by
  rw [← ZMod.card_units_eq_totient q, ← Fintype.card_subtype]
  exact Fintype.card_congr
    { toFun := fun x => x.2.unit
      invFun := fun u => ⟨(u : ZMod q), u.isUnit⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Units.ext rfl }

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1200000 in
/-- Global `L²` power saving for `primeSeries Y - S_near_glob Y` on the low-denominator minor arcs `W_low Y`. -/
theorem eventually_W_low_diff_L2 [GoldbachMajorCutoff] :
    ∃ C_low : ℝ, 0 < C_low ∧ ∀ᶠ Y : ℕ in atTop,
      (∫ t in (0 : ℝ)..1, (W_low Y).indicator
        (fun u => ‖primeSeries Y u - S_near_glob Y u‖ ^ 2) t) ≤
        C_low * (Y : ℝ) ^ (1 - 1 / 1000 : ℝ) := by
  obtain ⟨K_d, hKd, hDisc⟩ := norm_wHat_sub_wDisc_le
  obtain ⟨C_nz, hCnz, hNZ⟩ := eventually_near_zero_count
  obtain ⟨C_B, hCB, hPB⟩ := eventually_pieceB_q_bound
  let C_low : ℝ := 6 * C_B + 128 + 128 * (K_d + 16 * Real.pi) ^ 2 * C_nz ^ 2
  refine ⟨C_low, by positivity, ?_⟩
  filter_upwards [hNZ, hPB, eventually_beaumont_pow_geom, eventually_powScale_bounds,
      eventually_log_le_rpow (c := 2) (a := (1 / 40000 : ℝ)) (by norm_num) (by norm_num),
      eventually_ge_atTop (4000000 : ℕ)] with Y hnz hpb hg hgpow hlog hY
  have hY0 : 0 < Y := by omega
  have hYp : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY0
  have hY1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY0
  have hQ1 : 1 ≤ lowQ Y := pow_pos (by omega : 0 < powScale Y) 1000
  have hQ_le : (lowQ Y : ℝ) ≤ (Y : ℝ) ^ (1 / 2000 : ℝ) := by
    unfold lowQ
    calc
      ((powScale Y ^ 1000 : ℕ) : ℝ) = (powScale Y : ℝ) ^ 1000 := by push_cast; rfl
      _ ≤ ((Y : ℝ) ^ (1 / 2000000 : ℝ)) ^ 1000 := pow_le_pow_left₀ (by positivity) hgpow.2.1 1000
      _ = (Y : ℝ) ^ (1 / 2000 : ℝ) := by rw [← Real.rpow_mul_natCast hYp.le]; norm_num
  have hQ_lt_Y : lowQ Y < Y := by
    have h1 : (lowQ Y : ℝ) < (Y : ℝ) := by
      calc (lowQ Y : ℝ) ≤ (Y : ℝ) ^ (1 / 2000 : ℝ) := hQ_le
        _ ≤ (Y : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
        _ < (Y : ℝ) := by
          rw [← Real.sqrt_eq_rpow]
          have : (4000000 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
          exact (Real.sqrt_lt' hYp).mpr (by nlinarith)
    exact_mod_cast h1
  have hRapp_pos : 0 < appR Y := by have := hg.2.2.2.2.2.2.2.1; omega
  have hR_pos : 0 < lowRad Y := by unfold lowRad; positivity
  have hR_up : lowRad Y ≤ 8 * (Y : ℝ) ^ (-499 / 1000 : ℝ) := by
    unfold lowRad
    have hwin_lo : (1 / 2 : ℝ) * (Y : ℝ) ^ (1 / 2 : ℝ) ≤ (winLen Y : ℝ) := by
      have hr : (Y : ℝ) ^ (1 / 2 : ℝ) < (winLen Y : ℝ) + 1 := by
        rw [← Real.sqrt_eq_rpow]
        exact (Real.sqrt_lt' (by positivity)).mpr (by exact_mod_cast Nat.lt_succ_sqrt' Y)
      have hY4 : (4 : ℝ) ≤ (Y : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        exact Real.le_sqrt_of_sq_le (by exact_mod_cast (by omega : 16 ≤ Y))
      linarith
    have hgpos : (0 : ℝ) < (powScale Y : ℝ) := by exact_mod_cast (by omega : 0 < powScale Y)
    have hg2000 : (powScale Y : ℝ) ^ 2000 ≤ (Y : ℝ) ^ (1 / 1000 : ℝ) := by
      calc _ ≤ ((Y : ℝ) ^ (1 / 2000000 : ℝ)) ^ 2000 := pow_le_pow_left₀ hgpos.le hgpow.2.1 2000
        _ = (Y : ℝ) ^ (1 / 1000 : ℝ) := by rw [← Real.rpow_mul_natCast hYp.le]; norm_num
    have hRlo : (1 / 4 : ℝ) * (Y : ℝ) ^ (499 / 1000 : ℝ) ≤ (appR Y : ℝ) := by
      refine le_trans ?_ hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      rw [le_div_iff₀ (mul_pos (two_pos : (0 : ℝ) < 2) (pow_pos hgpos 2000))]
      calc
        (1 / 4 : ℝ) * (Y : ℝ) ^ (499 / 1000 : ℝ) * (2 * (powScale Y : ℝ) ^ 2000)
          = (1 / 2 : ℝ) * (Y : ℝ) ^ (499 / 1000 : ℝ) * (powScale Y : ℝ) ^ 2000 := by ring
        _ ≤ (1 / 2 : ℝ) * (Y : ℝ) ^ (499 / 1000 : ℝ) * (Y : ℝ) ^ (1 / 1000 : ℝ) :=
            mul_le_mul_of_nonneg_left hg2000 (by positivity)
        _ = (1 / 2 : ℝ) * (Y : ℝ) ^ (1 / 2 : ℝ) := by rw [mul_assoc, ← Real.rpow_add hYp]; norm_num
        _ ≤ (winLen Y : ℝ) := hwin_lo
    rw [div_le_iff₀ (by exact_mod_cast hRapp_pos)]
    calc (2 : ℝ) = (8 * (Y : ℝ) ^ (-499 / 1000 : ℝ)) * ((1 / 4 : ℝ) * (Y : ℝ) ^ (499 / 1000 : ℝ)) := by
          have : (Y : ℝ) ^ (-499 / 1000 : ℝ) * (Y : ℝ) ^ (499 / 1000 : ℝ) = 1 := by
            rw [← Real.rpow_add hYp]; norm_num
          linear_combination 2 * this.symm
      _ ≤ (8 * (Y : ℝ) ^ (-499 / 1000 : ℝ)) * (appR Y : ℝ) := mul_le_mul_of_nonneg_left hRlo (by positivity)
  have hsep : 3 * lowRad Y < 1 / ((lowQ Y : ℝ) ^ 2) := by
    have hQ2 : (lowQ Y : ℝ) ^ 2 ≤ (Y : ℝ) ^ (1 / 1000 : ℝ) := by
      calc _ ≤ ((Y : ℝ) ^ (1 / 2000 : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hQ_le 2
        _ = (Y : ℝ) ^ (1 / 1000 : ℝ) := by rw [← Real.rpow_mul_natCast hYp.le]; norm_num
    rw [lt_div_iff₀ (sq_pos_of_pos (by exact_mod_cast hQ1))]
    calc 3 * lowRad Y * (lowQ Y : ℝ) ^ 2
        ≤ 3 * (8 * (Y : ℝ) ^ (-499 / 1000 : ℝ)) * (Y : ℝ) ^ (1 / 1000 : ℝ) := by gcongr
      _ = 24 * (Y : ℝ) ^ (-498 / 1000 : ℝ) := by rw [mul_assoc, mul_assoc, ← Real.rpow_add hYp]; norm_num; ring
      _ < 1 := by
          have h24 : (24 : ℝ) < (Y : ℝ) ^ (498 / 1000 : ℝ) := by
            have h1 : (24 : ℝ) < (Y : ℝ) ^ (1 / 4 : ℝ) := by
              have h24_4 : (24 : ℝ) ^ (4 : ℕ) < (Y : ℝ) := by
                have : (24 : ℝ) ^ (4 : ℕ) = 331776 := by norm_num
                have hY' : (4000000 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
                linarith
              have := Real.rpow_lt_rpow (by positivity) h24_4 (by norm_num : (0 : ℝ) < 1 / 4)
              rwa [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 24),
                show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at this
            exact h1.trans_le (Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num))
          calc 24 * (Y : ℝ) ^ (-498 / 1000 : ℝ)
              < (Y : ℝ) ^ (498 / 1000 : ℝ) * (Y : ℝ) ^ (-498 / 1000 : ℝ) :=
                mul_lt_mul_of_pos_right h24 (Real.rpow_pos_of_pos hYp _)
            _ = 1 := by rw [← Real.rpow_add hYp]; norm_num
  -- Step 1: Dominate `∫_0^1 (W_low Y).indicator g` by `∑_{q ≤ lowQ Y} 2 * ∑_{a : ZMod q} ∫_{-R}^R ...`
  let g : ℝ → ℝ := fun u => ‖primeSeries Y u - S_near_glob Y u‖ ^ 2
  have hg_cont : Continuous g := by
    have hS : Continuous (primeSeries Y) := by
      unfold primeSeries GoldbachPolynomialMinor205.series GoldbachPolynomialMinor205.wave; fun_prop
    exact (hS.sub (S_near_glob_continuous hY0)).norm.pow 2
  have hcover : (∫ t in (0 : ℝ)..1, (W_low Y).indicator g t) ≤
      ∑ q ∈ Finset.Icc 1 (lowQ Y),
        ∑ a ∈ (Finset.range (q + 1)).filter (fun a => a.Coprime q),
          ∫ β in (-lowRad Y)..(lowRad Y),
            ‖primeSeries Y ((a : ℝ) / q + β) - S_near_arc Y q a β‖ ^ 2 := by
    have hpt (t : ℝ) : (W_low Y).indicator g t ≤
        ∑ q ∈ Finset.Icc 1 (lowQ Y),
          ∑ a ∈ (Finset.range (q + 1)).filter (fun a => a.Coprime q),
            (lowArc Y q a).indicator g t := by
      have hg_nn (u : ℝ) : 0 ≤ g u := sq_nonneg _
      by_cases ht : t ∈ W_low Y
      · rw [Set.indicator_of_mem ht]
        have hmem : t ∈ U_low Y := ht.2
        unfold U_low at hmem
        simp only [Set.mem_iUnion] at hmem
        rcases hmem with ⟨q, hq, a, ha, htA⟩
        have ha' : a ∈ (Finset.range (q + 1)).filter (fun a => a.Coprime q) :=
          Finset.mem_filter.mpr (Finset.mem_filter.mp ha)
        have h1 : g t = (lowArc Y q a).indicator g t := (Set.indicator_of_mem htA g).symm
        rw [h1]
        have hinner : (lowArc Y q a).indicator g t ≤
            ∑ a' ∈ (Finset.range (q + 1)).filter (fun a => a.Coprime q), (lowArc Y q a').indicator g t :=
          Finset.single_le_sum (fun _ _ => Set.indicator_nonneg (fun u _ => hg_nn u) _) ha'
        exact hinner.trans (Finset.single_le_sum
          (fun _ _ => Finset.sum_nonneg fun _ _ => Set.indicator_nonneg (fun u _ => hg_nn u) _) hq)
      · rw [Set.indicator_of_notMem ht]
        exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Set.indicator_nonneg (fun u _ => hg_nn u) _
    have hi_lhs : IntervalIntegrable ((W_low Y).indicator g) volume 0 1 := by
      have hi := hg_cont.intervalIntegrable (μ := volume) 0 1
      exact ⟨hi.1.indicator (W_low_measurable Y), hi.2.indicator (W_low_measurable Y)⟩
    have hi_arc (q a : ℕ) : IntervalIntegrable ((lowArc Y q a).indicator g) volume 0 1 := by
      have hi := hg_cont.intervalIntegrable (μ := volume) 0 1
      exact ⟨hi.1.indicator measurableSet_Icc, hi.2.indicator measurableSet_Icc⟩
    have hi_q (q : ℕ) : IntervalIntegrable
        (fun u => ∑ a ∈ (Finset.range (q + 1)).filter (fun a => a.Coprime q), (lowArc Y q a).indicator g u)
        volume 0 1 := by
      have h1 := IntervalIntegrable.sum ((Finset.range (q + 1)).filter (fun a => a.Coprime q))
        (fun a _ => hi_arc q a)
      have heq : (∑ a ∈ (Finset.range (q + 1)).filter (fun a => a.Coprime q), (lowArc Y q a).indicator g) =
          (fun u => ∑ a ∈ (Finset.range (q + 1)).filter (fun a => a.Coprime q), (lowArc Y q a).indicator g u) :=
        funext fun u => Finset.sum_apply u _ _
      rwa [heq] at h1
    have hmono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hi_lhs
      (IntervalIntegrable.sum _ fun q _ => hi_q q)
      (fun t _ => by simpa only [Finset.sum_apply] using hpt t)
    simp only [Finset.sum_apply] at hmono
    rw [intervalIntegral.integral_finsetSum (fun q _ => hi_q q)] at hmono
    refine hmono.trans (Finset.sum_le_sum fun q hq => ?_)
    rw [intervalIntegral.integral_finsetSum (fun a _ => hi_arc q a)]
    refine Finset.sum_le_sum fun a ha => ?_
    have hqm := Finset.mem_Icc.mp hq
    have ham := Finset.mem_filter.mp ha
    have haq : a ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp ham.1)
    have hshift : (∫ t in ((a : ℝ) / q - lowRad Y)..((a : ℝ) / q + lowRad Y), g t) =
        ∫ β in (-lowRad Y)..(lowRad Y),
          ‖primeSeries Y ((a : ℝ) / q + β) - S_near_arc Y q a β‖ ^ 2 := by
      have h1 := intervalIntegral.integral_comp_add_left g ((a : ℝ) / q) (a := -lowRad Y) (b := lowRad Y)
      have hl : (a : ℝ) / q + -lowRad Y = (a : ℝ) / q - lowRad Y := by ring
      rw [hl] at h1
      rw [← h1]
      refine intervalIntegral.integral_congr fun β hβ => ?_
      rw [Set.uIcc_of_le (by linarith)] at hβ
      have hmem : (a : ℝ) / q + β ∈ lowArc Y q a := ⟨by linarith [hβ.1], by linarith [hβ.2]⟩
      dsimp [g]
      rw [S_near_glob_eq_on_lowArc hR_pos hsep hqm.1 hqm.2 haq ham.2 hmem, add_sub_cancel_left]
    rw [← hshift, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      intervalIntegral.integral_of_le (by linarith : (a : ℝ) / q - lowRad Y ≤ (a : ℝ) / q + lowRad Y)]
    unfold lowArc
    rw [← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc,
      setIntegral_indicator measurableSet_Icc]
    exact setIntegral_mono_set
      (hg_cont.continuousOn.integrableOn_compact isCompact_Icc)
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall fun _ ht => ht.2)
  -- Step 2: Bound each `q ∈ Icc 1 (lowQ Y)` by `2 * ∑ a : ZMod q, ∫_{-R}^R ...`
  have hq_bound (q : ℕ) (hq : q ∈ Finset.Icc 1 (lowQ Y)) :
      (∑ a ∈ (Finset.range (q + 1)).filter (fun a => a.Coprime q),
        ∫ β in (-lowRad Y)..(lowRad Y),
          ‖primeSeries Y ((a : ℝ) / q + β) - S_near_arc Y q a β‖ ^ 2) ≤
      (6 * C_B + 128 + 128 * (K_d + 16 * Real.pi) ^ 2 * C_nz ^ 2) * (q : ℝ) * (Y : ℝ) ^ (1 - 1 / 400 : ℝ) := by
    have hqm := Finset.mem_Icc.mp hq
    letI : NeZero q := ⟨by omega⟩
    have hqp : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqm.1
    have hq_le : (q : ℝ) ≤ (Y : ℝ) ^ (1 / 2000 : ℝ) := (Nat.cast_le.mpr hqm.2).trans hQ_le
    -- Reduce `∑_{a ≤ q, coprime}` to `2 * ∑_{a : ZMod q}`
    have hto_zmod :
        (∑ a ∈ (Finset.range (q + 1)).filter (fun a => a.Coprime q),
          ∫ β in (-lowRad Y)..(lowRad Y),
            ‖primeSeries Y ((a : ℝ) / q + β) - S_near_arc Y q a β‖ ^ 2) ≤
        2 * ∑ a : ZMod q, ∫ β in (-lowRad Y)..(lowRad Y),
          ‖primeSeries Y ((a.val : ℝ) / q + β) - S_near_arc Y q a.val β‖ ^ 2 := by
      have hrewrite (a : ℕ) (haq : a ≤ q) :
          (∫ β in (-lowRad Y)..(lowRad Y),
            ‖primeSeries Y ((a : ℝ) / q + β) - S_near_arc Y q a β‖ ^ 2) =
          ∫ β in (-lowRad Y)..(lowRad Y),
            ‖primeSeries Y ((((a : ZMod q).val : ℕ) : ℝ) / q + β) - S_near_arc Y q (a : ZMod q).val β‖ ^ 2 := by
        refine intervalIntegral.integral_congr fun β _ => ?_
        rw [primeSeries_div_eq_zmod_val a haq β, S_near_arc_eq_zmod_val a β]
      have hterm_nn (a : ZMod q) :
          0 ≤ ∫ β in (-lowRad Y)..(lowRad Y),
            ‖primeSeries Y ((a.val : ℝ) / q + β) - S_near_arc Y q a.val β‖ ^ 2 :=
        intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
      by_cases hq1' : q = 1
      · subst hq1'
        have hfil : (Finset.range 2).filter (fun a => a.Coprime 1) = {0, 1} := by decide
        rw [hfil, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
        rw [hrewrite 0 (by omega), hrewrite 1 (by omega)]
        have hz0 : ((0 : ℕ) : ZMod 1) = (0 : ZMod 1) := Nat.cast_zero
        have hz1 : ((1 : ℕ) : ZMod 1) = (0 : ZMod 1) := Subsingleton.elim _ _
        have huniv : (Finset.univ : Finset (ZMod 1)) = {0} := Finset.univ_unique
        rw [huniv, Finset.sum_singleton, hz0, hz1]
        linarith
      · have hq2 : 2 ≤ q := by omega
        have hsub : (Finset.range (q + 1)).filter (fun a => a.Coprime q) ⊆ Finset.range q := by
          intro a ha
          have ham := Finset.mem_filter.mp ha
          have hlt := Finset.mem_range.mp ham.1
          refine Finset.mem_range.mpr ?_
          by_contra hge
          have heq : a = q := by omega
          subst heq
          have := ham.2; simp at this; omega
        have h1 : (∑ a ∈ (Finset.range (q + 1)).filter (fun a => a.Coprime q),
              ∫ β in (-lowRad Y)..(lowRad Y),
                ‖primeSeries Y ((a : ℝ) / q + β) - S_near_arc Y q a β‖ ^ 2) ≤
            ∑ a ∈ Finset.range q,
              ∫ β in (-lowRad Y)..(lowRad Y),
                ‖primeSeries Y ((a : ℝ) / q + β) - S_near_arc Y q a β‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
            intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
        have h2 : (∑ a ∈ Finset.range q,
              ∫ β in (-lowRad Y)..(lowRad Y),
                ‖primeSeries Y ((a : ℝ) / q + β) - S_near_arc Y q a β‖ ^ 2) =
            ∑ a : ZMod q, ∫ β in (-lowRad Y)..(lowRad Y),
              ‖primeSeries Y ((a.val : ℝ) / q + β) - S_near_arc Y q a.val β‖ ^ 2 := by
          refine Finset.sum_bij (fun a _ => (a : ZMod q)) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
          · intro a₁ h₁ a₂ h₂ heq
            have hv := congrArg ZMod.val heq
            rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp h₁),
              Nat.mod_eq_of_lt (Finset.mem_range.mp h₂)] at hv
          · intro a _
            exact ⟨a.val, Finset.mem_range.mpr a.val_lt, ZMod.natCast_zmod_val a⟩
          · intro a ha
            have hval : (a : ZMod q).val = a := by
              rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp ha)]
            rw [hval]
        rw [h2] at h1
        have hnn : 0 ≤ ∑ a : ZMod q, ∫ β in (-lowRad Y)..(lowRad Y),
            ‖primeSeries Y ((a.val : ℝ) / q + β) - S_near_arc Y q a.val β‖ ^ 2 :=
          Finset.sum_nonneg fun a _ => hterm_nn a
        linarith
    -- Split `primeSeries - S_near_arc` into Pieces A, B, C
    have hsplit3 (a : ZMod q) :
        (∫ β in (-lowRad Y)..(lowRad Y),
          ‖primeSeries Y ((a.val : ℝ) / q + β) - S_near_arc Y q a.val β‖ ^ 2) ≤
        3 * (∫ β in (-lowRad Y)..(lowRad Y),
              ‖primeSeries Y ((a.val : ℝ) / q + β) - S_lam_arc Y q a β‖ ^ 2) +
        3 * (∫ β in (-lowRad Y)..(lowRad Y),
              ‖S_lam_arc Y q a β - S_disc_arc Y q a β‖ ^ 2) +
        3 * (∫ β in (-lowRad Y)..(lowRad Y),
              ‖S_disc_arc Y q a β - S_near_arc Y q a.val β‖ ^ 2) := by
      have hS_cont : Continuous (fun β => primeSeries Y ((a.val : ℝ) / q + β)) := by
        unfold primeSeries GoldbachPolynomialMinor205.series GoldbachPolynomialMinor205.wave; fun_prop
      have hN_cont : Continuous (S_near_arc Y q a.val) := S_near_arc_continuous hY0 q a.val
      have hL_cont : Continuous (S_lam_arc Y q a) := S_lam_arc_continuous Y q a
      have hD_cont : Continuous (S_disc_arc Y q a) := S_disc_arc_continuous Y q a
      have hi1 := ((hS_cont.sub hL_cont).norm.pow 2).intervalIntegrable (μ := volume) (-lowRad Y) (lowRad Y)
      have hi2 := ((hL_cont.sub hD_cont).norm.pow 2).intervalIntegrable (μ := volume) (-lowRad Y) (lowRad Y)
      have hi3 := ((hD_cont.sub hN_cont).norm.pow 2).intervalIntegrable (μ := volume) (-lowRad Y) (lowRad Y)
      have hpt (β : ℝ) : ‖primeSeries Y ((a.val : ℝ) / q + β) - S_near_arc Y q a.val β‖ ^ 2 ≤
          3 * ‖primeSeries Y ((a.val : ℝ) / q + β) - S_lam_arc Y q a β‖ ^ 2 +
          3 * ‖S_lam_arc Y q a β - S_disc_arc Y q a β‖ ^ 2 +
          3 * ‖S_disc_arc Y q a β - S_near_arc Y q a.val β‖ ^ 2 := by
        have htri : ‖primeSeries Y ((a.val : ℝ) / q + β) - S_near_arc Y q a.val β‖ ≤
            ‖primeSeries Y ((a.val : ℝ) / q + β) - S_lam_arc Y q a β‖ +
            ‖S_lam_arc Y q a β - S_disc_arc Y q a β‖ +
            ‖S_disc_arc Y q a β - S_near_arc Y q a.val β‖ := by
          have heq : primeSeries Y ((a.val : ℝ) / q + β) - S_near_arc Y q a.val β =
              (primeSeries Y ((a.val : ℝ) / q + β) - S_lam_arc Y q a β) +
              (S_lam_arc Y q a β - S_disc_arc Y q a β) +
              (S_disc_arc Y q a β - S_near_arc Y q a.val β) := by ring
          rw [heq]
          exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith only [hsq,
          sq_nonneg (‖primeSeries Y ((a.val : ℝ) / q + β) - S_lam_arc Y q a β‖ - ‖S_lam_arc Y q a β - S_disc_arc Y q a β‖),
          sq_nonneg (‖primeSeries Y ((a.val : ℝ) / q + β) - S_lam_arc Y q a β‖ - ‖S_disc_arc Y q a β - S_near_arc Y q a.val β‖),
          sq_nonneg (‖S_lam_arc Y q a β - S_disc_arc Y q a β‖ - ‖S_disc_arc Y q a β - S_near_arc Y q a.val β‖)]
      have hm := intervalIntegral.integral_mono_on (by linarith : -lowRad Y ≤ lowRad Y)
        (((hS_cont.sub hN_cont).norm.pow 2).intervalIntegrable (μ := volume) _ _)
        (((hi1.const_mul 3).add (hi2.const_mul 3)).add (hi3.const_mul 3)) (fun β _ => hpt β)
      rw [intervalIntegral.integral_add ((hi1.const_mul 3).add (hi2.const_mul 3)) (hi3.const_mul 3),
        intervalIntegral.integral_add (hi1.const_mul 3) (hi2.const_mul 3),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul] at hm
      exact hm
    -- Piece A bound
    have hPA : (∑ a : ZMod q, ∫ β in (-lowRad Y)..(lowRad Y),
          ‖primeSeries Y ((a.val : ℝ) / q + β) - S_lam_arc Y q a β‖ ^ 2) ≤
        (128 / 6 : ℝ) * (q : ℝ) * (Y : ℝ) ^ (1 - 1 / 400 : ℝ) := by
      have hlog2Y : Real.log ((2 * Y : ℕ) : ℝ) ≤ (Y : ℝ) ^ (1 / 40000 : ℝ) := by
        have hle : ((2 * Y : ℕ) : ℝ) ≤ (Y : ℝ) ^ 2 := by
          have : 2 * Y ≤ Y * Y := Nat.mul_le_mul_right Y (by omega)
          have hR : ((2 * Y : ℕ) : ℝ) ≤ (Y : ℝ) * (Y : ℝ) := by exact_mod_cast this
          linarith [sq (Y : ℝ)]
        have h1 := Real.log_le_log (by positivity) hle
        rw [Real.log_pow] at h1
        exact h1.trans (by simpa only [Nat.cast_ofNat] using hlog)
      have ha_le (a : ZMod q) : (∫ β in (-lowRad Y)..(lowRad Y),
            ‖primeSeries Y ((a.val : ℝ) / q + β) - S_lam_arc Y q a β‖ ^ 2) ≤
          (128 / 6 : ℝ) * (Y : ℝ) ^ (1 - 1 / 400 : ℝ) := by
        have hpt : ∀ β ∈ Set.Icc (-lowRad Y) (lowRad Y),
            ‖primeSeries Y ((a.val : ℝ) / q + β) - S_lam_arc Y q a β‖ ^ 2 ≤
              (2 * Real.sqrt ((2 * Y : ℕ) : ℝ) * Real.log ((2 * Y : ℕ) : ℝ)) ^ 2 := fun β _ =>
          pow_le_pow_left₀ (norm_nonneg _)
            (norm_primeSeries_sub_S_lam_arc_le (by omega) (lt_of_le_of_lt hqm.2 hQ_lt_Y) a β) 2
        have hS_cont : Continuous (fun β => primeSeries Y ((a.val : ℝ) / q + β)) := by
          unfold primeSeries GoldbachPolynomialMinor205.series GoldbachPolynomialMinor205.wave; fun_prop
        have hi := (((hS_cont.sub (S_lam_arc_continuous Y q a)).norm.pow 2).intervalIntegrable (μ := volume) (-lowRad Y) (lowRad Y))
        have hint := intervalIntegral.integral_mono_on (by linarith : -lowRad Y ≤ lowRad Y) hi intervalIntegrable_const hpt
        rw [intervalIntegral.integral_const, smul_eq_mul,
          show lowRad Y - -lowRad Y = 2 * lowRad Y by ring] at hint
        refine hint.trans ?_
        have hsq : (2 * Real.sqrt ((2 * Y : ℕ) : ℝ) * Real.log ((2 * Y : ℕ) : ℝ)) ^ 2 ≤
            8 * (Y : ℝ) * (Y : ℝ) ^ (1 / 20000 : ℝ) := by
          have hlog0 : 0 ≤ Real.log ((2 * Y : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * Y))
          calc (2 * Real.sqrt ((2 * Y : ℕ) : ℝ) * Real.log ((2 * Y : ℕ) : ℝ)) ^ 2
              = 4 * (Real.sqrt ((2 * Y : ℕ) : ℝ)) ^ 2 * (Real.log ((2 * Y : ℕ) : ℝ)) ^ 2 := by ring
            _ = 4 * ((2 * Y : ℕ) : ℝ) * (Real.log ((2 * Y : ℕ) : ℝ)) ^ 2 := by
                rw [Real.sq_sqrt (by positivity)]
            _ = 8 * (Y : ℝ) * (Real.log ((2 * Y : ℕ) : ℝ)) ^ 2 := by push_cast; ring
            _ ≤ 8 * (Y : ℝ) * ((Y : ℝ) ^ (1 / 40000 : ℝ)) ^ 2 := by gcongr
            _ = 8 * (Y : ℝ) * (Y : ℝ) ^ (1 / 20000 : ℝ) := by
                rw [← Real.rpow_mul_natCast hYp.le]; norm_num
        calc (2 * lowRad Y) * (2 * Real.sqrt ((2 * Y : ℕ) : ℝ) * Real.log ((2 * Y : ℕ) : ℝ)) ^ 2
            ≤ (2 * (8 * (Y : ℝ) ^ (-499 / 1000 : ℝ))) * (8 * (Y : ℝ) * (Y : ℝ) ^ (1 / 20000 : ℝ)) := by
              exact mul_le_mul (mul_le_mul_of_nonneg_left hR_up (by norm_num)) hsq (sq_nonneg _) (by positivity)
          _ = 128 * (Y : ℝ) ^ (501 / 1000 + 1 / 20000 : ℝ) := by
              have : (Y : ℝ) ^ (-499 / 1000 : ℝ) * (Y : ℝ) * (Y : ℝ) ^ (1 / 20000 : ℝ) =
                  (Y : ℝ) ^ (501 / 1000 + 1 / 20000 : ℝ) := by
                conv_lhs => lhs; rhs; rw [← Real.rpow_one (Y : ℝ)]
                rw [← Real.rpow_add hYp, ← Real.rpow_add hYp]; norm_num
              linear_combination 128 * this
          _ ≤ (128 / 6 : ℝ) * (Y : ℝ) ^ (1 - 1 / 400 : ℝ) := by
              have h6 : (6 : ℝ) ≤ (Y : ℝ) ^ (1 / 4 : ℝ) := by
                have h6_4 : (6 : ℝ) ^ (4 : ℕ) ≤ (Y : ℝ) := by
                  have : (6 : ℝ) ^ (4 : ℕ) = 1296 := by norm_num
                  have : (4000000 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
                  linarith
                have := Real.rpow_le_rpow (by positivity) h6_4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
                rwa [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 6),
                  show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at this
              have hmul := mul_le_mul_of_nonneg_right h6 (Real.rpow_nonneg hYp.le (501 / 1000 + 1 / 20000 : ℝ))
              rw [← Real.rpow_add hYp] at hmul
              have hmon := Real.rpow_le_rpow_of_exponent_le hY1
                (by norm_num : (1 / 4 : ℝ) + (501 / 1000 + 1 / 20000) ≤ 1 - 1 / 400)
              linarith only [hmul, hmon]
      calc _ ≤ ∑ _a : ZMod q, (128 / 6 : ℝ) * (Y : ℝ) ^ (1 - 1 / 400 : ℝ) := Finset.sum_le_sum fun a _ => ha_le a
        _ = (q : ℝ) * ((128 / 6 : ℝ) * (Y : ℝ) ^ (1 - 1 / 400 : ℝ)) := by simp [ZMod.card]
        _ = (128 / 6 : ℝ) * (q : ℝ) * (Y : ℝ) ^ (1 - 1 / 400 : ℝ) := by ring
    -- Piece C bound via `additive_energy` + `norm_modeResDisc_sub_modeRes_le`
    have hPC : (∑ a : ZMod q, ∫ β in (-lowRad Y)..(lowRad Y),
          ‖S_disc_arc Y q a β - S_near_arc Y q a.val β‖ ^ 2) ≤
        (128 / 6 : ℝ) * (K_d + 16 * Real.pi) ^ 2 * C_nz ^ 2 * (q : ℝ) * (Y : ℝ) ^ (1 - 1 / 400 : ℝ) := by
      have hcont_c (a : ZMod q) : Continuous (fun β => ‖S_disc_arc Y q a β - S_near_arc Y q a.val β‖ ^ 2) :=
        ((S_disc_arc_continuous Y q a).sub (S_near_arc_continuous hY0 q a.val)).norm.pow 2
      rw [← intervalIntegral.integral_finsetSum (fun a _ => (hcont_c a).intervalIntegrable _ _)]
      have hpt_c (β : ℝ) (hβ : β ∈ Set.Icc (-lowRad Y) (lowRad Y)) :
          (∑ a : ZMod q, ‖S_disc_arc Y q a β - S_near_arc Y q a.val β‖ ^ 2) ≤
            (q : ℝ) * ((K_d + 16 * Real.pi) * C_nz * (Y : ℝ) ^ (518 / 1000 : ℝ)) ^ 2 := by
        have hsub (a : ZMod q) : S_disc_arc Y q a β - S_near_arc Y q a.val β =
            ∑ r : ZMod q, (modeResDisc Y q r β - modeRes Y q r β) * ZMod.stdAddChar (a * r) := by
          unfold S_disc_arc S_near_arc
          simp only [NeZero.ne q, ↓reduceDIte, ZMod.natCast_zmod_val, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun r _ => by ring
        simp_rw [hsub]
        rw [additive_energy]
        apply mul_le_mul_of_nonneg_left _ hqp.le
        have hβabs : |β| ≤ lowRad Y := abs_le.mpr hβ
        have hB_le : K_d + 2 * Real.pi * (Y : ℝ) * |β| ≤ (K_d + 16 * Real.pi) * (Y : ℝ) ^ (501 / 1000 : ℝ) := by
          have hYβ : (Y : ℝ) * |β| ≤ 8 * (Y : ℝ) ^ (501 / 1000 : ℝ) := by
            calc (Y : ℝ) * |β| ≤ (Y : ℝ) * (8 * (Y : ℝ) ^ (-499 / 1000 : ℝ)) :=
                  mul_le_mul_of_nonneg_left (hβabs.trans hR_up) hYp.le
              _ = 8 * (Y : ℝ) ^ (501 / 1000 : ℝ) := by
                  have : (Y : ℝ) * (Y : ℝ) ^ (-499 / 1000 : ℝ) = (Y : ℝ) ^ (501 / 1000 : ℝ) := by
                    conv_lhs => lhs; rw [← Real.rpow_one (Y : ℝ)]
                    rw [← Real.rpow_add hYp]; norm_num
                  linear_combination 8 * this
          have h1_le : (1 : ℝ) ≤ (Y : ℝ) ^ (501 / 1000 : ℝ) := Real.one_le_rpow hY1 (by norm_num)
          nlinarith [hKd, Real.pi_pos, hYβ, h1_le]
        have hφ_pos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hqm.1
        have hφ_ge1 : (1 : ℝ) ≤ (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hqm.1
        have hr_le (r : ZMod q) : ‖modeResDisc Y q r β - modeRes Y q r β‖ ^ 2 ≤
            if IsUnit r then
              ((1 / (q.totient : ℝ)) * ((K_d + 16 * Real.pi) * C_nz * (Y : ℝ) ^ (518 / 1000 : ℝ))) ^ 2
            else 0 := by
          by_cases hr : IsUnit r
          · rw [if_pos hr]
            have h1 := norm_modeResDisc_sub_modeRes_le hKd hDisc (Y := Y) (by omega) r β
            have h2 := hnz q hqm.2
            have h3 : (1 / (q.totient : ℝ)) *
                ((1 : ℝ) + ((nearZeta Y).card : ℝ) +
                  ∑ χ : DirichletCharacter ℂ q,
                    if hχ : χ ≠ 1 then ((nearChar Y (V7e.Vni χ hχ)).card : ℝ) else 0) *
                (K_d + 2 * Real.pi * (Y : ℝ) * |β|) ≤
                (1 / (q.totient : ℝ)) * ((K_d + 16 * Real.pi) * C_nz * (Y : ℝ) ^ (518 / 1000 : ℝ)) := by
              rw [mul_assoc]
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              calc _ ≤ (C_nz * (Y : ℝ) ^ (17 / 1000 : ℝ)) * ((K_d + 16 * Real.pi) * (Y : ℝ) ^ (501 / 1000 : ℝ)) :=
                    mul_le_mul h2 hB_le (by positivity) (by positivity)
                _ = (K_d + 16 * Real.pi) * C_nz * ((Y : ℝ) ^ (17 / 1000 : ℝ) * (Y : ℝ) ^ (501 / 1000 : ℝ)) := by ring
                _ = (K_d + 16 * Real.pi) * C_nz * (Y : ℝ) ^ (518 / 1000 : ℝ) := by
                    rw [← Real.rpow_add hYp]; norm_num
            exact pow_le_pow_left₀ (norm_nonneg _) (h1.trans h3) 2
          · unfold modeResDisc modeRes; simp [hr]
        calc
          (∑ r : ZMod q, ‖modeResDisc Y q r β - modeRes Y q r β‖ ^ 2)
            ≤ ∑ r : ZMod q, if IsUnit r then
                ((1 / (q.totient : ℝ)) * ((K_d + 16 * Real.pi) * C_nz * (Y : ℝ) ^ (518 / 1000 : ℝ))) ^ 2 else 0 :=
              Finset.sum_le_sum fun r _ => hr_le r
          _ = (((Finset.univ : Finset (ZMod q)).filter IsUnit).card : ℝ) *
                ((1 / (q.totient : ℝ)) * ((K_d + 16 * Real.pi) * C_nz * (Y : ℝ) ^ (518 / 1000 : ℝ))) ^ 2 := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          _ = (1 / (q.totient : ℝ)) * ((K_d + 16 * Real.pi) * C_nz * (Y : ℝ) ^ (518 / 1000 : ℝ)) ^ 2 := by
              rw [card_units_zmod_filter q]; field_simp [hφ_pos.ne']
          _ ≤ ((K_d + 16 * Real.pi) * C_nz * (Y : ℝ) ^ (518 / 1000 : ℝ)) ^ 2 :=
              mul_le_of_le_one_left (sq_nonneg _) (div_le_one_of_le₀ hφ_ge1 hφ_pos.le)
      have hi_c : IntervalIntegrable
          (fun β => ∑ a : ZMod q, ‖S_disc_arc Y q a β - S_near_arc Y q a.val β‖ ^ 2)
          volume (-lowRad Y) (lowRad Y) :=
        (continuous_finsetSum _ fun a _ => hcont_c a).intervalIntegrable (μ := volume) (-lowRad Y) (lowRad Y)
      have hint_c := intervalIntegral.integral_mono_on (by linarith : -lowRad Y ≤ lowRad Y)
        hi_c intervalIntegrable_const hpt_c
      rw [intervalIntegral.integral_const, smul_eq_mul,
        show lowRad Y - -lowRad Y = 2 * lowRad Y by ring] at hint_c
      refine hint_c.trans ?_
      calc
        (2 * lowRad Y) * ((q : ℝ) * ((K_d + 16 * Real.pi) * C_nz * (Y : ℝ) ^ (518 / 1000 : ℝ)) ^ 2)
          ≤ (2 * (8 * (Y : ℝ) ^ (-499 / 1000 : ℝ))) *
              ((q : ℝ) * ((K_d + 16 * Real.pi) ^ 2 * C_nz ^ 2 * (Y : ℝ) ^ (1036 / 1000 : ℝ))) := by
            have hsq : ((K_d + 16 * Real.pi) * C_nz * (Y : ℝ) ^ (518 / 1000 : ℝ)) ^ 2 =
                (K_d + 16 * Real.pi) ^ 2 * C_nz ^ 2 * (Y : ℝ) ^ (1036 / 1000 : ℝ) := by
              rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast hYp.le]; norm_num
            rw [hsq]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR_up (by norm_num)) (by positivity)
        _ = 16 * (K_d + 16 * Real.pi) ^ 2 * C_nz ^ 2 * (q : ℝ) * (Y : ℝ) ^ (537 / 1000 : ℝ) := by
            have : (Y : ℝ) ^ (-499 / 1000 : ℝ) * (Y : ℝ) ^ (1036 / 1000 : ℝ) = (Y : ℝ) ^ (537 / 1000 : ℝ) := by
              rw [← Real.rpow_add hYp]; norm_num
            linear_combination (16 * (K_d + 16 * Real.pi) ^ 2 * C_nz ^ 2 * (q : ℝ)) * this
        _ ≤ (128 / 6 : ℝ) * (K_d + 16 * Real.pi) ^ 2 * C_nz ^ 2 * (q : ℝ) * (Y : ℝ) ^ (1 - 1 / 400 : ℝ) := by
            have hpow : (Y : ℝ) ^ (537 / 1000 : ℝ) ≤ (Y : ℝ) ^ (1 - 1 / 400 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
            have h16 : (16 : ℝ) ≤ 128 / 6 := by norm_num
            have hnn : 0 ≤ (K_d + 16 * Real.pi) ^ 2 * C_nz ^ 2 * (q : ℝ) := by positivity
            calc
              16 * (K_d + 16 * Real.pi) ^ 2 * C_nz ^ 2 * (q : ℝ) * (Y : ℝ) ^ (537 / 1000 : ℝ)
                = 16 * ((K_d + 16 * Real.pi) ^ 2 * C_nz ^ 2 * (q : ℝ)) * (Y : ℝ) ^ (537 / 1000 : ℝ) := by ring
              _ ≤ (128 / 6) * ((K_d + 16 * Real.pi) ^ 2 * C_nz ^ 2 * (q : ℝ)) * (Y : ℝ) ^ (1 - 1 / 400 : ℝ) :=
                  mul_le_mul (mul_le_mul_of_nonneg_right h16 hnn) hpow (by positivity) (by positivity)
              _ = _ := by ring
    -- Combine Pieces A, B, C for fixed `q`
    have hPB_q := hpb q hqm.2
    refine hto_zmod.trans ?_
    calc
      2 * ∑ a : ZMod q, ∫ β in (-lowRad Y)..(lowRad Y),
            ‖primeSeries Y ((a.val : ℝ) / q + β) - S_near_arc Y q a.val β‖ ^ 2
        ≤ 2 * ∑ a : ZMod q,
            (3 * (∫ β in (-lowRad Y)..(lowRad Y),
                  ‖primeSeries Y ((a.val : ℝ) / q + β) - S_lam_arc Y q a β‖ ^ 2) +
             3 * (∫ β in (-lowRad Y)..(lowRad Y),
                  ‖S_lam_arc Y q a β - S_disc_arc Y q a β‖ ^ 2) +
             3 * (∫ β in (-lowRad Y)..(lowRad Y),
                  ‖S_disc_arc Y q a β - S_near_arc Y q a.val β‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hsplit3 a) (by norm_num)
      _ = 6 * (∑ a : ZMod q, ∫ β in (-lowRad Y)..(lowRad Y),
                ‖primeSeries Y ((a.val : ℝ) / q + β) - S_lam_arc Y q a β‖ ^ 2) +
          6 * (∑ a : ZMod q, ∫ β in (-lowRad Y)..(lowRad Y),
                ‖S_lam_arc Y q a β - S_disc_arc Y q a β‖ ^ 2) +
          6 * (∑ a : ZMod q, ∫ β in (-lowRad Y)..(lowRad Y),
                ‖S_disc_arc Y q a β - S_near_arc Y q a.val β‖ ^ 2) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
      _ ≤ 6 * ((128 / 6 : ℝ) * (q : ℝ) * (Y : ℝ) ^ (1 - 1 / 400 : ℝ)) +
          6 * (C_B * (q : ℝ) * (Y : ℝ) ^ (1 - 1 / 400 : ℝ)) +
          6 * ((128 / 6 : ℝ) * (K_d + 16 * Real.pi) ^ 2 * C_nz ^ 2 * (q : ℝ) * (Y : ℝ) ^ (1 - 1 / 400 : ℝ)) := by
          linarith only [hPA, hPB_q, hPC]
      _ = (6 * C_B + 128 + 128 * (K_d + 16 * Real.pi) ^ 2 * C_nz ^ 2) * (q : ℝ) * (Y : ℝ) ^ (1 - 1 / 400 : ℝ) := by
          ring
  -- Step 3: Sum `hq_bound` over `q ∈ Icc 1 (lowQ Y)`!
  refine hcover.trans ?_
  calc
    _ ≤ ∑ q ∈ Finset.Icc 1 (lowQ Y), C_low * (q : ℝ) * (Y : ℝ) ^ (1 - 1 / 400 : ℝ) :=
        Finset.sum_le_sum hq_bound
    _ ≤ ∑ _q ∈ Finset.Icc 1 (lowQ Y), C_low * (lowQ Y : ℝ) * (Y : ℝ) ^ (1 - 1 / 400 : ℝ) :=
        Finset.sum_le_sum fun q hq => by
          have hqle : (q : ℝ) ≤ (lowQ Y : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hq).2
          gcongr
    _ = ((Finset.Icc 1 (lowQ Y)).card : ℝ) * (C_low * (lowQ Y : ℝ) * (Y : ℝ) ^ (1 - 1 / 400 : ℝ)) := by simp
    _ = C_low * ((lowQ Y : ℝ) ^ 2 * (Y : ℝ) ^ (1 - 1 / 400 : ℝ)) := by
        rw [Nat.card_Icc]; simp only [Nat.add_sub_cancel]; ring
    _ ≤ C_low * ((Y : ℝ) ^ (1 / 1000 : ℝ) * (Y : ℝ) ^ (1 - 1 / 400 : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        calc (lowQ Y : ℝ) ^ 2 ≤ ((Y : ℝ) ^ (1 / 2000 : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hQ_le 2
          _ = (Y : ℝ) ^ (1 / 1000 : ℝ) := by rw [← Real.rpow_mul_natCast hYp.le]; norm_num
    _ = C_low * (Y : ℝ) ^ (1 - 3 / 2000 : ℝ) := by
        rw [← Real.rpow_add hYp]; norm_num
    _ ≤ C_low * (Y : ℝ) ^ (1 - 1 / 1000 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)) (by positivity)

set_option maxHeartbeats 800000 in
/-- Masked window Bessel bound for the low-arc remainder `(primeSeries Y)^2 - (S_near_glob Y)^2`. -/
theorem eventually_W_low_diff_window_bessel [GoldbachMajorCutoff] :
    ∃ C_lowW : ℝ, 0 < C_lowW ∧ ∀ᶠ Y : ℕ in atTop, ∀ y : ℕ,
      (∑ m ∈ Finset.Icc y (y + winLen Y),
        ‖maskedCoeff (W_low Y) (fun t => (primeSeries Y t) ^ 2 - (S_near_glob Y t) ^ 2) m‖ ^ 2) ≤
        C_lowW * (winLen Y : ℝ) * (Y : ℝ) ^ (2 - 1 / 2000 : ℝ) := by
  obtain ⟨C_low, hClow, hL2⟩ := eventually_W_low_diff_L2
  let C₁ : ℝ := 2 * C_low + 16 * Real.log 4
  let C_lowW : ℝ := 2 * (1 + 4 * Real.pi) * C₁ ^ 2
  have hlog4pos : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num)
  have hC₁ : 0 < C₁ := by dsimp [C₁]; positivity
  refine ⟨C_lowW, by positivity, ?_⟩
  filter_upwards [hL2, eventually_beaumont_pow_geom,
      eventually_log_le_rpow (c := 2) (a := (1 / 4000 : ℝ)) (by norm_num) (by norm_num),
      eventually_ge_atTop (16 : ℕ)] with Y hL2 hg hlog hY
  intro y
  have hY0 : 0 < Y := by omega
  have hYp : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY0
  have hY1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY0
  have hwin : 0 < winLen Y := hg.2.1
  have hwinR : (0 : ℝ) < (winLen Y : ℝ) := by exact_mod_cast hwin
  let S := primeSeries Y
  let N := S_near_glob Y
  let P : ℝ → ℂ := fun t => (S t) ^ 2 - (N t) ^ 2
  have hS_cont : Continuous S := by
    unfold S primeSeries GoldbachPolynomialMinor205.series GoldbachPolynomialMinor205.wave; fun_prop
  have hN_cont : Continuous N := S_near_glob_continuous hY0
  have hP_cont : Continuous P := (hS_cont.pow 2).sub (hN_cont.pow 2)
  -- Bound global `L¹` norm of `P` on `W_low Y` by elementary AM-GM with weight `w := Y^(1/2000)`!
  let w : ℝ := (Y : ℝ) ^ (1 / 2000 : ℝ)
  have hw_pos : 0 < w := Real.rpow_pos_of_pos hYp _
  have hw_ge1 : 1 ≤ w := Real.one_le_rpow hY1 (by norm_num)
  have hP_pt (u : ℝ) : ‖P u‖ ≤ (w / 2 + 1 / w) * ‖S u - N u‖ ^ 2 + (4 / w) * ‖S u‖ ^ 2 := by
    have hfac : P u = (S u - N u) * (2 * S u - (S u - N u)) := by dsimp [P]; ring
    have hnorm : ‖P u‖ ≤ ‖S u - N u‖ * (2 * ‖S u‖ + ‖S u - N u‖) := by
      rw [hfac, norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      calc ‖2 * S u - (S u - N u)‖ ≤ ‖2 * S u‖ + ‖S u - N u‖ := norm_sub_le _ _
        _ = 2 * ‖S u‖ + ‖S u - N u‖ := by rw [norm_mul, Complex.norm_ofNat]
    have hamgm : ‖S u - N u‖ * (2 * ‖S u‖ + ‖S u - N u‖) ≤
        (w / 2) * ‖S u - N u‖ ^ 2 + (1 / (2 * w)) * (2 * ‖S u‖ + ‖S u - N u‖) ^ 2 := by
      have hsq := sq_nonneg (w * ‖S u - N u‖ - (2 * ‖S u‖ + ‖S u - N u‖))
      have hdiv := div_nonneg hsq (mul_pos two_pos hw_pos).le
      have hid : (w * ‖S u - N u‖ - (2 * ‖S u‖ + ‖S u - N u‖)) ^ 2 / (2 * w) =
          (w / 2) * ‖S u - N u‖ ^ 2 + (1 / (2 * w)) * (2 * ‖S u‖ + ‖S u - N u‖) ^ 2 -
            ‖S u - N u‖ * (2 * ‖S u‖ + ‖S u - N u‖) := by field_simp [hw_pos.ne']; ring
      linarith only [hdiv, hid]
    have haux (a b : ℝ) : (2 * a + b) ^ 2 ≤ 8 * a ^ 2 + 2 * b ^ 2 := by
      nlinarith only [sq_nonneg (2 * a - b)]
    have h2sq : (2 * ‖S u‖ + ‖S u - N u‖) ^ 2 ≤ 8 * ‖S u‖ ^ 2 + 2 * ‖S u - N u‖ ^ 2 :=
      haux ‖S u‖ ‖S u - N u‖
    have hstep := mul_le_mul_of_nonneg_left h2sq (by positivity : (0 : ℝ) ≤ 1 / (2 * w))
    have hrew : (w / 2) * ‖S u - N u‖ ^ 2 + (1 / (2 * w)) * (8 * ‖S u‖ ^ 2 + 2 * ‖S u - N u‖ ^ 2) =
        (w / 2 + 1 / w) * ‖S u - N u‖ ^ 2 + (4 / w) * ‖S u‖ ^ 2 := by field_simp [hw_pos.ne']; ring
    linarith only [hnorm, hamgm, hstep, hrew]
  have hI_tot : (∫ t in (0 : ℝ)..1, (W_low Y).indicator (fun u => ‖P u‖) t) ≤
      C₁ * (Y : ℝ) ^ (1 - 1 / 4000 : ℝ) := by
    have hiP : IntervalIntegrable ((W_low Y).indicator (fun u => ‖P u‖)) volume 0 1 := by
      have hi := hP_cont.norm.intervalIntegrable (μ := volume) 0 1
      exact ⟨hi.1.indicator (W_low_measurable Y), hi.2.indicator (W_low_measurable Y)⟩
    have hiD : IntervalIntegrable ((W_low Y).indicator (fun u => ‖S u - N u‖ ^ 2)) volume 0 1 := by
      have hi := ((hS_cont.sub hN_cont).norm.pow 2).intervalIntegrable (μ := volume) 0 1
      exact ⟨hi.1.indicator (W_low_measurable Y), hi.2.indicator (W_low_measurable Y)⟩
    have hiS : IntervalIntegrable ((W_low Y).indicator (fun u => ‖S u‖ ^ 2)) volume 0 1 := by
      have hi := (hS_cont.norm.pow 2).intervalIntegrable (μ := volume) 0 1
      exact ⟨hi.1.indicator (W_low_measurable Y), hi.2.indicator (W_low_measurable Y)⟩
    have hpt_ind (u : ℝ) : (W_low Y).indicator (fun t => ‖P t‖) u ≤
        (w / 2 + 1 / w) * (W_low Y).indicator (fun t => ‖S t - N t‖ ^ 2) u +
        (4 / w) * (W_low Y).indicator (fun t => ‖S t‖ ^ 2) u := by
      by_cases hu : u ∈ W_low Y
      · simp only [Set.indicator_of_mem hu]; exact hP_pt u
      · simp [hu]
    have hmono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hiP
      ((hiD.const_mul (w / 2 + 1 / w)).add (hiS.const_mul (4 / w))) (fun u _ => hpt_ind u)
    rw [intervalIntegral.integral_add (hiD.const_mul _) (hiS.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
    have hS_int : (∫ t in (0 : ℝ)..1, (W_low Y).indicator (fun u => ‖S u‖ ^ 2) t) ≤
        4 * Real.log 4 * (Y : ℝ) ^ (1 + 1 / 4000 : ℝ) := by
      have h1 := GoldbachBeaumontHigh.masked_cell_le (W_low Y) (W_low_measurable Y) S hS_cont 0 1 (by norm_num)
      have h2 : (∫ t in (0 : ℝ)..1, ‖S t‖ ^ 2) ≤ Real.log 4 * (4 * (Y : ℝ)) * Real.log (4 * (Y : ℝ)) := by
        simpa only [Nat.cast_mul, Nat.cast_ofNat] using primeSeries_L2_le Y
      have hlog4Y : Real.log (4 * (Y : ℝ)) ≤ (Y : ℝ) ^ (1 / 4000 : ℝ) := by
        rw [Real.log_mul (by norm_num) hYp.ne']
        have h4le : Real.log 4 ≤ Real.log (Y : ℝ) :=
          Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 4 ≤ Y))
        linarith
      refine (h1.trans h2).trans ?_
      calc Real.log 4 * (4 * (Y : ℝ)) * Real.log (4 * (Y : ℝ))
          ≤ Real.log 4 * (4 * (Y : ℝ)) * (Y : ℝ) ^ (1 / 4000 : ℝ) :=
            mul_le_mul_of_nonneg_left hlog4Y (by positivity)
        _ = 4 * Real.log 4 * ((Y : ℝ) * (Y : ℝ) ^ (1 / 4000 : ℝ)) := by ring
        _ = 4 * Real.log 4 * (Y : ℝ) ^ (1 + 1 / 4000 : ℝ) := by
            conv_lhs => rhs; lhs; rw [← Real.rpow_one (Y : ℝ)]
            rw [← Real.rpow_add hYp]
    have hcoeff1 : w / 2 + 1 / w ≤ 2 * w := by
      have : 1 / w ≤ w := (div_le_one_of_le₀ hw_ge1 hw_pos.le).trans hw_ge1
      linarith
    have ht1 : (w / 2 + 1 / w) * (∫ t in (0 : ℝ)..1, (W_low Y).indicator (fun u => ‖S u - N u‖ ^ 2) t) ≤
        (2 * C_low) * (Y : ℝ) ^ (1 - 1 / 4000 : ℝ) := by
      have h1 := mul_le_mul hcoeff1 hL2
        (intervalIntegral.integral_nonneg (by norm_num) fun _ _ => Set.indicator_nonneg (fun _ _ => sq_nonneg _) _)
        (by positivity)
      refine h1.trans ?_
      calc (2 * w) * (C_low * (Y : ℝ) ^ (1 - 1 / 1000 : ℝ))
          = (2 * C_low) * ((Y : ℝ) ^ (1 / 2000 : ℝ) * (Y : ℝ) ^ (1 - 1 / 1000 : ℝ)) := by dsimp [w]; ring
        _ = (2 * C_low) * (Y : ℝ) ^ (1 - 1 / 2000 : ℝ) := by rw [← Real.rpow_add hYp]; norm_num
        _ ≤ (2 * C_low) * (Y : ℝ) ^ (1 - 1 / 4000 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)) (by positivity)
    have ht2 : (4 / w) * (∫ t in (0 : ℝ)..1, (W_low Y).indicator (fun u => ‖S u‖ ^ 2) t) ≤
        (16 * Real.log 4) * (Y : ℝ) ^ (1 - 1 / 4000 : ℝ) := by
      refine (mul_le_mul_of_nonneg_left hS_int (by positivity)).trans_eq ?_
      have hdiv : (Y : ℝ) ^ (1 + 1 / 4000 : ℝ) / (Y : ℝ) ^ (1 / 2000 : ℝ) = (Y : ℝ) ^ (1 - 1 / 4000 : ℝ) := by
        rw [← Real.rpow_sub hYp]; norm_num
      dsimp [w]; rw [div_mul_eq_mul_div, show 4 * (4 * Real.log 4 * (Y : ℝ) ^ (1 + 1 / 4000 : ℝ)) =
        (16 * Real.log 4) * (Y : ℝ) ^ (1 + 1 / 4000 : ℝ) by ring, mul_div_assoc, hdiv]
    calc
      (∫ t in (0 : ℝ)..1, (W_low Y).indicator (fun u => ‖P u‖) t)
        ≤ (w / 2 + 1 / w) * (∫ t in (0 : ℝ)..1, (W_low Y).indicator (fun u => ‖S u - N u‖ ^ 2) t) +
          (4 / w) * (∫ t in (0 : ℝ)..1, (W_low Y).indicator (fun u => ‖S u‖ ^ 2) t) := hmono
      _ ≤ (2 * C_low) * (Y : ℝ) ^ (1 - 1 / 4000 : ℝ) +
          (16 * Real.log 4) * (Y : ℝ) ^ (1 - 1 / 4000 : ℝ) := add_le_add ht1 ht2
      _ = C₁ * (Y : ℝ) ^ (1 - 1 / 4000 : ℝ) := by dsimp [C₁]; ring
  let E : ℝ := C₁ * (Y : ℝ) ^ (1 - 1 / 4000 : ℝ)
  have hE : 0 < E := by dsimp [E]; positivity
  have hloc : ∀ j < winLen Y,
      (∫ t in ((j : ℝ) / (winLen Y : ℝ))..(((j : ℝ) + 1) / (winLen Y : ℝ)),
        (W_low Y).indicator (fun u => ‖P u‖) t) ≤ E := by
    intro j hj
    have h0le : (0 : ℝ) ≤ (j : ℝ) / (winLen Y : ℝ) := by positivity
    have hle1 : (j : ℝ) / (winLen Y : ℝ) ≤ ((j : ℝ) + 1) / (winLen Y : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hwinR.le
    have hle2 : ((j : ℝ) + 1) / (winLen Y : ℝ) ≤ 1 := by
      rw [div_le_one hwinR]
      exact_mod_cast (show j + 1 ≤ winLen Y by omega)
    have hiP : IntervalIntegrable ((W_low Y).indicator (fun u => ‖P u‖)) volume 0 1 := by
      have hi := hP_cont.norm.intervalIntegrable (μ := volume) 0 1
      exact ⟨hi.1.indicator (W_low_measurable Y), hi.2.indicator (W_low_measurable Y)⟩
    exact (intervalIntegral.integral_mono_interval h0le hle1 hle2
      (Filter.Eventually.of_forall fun _ => Set.indicator_nonneg (fun _ _ => norm_nonneg _) _) hiP).trans hI_tot
  have hbess := masked_window_bessel (winLen Y) y hwin (W_low Y) (W_low_measurable Y) P hP_cont E hE hloc
  calc
    _ ≤ (2 * (1 + 4 * Real.pi) * (winLen Y : ℝ) * E) * E :=
        hbess.trans (mul_le_mul_of_nonneg_left hI_tot (by positivity))
    _ = C_lowW * (winLen Y : ℝ) * (Y : ℝ) ^ (2 - 1 / 2000 : ℝ) := by
        dsimp [E, C_lowW]
        have : ((Y : ℝ) ^ (1 - 1 / 4000 : ℝ)) * ((Y : ℝ) ^ (1 - 1 / 4000 : ℝ)) =
            (Y : ℝ) ^ (2 - 1 / 2000 : ℝ) := by
          rw [← Real.rpow_add hYp]; norm_num
        linear_combination (2 * (1 + 4 * Real.pi) * (winLen Y : ℝ) * C₁ ^ 2) * this

end Part4B

/-! ### Part 5: Endgame assembly for `Task5f859b375754df9a135c4965` -/

section Part5

open GoldbachWeightedException GoldbachSignedPairs GoldbachBeaumontLocalBessel

/-- Single short-window (`Icc y (y + √Y) ⊆ centralWindow Y`) power-saving Goldbach exception bound. -/
theorem eventually_single_window_exceptions :
    ∃ C_win δ_win : ℝ, 0 < C_win ∧ 0 < δ_win ∧ δ_win < 1 ∧
      ∀ᶠ Y : ℕ in atTop, ∀ y : ℕ,
        (Finset.Icc y (y + winLen Y) ⊆ GoldbachCenterWindows.centralWindow Y) →
        (((Finset.Icc y (y + winLen Y)).filter (fun m =>
          Even m ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = m)).card : ℝ) ≤
          C_win * (winLen Y : ℝ) * (Y : ℝ) ^ (-δ_win) := by
  obtain ⟨C, L_gap, H_div, D, c, hHdiv, hD, hc, hMaj⟩ := short_major_floor_and_bad_count
  letI : GoldbachMajorCutoff := C
  obtain ⟨C_hiW, hChiW, hHiW⟩ := eventually_W_high_window_bessel
  obtain ⟨C_lowW, hClowW, hLowW⟩ := eventually_W_low_diff_window_bessel
  have hSnear := eventually_W_low_S_near_sq_pointwise
  let δ_win : ℝ := 1 / 250000
  let C_win : ℝ := 2 * D + 9 * C_hiW / c ^ 2 + 9 * C_lowW / c ^ 2
  refine ⟨C_win, δ_win, by positivity, by norm_num [δ_win], by norm_num [δ_win], ?_⟩
  filter_upwards [hMaj, hHiW, hLowW, hSnear,
      eventually_pow_le_rpow (c := 3 / c) (a := (98 / 100 : ℝ)) (b := (1 : ℝ)) (by positivity) (by norm_num),
      eventually_ge_atTop (16 : ℕ)] with Y hMajY hHiWY hLowWY hSnearY hdom hY
  intro y hsub_cw
  have hY0 : 0 < Y := by omega
  have hYp : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY0
  have hY1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY0
  have hwin_lo : (1 / 2 : ℝ) * (Y : ℝ) ^ (1 / 2 : ℝ) ≤ (winLen Y : ℝ) := by
    have hr : (Y : ℝ) ^ (1 / 2 : ℝ) < (winLen Y : ℝ) + 1 := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.sqrt_lt' (by positivity)).mpr (by exact_mod_cast Nat.lt_succ_sqrt' Y)
    have hY4 : (4 : ℝ) ≤ (Y : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.le_sqrt_of_sq_le (by exact_mod_cast (by omega : 16 ≤ Y))
    linarith
  have hsn_le : (Y : ℝ) ^ (98 / 100 : ℝ) ≤ (c / 3) * (Y : ℝ) := by
    have h1 : (3 / c) * (Y : ℝ) ^ (98 / 100 : ℝ) ≤ (Y : ℝ) := by
      simpa only [Real.rpow_one] using hdom
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ c / 3)
    have hid : (c / 3) * ((3 / c) * (Y : ℝ) ^ (98 / 100 : ℝ)) = (Y : ℝ) ^ (98 / 100 : ℝ) := by
      field_simp [hc.ne']
    linarith only [hmul, hid]
  let I := Finset.Icc y (y + winLen Y)
  let E_all := I.filter (fun m => Even m ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = m)
  let E_bad := I.filter (fun m =>
    (Y : ℝ) ^ (81 / 400 : ℝ) < (classModulus (@cappedGlobalModes C Y L_gap) globalLevel H_div m : ℝ))
  let E_hi := I.filter (fun m =>
    (c / 3) * (Y : ℝ) ≤ ‖maskedCoeff (W_high Y) (fun t => (primeSeries Y t) ^ 2) m‖)
  let E_lo := I.filter (fun m =>
    (c / 3) * (Y : ℝ) ≤ ‖maskedCoeff (W_low Y) (fun t => (primeSeries Y t) ^ 2 - (S_near_glob Y t) ^ 2) m‖)
  have hS_cont : Continuous (primeSeries Y) := by
    unfold primeSeries GoldbachPolynomialMinor205.series GoldbachPolynomialMinor205.wave; fun_prop
  have hN_cont : Continuous (S_near_glob Y) := S_near_glob_continuous hY0
  have hcov : E_all ⊆ E_bad ∪ E_hi ∪ E_lo := by
    intro m hm
    obtain ⟨hmI, hmEven, hmNoRep⟩ := Finset.mem_filter.mp hm
    by_cases hbad : (Y : ℝ) ^ (81 / 400 : ℝ) <
        (classModulus (@cappedGlobalModes C Y L_gap) globalLevel H_div m : ℝ)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmI, hbad⟩))
    · have hgood := le_of_not_gt hbad
      have hmCW : m ∈ GoldbachCenterWindows.centralWindow Y := hsub_cw hmI
      have hmaj_re : c * (Y : ℝ) ≤ (majorCoefficient Y m).re := hMajY.2 m hmCW hmEven hgood
      have hmaj_norm : c * (Y : ℝ) ≤ ‖majorCoefficient Y m‖ := hmaj_re.trans (Complex.re_le_norm _)
      have hrep0 : GoldbachPolynomialMinor205.representations m = 0 := by
        unfold GoldbachPolynomialMinor205.representations
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro p hp
        obtain ⟨hpr, hpp, hqp⟩ := Finset.mem_filter.mp hp
        have hple : p ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hpr)
        exact hmNoRep ⟨p, m - p, hpp, hqp, by omega⟩
      have hcan := coefficients_cancel (X := Y) hrep0
      have hmin_norm : c * (Y : ℝ) ≤ ‖minorCoefficient Y m‖ := by
        have heq : minorCoefficient Y m = -majorCoefficient Y m := eq_neg_of_add_eq_zero_right hcan
        rw [heq, norm_neg]; exact hmaj_norm
      have hm4Y : m ≤ 4 * Y := by
        have := GoldbachCenterWindows.mem_centralWindow.mp hmCW; omega
      have hlow_split : maskedCoeff (W_low Y) (fun t => (primeSeries Y t) ^ 2) m =
          maskedCoeff (W_low Y) (fun t => (primeSeries Y t) ^ 2 - (S_near_glob Y t) ^ 2) m +
          maskedCoeff (W_low Y) (fun t => (S_near_glob Y t) ^ 2) m := by
        unfold maskedCoeff
        have hw_cont : Continuous (fun u : ℝ => (starRingEnd ℂ) (GoldbachBeaumontSampling.wave m u)) := by
          unfold GoldbachBeaumontSampling.wave; fun_prop
        have hi1 : IntervalIntegrable ((W_low Y).indicator (fun u =>
            ((primeSeries Y u) ^ 2 - (S_near_glob Y u) ^ 2) *
              (starRingEnd ℂ) (GoldbachBeaumontSampling.wave m u))) volume 0 1 := by
          have hi := (((hS_cont.pow 2).sub (hN_cont.pow 2)).mul hw_cont).intervalIntegrable (μ := volume) 0 1
          exact ⟨hi.1.indicator (W_low_measurable Y), hi.2.indicator (W_low_measurable Y)⟩
        have hi2 : IntervalIntegrable ((W_low Y).indicator (fun u =>
            (S_near_glob Y u) ^ 2 *
              (starRingEnd ℂ) (GoldbachBeaumontSampling.wave m u))) volume 0 1 := by
          have hi := ((hN_cont.pow 2).mul hw_cont).intervalIntegrable (μ := volume) 0 1
          exact ⟨hi.1.indicator (W_low_measurable Y), hi.2.indicator (W_low_measurable Y)⟩
        rw [← intervalIntegral.integral_add hi1 hi2]
        refine intervalIntegral.integral_congr fun u _ => ?_
        by_cases hu : u ∈ W_low Y
        · simp only [Set.indicator_of_mem hu]; ring
        · simp [hu]
      have htri : ‖minorCoefficient Y m‖ ≤
          ‖maskedCoeff (W_high Y) (fun t => (primeSeries Y t) ^ 2) m‖ +
          ‖maskedCoeff (W_low Y) (fun t => (primeSeries Y t) ^ 2 - (S_near_glob Y t) ^ 2) m‖ +
          ‖maskedCoeff (W_low Y) (fun t => (S_near_glob Y t) ^ 2) m‖ := by
        rw [minorCoefficient_split, hlow_split]
        have h1 := norm_add_le
          (maskedCoeff (W_low Y) (fun t => (primeSeries Y t) ^ 2 - (S_near_glob Y t) ^ 2) m +
           maskedCoeff (W_low Y) (fun t => (S_near_glob Y t) ^ 2) m)
          (maskedCoeff (W_high Y) (fun t => (primeSeries Y t) ^ 2) m)
        have h2 := norm_add_le
          (maskedCoeff (W_low Y) (fun t => (primeSeries Y t) ^ 2 - (S_near_glob Y t) ^ 2) m)
          (maskedCoeff (W_low Y) (fun t => (S_near_glob Y t) ^ 2) m)
        linarith only [h1, h2]
      have hsn := (hSnearY m hm4Y).trans hsn_le
      by_cases hhi : (c / 3) * (Y : ℝ) ≤ ‖maskedCoeff (W_high Y) (fun t => (primeSeries Y t) ^ 2) m‖
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmI, hhi⟩))
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmI, ?_⟩)
        linarith only [hmin_norm, htri, hsn, not_le.mp hhi]
  have hcard_sum : (E_all.card : ℝ) ≤ (E_bad.card : ℝ) + (E_hi.card : ℝ) + (E_lo.card : ℝ) := by
    have hnat : E_all.card ≤ E_bad.card + E_hi.card + E_lo.card :=
      (Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    exact_mod_cast hnat
  have hB1 : (E_bad.card : ℝ) ≤ (2 * D) * (winLen Y : ℝ) * (Y : ℝ) ^ (-δ_win) := by
    have h1 : (E_bad.card : ℝ) ≤ D * (Y : ℝ) ^ (119 / 400 : ℝ) := hMajY.1 y
    refine h1.trans ?_
    have hpow : (Y : ℝ) ^ (119 / 400 : ℝ) ≤ (Y : ℝ) ^ (1 / 2 : ℝ) * (Y : ℝ) ^ (-δ_win) := by
      rw [← Real.rpow_add hYp]
      exact Real.rpow_le_rpow_of_exponent_le hY1 (by unfold δ_win; norm_num)
    calc D * (Y : ℝ) ^ (119 / 400 : ℝ)
        ≤ D * ((Y : ℝ) ^ (1 / 2 : ℝ) * (Y : ℝ) ^ (-δ_win)) := mul_le_mul_of_nonneg_left hpow hD.le
      _ = (2 * D) * ((1 / 2 : ℝ) * (Y : ℝ) ^ (1 / 2 : ℝ)) * (Y : ℝ) ^ (-δ_win) := by ring
      _ ≤ (2 * D) * (winLen Y : ℝ) * (Y : ℝ) ^ (-δ_win) := by gcongr
  have hB2 : (E_hi.card : ℝ) ≤ (9 * C_hiW / c ^ 2) * (winLen Y : ℝ) * (Y : ℝ) ^ (-δ_win) := by
    have hmarkov : ((c / 3) * (Y : ℝ)) ^ 2 * (E_hi.card : ℝ) ≤
        ∑ m ∈ I, ‖maskedCoeff (W_high Y) (fun t => (primeSeries Y t) ^ 2) m‖ ^ 2 := by
      calc ((c / 3) * (Y : ℝ)) ^ 2 * (E_hi.card : ℝ)
          = ∑ _m ∈ E_hi, ((c / 3) * (Y : ℝ)) ^ 2 := by simp [mul_comm]
        _ ≤ ∑ m ∈ E_hi, ‖maskedCoeff (W_high Y) (fun t => (primeSeries Y t) ^ 2) m‖ ^ 2 :=
            Finset.sum_le_sum fun m hm =>
              pow_le_pow_left₀ (by positivity) (Finset.mem_filter.mp hm).2 2
        _ ≤ ∑ m ∈ I, ‖maskedCoeff (W_high Y) (fun t => (primeSeries Y t) ^ 2) m‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    have h2 := hmarkov.trans (hHiWY y)
    have hpos : (0 : ℝ) < ((c / 3) * (Y : ℝ)) ^ 2 := by positivity
    rw [← le_div_iff₀' hpos] at h2
    refine h2.trans_eq ?_
    have hdiv : (Y : ℝ) ^ (2 - 1 / 250000 : ℝ) / (Y : ℝ) ^ 2 = (Y : ℝ) ^ (-δ_win) := by
      rw [← Real.rpow_ofNat (Y : ℝ) 2, ← Real.rpow_sub hYp]; unfold δ_win; norm_num
    have hrew : C_hiW * (winLen Y : ℝ) * (Y : ℝ) ^ (2 - 1 / 250000 : ℝ) / ((c / 3) * (Y : ℝ)) ^ 2 =
        (9 * C_hiW / c ^ 2) * (winLen Y : ℝ) * ((Y : ℝ) ^ (2 - 1 / 250000 : ℝ) / (Y : ℝ) ^ 2) := by
      field_simp [hc.ne', hYp.ne']; ring
    rw [hrew, hdiv]
  have hB3 : (E_lo.card : ℝ) ≤ (9 * C_lowW / c ^ 2) * (winLen Y : ℝ) * (Y : ℝ) ^ (-δ_win) := by
    have hmarkov : ((c / 3) * (Y : ℝ)) ^ 2 * (E_lo.card : ℝ) ≤
        ∑ m ∈ I, ‖maskedCoeff (W_low Y) (fun t => (primeSeries Y t) ^ 2 - (S_near_glob Y t) ^ 2) m‖ ^ 2 := by
      calc ((c / 3) * (Y : ℝ)) ^ 2 * (E_lo.card : ℝ)
          = ∑ _m ∈ E_lo, ((c / 3) * (Y : ℝ)) ^ 2 := by simp [mul_comm]
        _ ≤ ∑ m ∈ E_lo, ‖maskedCoeff (W_low Y) (fun t => (primeSeries Y t) ^ 2 - (S_near_glob Y t) ^ 2) m‖ ^ 2 :=
            Finset.sum_le_sum fun m hm =>
              pow_le_pow_left₀ (by positivity) (Finset.mem_filter.mp hm).2 2
        _ ≤ ∑ m ∈ I, ‖maskedCoeff (W_low Y) (fun t => (primeSeries Y t) ^ 2 - (S_near_glob Y t) ^ 2) m‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    have h2 := hmarkov.trans (hLowWY y)
    have hpos : (0 : ℝ) < ((c / 3) * (Y : ℝ)) ^ 2 := by positivity
    rw [← le_div_iff₀' hpos] at h2
    refine h2.trans ?_
    have hdiv : (Y : ℝ) ^ (2 - 1 / 2000 : ℝ) / (Y : ℝ) ^ 2 ≤ (Y : ℝ) ^ (-δ_win) := by
      rw [← Real.rpow_ofNat (Y : ℝ) 2, ← Real.rpow_sub hYp]
      exact Real.rpow_le_rpow_of_exponent_le hY1 (by unfold δ_win; norm_num)
    have hrew : C_lowW * (winLen Y : ℝ) * (Y : ℝ) ^ (2 - 1 / 2000 : ℝ) / ((c / 3) * (Y : ℝ)) ^ 2 =
        (9 * C_lowW / c ^ 2) * (winLen Y : ℝ) * ((Y : ℝ) ^ (2 - 1 / 2000 : ℝ) / (Y : ℝ) ^ 2) := by
      field_simp [hc.ne', hYp.ne']; ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_left hdiv (by positivity)
  calc
    (E_all.card : ℝ) ≤ (E_bad.card : ℝ) + (E_hi.card : ℝ) + (E_lo.card : ℝ) := hcard_sum
    _ ≤ (2 * D) * (winLen Y : ℝ) * (Y : ℝ) ^ (-δ_win) +
        (9 * C_hiW / c ^ 2) * (winLen Y : ℝ) * (Y : ℝ) ^ (-δ_win) +
        (9 * C_lowW / c ^ 2) * (winLen Y : ℝ) * (Y : ℝ) ^ (-δ_win) := by linarith only [hB1, hB2, hB3]
    _ = C_win * (winLen Y : ℝ) * (Y : ℝ) ^ (-δ_win) := by dsimp [C_win]; ring

/-- Short-window regime (`√X ≤ H < X^(9/10)`): cover `Icc (X - H) X` inside `centralWindow (X / 3)`. -/
theorem short_window_exceptions_Icc :
    ∃ C_s δ_s : ℝ, 0 < C_s ∧ 0 < δ_s ∧ δ_s < 1 ∧ ∃ T_s : ℕ, ∀ X H : ℕ,
      T_s ≤ X → H ≤ X → (X : ℝ) ≤ (H : ℝ) ^ 2 → (H : ℝ) < (X : ℝ) ^ (9 / 10 : ℝ) →
      (((Finset.Icc (X - H) X).filter (fun n =>
        Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n)).card : ℝ) ≤
        C_s * (H : ℝ) ^ (1 - δ_s) := by
  obtain ⟨C_win, δ_win, hCw, hδ0, hδ1, hWin⟩ := eventually_single_window_exceptions
  obtain ⟨Y₀, hY₀⟩ := Filter.eventually_atTop.mp hWin
  obtain ⟨X_dom, hXdom⟩ := Filter.eventually_atTop.mp
    (eventually_pow_le_rpow (c := 100) (a := (9 / 10 : ℝ)) (b := (1 : ℝ)) (by norm_num) (by norm_num))
  let T_s : ℕ := max (max (3 * Y₀ + 1000) X_dom) 100000
  let C_s : ℝ := 2 * C_win * (4 : ℝ) ^ δ_win
  refine ⟨C_s, δ_win, by positivity, hδ0, hδ1, T_s, ?_⟩
  intro X H hX hHX hXleH2 hHlt
  have hY_ge : Y₀ ≤ X / 3 := by dsimp [T_s] at hX; omega
  let Y : ℕ := X / 3
  have hX100 : 100 * (H : ℝ) ≤ (X : ℝ) := by
    have h1 := hXdom X (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX)
    simp only [Real.rpow_one] at h1
    linarith
  have hH_le_100 : 100 * H ≤ X := by exact_mod_cast hX100
  have hW_pos : 0 < winLen Y := Nat.sqrt_pos.mpr (by dsimp [Y, T_s] at *; omega)
  have hW_le_H : winLen Y ≤ H := by
    have hsq : winLen Y ≤ Nat.sqrt X := Nat.sqrt_le_sqrt (Nat.div_le_self X 3)
    have hXleH2_nat : X ≤ H ^ 2 := by exact_mod_cast hXleH2
    have hsqrt_le : Nat.sqrt X ≤ H := by
      by_contra hlt
      push Not at hlt
      have h1 : (H + 1) * (H + 1) ≤ Nat.sqrt X * Nat.sqrt X := Nat.mul_le_mul hlt hlt
      have h2 : Nat.sqrt X * Nat.sqrt X ≤ X := Nat.sqrt_le X
      nlinarith
    exact hsq.trans hsqrt_le
  have hW_le_100 : 100 * winLen Y ≤ X := by
    have hsq : winLen Y * winLen Y ≤ Y := Nat.sqrt_le Y
    have : 10000 * (winLen Y * winLen Y) ≤ X * X := by
      dsimp [Y, T_s] at *; nlinarith
    nlinarith
  let P (n : ℕ) : Prop := Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n
  let k : ℕ := H / winLen Y + 1
  let y_of (j : ℕ) : ℕ := (X - H) + j * winLen Y
  have hcover : (Finset.Icc (X - H) X).filter P ⊆
      (Finset.range k).biUnion (fun j => (Finset.Icc (y_of j) (y_of j + winLen Y)).filter P) := by
    intro n hn
    obtain ⟨hnI, hPn⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn_lo, hn_hi⟩ := Finset.mem_Icc.mp hnI
    rw [Finset.mem_biUnion]
    let j := (n - (X - H)) / winLen Y
    have hj_lt : j < k := by
      have h1 : n - (X - H) ≤ H := by omega
      have h2 : j ≤ H / winLen Y := Nat.div_le_div_right h1
      dsimp [k]; omega
    refine ⟨j, Finset.mem_range.mpr hj_lt, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, hPn⟩⟩
    · have := Nat.div_mul_le_self (n - (X - H)) (winLen Y)
      dsimp [y_of, j]; omega
    · have hlt := Nat.lt_mul_div_succ (n - (X - H)) hW_pos
      rw [Nat.mul_comm] at hlt
      dsimp [y_of, j]
      rw [Nat.add_mul, one_mul] at hlt
      omega
  have hsub_cw (j : ℕ) (hj : j ∈ Finset.range k) :
      Finset.Icc (y_of j) (y_of j + winLen Y) ⊆ GoldbachCenterWindows.centralWindow Y := by
    intro m hm
    obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
    simp only [GoldbachCenterWindows.centralWindow, Finset.mem_filter, Finset.mem_Icc]
    have hjle : j ≤ H / winLen Y := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hjmul : j * winLen Y ≤ H := (Nat.mul_le_mul_right _ hjle).trans (Nat.div_mul_le_self H (winLen Y))
    dsimp [y_of, Y, T_s] at *; omega
  have hcard_le : (((Finset.Icc (X - H) X).filter P).card : ℝ) ≤
      ∑ j ∈ Finset.range k, (((Finset.Icc (y_of j) (y_of j + winLen Y)).filter P).card : ℝ) := by
    have hnat := (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    exact_mod_cast hnat
  have hkW : (k : ℝ) * (winLen Y : ℝ) ≤ 2 * (H : ℝ) := by
    have hnat : k * winLen Y ≤ 2 * H := by
      dsimp [k]; rw [Nat.add_mul, one_mul]
      have := Nat.div_mul_le_self H (winLen Y)
      omega
    exact_mod_cast hnat
  have hYp : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by dsimp [Y, T_s] at *; omega : 0 < Y)
  have hHp : (0 : ℝ) < (H : ℝ) := by
    have h1 : 0 < H := by
      have : 0 < X := by dsimp [T_s] at *; omega
      have hXleH2_nat : X ≤ H ^ 2 := by exact_mod_cast hXleH2
      by_contra h0; push Not at h0
      have hH0 : H = 0 := by omega
      subst hH0; simp at hXleH2_nat; omega
    exact_mod_cast h1
  have hY_pow : (Y : ℝ) ^ (-δ_win) ≤ (4 : ℝ) ^ δ_win * (H : ℝ) ^ (-δ_win) := by
    have hXle4Y : (X : ℝ) ≤ 4 * (Y : ℝ) := by exact_mod_cast (by dsimp [Y, T_s] at *; omega : X ≤ 4 * Y)
    have hHle4Y : (H : ℝ) ≤ 4 * (Y : ℝ) := (Nat.cast_le.mpr hHX).trans hXle4Y
    have h1 : (4 * (Y : ℝ)) ^ (-δ_win) ≤ (H : ℝ) ^ (-δ_win) :=
      Real.rpow_le_rpow_of_nonpos hHp hHle4Y (by linarith)
    rw [Real.mul_rpow (by norm_num) hYp.le] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 4) δ_win)
    have hid : (4 : ℝ) ^ δ_win * ((4 : ℝ) ^ (-δ_win) * (Y : ℝ) ^ (-δ_win)) = (Y : ℝ) ^ (-δ_win) := by
      rw [← mul_assoc, ← Real.rpow_add (by norm_num)]; norm_num
    linarith only [hmul, hid]
  calc
    (((Finset.Icc (X - H) X).filter P).card : ℝ)
      ≤ ∑ j ∈ Finset.range k, (((Finset.Icc (y_of j) (y_of j + winLen Y)).filter P).card : ℝ) := hcard_le
    _ ≤ ∑ _j ∈ Finset.range k, (C_win * (winLen Y : ℝ) * (Y : ℝ) ^ (-δ_win)) :=
        Finset.sum_le_sum fun j hj => hY₀ Y hY_ge (y_of j) (hsub_cw j hj)
    _ = C_win * ((k : ℝ) * (winLen Y : ℝ)) * (Y : ℝ) ^ (-δ_win) := by simp; ring
    _ ≤ C_win * (2 * (H : ℝ)) * ((4 : ℝ) ^ δ_win * (H : ℝ) ^ (-δ_win)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hkW hCw.le) hY_pow (by positivity) (by positivity)
    _ = C_s * ((H : ℝ) * (H : ℝ) ^ (-δ_win)) := by dsimp [C_s]; ring
    _ = C_s * (H : ℝ) ^ (1 - δ_win) := by
        congr 1
        conv_lhs => lhs; rw [← Real.rpow_one (H : ℝ)]
        rw [← Real.rpow_add hHp, sub_eq_add_neg]

/-- Global Goldbach exception bound `E([0, X]) ≤ C_all * X^(4/5)` from `BinaryShiftExceptionUnion`. -/
theorem all_exceptions_Icc_zero_le :
    ∃ C_all : ℝ, 0 < C_all ∧ ∀ X : ℕ, 1 ≤ X →
      (((Finset.Icc 0 X).filter (fun n =>
        Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n)).card : ℝ) ≤
        C_all * (X : ℝ) ^ (4 / 5 : ℝ) := by
  obtain ⟨X₀, hBin⟩ := Conjectures.Goldbach.BinaryShiftExceptionUnion
  let M₀ : ℕ := max X₀ 4
  have hM0_ge4 : 4 ≤ M₀ := le_max_right _ _
  have hM0_geX0 : X₀ ≤ M₀ := le_max_left _ _
  let P (n : ℕ) : Prop := Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n
  -- Single dyadic block bound from `BinaryShiftExceptionUnion` at `e = 1`
  have hdyad (M : ℕ) (hM : M₀ ≤ M) :
      (((Finset.Ico (M - 2) (2 * M - 2)).filter P).card : ℝ) ≤ (M : ℝ) ^ (4 / 5 : ℝ) := by
    have hM4 : 4 ≤ M := hM0_ge4.trans hM
    have hbin := hBin M (hM0_geX0.trans hM)
    let L := Nat.log 2 M / 2
    have hL1 : 1 ≤ L := by
      have : 2 ≤ Nat.log 2 M := Nat.le_log_of_pow_le (by norm_num) (by omega : 2 ^ 2 ≤ M)
      dsimp [L]; omega
    let G := fun m : ℕ => ((Finset.range (m + 1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (m - p))).card
    let E := (Finset.Ico M (2 * M)).filter (fun n => Even n ∧ 0 < ((Finset.Icc 1 L).filter (fun e => G (n - 2 ^ e) = 0)).card)
    have hinj : ((Finset.Ico (M - 2) (2 * M - 2)).filter P).card ≤ E.card := by
      refine Finset.card_le_card_of_injOn (fun m => m + 2) ?_ (fun _ _ _ _ h => by dsimp only at h; omega)
      intro m hm
      dsimp only
      obtain ⟨hmI, hmEven, hmNo⟩ := Finset.mem_filter.mp hm
      obtain ⟨hm1, hm2⟩ := Finset.mem_Ico.mp hmI
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr (by omega), ?_, ?_⟩
      · obtain ⟨k, hk⟩ := hmEven; exact ⟨k + 1, by omega⟩
      · refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hL1⟩, ?_⟩⟩
        rw [show m + 2 - 2 ^ 1 = m by omega]
        dsimp [G]
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro p hp
        obtain ⟨hpr, hpp, hqp⟩ := Finset.mem_filter.mp hp
        have hple : p ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hpr)
        exact hmNo ⟨p, m - p, hpp, hqp, by omega⟩
    have hpow5 : (((Finset.Ico (M - 2) (2 * M - 2)).filter P).card : ℝ) ^ (5 : ℕ) ≤ (M : ℝ) ^ (4 : ℕ) := by
      have hnat : ((Finset.Ico (M - 2) (2 * M - 2)).filter P).card ^ 5 ≤ M ^ 4 :=
        (Nat.pow_le_pow_left hinj 5).trans hbin
      exact_mod_cast hnat
    have hr : (((Finset.Ico (M - 2) (2 * M - 2)).filter P).card : ℝ) =
        ((((Finset.Ico (M - 2) (2 * M - 2)).filter P).card : ℝ) ^ (5 : ℕ)) ^ (1 / 5 : ℝ) := by
      rw [← Real.rpow_natCast_mul (Nat.cast_nonneg _)]; norm_num
    rw [hr]
    calc _ ≤ ((M : ℝ) ^ (4 : ℕ)) ^ (1 / 5 : ℝ) := Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg _) 5) hpow5 (by norm_num)
      _ = (M : ℝ) ^ (4 / 5 : ℝ) := by rw [← Real.rpow_natCast_mul (Nat.cast_nonneg _)]; norm_num
  let r : ℝ := (2 : ℝ) ^ (4 / 5 : ℝ)
  have hr1 : 1 < r := Real.one_lt_rpow (by norm_num) (by norm_num)
  let C_all : ℝ := (M₀ : ℝ) + ((M₀ : ℝ) ^ (4 / 5 : ℝ) / (r - 1)) * (6 : ℝ) ^ (4 / 5 : ℝ)
  refine ⟨C_all, by have : (0 : ℝ) < r - 1 := sub_pos.mpr hr1; positivity, ?_⟩
  intro X hX
  let K : ℕ := Nat.log 2 (X + 2) + 1
  have h2K_gt : X + 2 < 2 ^ K := Nat.lt_pow_succ_log_self (by norm_num) (X + 2)
  have h2K_le : 2 ^ K ≤ 2 * (X + 2) := by
    dsimp [K]; rw [pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  have hcov : (Finset.Icc 0 X).filter P ⊆
      (Finset.Icc 0 (M₀ - 2)).filter P ∪
      (Finset.range K).biUnion (fun k => (Finset.Ico (2 ^ k * M₀ - 2) (2 ^ (k + 1) * M₀ - 2)).filter P) := by
    intro n hn
    obtain ⟨hnI, hPn⟩ := Finset.mem_filter.mp hn
    have hnX : n ≤ X := (Finset.mem_Icc.mp hnI).2
    by_cases hsm : n ≤ M₀ - 2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hsm⟩, hPn⟩)
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ?_)
      have hge : M₀ ≤ n + 2 := by omega
      let q := (n + 2) / M₀
      have hq1 : 1 ≤ q := (Nat.le_div_iff_mul_le (by omega : 0 < M₀)).mpr (by omega)
      let k := Nat.log 2 q
      have hk_le : 2 ^ k ≤ q := Nat.pow_log_le_self 2 (by omega)
      have hk_gt : q < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) q
      have hk_lt_K : k < K := by
        have hq_le : q ≤ X + 2 := (Nat.div_le_self _ _).trans (by omega)
        have h1 : 2 ^ k < 2 ^ K := lt_of_le_of_lt (hk_le.trans hq_le) h2K_gt
        exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h1
      refine ⟨k, Finset.mem_range.mpr hk_lt_K, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨?_, ?_⟩, hPn⟩⟩
      · have h1 : 2 ^ k * M₀ ≤ q * M₀ := Nat.mul_le_mul_right M₀ hk_le
        have h2 : q * M₀ ≤ n + 2 := Nat.div_mul_le_self (n + 2) M₀
        omega
      · have h1 : n + 2 < (q + 1) * M₀ := by
          have := Nat.lt_mul_div_succ (n + 2) (by omega : 0 < M₀)
          rw [Nat.mul_comm] at this; exact this
        have h2 : q + 1 ≤ 2 ^ (k + 1) := hk_gt
        have h3 : (q + 1) * M₀ ≤ 2 ^ (k + 1) * M₀ := Nat.mul_le_mul_right M₀ h2
        omega
  have hcard_le : (((Finset.Icc 0 X).filter P).card : ℝ) ≤
      (((Finset.Icc 0 (M₀ - 2)).filter P).card : ℝ) +
      ∑ k ∈ Finset.range K, (((Finset.Ico (2 ^ k * M₀ - 2) (2 ^ (k + 1) * M₀ - 2)).filter P).card : ℝ) := by
    have hnat := (Finset.card_le_card hcov).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
    exact_mod_cast hnat
  have hsm_le : (((Finset.Icc 0 (M₀ - 2)).filter P).card : ℝ) ≤ (M₀ : ℝ) * (X : ℝ) ^ (4 / 5 : ℝ) := by
    have h1 : ((Finset.Icc 0 (M₀ - 2)).filter P).card ≤ M₀ :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans (by rw [Nat.card_Icc]; omega)
    have h1R : (((Finset.Icc 0 (M₀ - 2)).filter P).card : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast h1
    have hX1 : (1 : ℝ) ≤ (X : ℝ) ^ (4 / 5 : ℝ) := Real.one_le_rpow (by exact_mod_cast hX) (by norm_num)
    nlinarith
  have hgeom : (∑ k ∈ Finset.range K, r ^ k) ≤ r ^ K / (r - 1) := by
    have hsum := geom_sum_mul r K
    have hrsub : 0 < r - 1 := sub_pos.mpr hr1
    rw [le_div_iff₀ hrsub]
    linarith [hsum]
  have hdyad_sum : (∑ k ∈ Finset.range K,
        (((Finset.Ico (2 ^ k * M₀ - 2) (2 ^ (k + 1) * M₀ - 2)).filter P).card : ℝ)) ≤
      ((M₀ : ℝ) ^ (4 / 5 : ℝ) / (r - 1)) * (6 : ℝ) ^ (4 / 5 : ℝ) * (X : ℝ) ^ (4 / 5 : ℝ) := by
    have hterm (k : ℕ) : (((Finset.Ico (2 ^ k * M₀ - 2) (2 ^ (k + 1) * M₀ - 2)).filter P).card : ℝ) ≤
        (M₀ : ℝ) ^ (4 / 5 : ℝ) * r ^ k := by
      have hM : M₀ ≤ 2 ^ k * M₀ := Nat.le_mul_of_pos_left M₀ (by positivity)
      have heq : 2 * (2 ^ k * M₀) = 2 ^ (k + 1) * M₀ := by rw [pow_succ']; ring
      have hd := hdyad (2 ^ k * M₀) hM
      rw [heq] at hd
      refine hd.trans_eq ?_
      push_cast
      rw [Real.mul_rpow (by positivity) (by positivity), mul_comm]
      congr 1
      dsimp [r]
      rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm,
        Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
    have hrK : r ^ K ≤ (6 : ℝ) ^ (4 / 5 : ℝ) * (X : ℝ) ^ (4 / 5 : ℝ) := by
      have h6 : 2 ^ K ≤ 6 * X := by omega
      have h6R : ((2 : ℝ) ^ K) ≤ 6 * (X : ℝ) := by exact_mod_cast h6
      have heq : r ^ K = ((2 : ℝ) ^ K) ^ (4 / 5 : ℝ) := by
        dsimp [r]
        rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), mul_comm,
          Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]
      rw [heq, ← Real.mul_rpow (by norm_num) (Nat.cast_nonneg X)]
      exact Real.rpow_le_rpow (by positivity) h6R (by norm_num)
    calc
      _ ≤ ∑ k ∈ Finset.range K, (M₀ : ℝ) ^ (4 / 5 : ℝ) * r ^ k := Finset.sum_le_sum fun k _ => hterm k
      _ = (M₀ : ℝ) ^ (4 / 5 : ℝ) * ∑ k ∈ Finset.range K, r ^ k := (Finset.mul_sum _ _ _).symm
      _ ≤ (M₀ : ℝ) ^ (4 / 5 : ℝ) * (r ^ K / (r - 1)) := mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = ((M₀ : ℝ) ^ (4 / 5 : ℝ) / (r - 1)) * r ^ K := by ring
      _ ≤ ((M₀ : ℝ) ^ (4 / 5 : ℝ) / (r - 1)) * ((6 : ℝ) ^ (4 / 5 : ℝ) * (X : ℝ) ^ (4 / 5 : ℝ)) :=
          mul_le_mul_of_nonneg_left hrK (div_nonneg (by positivity) (sub_pos.mpr hr1).le)
      _ = _ := by ring
  calc
    (((Finset.Icc 0 X).filter P).card : ℝ)
      ≤ (M₀ : ℝ) * (X : ℝ) ^ (4 / 5 : ℝ) +
        ((M₀ : ℝ) ^ (4 / 5 : ℝ) / (r - 1)) * (6 : ℝ) ^ (4 / 5 : ℝ) * (X : ℝ) ^ (4 / 5 : ℝ) :=
        hcard_le.trans (add_le_add hsm_le hdyad_sum)
    _ = C_all * (X : ℝ) ^ (4 / 5 : ℝ) := by dsimp [C_all]; ring

theorem main_theorem :
    ∀ ε : ℝ, 0 < ε → ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∃ T : ℕ,
      ∀ X H : ℕ, T ≤ X → H ≤ X → (X : ℝ) ≤ (H : ℝ) ^ 2 →
        (({n : ℕ | n ∈ (Finset.Icc (X - H) X : Set ℕ) ∧ Even n ∧
          ¬ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n)}).ncard : ℝ) ≤
          C * (H : ℝ) ^ (1 - δ) := by
  intro _ _
  obtain ⟨C_s, δ_s, hCs, hδs0, hδs1, T_s, hShort⟩ := short_window_exceptions_Icc
  obtain ⟨C_all, hCall, hAll⟩ := all_exceptions_Icc_zero_le
  let δ : ℝ := min δ_s (1 / 9)
  let C : ℝ := max C_s C_all
  let T : ℕ := max T_s 1
  have hδ0 : 0 < δ := lt_min hδs0 (by norm_num)
  have hδ1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hC0 : 0 < C := lt_of_lt_of_le hCs (le_max_left _ _)
  refine ⟨δ, C, hδ0, hδ1, hC0, T, ?_⟩
  intro X H hX hHX hXleH2
  have hX1 : 1 ≤ X := le_trans (le_max_right _ _) hX
  have hH1 : 1 ≤ H := by
    have hnat : X ≤ H ^ 2 := by exact_mod_cast hXleH2
    by_contra h0; push Not at h0
    have hH0 : H = 0 := by omega
    subst hH0; simp at hnat; omega
  have hH1R : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH1
  let F := (Finset.Icc (X - H) X).filter (fun n =>
    Even n ∧ ¬ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n))
  have hset : {n : ℕ | n ∈ (Finset.Icc (X - H) X : Set ℕ) ∧ Even n ∧
      ¬ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n)} = (F : Set ℕ) := by
    ext n; simp [F]
  rw [hset, Set.ncard_coe_finset]
  by_cases hsmall : (H : ℝ) < (X : ℝ) ^ (9 / 10 : ℝ)
  · have hs := hShort X H (le_trans (le_max_left _ _) hX) hHX hXleH2 hsmall
    refine hs.trans ?_
    have hpow : (H : ℝ) ^ (1 - δ_s) ≤ (H : ℝ) ^ (1 - δ) :=
      Real.rpow_le_rpow_of_exponent_le hH1R (sub_le_sub_left (min_le_left _ _) 1)
    exact mul_le_mul (le_max_left _ _) hpow (by positivity) hC0.le
  · have hlarge : (X : ℝ) ^ (9 / 10 : ℝ) ≤ (H : ℝ) := not_lt.mp hsmall
    have hsub : F ⊆ (Finset.Icc 0 X).filter (fun n =>
        Even n ∧ ¬ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n)) := by
      intro n hn
      obtain ⟨hnI, hP⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Finset.mem_Icc.mp hnI).2⟩, hP⟩
    have hcard : (F.card : ℝ) ≤ C_all * (X : ℝ) ^ (4 / 5 : ℝ) :=
      (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hAll X hX1)
    have hXpow : (X : ℝ) ^ (4 / 5 : ℝ) ≤ (H : ℝ) ^ (1 - δ) := by
      have h1 : (X : ℝ) ^ (4 / 5 : ℝ) = ((X : ℝ) ^ (9 / 10 : ℝ)) ^ (8 / 9 : ℝ) := by
        rw [← Real.rpow_mul (Nat.cast_nonneg X)]; norm_num
      rw [h1]
      calc ((X : ℝ) ^ (9 / 10 : ℝ)) ^ (8 / 9 : ℝ)
          ≤ (H : ℝ) ^ (8 / 9 : ℝ) := Real.rpow_le_rpow (by positivity) hlarge (by norm_num)
        _ ≤ (H : ℝ) ^ (1 - δ) := Real.rpow_le_rpow_of_exponent_le hH1R
            (by linarith [min_le_right δ_s (1 / 9 : ℝ)])
    refine hcard.trans ?_
    exact mul_le_mul (le_max_right _ _) hXpow (by positivity) hC0.le

end Part5

end
end Task5f859b37

theorem Conjectures.Cuts.Task5f859b375754df9a135c4965 :
    ∀ ε : ℝ, 0<ε → ∃ δ C : ℝ, 0<δ ∧ δ<1 ∧ 0<C ∧ ∃ T : ℕ, ∀ X H : ℕ, T≤X → H≤X → (X:ℝ) ≤ (H:ℝ)^2 → (({n : ℕ | n ∈ (Finset.Icc (X-H) X : Set ℕ) ∧ Even n ∧ ¬ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n)}).ncard:ℝ) ≤ C*(H:ℝ)^(1-δ) :=
  Task5f859b37.main_theorem
