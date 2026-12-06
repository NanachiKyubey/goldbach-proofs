import Goldbach.LinnikMassAuxRow
import Goldbach.LinnikMassAuxSchur
import Goldbach.LinnikMassAuxShell

namespace Goldbach.LinnikMass

open Finset Linnik Filter MeasureTheory
open scoped Classical

noncomputable section

lemma mass_mono {E G : Set ℝ} {v : ℝ → ℂ} (h : E ⊆ G) (hv : Continuous v) :
    mass E v ≤ mass G v :=
  integral_mono_measure (Measure.restrict_mono h le_rfl) (Eventually.of_forall fun _ => sq_nonneg _)
    (integrable_haar_restrict (hv.norm.pow 2) G)

lemma mass_partition {E G : Set ℝ} {v : ℝ → ℂ} (hG : MeasurableSet G) (hGE : G ⊆ E)
    (hv : Continuous v) : mass E v = mass G v + mass (E \ G) v := by
  have h := integral_inter_add_sdiff hG (integrable_haar_restrict (hv.norm.pow 2) E)
  rw [Set.inter_eq_right.mpr hGE] at h
  exact h.symm

lemma mass_iUnion_le {ι : Type*} [Fintype ι] (E : ι → Set ℝ) (hE : ∀ i, MeasurableSet (E i))
    (v : ℝ → ℂ) (hv : Continuous v) : mass (⋃ i, E i) v ≤ ∑ i, mass (E i) v := by
  let g (α : ℝ) := ‖v α‖ ^ 2
  have hg : Integrable g haar := integrable_haar (hv.norm.pow 2)
  have he (i : ι) : mass (E i) v = ∫ α, (E i).indicator g α ∂haar :=
    (integral_indicator (hE i)).symm
  change (∫ α in ⋃ i, E i, g α ∂haar) ≤ _
  rw [← integral_indicator (MeasurableSet.iUnion hE)]
  simp_rw [he]
  rw [← integral_finsetSum _ (fun i _ => hg.indicator (hE i))]
  refine integral_mono (hg.indicator (MeasurableSet.iUnion hE))
    (integrable_finsetSum _ (fun i _ => hg.indicator (hE i))) fun α => ?_
  have hn (i : ι) : 0 ≤ (E i).indicator g α := by
    by_cases h : α ∈ E i
    · rw [Set.indicator_of_mem h]
      exact sq_nonneg _
    · rw [Set.indicator_of_notMem h]
  by_cases h : α ∈ ⋃ i, E i
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
    have heq : (E i).indicator g α = g α := Set.indicator_of_mem hi _
    rw [Set.indicator_of_mem h, ← heq]
    exact single_le_sum (f := fun j => (E j).indicator g α) (fun j _ => hn j) (mem_univ i)
  · rw [Set.indicator_of_notMem h]
    exact sum_nonneg fun i _ => hn i

lemma mass_add_le (E : Set ℝ) (v w : ℝ → ℂ) (hv : Continuous v) (hw : Continuous w) :
    mass E (fun α => v α + w α) ≤ 2 * (mass E v + mass E w) := by
  have hV : Continuous (fun α => ‖v α‖ ^ 2) := hv.norm.pow 2
  have hW : Continuous (fun α => ‖w α‖ ^ 2) := hw.norm.pow 2
  calc
    _ ≤ ∫ α in E, 2 * (‖v α‖ ^ 2 + ‖w α‖ ^ 2) ∂haar :=
      integral_mono (integrable_haar_restrict ((hv.add hw).norm.pow 2) E)
        (integrable_haar_restrict (continuous_const.mul (hV.add hW)) E)
        (fun α => Fourier.norm_add_sq_le_two (v α) (w α))
    _ = _ := by
      rw [integral_const_mul, integral_add (integrable_haar_restrict hV _) (integrable_haar_restrict hW _)]
      rfl

lemma mass_weighted_sum_le {ι : Type*} (I : Finset ι) (w : ι → ℝ) (v : ι → ℝ → ℂ)
    (E : Set ℝ) (hw : ∀ i ∈ I, 0 ≤ w i) (hv : ∀ i, Continuous (v i)) {U K : ℝ}
    (hU : ∑ i ∈ I, w i ≤ U) (hK : 0 ≤ K) (h : ∀ i ∈ I, mass E (v i) ≤ K) :
    mass E (fun α => ∑ i ∈ I, (w i : ℂ) * v i α) ≤ U^2*K := by
  let total := ∑ i ∈ I, w i
  have htotal : 0 ≤ total := sum_nonneg hw
  have hpoint (α : ℝ) : ‖∑ i ∈ I, (w i : ℂ) * v i α‖ ^ 2 ≤
      total * ∑ i ∈ I, w i * ‖v i α‖ ^ 2 := by
    calc
      _ ≤ (∑ i ∈ I, w i * ‖v i α‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _)
          ((norm_sum_le I (fun i => (w i : ℂ) * v i α)).trans
            (sum_le_sum fun i hi => by rw [norm_mul, Complex.norm_of_nonneg (hw i hi)])) 2
      _ ≤ _ := by
        let a (i : ι) := Real.sqrt (w i)
        let b (i : ι) := Real.sqrt (w i) * ‖v i α‖
        have hC := sum_mul_sq_le_sq_mul_sq I a b
        have hab : (∑ i ∈ I, a i * b i) = ∑ i ∈ I, w i * ‖v i α‖ :=
          sum_congr rfl fun i hi => by
            dsimp only [a, b]
            rw [← mul_assoc, Real.mul_self_sqrt (hw i hi)]
        have ha : (∑ i ∈ I, a i ^ 2) = ∑ i ∈ I, w i :=
          sum_congr rfl fun i hi => Real.sq_sqrt (hw i hi)
        have hb : (∑ i ∈ I, b i ^ 2) = ∑ i ∈ I, w i * ‖v i α‖ ^ 2 :=
          sum_congr rfl fun i hi => by
            dsimp only [b]
            rw [mul_pow, Real.sq_sqrt (hw i hi)]
        simpa only [hab, ha, hb] using hC
  calc
    _ ≤ ∫ α in E, total * ∑ i ∈ I, w i * ‖v i α‖ ^ 2 ∂haar :=
      integral_mono (integrable_haar_restrict (by fun_prop) _)
        (integrable_haar_restrict (by fun_prop) _) hpoint
    _ = total * ∑ i ∈ I, w i * mass E (v i) := by
      rw [integral_const_mul, integral_finsetSum _ (fun _ _ => integrable_haar_restrict (by fun_prop) _)]
      congr 1
      exact sum_congr rfl fun i _ => integral_const_mul _ _
    _ ≤ total * (total * K) := by
      apply mul_le_mul_of_nonneg_left _ htotal
      rw [sum_mul]
      exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi) (hw i hi)
    _ = total ^ 2 * K := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ htotal hU 2) hK

lemma cutoff_for_rows (hCutoff : lk_cutoff) :
    ∀ᶠ X : ℕ in atTop, 4 * 2^ell (Y X) ≤ X ∧ (ell (Y X) : ℝ) ≤ 2 * L X := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hCutoff.2.2.1
  filter_upwards [eventually_ge_atTop N₀, eventually_ge_atTop 3] with X hX₀ hX
  have hY : N₀ ≤ Y X := by unfold Y; omega
  have hx := one_le_x_of_three hX
  have hx₀ := zero_lt_one.trans_le hx
  have hX₃ : (3 : ℝ) ≤ x X := Nat.cast_le.mpr hX
  have hlog : 1 ≤ Real.log (2*x X) := by
    have hle := Real.log_le_log (show (0 : ℝ) < 4 by norm_num) (show 4 ≤ 2*x X by linarith)
    have h4 : Real.log 4 = 2*Real.log 2 := by
      rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
      norm_num
    linarith only [hle, h4, Real.log_two_gt_d9]
  have hpower := hN₀ (Y X) hY
  rw [PowerSavingGap.cast_Y] at hpower
  have hpow : (2 : ℝ)^ell (Y X) ≤ x X / 4 := by
    refine hpower.trans ((div_le_iff₀ (show 0 < 16*Real.log (2*x X)^2 by positivity)).2 ?_)
    have hs := pow_le_pow_left₀ (by norm_num : 0 ≤ (1 : ℝ)) hlog 2
    have hm := mul_le_mul_of_nonneg_left hs hx₀.le
    nlinarith only [hm, hx₀]
  have hsize : (4 : ℝ) * 2^ell (Y X) ≤ x X := by linarith
  have hlog2 : (1 : ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hupper : (2 : ℝ)^ell (Y X) ≤ 2*x X := by linarith
  have hlength := Real.log_le_log (by positivity) hupper
  rw [Real.log_pow] at hlength
  refine ⟨by unfold x at hsize; exact_mod_cast hsize, ?_⟩
  unfold L
  nlinarith only [hlength, mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg (ell (Y X)) : 0 ≤ (_ : ℝ))]

lemma side_le_X {X : ℕ} {T : Piece} (hT : rectangle X T) : T.N ≤ X := by
  have h := (Nat.mul_le_mul_right T.N hT.1).trans hT.2.2.1
  unfold Y at h
  omega

private lemma mode_weight_nonneg (Z h : ℕ) (hh : h ∈ range (U_N Z)) : 0 ≤ modeWeight Z h := by
  unfold modeWeight
  exact div_nonneg (by norm_num) (by
    have hbound : (h : ℝ) ≤ U_N Z := Nat.cast_le.mpr (mem_range.mp hh).le
    have hmin := le_min (Nat.cast_nonneg (α := ℝ) h) (sub_nonneg.mpr hbound)
    linarith)

lemma low_row_piece_mass {X : ℕ} {T : Piece} (hX : 3 ≤ X) (hT : rectangle X T)
    {E : Set ℝ} (hE : MeasurableSet E) (hEc : E ⊆ circle) (ρ : Coeff)
    (hρ : ∀ α, 0 ≤ (poly ρ α).re)
    (hrow : ∀ α ∈ E, 1 ≤ (poly ρ α).re ∧ row T.M T.N ρ α ≤ theta X * T.N) :
    mass E T.val ≤ 8 * x X ^ (1-slack+6*loss) := by
  obtain ⟨hM,hZ,hprod,_,hab,hweights⟩ := hT
  have hx := zero_lt_one.trans_le (one_le_x_of_three hX)
  let A := x X ^ loss
  let mode (h : ℕ) := bilinSum (T.a h) (T.b h) T.M T.N
  have hat : ∀ h, mass E (mode h) ≤ 8 * x X ^ (1-slack+4*loss) := by
    intro h
    have hY : (T.M : ℝ) * T.N ≤ 2 * x X := by
      simpa only [Nat.cast_mul, PowerSavingGap.cast_Y] using
        (Nat.cast_le.mpr hprod : (↑(T.M*T.N) : ℝ) ≤ ↑(Y X))
    have hW : 0 ≤ theta X * T.N := by unfold theta; positivity
    calc
      _ ≤ 4 * (T.M : ℝ) * A^2 * A^2 * (theta X * T.N) :=
        lk_schur_of T.M T.N ρ E (T.a h) (T.b h) A A (theta X * T.N) hM hZ hE hEc hW (hab h) hρ hrow
      _ = ((T.M : ℝ) * T.N) * (4 * A^2 * A^2 * theta X) := by ring
      _ ≤ (2 * x X) * (4 * A^2 * A^2 * theta X) :=
        mul_le_mul_of_nonneg_right hY (by unfold theta A; positivity)
      _ = 8 * (x X ^ (1 : ℝ) * (A^2 * A^2 * theta X)) := by rw [Real.rpow_one]; ring
      _ = _ := by
        dsimp only [A, theta]
        rw [← Real.rpow_mul_natCast hx.le, ← Real.rpow_add hx, ← Real.rpow_add hx,
          ← Real.rpow_add hx]
        congr 2
        push_cast
        ring
  calc
    _ ≤ A^2 * (8 * x X ^ (1-slack+4*loss)) :=
      mass_weighted_sum_le (range (U_N T.N)) (modeWeight T.N) mode E
        (mode_weight_nonneg T.N) (fun h => continuous_bilinSum _ _ _ _) hweights (by positivity) (fun h _ => hat h)
    _ = _ := by
      dsimp only [A]
      rw [← Real.rpow_mul_natCast hx.le, mul_left_comm, ← Real.rpow_add hx]
      congr 2
      push_cast
      ring

end
end Goldbach.LinnikMass
