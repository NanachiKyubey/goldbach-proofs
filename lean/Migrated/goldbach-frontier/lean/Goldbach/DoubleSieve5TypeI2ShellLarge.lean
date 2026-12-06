import Goldbach.DoubleSieve5TypeI2Shell
import Goldbach.DoubleSieve5TypeI2ShellHeight
import Goldbach.DoubleSieve5TypeI2ShellLargePointwise

namespace Goldbach.DoubleSieve5TypeI2Shell

open Finset Set MeasureTheory Function DS5Plan
open scoped Classical

noncomputable section

open SieveRangePieces (one_lt_x one_le_L)

theorem continuous_boxSum (X : ℕ) (b : TwoSmoothBox) : Continuous (boxSum X b) := by
  unfold boxSum boxSumWith
  refine continuous_finsetSum _ fun n _ => continuous_finsetSum _ fun v _ =>
    continuous_finsetSum _ fun w _ => ?_
  split_ifs
  · unfold e
    fun_prop
  · exact continuous_const

theorem assigned_spectrum_measure_le {X : ℕ} {A : Finset ℕ} {level R : ℝ} {arc : ℝ → ArcData}
    (hX : 3 ≤ X) (hm : 0 < m A) (hl : 0 < level) :
    (volume (DS5Plan.spectrum X A level R arc)).toReal ≤ 1 / ((level * srEta X) ^ 2 * m A) := by
  let J := Set.Ico (0 : ℝ) 1
  let F := {α ∈ J | level * srEta X * m A ≤ ‖srAhat A α‖}
  have hne : A.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hm)
  have hsub : DS5Plan.spectrum X A level R arc ⊆ F := fun _ h => ⟨h.1, h.2.1⟩
  have hF : volume F < ⊤ :=
    (measure_mono (show F ⊆ J from fun _ h => h.1)).trans_lt (by simp [J, Real.volume_Ico])
  exact (ENNReal.toReal_mono hF.ne (measure_mono hsub)).trans (ds5_spectrum_measure X A level hX hne hl)

set_option maxHeartbeats 600000 in
/-- Integrate a pointwise height bound over the original spectrum. The new
partition need only preserve membership in that spectrum and the height cutoff. -/
theorem assigned_spectrum_integral_le {X : ℕ} {A : Finset ℕ} {level R M N H : ℝ}
    {arc : ℝ → ArcData} {f : ℝ → ℝ} (hX : 4 ≤ X) (hN : 0 ≤ N)
    (hf : Continuous f)
    (harc : ∀ α ∈ Set.Ico (0 : ℝ) 1, ArcWide X α (arc α))
    (hs : MeasurableSet (DS5Plan.spectrum X A level R arc))
    (hpoint : ∀ α ∈ DS5Plan.spectrum X A level R arc, ∀ d, ArcWide X α d → R ≤ B X d →
      f α ≤ M + N * (x X / B X d) ^ 2)
    (hheight : ∀ U : wideCentres X → Set ℝ,
      (∀ i, MeasurableSet (U i)) → (∀ i, U i ⊆ wideCell X R i.val) →
      (∀ i α, α ∈ U i → level * srEta X * m A ≤ ‖srAhat A α‖) →
      (∑ i : wideCentres X, ∫ α in U i,
        (x X / chartHeight X i.val.1 (α - centre i.val)) ^ 2) ≤ H) :
    (∫ α in DS5Plan.spectrum X A level R arc, f α) ≤
      M * (volume (DS5Plan.spectrum X A level R arc)).toReal + N * H := by
  let S := DS5Plan.spectrum X A level R arc
  obtain ⟨U, hU, hdis, hUnion, hc⟩ := spectrum_disjoint_wideCells hX harc hs
  have hsub (i : wideCentres X) : U i ⊆ S := by
    intro α hα
    change α ∈ DS5Plan.spectrum X A level R arc
    rw [← hUnion]
    exact Set.mem_iUnion.mpr ⟨i, hα⟩
  have hI (i : wideCentres X) : U i ⊆ Set.Icc (0 : ℝ) 1 :=
    fun α hα => Set.Ico_subset_Icc_self (hsub i hα).1
  have hfi (i : wideCentres X) : IntegrableOn f (U i) := hf.integrableOn_Icc.mono_set (hI i)
  let G (i : wideCentres X) (α : ℝ) :=
    (x X / chartHeight X i.val.1 (α - centre i.val)) ^ (2 : ℕ)
  have hGc (i : wideCentres X) : Continuous (G i) := by
    have hq : 0 < (i.val.1 : ℝ) := Nat.cast_pos.mpr (wideCentre_bounds i).1
    have hx : 0 ≤ x X := by unfold x; positivity
    unfold G
    refine (continuous_const.div ?_ (fun α => ?_)).pow _
    · unfold chartHeight
      fun_prop
    · unfold chartHeight
      positivity
  have hNFi (i : wideCentres X) : IntegrableOn (fun α => N * G i α) (U i) :=
    (continuous_const.mul (hGc i)).integrableOn_Icc.mono_set (hI i)
  have hMi (i : wideCentres X) (c : ℝ) : IntegrableOn (fun _ => c) (U i) :=
    continuous_const.integrableOn_Icc.mono_set (hI i)
  have hsum : (∑ i : wideCentres X, (volume (U i)).toReal) = (volume S).toReal := by
    have h := integral_iUnion_fintype (f := fun _ : ℝ => (1 : ℝ)) hU hdis (fun i => hMi i 1)
    simpa only [hUnion, setIntegral_const, Measure.real, smul_eq_mul, mul_one] using h.symm
  calc
    _ = ∑ i : wideCentres X, ∫ α in U i, f α := by
      rw [← hUnion]
      exact integral_iUnion_fintype hU hdis hfi
    _ ≤ ∑ i : wideCentres X, ∫ α in U i, M + N * G i α := by
      refine Finset.sum_le_sum fun i _ => setIntegral_mono_on (hfi i) ((hMi i M).add (hNFi i))
        (hU i) fun α hα => ?_
      let d : ArcData := ⟨i.val.1, i.val.2.1, α - centre i.val, i.val.2.2⟩
      have hd : ArcWide X α d := wideCell_arc i (hc i hα)
      have hB : R ≤ B X d := (hc i hα).2
      have h := hpoint α (hsub i hα) d hd hB
      change f α ≤ M + N * (x X / B X d) ^ (2 : ℕ)
      exact h
    _ = M * (volume S).toReal + N * (∑ i : wideCentres X, ∫ α in U i, G i α) := by
      have h (i : wideCentres X) :
          (∫ α in U i, M + N * G i α) = M * (volume (U i)).toReal + N * ∫ α in U i, G i α := by
        rw [integral_add (hMi i M) (hNFi i), setIntegral_const, integral_const_mul,
          Measure.real, smul_eq_mul, mul_comm (volume (U i)).toReal M]
      simp_rw [h]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum]
    _ ≤ _ := add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (hheight U hU hc (fun i _ hα => (hsub i hα).2.1)) hN)

/-- The large-side estimate is elementary and uses the arbitrary assigned
spectrum with its literal cutoff. -/
theorem ds5_large_side : LargeSideEstimate := by
  intro a ρ level r K ε family _ hρ hl _ _ hK hε hfamily
  obtain ⟨Xp, _, hp⟩ := eventually_large_side_pointwise (a := a) (r := r)
    hρ hK (show 0 < ε / 4 by positivity) hfamily
  obtain ⟨Xh, _, hh⟩ := eventually_assigned_height_integral_le hl (show 0 < ε / 2 by positivity)
  obtain ⟨Xm, _, hlog⟩ := ps_log_budget_of (1 / level ^ 2) (ε / 2) 10 (by positivity)
  refine ⟨2, by norm_num, max 4 (max Xp (max Xh Xm)), by omega, ?_⟩
  intro X hX A b arc hA hmass hb hbox hlarge harc hs
  have hX₃ : 3 ≤ X := by omega
  have hx := zero_lt_one.trans (one_lt_x hX₃)
  have hR : 0 < x X ^ ρ := Real.rpow_pos_of_pos hx _
  have hm : 0 < m A := (Real.rpow_pos_of_pos hx a).trans_le hmass
  let S := DS5Plan.spectrum X A level (x X ^ ρ) arc
  let E := x X ^ (ε / 4)
  let V := x X ^ ((1 + a) / 2 - r)
  let H := x X * (1 / x X ^ ρ + 1 / m A)
  have hM : 0 ≤ 2 * E ^ 2 * V ^ 2 := by positivity
  have hN : 0 ≤ 2 * E ^ 2 := by positivity
  have hη : 1 / (level * srEta X) ^ 2 ≤ x X ^ (ε / 2) := calc
    _ = (1 / level ^ 2) * L X ^ 10 := by
      have hL := one_le_L hX₃
      unfold srEta
      field_simp
    _ ≤ _ := by simpa only [abs_of_pos (show 0 < 1 / level ^ 2 by positivity)]
      using hlog X (by omega)
  have hmeasure : (volume S).toReal ≤ x X ^ (ε / 2) / m A := by
    refine (assigned_spectrum_measure_le hX₃ hm hl).trans ?_
    rw [← div_div]
    exact div_le_div_of_nonneg_right hη hm.le
  have hpoint (α : ℝ) (_ : α ∈ S) (d : ArcData) (ha : ArcWide X α d) (hB : x X ^ ρ ≤ B X d) :
      ‖boxSum X b α‖ ^ 2 ≤ 2 * E ^ 2 * V ^ 2 + (2 * E ^ 2) * (x X / B X d) ^ 2 := by
    let W := x X / B X d
    have h := hp X (by omega) b α d hb hbox hlarge ha hB
    calc
      _ ≤ (E * (V + W)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
      _ = E ^ 2 * (V + W) ^ 2 := mul_pow _ _ _
      _ ≤ E ^ 2 * (2 * (V ^ 2 + W ^ 2)) :=
        mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (V - W)]) (sq_nonneg _)
      _ = _ := by unfold W; ring
  have hS := assigned_spectrum_integral_le (show 4 ≤ X by omega) hN
    ((continuous_boxSum X b).norm.pow 2) harc hs hpoint
    (fun U hU hc hr => hh X (by omega) A (x X ^ ρ) U hm hR hA hU hc hr)
  refine hS.trans ?_
  calc
    _ ≤ (2 * E ^ 2 * V ^ 2) * (x X ^ (ε / 2) / m A) + (2 * E ^ 2) * (x X ^ (ε / 2) * H) :=
      add_le_add (mul_le_mul_of_nonneg_left hmeasure hM) le_rfl
    _ = _ := by
      have hE : E ^ 2 = x X ^ (ε / 2) := by
        unfold E
        rw [← Real.rpow_mul_natCast hx.le]
        push_cast
        congr 1
        ring
      have hV : V ^ 2 = x X ^ (1 + a - 2 * r) := by
        unfold V
        rw [← Real.rpow_mul_natCast hx.le]
        push_cast
        congr 1
        ring
      rw [hE, hV, show x X ^ ε = x X ^ (ε / 2) * x X ^ (ε / 2) by
        rw [← Real.rpow_add hx]; congr 1; ring]
      unfold largeSideBudget H
      ring

end

end Goldbach.DoubleSieve5TypeI2Shell
