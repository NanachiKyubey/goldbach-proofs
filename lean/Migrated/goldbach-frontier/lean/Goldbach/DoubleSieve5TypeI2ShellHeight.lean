import Goldbach.DoubleSieve5TypeI2ShellIntegrals
import Goldbach.SieveRangePiecesAuxLevel
import Batteries.Tactic.OpenPrivate

namespace Goldbach.DoubleSieve5TypeI2Shell

open Finset Set MeasureTheory DS5Plan
open scoped Classical

noncomputable section

open SieveRangePieces (dyadic_mem mem_sides_bounds one_le_L one_lt_x)
open private sides_card_log from Goldbach.SieveRangePiecesAuxLevel

private def heightKernel (X D : ℕ) (R β : ℝ) : ℝ :=
  (R + D + (D : ℝ) * x X * |β|)⁻¹ ^ 2

private theorem heightKernel_continuous {X D : ℕ} {R : ℝ} (hR : 0 < R) :
    Continuous (heightKernel X D R) := by
  unfold heightKernel
  apply Continuous.pow _ _
  exact (continuous_const.add (continuous_const.mul continuous_abs)).inv₀
    (fun β => (show 0 < R + D + (D : ℝ) * x X * |β| by unfold x; positivity).ne')

private theorem ahat_offset_sq_continuous (A : Finset ℕ) (q a : ℕ) :
    Continuous (fun β : ℝ => ‖srAhat A ((a : ℝ) / q + β)‖ ^ (2 : ℕ)) := by
  have h : Continuous (srAhat A) :=
    continuous_finsetSum A fun n _ => LinnikAssembly.continuous_e_mul n
  exact (h.comp (continuous_const.add continuous_id)).norm.pow 2

private theorem abs_offset_le_one {X q : ℕ} {β : ℝ} (hX : 4 ≤ X) (hq : 1 ≤ q)
    (hβ : |β| ≤ deltaQ X q) : β ∈ Set.Icc (-1 : ℝ) 1 := by
  have hx : 4 ≤ x X := by unfold x; exact_mod_cast hX
  have hs : 2 ≤ Real.sqrt (x X) := by
    have h := Real.sqrt_le_sqrt hx
    norm_num at h
    exact h
  have hq' : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr hq
  have hd : 2 ≤ (q : ℝ) * Real.sqrt (x X) :=
    hs.trans (le_mul_of_one_le_left (by positivity) hq')
  exact abs_le.mp (hβ.trans ((div_le_one (by linarith only [hd])).mpr hd))

private theorem dyadic_height_integral {X D : ℕ} {A : Finset ℕ} {R : ℝ}
    (hX : 3 ≤ X) (hD : 1 ≤ D) (hR : 0 < R) (hA : A ⊆ Icc X (Y X)) :
    (∑ q ∈ J_N D, ∑ a ∈ range q,
      ∫ β in Set.Icc (-1 : ℝ) 1,
        ‖srAhat A ((a : ℝ) / q + β)‖ ^ 2 * heightKernel X D R β) ≤
      (4 / x X) * (m A + m A ^ 2 * srMaxDiv X / R) := by
  let I := Set.Icc (-1 : ℝ) 1
  let f (q a : ℕ) (β : ℝ) := ‖srAhat A ((a : ℝ) / q + β)‖ ^ (2 : ℕ)
  let W := heightKernel X D R
  let H := 2 * (D : ℝ) ^ 2 * m A + 2 * D * m A ^ 2 * srMaxDiv X
  have hW : Continuous W := heightKernel_continuous hR
  have hf (q a : ℕ) : Continuous (f q a) := ahat_offset_sq_continuous A q a
  have hfi (q a : ℕ) : IntegrableOn (fun β => f q a β * W β) I :=
    ((hf q a).mul hW).integrableOn_Icc
  have hHi : IntegrableOn (fun β => H * W β) I :=
    (continuous_const.mul hW).integrableOn_Icc
  have hD₀ : 0 < (D : ℝ) := Nat.cast_pos.mpr hD
  have hx := zero_lt_one.trans (one_lt_x hX)
  have hm : 0 ≤ m A := by unfold m; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  change (∑ q ∈ J_N D, ∑ a ∈ range q, ∫ β in I, f q a β * W β) ≤ _
  calc
    _ = ∫ β in I, (∑ q ∈ J_N D, ∑ a ∈ range q, f q a β) * W β := by
      simp_rw [Finset.sum_mul]
      rw [integral_finsetSum (J_N D)]
      · refine sum_congr rfl fun q _ => ?_
        rw [integral_finsetSum (range q) (fun a _ => hfi q a)]
      · exact fun q _ => integrable_finsetSum (range q) fun a _ => hfi q a
    _ ≤ ∫ β in I, H * W β := by
      refine setIntegral_mono_on ?_ hHi measurableSet_Icc ?_
      · simp_rw [Finset.sum_mul]
        apply integrable_finsetSum (J_N D) fun q _ => ?_
        exact integrable_finsetSum (range q) fun a _ => hfi q a
      · intro β _
        exact mul_le_mul_of_nonneg_right (sr_offset_l2_of X D A β hD hA) (sq_nonneg _)
    _ ≤ H * (2 / (((D : ℝ) * x X) * (R + D))) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (integral_height_kernel_le (show 0 < R + (D : ℝ) by positivity)
          (mul_pos hD₀ hx)) hH
    _ = (4 / x X) * ((D : ℝ) / (R + D) * m A + m A ^ 2 * srMaxDiv X / (R + D)) := by
      unfold H
      field_simp
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact add_le_add
        (by
          have hd := (div_le_one (show 0 < R + (D : ℝ) by positivity)).2
            (le_add_of_nonneg_left hR.le)
          simpa using mul_le_mul_of_nonneg_right hd hm)
        (div_le_div_of_nonneg_left (by positivity) hR (le_add_of_nonneg_right (by positivity)))

private theorem height_kernel_majorizes {X D q : ℕ} {R β : ℝ}
    (hR : 0 < R) (hq : q ∈ J_N D) (hB : R ≤ chartHeight X q β) :
    (x X / chartHeight X q β) ^ 2 ≤ 4 * x X ^ 2 * heightKernel X D R β := by
  have hx : 0 ≤ x X := by unfold x; positivity
  have h : (D : ℝ) ≤ q := Nat.cast_le.mpr (mem_Ico.mp hq).1
  have hh : R + (D : ℝ) + (D : ℝ) * x X * |β| ≤ 2 * chartHeight X q β := by
    have ht := mul_le_mul_of_nonneg_right h (show 0 ≤ 1 + x X * |β| by positivity)
    unfold chartHeight at hB ⊢
    linarith only [hB, ht]
  have hb : 0 < chartHeight X q β := hR.trans_le hB
  have hc : 0 < R + (D : ℝ) + D * x X * |β| := by positivity
  have hd : x X / chartHeight X q β ≤ 2 * x X / (R + D + (D : ℝ) * x X * |β|) := by
    apply (div_le_div_iff₀ hb hc).2
    nlinarith only [mul_le_mul_of_nonneg_left hh hx]
  calc
    _ ≤ (2 * x X / (R + D + (D : ℝ) * x X * |β|)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hd 2
    _ = _ := by rw [heightKernel, div_pow, mul_pow, inv_pow, div_eq_mul_inv]; norm_num

/-- A continuous height envelope on any measurable selection of wide arcs
in the rich spectrum. The Fourier second moment is summed at common offsets. -/
theorem assigned_height_integral_le {X : ℕ} {A : Finset ℕ} {level R : ℝ}
    {U : wideCentres X → Set ℝ} (hX : 4 ≤ X) (hm : 0 < m A) (hl : 0 < level)
    (hR : 0 < R) (hA : A ⊆ Icc X (Y X))
    (hU : ∀ i, MeasurableSet (U i)) (hcell : ∀ i, U i ⊆ wideCell X R i.val)
    (hrich : ∀ i α, α ∈ U i → level * srEta X * m A ≤ ‖srAhat A α‖) :
    (∑ i : wideCentres X, ∫ α in U i,
      (x X / chartHeight X i.val.1 (α - centre i.val)) ^ 2) ≤
      48 * ((srSides X).card : ℝ) / (level * srEta X) ^ 2 *
        (x X * ((srMaxDiv X : ℝ) / R + 1 / m A)) := by
  let I := Set.Icc (-1 : ℝ) 1
  let t := level * srEta X * m A
  let g (q a : ℕ) (β : ℝ) := ‖srAhat A ((a : ℝ) / q + β)‖ ^ (2 : ℕ)
  let F (D q a : ℕ) (β : ℝ) := g q a β * heightKernel X D R β
  let C := 4 * x X ^ 2 / t ^ 2
  have hX3 : 3 ≤ X := by omega
  have ht : 0 < t := by
    dsimp [t]
    positivity [SieveRangeLevels.eta_pos (one_lt_x hX3).le]
  have hx := zero_lt_one.trans (one_lt_x hX3)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hF (D q a : ℕ) : Continuous (F D q a) := by
    exact (ahat_offset_sq_continuous A q a).mul (heightKernel_continuous hR)
  have hfi (D q a : ℕ) : IntegrableOn (F D q a) I := (hF D q a).integrableOn_Icc
  have hF₀ (D q a : ℕ) (β : ℝ) : 0 ≤ F D q a β := by unfold F g heightKernel; positivity
  let J (D q a : ℕ) : ℝ := ∫ β in I, F D q a β
  have hJ (D q a : ℕ) : 0 ≤ J D q a := integral_nonneg fun β => hF₀ D q a β
  let L (q a : ℕ) : ℝ := ∑ D ∈ srSides X, if q ∈ J_N D then J D q a else 0
  have hL (q a : ℕ) : 0 ≤ L q a := Finset.sum_nonneg fun D _ => by
    split_ifs
    · exact hJ D q a
    · exact le_rfl
  have hchart (i : wideCentres X) :
      (∫ α in U i, (x X / chartHeight X i.val.1 (α - centre i.val)) ^ 2) ≤
        C * L i.val.1 i.val.2.1 := by
    let q := i.val.1
    let a := i.val.2.1
    let V := offsetSet i.val (U i)
    obtain ⟨hq, hqQ, _, _, _⟩ := wideCentre_bounds i
    have hQY : Q X ≤ Y X := by
      apply Nat.floor_le_of_le
      have hs : Real.sqrt (x X) ≤ x X := (Real.sqrt_le_iff).2
        ⟨hx.le, by simpa [pow_two] using (le_mul_of_one_le_right hx.le (one_lt_x hX3).le)⟩
      simpa [Y, x] using hs.trans (show x X ≤ 2 * x X by linarith)
    obtain ⟨D, hD, hqD, _⟩ := dyadic_mem (Finset.mem_Icc.mpr ⟨hq, hqQ.trans hQY⟩)
    have hV : MeasurableSet V := (hU i).preimage (continuous_id.add continuous_const).measurable
    have hVsub : V ⊆ I := by
      intro β hβ
      have h := (hcell i hβ).1
      change |β + centre i.val - centre i.val| ≤ deltaQ X q at h
      rw [add_sub_cancel_right] at h
      exact abs_offset_le_one hX hq h
    have hq₀ : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
    have hh : Continuous (fun β => (x X / chartHeight X q β) ^ (2 : ℕ)) :=
      (continuous_const.div (continuous_const.mul
        (continuous_const.add (continuous_const.mul continuous_abs)))
        (fun β => (show 0 < chartHeight X q β by
          unfold chartHeight
          positivity).ne')).pow _
    rw [setIntegral_offset i.val (U i) (fun β => (x X / chartHeight X q β) ^ 2)]
    calc
      _ ≤ ∫ β in V, C * F D q a β := by
        apply setIntegral_mono_on (hh.integrableOn_Icc.mono_set hVsub)
          ((continuous_const.mul (hF D q a)).integrableOn_Icc.mono_set hVsub) hV
        intro β hβ
        have h := (hcell i hβ).2
        change R ≤ chartHeight X q (β + centre i.val - centre i.val) at h
        rw [add_sub_cancel_right] at h
        have hr := hrich i (β + centre i.val) hβ
        have he : srAhat A (β + centre i.val) = srAhat A ((a : ℝ) / q + β) := by
          rw [show β + centre i.val = (a : ℝ) / q + β + i.val.2.2 by dsimp [centre, a, q]; ring,
            ahat_add_int]
        rw [he] at hr
        have hg : t ^ 2 ≤ g q a β := pow_le_pow_left₀ ht.le hr 2
        calc
          _ ≤ 4 * x X ^ 2 * heightKernel X D R β := height_kernel_majorizes hR hqD h
          _ = C * (t ^ 2 * heightKernel X D R β) := by dsimp [C]; field_simp
          _ ≤ C * F D q a β := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hg (sq_nonneg _)) hC
      _ ≤ ∫ β in I, C * F D q a β :=
        setIntegral_mono_set ((continuous_const.mul (hF D q a)).integrableOn_Icc)
          (ae_of_all _ fun β => mul_nonneg hC (hF₀ D q a β)) hVsub.eventuallyLE
      _ = C * J D q a := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (by
        unfold L
        have hle := Finset.single_le_sum
          (f := fun D => if q ∈ J_N D then J D q a else 0)
          (fun D _ => by
            split_ifs
            · exact hJ D q a
            · exact le_rfl) hD
        rwa [if_pos hqD] at hle) hC
  have hsum :
      (∑ q ∈ Icc 1 (Q X), ∑ a ∈ range q, L q a) ≤
        ((srSides X).card : ℝ) * ((4 / x X) * (m A + m A ^ 2 * srMaxDiv X / R)) := by
    have hex (q : ℕ) : (∑ a ∈ range q, L q a) =
        ∑ D ∈ srSides X, ∑ a ∈ range q, if q ∈ J_N D then J D q a else 0 := Finset.sum_comm
    simp_rw [hex]
    calc
      _ = ∑ D ∈ srSides X, ∑ q ∈ Icc 1 (Q X), ∑ a ∈ range q,
          if q ∈ J_N D then J D q a else 0 := Finset.sum_comm
      _ ≤ ∑ _D ∈ srSides X, (4 / x X) * (m A + m A ^ 2 * srMaxDiv X / R) := by
        refine Finset.sum_le_sum fun D hD => ?_
        have hpush (q : ℕ) :
          (∑ a ∈ range q, if q ∈ J_N D then J D q a else 0) =
            if q ∈ J_N D then ∑ a ∈ range q, J D q a else 0 := by split_ifs <;> simp
        simp_rw [hpush]
        rw [← Finset.sum_filter]
        exact (Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => (Finset.mem_filter.mp hq).2)
          fun q _ _ => Finset.sum_nonneg fun a _ => hJ D q a).trans
            (dyadic_height_integral hX3 (mem_sides_bounds hD).1 hR hA)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  calc
    _ ≤ ∑ i : wideCentres X, C * L i.val.1 i.val.2.1 :=
      Finset.sum_le_sum fun i _ => hchart i
    _ ≤ ∑ q ∈ Icc 1 (Q X), ∑ a ∈ range q, ∑ _j ∈ Finset.Icc (-1 : ℤ) 1, C * L q a :=
      sum_wideCentres_le X (fun q a _ => C * L q a) (fun q a _ => mul_nonneg hC (hL q a))
    _ = (3 * C) * (∑ q ∈ Icc 1 (Q X), ∑ a ∈ range q, L q a) := by
      have h3 : (Finset.Icc (-1 : ℤ) 1).card = 3 := by decide
      simp_rw [Finset.sum_const, nsmul_eq_mul, h3, Nat.cast_ofNat, ← mul_assoc, ← Finset.mul_sum]
    _ ≤ (3 * C) * (((srSides X).card : ℝ) *
        ((4 / x X) * (m A + m A ^ 2 * srMaxDiv X / R))) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by
      dsimp [C, t]
      have hη := SieveRangeLevels.eta_pos (one_lt_x hX3).le
      field_simp
      ring

/-- The elementary height bound costs an arbitrarily small power after
absorbing the divisor function, the number of dyads and the spectrum threshold. -/
theorem eventually_assigned_height_integral_le {level ε : ℝ} (hl : 0 < level) (hε : 0 < ε) :
    sr2Eventually fun X => ∀ (A : Finset ℕ) (R : ℝ) (U : wideCentres X → Set ℝ),
      0 < m A → 0 < R → A ⊆ Icc X (Y X) →
      (∀ i, MeasurableSet (U i)) → (∀ i, U i ⊆ wideCell X R i.val) →
      (∀ i α, α ∈ U i → level * srEta X * m A ≤ ‖srAhat A α‖) →
      (∑ i : wideCentres X, ∫ α in U i,
        (x X / chartHeight X i.val.1 (α - centre i.val)) ^ 2) ≤
        x X ^ ε * (x X * (1 / R + 1 / m A)) := by
  obtain ⟨Xd, _, hd⟩ := sr_divisor_budget_of (ε / 2) (by positivity)
  obtain ⟨Xl, _, hl'⟩ := ps_log_budget_of (96 / level ^ 2) (ε / 2) 11 (by positivity)
  refine ⟨max 4 (max Xd Xl), by omega, ?_⟩
  intro X hX A R U hm hR hA hU hc hr
  have hX3 : 3 ≤ X := by omega
  have hx := one_lt_x hX3
  have ht := Real.one_le_rpow hx.le (show 0 ≤ ε / 2 by positivity)
  have hdiv : (srMaxDiv X : ℝ) ≤ x X ^ (ε / 2) := by
    have hnat : srMaxDiv X ≤ ⌊x X ^ (ε / 2)⌋₊ := by
      apply Finset.sup_le
      intro n hn
      exact Nat.le_floor (hd X (by omega) n (Finset.mem_Icc.mp hn).1
        (by have := (Finset.mem_Icc.mp hn).2; omega))
    exact (Nat.cast_le.mpr hnat).trans (Nat.floor_le (by positivity))
  have hs : 48 * ((srSides X).card : ℝ) / (level * srEta X) ^ 2 ≤ x X ^ (ε / 2) := calc
    _ ≤ 48 * (2 * Goldbach.L X) / (level * srEta X) ^ 2 := by
      gcongr
      exact sides_card_log hX3
    _ = (96 / level ^ 2) * Goldbach.L X ^ 11 := by
      unfold srEta
      field_simp
      ring
    _ ≤ _ := by simpa [abs_of_pos (show 0 < 96 / level ^ 2 by positivity)] using hl' X (by omega)
  have hcost : (srMaxDiv X : ℝ) / R + 1 / m A ≤ x X ^ (ε / 2) * (1 / R + 1 / m A) := by
    rw [mul_add, mul_one_div, mul_one_div]
    exact add_le_add (div_le_div_of_nonneg_right hdiv hR.le) (div_le_div_of_nonneg_right ht hm.le)
  refine (assigned_height_integral_le (show 4 ≤ X by omega) hm hl hR hA hU hc hr).trans ?_
  calc
    _ ≤ x X ^ (ε / 2) * (x X * (x X ^ (ε / 2) * (1 / R + 1 / m A))) := by gcongr
    _ = _ := by
      rw [show ε = ε / 2 + ε / 2 by ring, Real.rpow_add (zero_lt_one.trans hx)]
      ring

end

end Goldbach.DoubleSieve5TypeI2Shell
