import Goldbach.LinnikDefs
import Goldbach.PowerSavingElementary

namespace Goldbach.LinnikMass

open Finset Linnik Filter MeasureTheory Set
open scoped Topology

noncomputable section

@[fun_prop] lemma continuous_e : Continuous e := by
  unfold e
  fun_prop

@[fun_prop] lemma continuous_expSum (v : ℕ → ℂ) (N : ℕ) :
    Continuous (expSum v N) := by
  unfold expSum
  fun_prop

@[fun_prop] lemma continuous_F (X : ℕ) : Continuous (F X) :=
  continuous_expSum _ _

@[fun_prop] lemma continuous_stepError (X d : ℕ) : Continuous (stepError X d) := by
  unfold stepError S
  fun_prop

@[fun_prop] lemma continuous_negativeBlock (H : ℕ) : Continuous (negativeBlock H) := by
  unfold negativeBlock
  fun_prop

@[fun_prop] lemma continuous_poly (ρ : Coeff) : Continuous (poly ρ) := by
  unfold poly
  fun_prop

@[fun_prop] lemma continuous_bilinSum (a b : ℕ → ℂ) (M Z : ℕ) :
    Continuous (bilinSum a b M Z) := by
  unfold bilinSum
  fun_prop

@[fun_prop] lemma continuous_piece (T : Piece) : Continuous T.val := by
  unfold Piece.val
  fun_prop

@[fun_prop] lemma continuous_residual {n : ℕ} (X : ℕ) (T : Fin n → Piece) :
    Continuous (residual X T) := by
  unfold residual
  fun_prop

@[fun_prop] lemma continuous_fejer (L : ℕ) : Continuous (fejerKernel L) := by
  unfold fejerKernel
  fun_prop

@[fun_prop] lemma continuous_rowKernel (M Z : ℕ) :
    Continuous (fun p : ℝ × ℝ => rowKernel M Z p.1 p.2) := by
  unfold rowKernel
  fun_prop

lemma measurableSet_circle : MeasurableSet circle := measurableSet_Ico

scoped instance : IsFiniteMeasure haar where
  measure_univ_lt_top := by
    rw [haar, Measure.restrict_apply_univ, circle, Real.volume_Ico]
    simp

lemma integrable_haar {V : Type*} [NormedAddCommGroup V] {g : ℝ → V} (hg : Continuous g) :
    Integrable g haar :=
  (hg.continuousOn.integrableOn_Icc (μ := volume)).mono_set Ico_subset_Icc_self

lemma integrable_haar_restrict {V : Type*} [NormedAddCommGroup V] {g : ℝ → V}
    (hg : Continuous g) (E : Set ℝ) : Integrable g (haar.restrict E) :=
  (integrable_haar hg).mono_measure Measure.restrict_le_self

lemma mass_le_const {E : Set ℝ} {v : ℝ → ℂ} (hE : MeasurableSet E) (hv : Continuous v)
    {C : ℝ} (hC : ∀ α ∈ E, ‖v α‖ ^ 2 ≤ C) : mass E v ≤ C * haar.real E := by
  unfold mass
  calc
    _ ≤ ∫ _ in E, C ∂haar :=
      integral_mono_ae (integrable_haar_restrict (hv.norm.pow 2) E)
        ((integrable_haar (continuous_const : Continuous (fun _ : ℝ => C))).mono_measure
          Measure.restrict_le_self)
        ((ae_restrict_mem hE).mono hC)
    _ = _ := by rw [integral_const, measureReal_restrict_apply_univ, smul_eq_mul, mul_comm]

lemma eventually_log_le (C h : ℝ) (n : ℕ) (hh : 0 < h) :
    ∀ᶠ X : ℕ in atTop, |C| * L X ^ n ≤ x X ^ h := by
  obtain ⟨X₀, _, hX₀⟩ := ps_log_budget_of C h n hh
  exact eventually_atTop.mpr ⟨X₀, hX₀⟩

lemma eventually_const_le (C h : ℝ) (hh : 0 < h) :
    ∀ᶠ X : ℕ in atTop, C ≤ x X ^ h :=
  (eventually_log_le C h 0 hh).mono fun X hX => (le_abs_self C).trans (by simpa using hX)

lemma isClosed_region (γ : ℝ) : IsClosed (region γ) := by
  let U := {w : ℂ // ‖w‖ = 1}
  have he : region γ = {z : ℂ | ‖z‖ ≤ 1} ∩
      ⋂ w : U, {z | projection w.val z ^ 2 ≤ γ ^ 2 * moment w.val z} := by
    ext z
    simp only [region, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    exact and_congr_right fun _ => ⟨fun h w => h w w.property, fun h w hw => h ⟨w, hw⟩⟩
  rw [he]
  refine (isClosed_le continuous_norm continuous_const).inter (isClosed_iInter fun w => ?_)
  unfold projection moment
  exact isClosed_le (by fun_prop) (by fun_prop)

@[fun_prop] lemma continuous_zMean (l : ℕ) : Continuous (zMean l) := by
  unfold zMean G
  fun_prop

lemma measurableSet_bad (N : ℕ) : MeasurableSet (bad N) :=
  measurableSet_circle.inter
    ((isClosed_region lam).measurableSet.preimage (continuous_zMean _).measurable).compl

lemma shell_subset_bad (X : ℕ) : shell X ⊆ bad (Y X) := fun _ h => h.1

lemma bad_subset_circle (N : ℕ) : bad N ⊆ circle := fun _ h => h.1

lemma shell_subset_circle (X : ℕ) : shell X ⊆ circle :=
  (shell_subset_bad X).trans (bad_subset_circle _)

private def liftedArc (q n : ℕ) (k : ℤ) (α : ℝ) : ArcData :=
  ⟨q, n, α - (n : ℝ) / q - k, k⟩

private lemma measurableSet_arc_test (X q n : ℕ) (k : ℤ) :
    MeasurableSet {α : ℝ | Arc (Q X) α (liftedArc q n k α) ∧
      Bmin X ≤ B X (liftedArc q n k α)} := by
  have hβ : Continuous (fun α => (liftedArc q n k α).β) := by
    unfold liftedArc
    fun_prop
  have hb : Continuous (fun α => B X (liftedArc q n k α)) := by
    unfold B
    change Continuous (fun α => (q : ℝ) * (1 + x X * |(liftedArc q n k α).β|))
    fun_prop
  have he : ∀ α : ℝ, α = (n : ℝ) / q + (α - (n : ℝ) / q - k) + k := by
    intro α
    ring
  have htest :
      {α : ℝ | Arc (Q X) α (liftedArc q n k α) ∧ Bmin X ≤ B X (liftedArc q n k α)} =
      {α : ℝ | 1 ≤ q ∧ q ≤ Q X ∧ n.Coprime q ∧
        |(liftedArc q n k α).β| ≤ 1 / (((Q X : ℝ) + 1) * q) ∧
        Bmin X ≤ B X (liftedArc q n k α)} := by
    ext α
    change (_ ∧ _ ∧ _ ∧ _ ∧ (α = (n : ℝ) / q + (α - (n : ℝ) / q - k) + k)) ∧ _ ↔ _
    rw [show (α = (n : ℝ) / q + (α - (n : ℝ) / q - k) + k) ↔ True from
      iff_true_intro (he α)]
    simp only [Set.mem_ofPred_eq, liftedArc, and_true, and_assoc]
  rw [htest]
  exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
    ((MeasurableSet.const _).inter ((isClosed_le hβ.abs continuous_const).measurableSet.inter
      (isClosed_le continuous_const hb).measurableSet)))

lemma measurableSet_shell (X : ℕ) : MeasurableSet (shell X) := by
  have hu : {α : ℝ | ∃ d : ArcData, Arc (Q X) α d ∧ Bmin X ≤ B X d} =
      ⋃ q : ℕ, ⋃ n : ℕ, ⋃ k : ℤ,
        {α : ℝ | Arc (Q X) α (liftedArc q n k α) ∧
          Bmin X ≤ B X (liftedArc q n k α)} := by
    ext α
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨q, n, β, k⟩, ha, hb⟩
      have he := ha.2.2.2.2
      change α = (n : ℝ) / q + β + k at he
      have hβ : α - (n : ℝ) / q - k = β := by linarith only [he]
      exact ⟨q, n, k, by simpa only [liftedArc, hβ] using ha,
        by simpa only [liftedArc, hβ] using hb⟩
    · rintro ⟨q, n, k, ha, hb⟩
      exact ⟨liftedArc q n k α, ha, hb⟩
  change MeasurableSet (bad (Y X) ∩ ({α | 2 * level X ≤ ‖F X α‖} ∩
    {α | ∃ d : ArcData, Arc (Q X) α d ∧ Bmin X ≤ B X d}))
  rw [hu]
  exact (measurableSet_bad _).inter
    ((isClosed_le continuous_const (continuous_F X).norm).measurableSet.inter
      (MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun n =>
        MeasurableSet.iUnion fun k => measurableSet_arc_test X q n k))

end
end Goldbach.LinnikMass
