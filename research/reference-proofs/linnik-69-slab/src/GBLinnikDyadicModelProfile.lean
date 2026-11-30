import GBLinnikDyadicActualCover
import GBLinnikDyadicContinuumTail

open Real MeasureTheory Set Finset
noncomputable section
namespace GBLinnikDyadicModelProfile
open GBLinnikDyadicActualCover (tailTerm place)
open GBLinnikDyadicCompact (reduced principal_coefficient)
open GBLinnikMajorAnalyticCompactTransfer (main)
open GBLinnikMajorAnalyticCompactGauss (phase)
open GBLinnikMajorAnalyticCompactParseval (gaussMatrix packet_phase)
open GBLinnikMajorAnalyticCompactUniform (main_continuous)

local instance (k : ℕ) : NeZero (2^k : ℕ) := ⟨pow_ne_zero _ (by norm_num)⟩

def geom (N : ℕ) (β : ℝ) : ℂ := (N:ℂ)*main ((N:ℝ)*β)

def profile (N : ℕ) (x : ℝ) : ℝ :=
  √(‖geom N x‖^2+‖geom N (x-1/2)‖^2+‖geom N (x-1)‖^2)

theorem profile_nonneg (N : ℕ) (x : ℝ) : 0≤profile N x := Real.sqrt_nonneg _

theorem profile_cont (N : ℕ) : Continuous (profile N) := by
  have hc : Continuous (geom N) :=
    continuous_const.mul (main_continuous.comp (continuous_const.mul continuous_id))
  unfold profile
  exact Real.continuous_sqrt.comp ((hc.norm.pow 2).add
    ((hc.comp (continuous_id.sub continuous_const)).norm.pow 2) |>.add
    ((hc.comp (continuous_id.sub continuous_const)).norm.pow 2))

theorem profile_dominates_model (N k : ℕ) (a : ZMod (2^k)) (ha : a∈reduced k)
    (x β : ℝ) (hx : x=place k a+β ∨ (k=0 ∧ x=1+place k a+β)) :
    ‖tailTerm N k a β‖≤profile N x := by
  have hcop : a.val.Coprime (2^k) := (ZMod.isUnit_iff_coprime _ _).mp
    (by simpa only [ZMod.natCast_zmod_val] using (mem_filter.mp ha).2)
  have hphase : phase (2^k) a.val = fun t => ZMod.stdAddChar (a*t) := by
    funext t
    rw [packet_phase,ZMod.natCast_zmod_val]
  have hg := principal_coefficient k a.val hcop
  rw [hphase] at hg
  unfold tailTerm
  rw [show gaussMatrix a (1:DirichletCharacter ℂ (2^k)) =
    if k=0 then 1 else if k=1 then -1 else 0 from hg]
  by_cases hk : k=0
  · subst k
    have ha0 : a.val=0 := by
      have h := ZMod.val_lt a
      change a.val<1 at h
      omega
    simp only [ite_eq_left rfl] 
    norm_num
    have hc : place 0 a=0 := by simp [place,ha0]
    rcases hx with h|⟨_,h⟩
    · have hβ : β=x := by linarith
      rw [hβ]
      rw [← show ‖geom N x‖ = (N:ℝ)*‖main ((N:ℝ)*x)‖ by simp [geom,norm_mul]]
      unfold profile
      exact (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr (by nlinarith [sq_nonneg ‖geom N x‖,sq_nonneg ‖geom N (x-1/2)‖,sq_nonneg ‖geom N (x-1)‖])
    · have hβ : β=x-1 := by linarith
      rw [hβ]
      rw [← show ‖geom N (x-1)‖ = (N:ℝ)*‖main ((N:ℝ)*(x-1))‖ by simp [geom,norm_mul]]
      unfold profile
      exact (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr (by nlinarith [sq_nonneg ‖geom N x‖,sq_nonneg ‖geom N (x-1/2)‖,sq_nonneg ‖geom N (x-1)‖])
  · rw [ite_eq_right hk]
    by_cases hk1 : k=1
    · subst k
      have ha1 : a.val=1 := by
        have h := ZMod.val_lt a
        change a.val<2 at h
        have h₀ : a.val≠0 := by
          intro he
          rw [he] at hcop
          norm_num at hcop
        omega
      have hc : place 1 a=1/2 := by simp [place,ha1]
      have hβ : β=x-1/2 := by
        rcases hx with h|⟨h,_⟩
        · linarith
        · omega
      rw [hβ]
      norm_num
      rw [← show ‖geom N (x-1/2)‖ = (N:ℝ)*‖main ((N:ℝ)*(x-1/2))‖ by simp [geom,norm_mul]]
      unfold profile
      exact (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr (by nlinarith [sq_nonneg ‖geom N x‖,sq_nonneg ‖geom N (x-1/2)‖,sq_nonneg ‖geom N (x-1)‖])
    · rw [ite_eq_right hk1,zero_div,zero_mul,zero_mul,norm_zero]
      exact profile_nonneg _ _

theorem profile_memlp (N : ℕ) {E : Set ℝ} (hsub : E⊆Icc (0:ℝ) 1) :
    MemLp (profile N) 2 (volume.restrict E) := by
  apply (memLp_two_iff_integrable_sq_norm (profile_cont N).aestronglyMeasurable).mpr
  have hg : IntegrableOn (fun x => (profile N x)^2) E :=
    (((profile_cont N).pow 2).integrableOn_Icc (μ:=volume)).mono_set hsub
  simpa only [Real.norm_of_nonneg (profile_nonneg _ _),IntegrableOn] using hg

private theorem translate_tail (N : ℕ) (hN : 0<N) (R c : ℝ) (hR : 16≤R)
    {E : Set ℝ} (hE : MeasurableSet E) (haway : ∀ x∈E, R/N < |x-c|) :
    (∫ x in E, ‖geom N (x-c)‖^2) ≤ (2*(N:ℝ)*(GBLinnikLaplaceTail.coeff 0)^2)/(5*R^5) := by
  let T : Set ℝ := {x | R/(N:ℝ) < |x|}
  let f (x : ℝ) := ‖geom N x‖^2
  let g := T.indicator f
  have hT : MeasurableSet T := measurableSet_lt measurable_const continuous_abs.measurable
  have h := GBLinnikDyadicContinuumTail.physical_two_sided R (N:ℝ) hR (by exact_mod_cast hN)
  have hg : Integrable g volume := h.1.integrable_indicator hT
  have hp : MeasurePreserving (fun x : ℝ => x-c) volume volume := by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure ℝ) (-c)
  have he : MeasurableEmbedding (fun x : ℝ => x-c) := by
    rw [show (fun x : ℝ => x-c) = (Homeomorph.addRight (-c) : ℝ → ℝ) from
      funext (fun x => sub_eq_add_neg x c)]
    exact (Homeomorph.addRight (-c)).isClosedEmbedding.measurableEmbedding
  have hgF : Integrable (fun x => g (x-c)) volume := by
    change Integrable (g ∘ fun x : ℝ => x-c) volume
    rw [← he.integrable_map_iff, hp.map_eq]
    exact hg
  calc
    _ = ∫ x in E, g (x-c) := by
      apply setIntegral_congr_fun hE
      intro x hx
      exact (indicator_of_mem (haway x hx) f).symm
    _ ≤ ∫ x, g (x-c) := setIntegral_le_integral hgF
      (Filter.Eventually.of_forall (fun x => indicator_nonneg (fun y _ => sq_nonneg (‖geom N y‖)) (x-c)))
    _ = ∫ x, g x := hp.integral_comp he g
    _ = ∫ x in T, f x := integral_indicator hT
    _ ≤ _ := h.2

/-- An omitted region away from q=1 and q=2 has compact continuum-model
energy charged only by the three explicit tails. -/
theorem profile_energy (N : ℕ) (hN : 0<N) (R : ℝ) (hR : 16≤R)
    {E : Set ℝ} (hE : MeasurableSet E) (hsub : E⊆Icc (0:ℝ) 1)
    (haway : ∀ x∈E, R/N< |x| ∧ R/N< |x-1/2| ∧ R/N< |x-1|) :
    (∫ x in E, (profile N x)^2) ≤ (6*(N:ℝ)*(GBLinnikLaplaceTail.coeff 0)^2)/(5*R^5) := by
  have hc : Continuous (geom N) :=
    continuous_const.mul (main_continuous.comp (continuous_const.mul continuous_id))
  have hi (c : ℝ) : IntegrableOn (fun x => ‖geom N (x-c)‖^2) E :=
    ((hc.comp (continuous_id.sub continuous_const)).norm.pow 2).integrableOn_Icc (μ:=volume) |>.mono_set hsub
  have ha := translate_tail N hN R 0 hR hE (fun x hx => by simpa only [sub_zero] using (haway x hx).1)
  have hb := translate_tail N hN R (1/2) hR hE (fun x hx => (haway x hx).2.1)
  have hh := translate_tail N hN R 1 hR hE (fun x hx => (haway x hx).2.2)
  simp only [sub_zero] at ha
  have he (x : ℝ) : (profile N x)^2 = ‖geom N (x-0)‖^2+‖geom N (x-1/2)‖^2+‖geom N (x-1)‖^2 := by
    unfold profile
    rw [Real.sq_sqrt (by positivity),sub_zero]
  simp_rw [he]
  have h01 : IntegrableOn (fun x => ‖geom N (x-0)‖^2+‖geom N (x-1/2)‖^2) E := by
    exact (hi 0).add (hi (1/2))
  rw [integral_add h01 (hi 1),integral_add (hi 0) (hi (1/2))]
  simp only [sub_zero]
  exact (add_le_add (add_le_add ha hb) hh).trans_eq (by ring)

#print axioms profile_dominates_model
#print axioms profile_energy
end GBLinnikDyadicModelProfile
