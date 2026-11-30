import GBLinnikMGlobTransition
import LinnikArcGeometry

open Real
namespace GBLinnikMGlobPointwise
open GBLinnikSmallPhysicalParameters GBLinnikSmallScalar
noncomputable section
open scoped Classical

/-- Real Dirichlet center with the reduced denominator and strong width. -/
def IsDirichlet (N : ℕ) (θ : ℝ) (r : ℚ) : Prop :=
  (r.den:ℝ) ≤ QD (Yof N) ∧ |θ-(r:ℝ)| ≤ 1/((r.den:ℝ)*QD (Yof N))

/-- Reduced rational support of the globally truncated pole. -/
def IsGlobal (N : ℕ) (θ : ℝ) (r : ℚ) : Prop :=
  (r.den:ℝ) ≤ Qglob N ∧ |θ-(r:ℝ)| ≤ 1/(4*(r.den:ℝ)*Qglob N)

def centeredPole (N : ℕ) (θ : ℝ) (r : ℚ) : ℂ :=
  pole r.den (Yof N) (θ-(r:ℝ))

def globalPole (N : ℕ) (θ : ℝ) : ℂ :=
  if h : ∃ r, IsGlobal N θ r then centeredPole N θ h.choose else 0

def largeCoef (N : ℕ) : ℝ :=
  (299/40:ℝ)/(25*(6/5:ℝ)^(1/4:ℝ)*Real.log (Yof N))

def shoulderCoef (N : ℕ) : ℝ :=
  (7:ℝ)*cD/(2*π*(Yof N)^(1/4:ℝ)*Real.log (Yof N))

def scale (N : ℕ) : ℝ := (Yof N)^(3/4:ℝ)*Real.log (Yof N)

private lemma frozen_one_le {N : ℕ} (hN : (2^13-2)*2^61+4*10^18<N) :
    1 ≤ Yof N := (by norm_num : (1:ℝ)≤10^22).trans
  (GBLinnikCentralPrincipalGamma.physical_threshold hN)

theorem dirichlet_exists {N : ℕ} (hN : (2^13-2)*2^61+4*10^18<N) (θ : ℝ) :
    ∃ r, IsDirichlet N θ r := by
  obtain ⟨r, _, hq, ha, _⟩ := LinnikArcGeometry.dirichlet_sqrt θ (Yof N) (frozen_one_le hN)
  exact ⟨r,hq,ha⟩

theorem global_unique {N : ℕ} (hN : (2^13-2)*2^61+4*10^18<N)
    {θ : ℝ} {r s : ℚ} (hr : IsGlobal N θ r) (hs : IsGlobal N θ s) : r=s := by
  have hNpos : 0<N := (Nat.zero_le _).trans_lt hN
  exact LinnikArcGeometry.global_core_nonoverlap (by exact_mod_cast hNpos)
    hr.1 hs.1 hr.2 hs.2

lemma dirichlet_implies_global {N : ℕ} (hN : (2^13-2)*2^61+4*10^18<N)
    {θ : ℝ} {r : ℚ} (hr : IsDirichlet N θ r) (hq : (r.den:ℝ)≤Qglob N) :
    IsGlobal N θ r := by
  letI : NeZero r.den := ⟨r.pos.ne'⟩
  exact ⟨hq, hr.2.trans (widths_nested hN)⟩

lemma global_den_dirichlet {N : ℕ} (hN : (2^13-2)*2^61+4*10^18<N)
    {θ : ℝ} {s : ℚ} (hs : IsGlobal N θ s) : (s.den:ℝ) ≤ QD (Yof N) := by
  have hY : 0<Yof N := zero_lt_one.trans_le (frozen_one_le hN)
  have hQ : 0 < Qglob N := by rw [Qglob_scale hY]; positivity
  exact hs.1.trans (by linarith only [hQ, global_cutoff_le_dirichlet hN])

theorem globalPole_eq {N : ℕ} (hN : (2^13-2)*2^61+4*10^18<N)
    {θ : ℝ} {s : ℚ} (hs : IsGlobal N θ s) : globalPole N θ = centeredPole N θ s := by
  classical
  let h : ∃ r, IsGlobal N θ r := ⟨s,hs⟩
  unfold globalPole
  rw [dif_pos h, global_unique hN h.choose_spec hs]

theorem globalPole_zero {N : ℕ} {θ : ℝ} (h : ¬∃ r, IsGlobal N θ r) :
    globalPole N θ = 0 := by
  unfold globalPole
  rw [dif_neg h]

/-- Select the global center itself whenever it is in the narrower Dirichlet
arc. Otherwise any Dirichlet approximation has a large denominator. -/
theorem select_center {N : ℕ} (hN : (2^13-2)*2^61+4*10^18<N) (θ : ℝ) :
    ∃ r, IsDirichlet N θ r ∧
      (IsGlobal N θ r ∨
        (Qglob N < (r.den:ℝ) ∧ ¬∃ s, IsGlobal N θ s ∧ IsDirichlet N θ s)) := by
  obtain ⟨r,hr⟩ := dirichlet_exists hN θ
  by_cases h : ∃ s, IsGlobal N θ s ∧ IsDirichlet N θ s
  · obtain ⟨s, hs, hd⟩ := h
    exact ⟨s,hd,Or.inl hs⟩
  · refine ⟨r,hr,Or.inr ⟨?_,h⟩⟩
    by_contra! hq
    exact h ⟨r,dirichlet_implies_global hN hr hq,hr⟩

/-- Case selection and exact pointwise discrepancy with the globally
truncated pole. This does not hide any overlap estimate in a premise. -/
theorem select_center_pole_error {N : ℕ} (hN : (2^13-2)*2^61+4*10^18<N)
    (hmax : N≤2^143) (θ : ℝ) :
    ∃ r, IsDirichlet N θ r ∧
      (IsGlobal N θ r → centeredPole N θ r = globalPole N θ) ∧
      ‖centeredPole N θ r - globalPole N θ‖ ≤ (largeCoef N+shoulderCoef N)*scale N := by
  have hY : 0<Yof N := zero_lt_one.trans_le (frozen_one_le hN)
  have hL : 0<Real.log (Yof N) := lt_of_lt_of_le (by norm_num) (lower_log hN)
  have hB1 : 0≤largeCoef N*scale N := by unfold largeCoef scale; positivity
  have hB2 : 0≤shoulderCoef N*scale N := by unfold shoulderCoef scale cD; positivity
  have hT : largeCoef N*scale N+shoulderCoef N*scale N = (largeCoef N+shoulderCoef N)*scale N :=
    (add_mul _ _ _).symm
  obtain ⟨r,hr,hcase⟩ := select_center hN θ
  refine ⟨r, hr, (fun h => (globalPole_eq hN h).symm), ?_⟩
  rw [←hT]
  rcases hcase with hg | ⟨hbig,hnomatch⟩
  · rw [globalPole_eq hN hg,sub_self,norm_zero]
    exact add_nonneg hB1 hB2
  · letI : NeZero r.den := ⟨r.pos.ne'⟩
    have hBr : ‖centeredPole N θ r‖ ≤ largeCoef N*scale N :=
      large_q_slab hN hmax hbig.le hr.1
    have hBg : ‖globalPole N θ‖ ≤ shoulderCoef N*scale N := by
      by_cases hex : ∃ s, IsGlobal N θ s
      · obtain ⟨s,hs⟩ := hex
        letI : NeZero s.den := ⟨s.pos.ne'⟩
        rw [globalPole_eq hN hs]
        by_cases ha : |θ-(s:ℝ)| ≤ 1/((s.den:ℝ)*QD (Yof N))
        · exact (hnomatch ⟨s,hs,global_den_dirichlet hN hs,ha⟩).elim
        · exact shoulder_slab hN hmax hs.1 (le_of_lt (lt_of_not_ge ha))
      · rw [globalPole_zero hex,norm_zero]
        exact hB2
    exact (norm_sub_le _ _).trans (add_le_add hBr hBg)

#print axioms select_center
#print axioms select_center_pole_error
end
end GBLinnikMGlobPointwise
