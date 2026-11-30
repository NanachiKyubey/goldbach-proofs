import GBLinnikDyadicChartIntegral
import GBLinnikDyadicCoverEnergy
import GBLinnikMajorAnalyticCompactPrimePower
import GBLinnikMajorAnalyticCompactQ1Phase

open MeasureTheory Set Finset
open scoped BigOperators
noncomputable section
namespace GBLinnikDyadicActualCover
open GBLinnikTransfer GBLinnikDyadicArcGeometry GBLinnikDyadicChartIntegral
open GBLinnikDyadicVertical (width)
open GBLinnikDyadicCompact (reduced)
open GBLinnikMajorAnalyticCompactCorrections (centeredPrime)
open GBLinnikMajorAnalyticCompactFullQ (arcNorm)
open GBLinnikMajorAnalyticCompactGauss (compactPrime)
open GBLinnikMajorAnalyticCompactTransfer (main)
open GBLinnikMajorAnalyticCompactPrimePower (oddPrime primeError vonMangoldt_oddPrime_eq)
open GBLinnikMajorAnalyticCompactParseval (gaussMatrix)
open GBLinnikMajorAnalyticWindow (l2)
open GBLinnikMajorAnalyticCompactGeometryPull (wave_period_one)

local instance (k : ℕ) : NeZero (2^k : ℕ) := ⟨pow_ne_zero _ (by norm_num)⟩

abbrev Chart (n : ℕ) := Σ k : Fin n, ↥(reduced k.val)

def place (k : ℕ) (a : ZMod (2^k)) : ℝ := (a.val:ℝ)/(2:ℝ)^k

def tailTerm (N k : ℕ) (a : ZMod (2^k)) (β : ℝ) : ℂ :=
  gaussMatrix a (1 : DirichletCharacter ℂ (2^k))/((2^k:ℕ).totient:ℂ) *
    (N:ℂ)*main ((N:ℝ)*β)

def chartError (N n : ℕ) (d : ℝ) (i : Chart n) : ℝ → ℝ :=
  chart i.1.val (place i.1.val i.2.val) d (centeredPrime N i.2.val)

private theorem center_cont (N k : ℕ) (a : ZMod (2^k)) :
    Continuous (centeredPrime N a) := by
  unfold centeredPrime compactPrime
  apply Continuous.sub
  · apply continuous_finsetSum
    intro j _
    unfold GBLinnikFourier.wave
    fun_prop
  · exact continuous_const.mul (GBLinnikMajorAnalyticCompactUniform.main_continuous.comp
      (continuous_const.mul continuous_id))

private theorem compact_period (N : ℕ) : Function.Periodic (compactPrime N) 1 := by
  intro x
  unfold compactPrime
  apply sum_congr rfl
  intro j _
  rw [wave_period_one (j:ℤ) x]

private theorem pp_memlp (N : ℕ) {E : Set ℝ} (hE : MeasurableSet E)
    (hsub : E⊆Icc (0:ℝ) 1) : MemLp (fun x => ‖primeError N x‖) 2 (volume.restrict E) := by
  have hc : Continuous (primeError N) := by
    unfold primeError
    apply continuous_finsetSum
    intro j _
    unfold GBLinnikFourier.wave
    fun_prop
  have hI : IntegrableOn (fun x => ‖primeError N x‖^2) E :=
    (hc.norm.pow 2).integrableOn_Icc.mono_set hsub
  refine (memLp_two_iff_integrable_sq_norm hc.norm.aestronglyMeasurable).mpr ?_
  simpa only [Real.norm_of_nonneg (norm_nonneg _), IntegrableOn] using hI

/-- Sum of compact prime energy over an omitted subset of the circle, with
only the physical continuum pole tail left as an input. -/
theorem actual_omitted_energy (N n M : ℕ) (hn : 0<n) (hM : 2≤M)
    {E : Set ℝ} (hE : MeasurableSet E) (hsub : E⊆Icc (0:ℝ) 1)
    (hbad : ∀ x∈E, ∃ k<n, extremeCylinder M (Int.fract ((2:ℝ)^k*x)))
    (m : ℝ → ℝ) (hm₀ : ∀ x, 0≤m x) (hm : MemLp m 2 (volume.restrict E))
    (hModel : ∀ x∈E, ∀ k<n, ∀ a∈reduced k, ∀ β,
      |β|≤width k (1/(2:ℝ)^M) →
      (x=place k a+β ∨ (k=0 ∧ x=1+place k a+β)) →
      ‖tailTerm N k a β‖≤m x) :
    √(∫ x in E, ‖oddPrime N x‖^2) ≤
      √(∑ k ∈ range n, (arcNorm (reduced k) (width k (1/(2:ℝ)^M)) (centeredPrime N))^2) +
        l2 (volume.restrict E) (fun x => ‖primeError N x‖) + l2 (volume.restrict E) m := by
  classical
  let d := 1/(2:ℝ)^M
  have hd : 0≤d := by unfold d; positivity
  have hd' : d<1/2 := by
    have hp : (4:ℝ)≤(2:ℝ)^M := by
      convert (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hM :
        (2:ℝ)^2 ≤ (2:ℝ)^M) using 1 <;> norm_num
    unfold d
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith
  let a (i : Chart n) := chartError N n d i
  have hc (i : Chart n) := chart_sq i.1.val (place i.1.val i.2.val) d
    (centeredPrime N i.2.val) (center_cont N _ _) hd hd' hE
  have hn0 : (0:ZMod (2^(0:ℕ))) ∈ reduced 0 := by
    have h : (0:ZMod (2^(0:ℕ)))=1 := by apply ZMod.val_injective (n:=1); decide
    exact mem_filter.mpr ⟨mem_univ _,h ▸ isUnit_one⟩
  have hzero : place 0 (0:ZMod (2^(0:ℕ))) = 0 := by simp [place]
  have hbranch (x : ℝ) (hx : x∈E) (k : ℕ) (hk : k<n) (b : ZMod (2^k))
      (hb : b∈reduced k) (β : ℝ)
      (hβ : |β|≤width k d)
      (hxy : x=place k b+β ∨ (k=0 ∧ x=1+place k b+β)) :
      ‖oddPrime N x‖≤‖centeredPrime N b β‖+‖primeError N x‖+m x := by
    have hPos : compactPrime N x=compactPrime N (place k b+β) := by
      rcases hxy with h|⟨_,h⟩
      · rw [h]
      · rw [h,show 1+place k b+β=(place k b+β)+1 by ring,compact_period]
    have hEq : compactPrime N x = centeredPrime N b β + tailTerm N k b β := by
      rw [hPos]
      unfold centeredPrime tailTerm place
      push_cast
      ring
    have hE : oddPrime N x = centeredPrime N b β + tailTerm N k b β - primeError N x := by
      rw [vonMangoldt_oddPrime_eq] at hEq
      linear_combination hEq
    rw [hE]
    exact (norm_sub_le _ _).trans (by
      have h1 := norm_add_le (centeredPrime N b β) (tailTerm N k b β)
      have h2 := hModel x hx k hk b hb β hβ hxy
      linarith)
  have hCover : ∀ᵐ x ∂volume.restrict E, ∃ i∈(univ : Finset (Chart n)),
      ‖oddPrime N x‖≤a i x+‖primeError N x‖+m x := by
    rw [ae_restrict_iff' hE]
    apply Filter.Eventually.of_forall
    intro x hx
    obtain ⟨k,hk,hX⟩ := hbad x hx
    rcases cylinder_reduced k M (by omega) (hsub hx) hX with hp | hm | ⟨j,hj,b,hb,hr⟩
    · let i : Chart n := ⟨⟨0,hn⟩,⟨0,hn0⟩⟩
      refine ⟨i,mem_univ _,?_⟩
      have hs := hbranch x hx 0 hn 0 hn0 x (by simpa only [width,pow_zero,one_mul] using hp)
        (Or.inl (by rw [hzero,zero_add]))
      have ha : ‖centeredPrime N (0:ZMod (2^(0:ℕ))) x‖ ≤ a i x := by
        have h0 : x∈Icc (0:ℝ) d := ⟨(hsub hx).1,le_trans (le_abs_self x) hp⟩
        simp only [a,i,chartError,chart,dite_eq_left rfl,ite_eq_left rfl,indicator_of_mem h0]
        exact le_add_of_nonneg_right (indicator_nonneg (fun _ _ => norm_nonneg _) x)
      linarith
    · let i : Chart n := ⟨⟨0,hn⟩,⟨0,hn0⟩⟩
      refine ⟨i,mem_univ _,?_⟩
      have hs := hbranch x hx 0 hn 0 hn0 (x-1)
        (by simpa only [width,pow_zero,one_mul] using hm)
        (Or.inr ⟨rfl,by rw [hzero]; ring⟩)
      have ha : ‖centeredPrime N (0:ZMod (2^(0:ℕ))) (x-1)‖ ≤ a i x := by
        have h1 : x∈Icc (1-d) 1 := ⟨by linarith [(abs_le.mp hm).1],(hsub hx).2⟩
        simp only [a,i,chartError,chart,dite_eq_left rfl,ite_eq_left rfl,indicator_of_mem h1]
        exact le_add_of_nonneg_left (indicator_nonneg (fun _ _ => norm_nonneg _) x)
      linarith
    · by_cases hj0 : j=0
      · subst j
        have hb0 : b.val=0 := by
          have h := ZMod.val_lt b
          change b.val<1 at h
          omega
        have hp : |x|≤d := by simpa only [hb0,width,pow_zero,one_mul,Nat.cast_zero,zero_div,sub_zero] using hr
        let i : Chart n := ⟨⟨0,hn⟩,⟨0,hn0⟩⟩
        refine ⟨i,mem_univ _,?_⟩
        have hs := hbranch x hx 0 hn 0 hn0 x (by simpa only [width,pow_zero,one_mul] using hp)
          (Or.inl (by rw [hzero,zero_add]))
        have ha : ‖centeredPrime N (0:ZMod (2^(0:ℕ))) x‖ ≤ a i x := by
          have h0 : x∈Icc (0:ℝ) d := ⟨(hsub hx).1,le_trans (le_abs_self x) hp⟩
          simp only [a,i,chartError,chart,dite_eq_left rfl,ite_eq_left rfl,indicator_of_mem h0]
          exact le_add_of_nonneg_right (indicator_nonneg (fun _ _ => norm_nonneg _) x)
        linarith
      · let i : Chart n := ⟨⟨j,hj.trans_lt hk⟩,⟨b,hb⟩⟩
        refine ⟨i,mem_univ _,?_⟩
        have hβ : |x-place j b|≤width j d := hr
        have hX := abs_le.mp hβ
        have h0 : x∈Icc (-width j d+place j b) (width j d+place j b) :=
          ⟨by linarith [hX.1],by linarith [hX.2]⟩
        have hs := hbranch x hx j (hj.trans_lt hk) b hb (x-place j b) hβ (Or.inl (by ring))
        simpa [a,i,chartError,chart,hj0,h0] using hs
  have hA := GBLinnikDyadicCoverEnergy.covered_l2 (volume.restrict E) (univ : Finset (Chart n))
    (oddPrime N) a (fun x => ‖primeError N x‖) m (fun _ => norm_nonneg _) hm₀
    (pp_memlp N hE hsub) hm (fun i _ => chart_nonneg _ _ _ _) (fun i _ => (hc i).1) hCover
  apply hA.trans
  apply add_le_add (add_le_add ?_ le_rfl) le_rfl
  apply Real.sqrt_le_sqrt
  have hS := sum_le_sum (s:=(univ : Finset (Chart n))) (fun i _ => (hc i).2)
  apply hS.trans_eq
  rw [Fintype.sum_sigma]
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro k _
  unfold arcNorm
  rw [Real.sq_sqrt (intervalIntegral.integral_nonneg (by
    have h : 0≤width k.val d := by unfold width; positivity
    linarith) (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _)))]
  rw [intervalIntegral.integral_finsetSum]
  · exact (reduced k.val).sum_coe_sort (fun i => ∫ β in -width k.val d..width k.val d, ‖centeredPrime N i β‖^2)
  · intro x _
    exact ((center_cont N k.val x).norm.pow 2).intervalIntegrable _ _

#print axioms actual_omitted_energy
end GBLinnikDyadicActualCover
