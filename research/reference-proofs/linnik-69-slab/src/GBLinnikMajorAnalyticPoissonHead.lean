import GBLinnikMajorAnalyticPoissonWindows

open Complex Finset Set Real
namespace GBLinnikMajorAnalyticPoissonHead
open GBLinnikMajorAnalyticPoissonMoments GBLinnikMajorAnalyticPoissonWeighted
open GBLinnikMajorAnalyticRowsRepeated
open GBLinnikMajorAnalyticAmplitude GBLinnikMajorAnalyticWindowFrozen
open GBLinnikMajorAnalyticSpectralSummability

noncomputable section
def headT : ℝ := 2 * Real.exp 1
def headB (q : ℕ) (κ : ℝ) := (15/2:ℝ)*(rowBudget q headT + κ + 1/10)

lemma headT_bounds : 5 ≤ headT ∧ headT ≤ 11/2 := by
  unfold headT
  constructor <;> linarith [Real.exp_one_gt_d9,Real.exp_one_lt_d9]

lemma mass_ge_head : (3/10:ℝ) ≤ mass headT := by
  change (3/10:ℝ) ≤ GBLinnikE2Mass.mass headT
  have hT : 0<headT := lt_of_lt_of_le (by norm_num) headT_bounds.1
  have hh := GBLinnikE2Mass.mass_lower (T:=headT) (h:=2) hT (by norm_num)
  norm_num [Real.arctan_one] at hh
  have hlog : Real.log 2 ≤ (3/4:ℝ) := by
    apply (Real.log_le_iff_le_exp (by norm_num)).mpr
    have h' := Real.sum_le_exp_of_nonneg (x:=3/4) (by norm_num) 4
    norm_num [Finset.sum_range_succ,Nat.factorial] at h'
    linarith
  have hx : (2/headT) * Real.log 2 ≤ 3/10 := by
    have ht := headT_bounds.1
    rw [div_mul_eq_mul_div, div_le_iff₀ hT]
    linarith
  have hb : (3/10:ℝ) ≤ (2/Real.pi)*(Real.pi/4-(2/headT)*Real.log 2) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ Real.pi_pos]
    linarith only [hx,Real.pi_gt_three]
  exact hb.trans hh

lemma head_pointwise_finite {ι : Type*} (S : Finset ι) (γ : ι → ℝ)
    {q : ℕ} [NeZero q] {κ ε v : ℝ} (hκ : 0≤κ) (he : |ε|≤1) (hv : 0≤v) (hv' : v≤1)
    (hr : ∀ t, ∑ i ∈ S, K (t-γ i) ≤ rowBudget q t+κ)
    (c : ι → ℂ) (hc : ∀ i, ‖c i‖≤1) :
    ‖∑ i ∈ S, c i * amp ε (γ i) v * phase (-γ i) v‖ ≤ headB q κ := by
  let L := rowBudget q headT+κ+1/10
  let R := ∑ i ∈ S, f 0 (γ i/headT)
  have hT : 0<headT := lt_of_lt_of_le (by norm_num) headT_bounds.1
  have hL : 0≤L := by unfold L; positivity [rowBudget_nonneg (q:=q) headT]
  have hp : 0<2*Real.pi*mass headT := by positivity [Real.pi_pos,mass_ge_head]
  have hR := row_raw_moment S γ (n:=0) (Or.inl rfl) hT (rowBudget q headT+κ) (1/5)
    (fun t => (hr t).trans (log_row_quad hT _ _))
  norm_num [Nat.factorial] at hR
  have hh : (2*Real.pi*mass headT)*R ≤ headT*L := by
    convert hR using 1 <;> unfold L R <;> ring
  calc
    _ ≤ ∑ i ∈ S, ‖c i * amp ε (γ i) v * phase (-γ i) v‖ := norm_sum_le _ _
    _ ≤ Real.sqrt (2*Real.pi)*R := by
      unfold R
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      simp only [norm_mul,phase_norm,mul_one]
      have h0 := (mul_le_of_le_one_left (norm_nonneg _) (hc i)).trans (amp_norm_decay hv he (γ i))
      apply h0.trans
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold f headT
      rw [pow_zero,one_mul,Real.exp_le_exp,abs_div,abs_of_pos (by positivity : 0<2*Real.exp 1),Real.exp_neg]
      have hE : (Real.exp 1)⁻¹ ≤ (Real.exp v)⁻¹ :=
        inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.mpr hv')
      have h := mul_le_mul_of_nonneg_right (neg_le_neg hE) (abs_nonneg (γ i))
      convert h using 1 <;> ring
    _ ≤ headB q κ := by
      have hπ : (22/9:ℝ) ≤ Real.sqrt (2*Real.pi) := by
        apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
        linarith [Real.pi_gt_three]
      have hc' : headT ≤ (15/2:ℝ)*Real.sqrt (2*Real.pi)*mass headT := by
        calc
          _ ≤ 11/2 := headT_bounds.2
          _ = (15/2:ℝ)*(22/9)*(3/10) := by norm_num
          _ ≤ _ := by
            exact mul_le_mul (mul_le_mul_of_nonneg_left hπ (by norm_num)) mass_ge_head
              (by norm_num) (by positivity)
      have hs : 0<Real.sqrt (2*Real.pi) := Real.sqrt_pos.2 (by positivity)
      unfold headB
      change Real.sqrt (2*Real.pi)*R ≤ (15/2)*L
      apply le_of_mul_le_mul_right ?_ (mul_pos hs (by linarith only [mass_ge_head] : 0 < mass headT))
      have h := hh.trans (mul_le_mul_of_nonneg_right hc' hL)
      rw [show Real.sqrt (2*Real.pi) * R * (Real.sqrt (2*Real.pi)*mass headT) =
        (2*Real.pi*mass headT)*R by
          calc
            _ = (Real.sqrt (2*Real.pi))^2*mass headT*R := by ring
            _ = _ := by rw [Real.sq_sqrt (by positivity)]]
      convert h using 1 <;> ring

lemma head_pointwise {ι : Type*} (γ : ι → ℝ)
    {q : ℕ} [NeZero q] {κ ε v : ℝ} (hκ : 0≤κ) (he : |ε|≤1) (hv : 0≤v) (hv' : v≤1)
    (hR : Summable (fun i => 4/(4+(γ i)^2)))
    (hr : ∀ S : Finset ι, ∀ t, ∑ i ∈ S, K (t-γ i) ≤ rowBudget q t+κ)
    (c : ι → ℂ) (hc : ∀ i, ‖c i‖≤1) :
    ‖∑' i, c i * amp ε (γ i) v * phase (-γ i) v‖ ≤ headB q κ := by
  have h := (packet_summable γ c hc hR he hv (x:=v)).hasSum
  exact le_of_tendsto' h.norm (fun S => head_pointwise_finite S γ hκ he hv hv' (hr S) c hc)

open GBLinnikMajorAnalyticCompletedZeros GBLinnikMajorAnalyticPrincipalBudget
open GBLinnikMajorAnalyticXiRow XiZeros GBLinnikMajorAnalyticGlobalRow

theorem nonprincipal_head_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (hp : χ.IsPrimitive) (hGRH : rightNonvanishing)
    (ε : ℝ) (hε : |ε| ≤ 1) (c : Repeated χ → ℂ) (hc : ∀ i, ‖c i‖ ≤ 1)
    {v : ℝ} (hv : 0≤v) (hv' : v≤1) :
    let γ := @GBLinnikMajorAnalyticActualWindow.ordinate q _ χ
    ‖∑' i, c i * amp ε (γ i) v * phase (-γ i) v‖ ≤ headB q 0 := by
  intro γ
  apply head_pointwise γ (by norm_num) hε hv hv' _ _ c hc
  · have h := (primitive_repeat_row χ hχ hp hGRH 0).summable
    simpa only [γ,GBLinnikMajorAnalyticActualWindow.ordinate,zero_sub,neg_sq] using h
  · intro S t
    simpa only [K,γ,GBLinnikMajorAnalyticActualWindow.ordinate,add_zero] using
      primitive_finite_budget χ hχ hp hGRH t S

theorem principal_head_bound (hGRH : rightNonvanishing)
    (ε : ℝ) (hε : |ε| ≤ 1) (c : RepeatedXi → ℂ) (hc : ∀ i, ‖c i‖ ≤ 1)
    {v : ℝ} (hv : 0≤v) (hv' : v≤1) :
    let γ := GBLinnikMajorAnalyticPrincipalWindow.ordinate
    ‖∑' i, c i * amp ε (γ i) v * phase (-γ i) v‖ ≤ headB 1 (32/15) := by
  intro γ
  apply head_pointwise γ (by norm_num) hε hv hv' _ _ c hc
  · have h := xi_row hGRH (σ:=5/2) (by norm_num) 0
    norm_num [lorentz] at h
    have h' := repeat_hasSum (fun z : NontrivialZero => analyticOrderNatAt riemannZeta z.val)
      (fun z => 4/(4+(z.val.im)^2)) (fun _ => by positivity) h
    exact h'.summable
  · intro S t
    simpa only [K,γ,GBLinnikMajorAnalyticPrincipalWindow.ordinate] using
      principal_finite_budget hGRH t S

end
end GBLinnikMajorAnalyticPoissonHead
#print axioms GBLinnikMajorAnalyticPoissonHead.nonprincipal_head_bound
#print axioms GBLinnikMajorAnalyticPoissonHead.principal_head_bound
