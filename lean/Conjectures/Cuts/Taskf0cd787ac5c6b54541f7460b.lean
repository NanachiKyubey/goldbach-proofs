import Mathlib
import Conjectures.Goldbach.GmDirichletZeroCount

section
namespace GoldbachMertensSum
noncomputable def g (t : ℝ) := (Real.log t+1)/(t^2*(Real.log t)^2)
end GoldbachMertensSum
namespace MertensHighGrid
open Real
noncomputable def R (y : ℝ) := Real.sqrt y*Real.log y
theorem log_small {t : ℝ} (ht : t≤10^12) (hp : 0<t) : log t≤28 := by
  apply (log_le_iff_le_exp hp).mpr
  calc
    t ≤ 10^12 := ht
    _ ≤ (2.7:ℝ)^28 := by norm_num
    _ ≤ (exp 1)^28 := pow_le_pow_left₀ (by norm_num) (exp_one_gt_d9.le.trans' (by norm_num)) _
    _ = exp (28:ℝ) := by rw [←exp_nat_mul];norm_num
end MertensHighGrid
end

section
open Real Complex Set MeasureTheory Filter Topology
namespace MertensLaplaceKernel
noncomputable section

def density (L t : ℝ) := (1+t)*Real.exp (-(L*t))
def transform (L : ℝ) (z : ℂ) :=
  ∫ t : ℝ in Ioi 0, (density L t:ℂ)/(z+(t:ℂ))

theorem shifted_norm (z : ℂ) (hz : 0≤z.re) {t : ℝ} (ht : 0≤t) : ‖z‖≤‖z+(t:ℂ)‖ := by
  have h : ‖z‖^2≤‖z+(t:ℂ)‖^2 := by
    rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
    simp only [Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,add_zero]
    nlinarith only [mul_nonneg hz ht,sq_nonneg t]
  nlinarith only [h,norm_nonneg z,norm_nonneg (z+(t:ℂ))]

theorem moments {L : ℝ} (hL : 0<L) :
    (∫ t : ℝ in Ioi 0, Real.exp (-(L*t)))=1/L ∧
    (∫ t : ℝ in Ioi 0, t*Real.exp (-(L*t)))=(1/L)^2 := by
  constructor
  · have h:=Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=1) (by norm_num) hL
    simpa only [sub_self,Real.rpow_zero,one_mul,Real.rpow_one,Real.Gamma_one,mul_one] using h
  · have h:=Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=2) (by norm_num) hL
    norm_num [Real.Gamma_add_one] at h ⊢
    exact h

theorem total {L : ℝ} (hL : 0<L) :
    IntegrableOn (density L) (Ioi 0) ∧ (∫ t : ℝ in Ioi 0,density L t)=1/L+1/L^2 := by
  obtain ⟨h₀,h₁⟩:=moments hL
  have i₀ : IntegrableOn (fun t : ℝ=>Real.exp (-(L*t))) (Ioi 0) := by
    by_contra hn
    have h:=integral_undef hn
    rw [h₀] at h
    exact (by positivity : 0<1/L).ne' h
  have i₁ : IntegrableOn (fun t : ℝ=>t*Real.exp (-(L*t))) (Ioi 0) := by
    by_contra hn
    have h:=integral_undef hn
    rw [h₁] at h
    exact (by positivity : 0<(1/L)^2).ne' h
  have eq : density L=(fun t : ℝ=>Real.exp (-(L*t)))+(fun t : ℝ=>t*Real.exp (-(L*t))) := by
    funext t;simp [density,add_mul]
  rw [eq]
  refine ⟨i₀.add i₁,?_⟩
  change (∫ t : ℝ in Ioi 0, Real.exp (-(L*t))+t*Real.exp (-(L*t)))=_
  rw [integral_add i₀ i₁,h₀,h₁]
  ring

theorem bound {L : ℝ} (hL : 0<L) (z : ℂ) (hz : 0≤z.re) (hn : z≠0) :
    ‖transform L z‖≤(1/L+1/L^2)/‖z‖ := by
  obtain ⟨hI,hval⟩:=total hL
  have hd : 0<‖z‖ := norm_pos_iff.mpr hn
  calc
    ‖transform L z‖ ≤ ∫ t : ℝ in Ioi 0,density L t/‖z‖ := by
      apply norm_integral_le_of_norm_le (hI.div_const _)
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
      have tp : 0<t := ht
      have pos : 0≤density L t := by dsimp [density];positivity
      rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg pos]
      exact div_le_div_of_nonneg_left pos hd (shifted_norm z hz tp.le)
    _ = _ := by rw [integral_div,hval]

end
end MertensLaplaceKernel
end

section
open Real Complex Set MeasureTheory Filter Topology Function MertensLaplaceKernel
namespace MertensLaplaceIdentity
noncomputable section

def F (L : ℝ) (z : ℂ) (u t : ℝ) : ℂ :=
  (density L t:ℂ)*Complex.exp (-(z+(t:ℂ))*u)

def originalIntegral (L : ℝ) (z : ℂ) : ℂ :=
  ∫ u : ℝ in Ioi 0, Complex.exp (-z*u)*((1/(L+u)+1/(L+u)^2:ℝ):ℂ)

theorem split (L u t : ℝ) (z : ℂ) :
    F L z u t=Complex.exp (-z*u)*(density (L+u) t:ℂ) := by
  unfold F density
  rw [show -(z+(t:ℂ))*(u:ℂ)=(-z)*(u:ℂ)+((-((u*t):ℝ):ℝ):ℂ) by push_cast;ring,
    Complex.exp_add,←Complex.ofReal_exp]
  rw [show -((L+u)*t)=-(L*t)+-(u*t) by ring,Real.exp_add]
  push_cast
  ring

theorem absolute {L : ℝ} (hL : 0<L) (z : ℂ) (hz : 0<z.re) :
    Integrable (uncurry (F L z)) ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioi (0:ℝ)))) := by
  let μ := volume.restrict (Ioi (0:ℝ))
  have hmem : ∀ᵐ p : ℝ×ℝ ∂μ.prod μ,p∈(Ioi (0:ℝ) ×ˢ Ioi (0:ℝ)) := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_Ioi.prod measurableSet_Ioi)).mpr
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    exact ⟨hu,ht⟩
  have i₀ := integrableOn_exp_mul_Ioi (a:=-z.re) (by linarith) 0
  have i₁ := (total hL).1
  apply (i₀.mul_prod i₁).mono'
  · apply Continuous.aestronglyMeasurable
    unfold uncurry F density
    fun_prop
  · filter_upwards [hmem] with p h
    obtain ⟨u,t⟩:=p
    obtain ⟨hu,ht⟩:=h
    change 0<u at hu
    change 0<t at ht
    have npos : 0≤density L t := by unfold density;positivity
    change ‖(density L t:ℂ)*Complex.exp (-(z+(t:ℂ))*u)‖≤Real.exp (-z.re*u)*density L t
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg npos,Complex.norm_exp,mul_comm (density L t)]
    apply mul_le_mul_of_nonneg_right _ npos
    apply Real.exp_le_exp.mpr
    simp only [Complex.mul_re,Complex.neg_re,Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    nlinarith only [mul_nonneg ht.le hu.le]

theorem original_eq {L : ℝ} (hL : 0<L) (z : ℂ) (hz : 0<z.re) :
    originalIntegral L z=transform L z := by
  have hF:=absolute hL z hz
  calc
    originalIntegral L z = ∫ u : ℝ in Ioi 0, ∫ t : ℝ in Ioi 0, F L z u t := by
      unfold originalIntegral
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u hu
      have hp : 0<L+u := add_pos hL hu
      simp_rw [split]
      rw [integral_const_mul,integral_complex_ofReal,(total hp).2]
    _ = ∫ t : ℝ in Ioi 0,∫ u : ℝ in Ioi 0,F L z u t := integral_integral_swap hF
    _ = transform L z := by
      unfold transform
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      have hr : (-(z+(t:ℂ))).re<0 := by
        simp only [Complex.neg_re,Complex.add_re,Complex.ofReal_re]
        exact neg_neg_of_pos (add_pos hz ht)
      simp only [F]
      rw [integral_const_mul,integral_exp_mul_complex_Ioi hr]
      simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero,neg_div_neg_eq,one_div,div_eq_mul_inv,inv_neg,neg_one_mul,neg_neg]

theorem original_bound {L : ℝ} (hL : 0<L) (z : ℂ) (hz : 0<z.re) :
    ‖originalIntegral L z‖≤(1/L+1/L^2)/‖z‖ := by
  rw [original_eq hL z hz]
  apply bound hL z hz.le
  rintro rfl
  simpa using hz

end
end MertensLaplaceIdentity
end

section
open Real Complex Filter MertensLaplaceIdentity MertensHighGrid
namespace MertensZeroTransfer
noncomputable section

def weight (L : ℝ) := 1/L+1/L^2
def lowMass (ρ : ℂ) : ℝ := 1/(‖ρ‖*‖1-ρ‖)
def highMass (ρ : ℂ) : ℝ := 1/ρ.im^2
def mode (y : ℝ) (ρ : ℂ) :=
  (Complex.exp ((ρ-1)*(Real.log y:ℂ))/ρ)*originalIntegral (Real.log y) (1-ρ)

theorem point {y : ℝ} (hy : 1<y) (ρ : ℂ) (hβ : ρ.re<1) :
    ‖mode y ρ‖≤Real.exp ((ρ.re-1)*Real.log y)*weight (Real.log y)*lowMass ρ := by
  have hpos : 0<(1-ρ).re := by simp only [Complex.sub_re,Complex.one_re];linarith
  have h:=original_bound (Real.log_pos hy) (1-ρ) hpos
  unfold mode
  rw [norm_mul,norm_div,Complex.norm_exp]
  simp only [Complex.mul_re,Complex.sub_re,Complex.one_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  apply (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq
  unfold weight lowMass
  ring

theorem high {y : ℝ} (hy : 1<y) (ρ : ℂ) (hβ : ρ.re<1) (hγ : ρ.im≠0) :
    ‖mode y ρ‖≤weight (Real.log y)*highMass ρ := by
  have L:=Real.log_pos hy
  have e : Real.exp ((ρ.re-1)*Real.log y)≤1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) L.le)
  have A:=Complex.abs_im_le_norm ρ
  have B:=Complex.abs_im_le_norm (1-ρ)
  simp only [Complex.sub_im,Complex.one_im,zero_sub,abs_neg] at B
  have den : ρ.im^2≤‖ρ‖*‖1-ρ‖ := by
    simpa only [←sq,sq_abs] using mul_le_mul A B (abs_nonneg _) (norm_nonneg _)
  have c : lowMass ρ≤highMass ρ := one_div_le_one_div_of_le (sq_pos_of_ne_zero hγ) den
  have wpos : 0≤weight (Real.log y) := by unfold weight;positivity
  have lpos : 0≤lowMass ρ := by unfold lowMass;positivity
  apply (point hy ρ hβ).trans
  simpa only [one_mul] using mul_le_mul (mul_le_mul_of_nonneg_right e wpos) c lpos (mul_nonneg zero_le_one wpos)

theorem series {ι : Type*} (f : ι→ℂ) (w : ι→ℝ) (b : ℝ)
    (hw : Summable w) (h : ∀ i,‖f i‖≤b*w i) :
    ‖∑' i,f i‖≤b*∑' i,w i := by
  have hb:=hw.mul_left b
  have hn:=Summable.of_nonneg_of_le (fun i=>norm_nonneg (f i)) h hb
  apply (norm_tsum_le_tsum_norm hn).trans
  simpa only [tsum_mul_left] using hn.tsum_le_tsum h hb
end
end MertensZeroTransfer
end

section
open Real Complex Set MeasureTheory Filter Topology
open MertensZeroTransfer MertensLaplaceIdentity
namespace MertensSpectralLogChange
noncomputable section

def integrand (ρ : ℂ) (t : ℝ) : ℂ :=
  (GoldbachMertensSum.g t:ℂ)*((t:ℂ)^ρ)/ρ

theorem log_image {y : ℝ} (hy : 0<y) :
    (fun u:ℝ=>Real.exp (Real.log y+u)) '' Ioi 0=Ioi y := by
  ext t
  constructor
  · rintro ⟨u,hu,rfl⟩
    change y<Real.exp (Real.log y+u)
    calc y=Real.exp (Real.log y) := (Real.exp_log hy).symm
         _ < _ := Real.exp_lt_exp.mpr (lt_add_of_pos_right _ hu)
  · intro ht
    have tp:=hy.trans ht
    refine ⟨Real.log t-Real.log y,sub_pos.mpr (Real.log_lt_log hy ht),?_⟩
    change Real.exp (Real.log y+(Real.log t-Real.log y))=t
    rw [show Real.log y+(Real.log t-Real.log y)=Real.log t by ring,Real.exp_log tp]

theorem jacobian_weight {v : ℝ} (hv : 0<v) :
    Real.exp v*GoldbachMertensSum.g (Real.exp v)=Real.exp (-v)*(1/v+1/v^2) := by
  rw [GoldbachMertensSum.g,Real.log_exp,Real.exp_neg]
  have he:=Real.exp_pos v
  field_simp

theorem at_log {L u : ℝ} (hL : 0<L) (hu : 0≤u) (ρ : ℂ) :
    Real.exp (L+u) • integrand ρ (Real.exp (L+u)) =
      (Complex.exp ((ρ-1)*(L:ℂ))/ρ)*
      (Complex.exp (-(1-ρ)*(u:ℂ))*((1/(L+u)+1/(L+u)^2:ℝ):ℂ)) := by
  let v:=L+u
  have hv : 0<v := add_pos_of_pos_of_nonneg hL hu
  have he:=Real.exp_pos v
  have hp : ((Real.exp v:ℝ):ℂ)^ρ=Complex.exp (ρ*(v:ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast he.ne'),←Complex.ofReal_log he.le,Real.log_exp,mul_comm]
  have pair : (Real.exp (-v):ℂ)*Complex.exp (ρ*(v:ℂ))=Complex.exp ((ρ-1)*(L:ℂ))*Complex.exp (-(1-ρ)*(u:ℂ)) := by
    rw [Complex.ofReal_exp,←Complex.exp_add,←Complex.exp_add]
    congr 1
    dsimp [v];push_cast;ring
  change Real.exp v • integrand ρ (Real.exp v)=_
  rw [Complex.real_smul,integrand,hp]
  calc
    _ = ((Real.exp v*GoldbachMertensSum.g (Real.exp v):ℝ):ℂ)*Complex.exp (ρ*(v:ℂ))/ρ := by push_cast;ring
    _ = ((Real.exp (-v):ℂ)*Complex.exp (ρ*(v:ℂ)))*((1/v+1/v^2:ℝ):ℂ)/ρ := by
      rw [jacobian_weight hv,Complex.ofReal_mul];ring
    _ = _ := by rw [pair];dsimp [v];ring

theorem mode_integral {y : ℝ} (hy : 1<y) (ρ : ℂ) :
    (∫ t : ℝ in Ioi y, integrand ρ t)=mode y ρ := by
  let L:=Real.log y
  have py:=zero_lt_one.trans hy
  have lp:=Real.log_pos hy
  have hD (u : ℝ) : HasDerivAt (fun u:ℝ=>Real.exp (L+u)) (Real.exp (L+u)) u := by
    have hid : HasDerivAt (fun v:ℝ=>L+v) 1 u := by simpa only [id_eq] using (hasDerivAt_id u).const_add L
    simpa only [Function.comp_def,mul_one] using ((Real.hasDerivAt_exp (L+u)).comp u hid)
  have hinj : Set.InjOn (fun u:ℝ=>Real.exp (L+u)) (Ioi 0) := by
    intro u hu v hv he
    exact add_left_cancel (Real.exp_injective he)
  have changevar:=integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun u _=> (hD u).hasDerivWithinAt) hinj (integrand ρ)
  rw [show (fun u:ℝ=>Real.exp (L+u)) '' Ioi 0=Ioi y from log_image py] at changevar
  rw [changevar]
  unfold mode originalIntegral
  rw [←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  change |Real.exp (L+u)| • integrand ρ (Real.exp (L+u)) =
    (Complex.exp ((ρ-1)*(L:ℂ))/ρ)*(Complex.exp (-(1-ρ)*(u:ℂ))*((1/(L+u)+1/(L+u)^2:ℝ):ℂ))
  rw [abs_of_pos (Real.exp_pos _)]
  exact at_log lp (le_of_lt hu) ρ

end
end MertensSpectralLogChange
end

section
open Real Complex Set MeasureTheory
namespace MertensSmoothCutProof
noncomputable section
def I (x : ℝ) (r : ℂ) := ∫ t : ℝ in Set.Ioi x, (GoldbachMertensSum.g t:ℂ)*(t:ℂ)^r/r
end
end MertensSmoothCutProof
end

section
open Real Complex Finset Filter Topology MertensZeroTransfer
namespace MertensZeroShells
noncomputable section

def H : ℝ := 3000000000000

theorem series_value (n : ℕ) :
    (∑ j∈range n,((j:ℝ)+30)/2^j)=62-(2*(n:ℝ)+62)/2^n := by
  induction n with
  | zero=>norm_num
  | succ n ih=>
    rw [sum_range_succ,ih,pow_succ,Nat.cast_succ]
    ring

theorem reciprocal {ρ : ℂ} {j : ℕ} (h : H*(2:ℝ)^j≤|ρ.im|) :
    highMass ρ≤1/(H*(2:ℝ)^j)^2 := by
  have hp : (0:ℝ)<H := by norm_num [H]
  apply one_div_le_one_div_of_le (sq_pos_of_pos (mul_pos hp (by positivity)))
  simpa only [sq_abs] using pow_le_pow_left₀ (mul_nonneg hp.le (by positivity)) h 2


end
end MertensZeroShells
end

section
open Real Complex Finset MertensZeroShells MertensZeroTransfer
namespace MertensActualZeroTail
noncomputable section
/-- Both signs are included. The analytic order supplies the multiplicity. -/
abbrev HighZero := {r : ℂ // 0<r.re ∧ r.re<1 ∧ riemannZeta r=0 ∧ H≤|r.im|}
def order (r : ℂ) := analyticOrderNatAt riemannZeta r
def Count : Prop := ∀ T : ℝ,2≤T → ∃ Z : Finset ℂ,
  (∀ r : ℂ,r∈Z ↔ 0<r.re ∧ r.re<1 ∧ |r.im|≤T ∧ riemannZeta r=0) ∧
  |((∑ r∈Z,order r:ℕ):ℝ)-(T/Real.pi)*Real.log (T/(2*Real.pi*Real.exp 1))| ≤ 0.35*Real.log T+6.5

theorem count_bound (hc : Count) {T : ℝ} (ht : H≤T) (s : Finset HighZero)
    (hs : ∀ z∈s,|z.val.im|≤T) : (∑ z∈s,(order z.val:ℝ))≤2*T*Real.log T := by
  classical
  have ht8 : (8:ℝ)≤T := le_trans (by norm_num [H]) ht
  have ht0 : 0<T := by linarith
  obtain ⟨Z,hZ,herr⟩:=hc T (by linarith)
  have sub : s.image Subtype.val⊆Z := by
    intro r hr
    obtain ⟨z,hz,rfl⟩:=mem_image.mp hr
    exact (hZ _).mpr ⟨z.property.1,z.property.2.1,hs z hz,z.property.2.2.1⟩
  have incl:=sum_le_sum_of_subset_of_nonneg (f:=fun r:ℂ=>(order r:ℝ)) sub (fun _ _ _=>Nat.cast_nonneg _)
  rw [sum_image (by intro a _ b _ h;exact Subtype.ext h)] at incl
  rw [Nat.cast_sum] at herr
  have hl : (1:ℝ)≤Real.log T := (Real.le_log_iff_exp_le ht0).mpr (by linarith only [Real.exp_one_lt_d9,ht8])
  have hp : (1:ℝ)≤Real.pi := by linarith only [Real.pi_gt_three]
  have hd : (1:ℝ)≤2*Real.pi*Real.exp 1 := by nlinarith only [Real.pi_gt_three,Real.exp_one_gt_d9,mul_nonneg (sub_nonneg.mpr hp) (Real.exp_pos 1).le]
  have L:=Real.log_le_log (div_pos ht0 (by positivity : 0<2*Real.pi*Real.exp 1)) (div_le_self ht0.le hd)
  have b:=mul_le_mul_of_nonneg_left L (div_nonneg ht0.le Real.pi_pos.le)
  have c:=mul_le_mul_of_nonneg_right (div_le_self ht0.le hp) (by linarith : 0≤Real.log T)
  have d:=mul_le_mul_of_nonneg_right ht8 (by linarith : 0≤Real.log T)
  linarith only [incl,(abs_le.mp herr).2,b,c,d,hl]

theorem log_height (j : ℕ) : Real.log (H*(2:ℝ)^(j+1))≤(j:ℝ)+30 := by
  have hH : (0:ℝ)<H := by norm_num [H]
  have h29 : Real.log H≤29 := by
    apply (Real.log_le_iff_le_exp hH).mpr
    calc H≤(2.7:ℝ)^29 := by norm_num [H]
         _≤(Real.exp 1)^29 := pow_le_pow_left₀ (by norm_num) (Real.exp_one_gt_d9.le.trans' (by norm_num)) _
         _=Real.exp 29 := by rw [←Real.exp_nat_mul];norm_num
  have h2 : Real.log 2≤1 := (Real.log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ))).trans (by norm_num)
  rw [Real.log_mul hH.ne' (by positivity),Real.log_pow]
  push_cast
  linarith only [h29,mul_le_mul_of_nonneg_left h2 (show 0≤(j:ℝ)+1 by positivity)]

theorem actual_tail (hc : Count) :
    Summable (fun z : HighZero=>(order z.val:ℝ)*highMass z.val) ∧
    (∑' z : HighZero,(order z.val:ℝ)*highMass z.val)≤248/H := by
  classical
  have hH : (0:ℝ)<H := by norm_num [H]
  have exists_shell (z : HighZero) : ∃ j : ℕ,H*(2:ℝ)^j≤|z.val.im| ∧ |z.val.im|≤H*2^(j+1) := by
    obtain ⟨j,lo,hi⟩:=exists_nat_pow_near ((one_le_div hH).mpr z.property.2.2.2) (by norm_num : (1:ℝ)<2)
    exact ⟨j,by simpa only [mul_comm H] using (le_div_iff₀ hH).mp lo,
      by simpa only [mul_comm H] using (div_lt_iff₀ hH).mp hi |>.le⟩
  choose shell lower upper using exists_shell
  have pos : 0≤(fun z : HighZero=>(order z.val:ℝ)*highMass z.val) := by
    intro z;unfold highMass;positivity
  have finite (s : Finset HighZero) : (∑ z∈s,(order z.val:ℝ)*highMass z.val)≤248/H := by
    let K:=s.sup shell+1
    have idx (z : HighZero) (hz : z∈s) : shell z∈range K := mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hz))
    have eq : (∑ j∈range K,∑ z∈s.filter (fun z=>shell z=j),(order z.val:ℝ)*highMass z.val)=
        ∑ z∈s,(order z.val:ℝ)*highMass z.val := by
      simp_rw [sum_filter];rw [sum_comm];apply sum_congr rfl
      intro z hz
      simpa [idx z hz] using (Finset.sum_ite_eq (range K) (shell z) (fun _=>(order z.val:ℝ)*highMass z.val))
    have bin (j : ℕ) : (∑ z∈s.filter (fun z=>shell z=j),(order z.val:ℝ)*highMass z.val)≤
        (4/H)*(((j:ℝ)+30)/2^j) := by
      let t:=s.filter (fun z=>shell z=j)
      let T:=H*(2:ℝ)^(j+1)
      have hT : H≤T := by simpa only [mul_one] using mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_num : (1:ℝ)≤2) : 1≤(2:ℝ)^(j+1)) hH.le
      have c:=count_bound hc hT t (fun z hz=>by simpa only [T,(mem_filter.mp hz).2] using upper z)
      have d:=(mul_le_mul_of_nonneg_left (log_height j) (show 0≤2*T by dsimp [T];positivity))
      have m : (∑ z∈t,(order z.val:ℝ)*highMass z.val)≤(∑ z∈t,(order z.val:ℝ))*(1/(H*(2:ℝ)^j)^2) := by
        rw [sum_mul]
        apply sum_le_sum
        intro z hz
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        exact reciprocal (by simpa only [(mem_filter.mp hz).2] using lower z)
      apply m.trans
      apply (mul_le_mul_of_nonneg_right (c.trans d) (by positivity : 0≤1/(H*(2:ℝ)^j)^2)).trans_eq
      dsimp [T];rw [pow_succ];field_simp
      <;> ring
    rw [←eq]
    apply (sum_le_sum (fun j _=>bin j)).trans
    rw [←mul_sum,series_value]
    have non : (0:ℝ)≤(2*(K:ℝ)+62)/2^K := by positivity
    calc
      _≤(4/H)*62 := mul_le_mul_of_nonneg_left (by linarith only [non]) (by positivity)
      _=248/H := by ring
  exact ⟨summable_of_sum_le pos finite,Real.tsum_le_of_sum_le pos finite⟩
end
end MertensActualZeroTail
end

section
open MertensActualZeroTail MertensZeroShells MertensZeroTransfer
namespace MertensProjectZeroTail
theorem count : Count := by
  intro T ht
  exact Conjectures.Goldbach.GmDirichletZeroCountAux.ZetaCaseQ1.zeta_zero_count ht
theorem bound :
    Summable (fun z : HighZero=>(order z.val:ℝ)*highMass z.val) ∧
    (∑' z : HighZero,(order z.val:ℝ)*highMass z.val)≤248/H := actual_tail count
end MertensProjectZeroTail
end

section
open Real
namespace MertensSmoothFromZeros
theorem log_floor {y : ℝ} (hy : 90000000000≤y) : 25≤Real.log y := by
  apply (Real.le_log_iff_exp_le (by linarith : 0<y)).mpr
  calc
    Real.exp 25=(Real.exp 1)^25 := by rw [←Real.exp_nat_mul];norm_num
    _ ≤ (2.72:ℝ)^25 := pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_one_lt_d9.le.trans (by norm_num)) _
    _ ≤ _ := by norm_num at hy ⊢;linarith only [hy]
end MertensSmoothFromZeros
end

section
open Complex Real MertensActualZeroTail MertensZeroTransfer MertensZeroShells MertensSmoothCutProof
namespace MertensFiniteHigh
noncomputable section
theorem point {x : ℝ} (hx : 90000000000≤x) (r : HighZero) : ‖I x r.val‖≤0.042*highMass r.val := by
  have pos : 1<x := by linarith
  have gamma : r.val.im≠0 := abs_pos.mp (lt_of_lt_of_le (by norm_num [H] : 0<H) r.property.2.2.2)
  have b := MertensZeroTransfer.high pos r.val r.property.2.1 gamma
  have eq : I x r.val=mode x r.val := MertensSpectralLogChange.mode_integral pos r.val
  have l := MertensSmoothFromZeros.log_floor hx
  have w : weight (Real.log x)≤0.042 := by
    have s := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<25) l
    have t := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<25^2) (pow_le_pow_left₀ (by norm_num) l 2)
    unfold weight
    linarith only [s,t]
  rw [eq]
  exact b.trans (mul_le_mul_of_nonneg_right w (by unfold highMass;positivity))

theorem contribution {y : ℝ} (a : 90000000000≤y) (b : y≤10^12) :
    Real.sqrt y*Real.log y*(∑' r : HighZero,(MertensActualZeroTail.order r.val:ℂ)*(I y r.val-I (10^19) r.val)).re≤0.0002 := by
  let f:=fun r:HighZero=>(MertensActualZeroTail.order r.val:ℂ)*(I y r.val-I (10^19) r.val)
  let w:=fun r:HighZero=>(MertensActualZeroTail.order r.val:ℝ)*highMass r.val
  have one (r : HighZero) : ‖f r‖≤0.084*w r := by
    have h:=(norm_sub_le (I y r.val) (I (10^19) r.val)).trans (add_le_add (point a r) (point (by norm_num) r))
    dsimp [f,w]
    rw [norm_mul,Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans_eq (by ring)
  obtain ⟨summ,total⟩:=MertensProjectZeroTail.bound
  have v:=((Complex.re_le_norm _).trans (MertensZeroTransfer.series f w 0.084 summ one)).trans
    (mul_le_mul_of_nonneg_left total (by norm_num))
  have hx : 1<y := by linarith
  have hr : Real.sqrt y≤1000000 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num at b ⊢;exact b)
  have l:=MertensHighGrid.log_small b (zero_lt_one.trans hx)
  have Rmax : Real.sqrt y*Real.log y≤1000000*28 := mul_le_mul hr l (Real.log_pos hx).le (by norm_num)
  apply (mul_le_mul_of_nonneg_left v (mul_nonneg (Real.sqrt_nonneg _) (Real.log_pos hx).le)).trans
  apply (mul_le_mul_of_nonneg_right Rmax (by norm_num [H] : 0≤0.084*(248/H))).trans
  norm_num [H]
end
end MertensFiniteHigh
end

theorem Conjectures.Cuts.Taskf0cd787ac5c6b54541f7460b : (have x1 : ℝ → ℂ → ℂ := fun (x1 : ℝ) (x2 : ℂ) => ∫ (x3 : ℝ) in Set.Ioi x1, ↑((Real.log x3 + (1 : ℝ)) / (x3 ^ (2 : ℕ) * Real.log x3 ^ (2 : ℕ))) * ↑x3 ^ x2 / x2; let x2 : Type := { x2 : ℂ // (0 : ℝ) < x2.re ∧ x2.re < (1 : ℝ) ∧ riemannZeta x2 = (0 : ℂ) ∧ (3000000000000 : ℝ) ≤ |x2.im| }; ∀ (x3 : ℝ), (90000000000 : ℝ) ≤ x3 → x3 ≤ (10 : ℝ) ^ (12 : ℕ) → √x3 * Real.log x3 * (∑' (x6 : x2), ↑(analyticOrderNatAt riemannZeta ↑x6) * (x1 x3 ↑x6 - x1 ((10 : ℝ) ^ (19 : ℕ)) ↑x6)).re ≤ 2e-4) := fun _ a b => MertensFiniteHigh.contribution a b
