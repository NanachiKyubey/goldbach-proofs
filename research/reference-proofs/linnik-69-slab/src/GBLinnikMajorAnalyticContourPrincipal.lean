import GBLinnikMajorAnalyticContourPrincipalData
import GBLinnikMajorAnalyticLogDerivCont

open Complex Set Filter MeasureTheory Finset
open scoped Topology
namespace GBLinnikMajorAnalyticContourPrincipal
open GBLinnikMajorAnalyticCompletedZeros GBLinnikMajorAnalyticCompletedZeros.Primitive
open GBLinnikMajorAnalyticGlobalRow GBLinnikMajorAnalyticContourXiArch GBLinnikMajorAnalyticContourPrincipalData
open XiZeros GBLinnikMajorAnalyticXiCore GBLinnikMajorAnalyticXiRow
open GBLinnikMajorAnalyticContourHeights GBLinnikMajorAnalyticContourZeroFamily
open GBLinnikMajorAnalyticContourVertical GBLinnikMajorAnalyticContourExhaust
open GBLinnikMajorAnalyticGammaLaplace GBLinnikMajorAnalyticPrimeShift
open GBLinnikWeilDirichletPrime (c s re_s)

noncomputable section
set_option maxHeartbeats 2500000

variable (hGRH : rightNonvanishing)
include hGRH

def d₀ (t : ℝ) : ℝ := 1/(10*(4+1)*(1+|t|))

private theorem rect_data {z : ℂ} (hz : 0<z.re) :
    ∃ (lo hi : ℕ → ℝ) (S : ℕ → Finset ℂ),
      Tendsto lo atTop atBot ∧ Tendsto hi atTop atTop ∧
      Tendsto (fun n => |lo n|) atTop atTop ∧ Tendsto (fun n => |hi n|) atTop atTop ∧
      (∀ n, lo n < 0 ∧ 0 < hi n) ∧
      (∀ n, lo n≤ -1 ∧ 1≤hi n) ∧
      (∀ n, (∀ r : NontrivialZero, d₀ (lo n) ≤ |lo n-r.val.im|) ∧
        (∀ r : NontrivialZero, d₀ (hi n) ≤ |hi n-r.val.im|)) ∧
      (∀ n p, p∈S n → (1/4:ℝ)<p.re ∧ p.re<2 ∧ lo n<p.im ∧ p.im<hi n) ∧
      (∀ n p, p∈Icc (1/4:ℝ) 2 ×ℂ Icc (lo n) (hi n) → (F₁ p=0 ↔ p∈S n)) ∧
      (∀ n p, p∈S n → analyticOrderAt F₁ p ≠ ⊤) ∧
      Tendsto (fun n => ∑ p ∈ S n, (analyticOrderNatAt F₁ p:ℂ)*K z p) atTop
        (𝓝 (∑' r : NontrivialZero, (analyticOrderNatAt F₁ r.val:ℂ)*K z r.val)) := by
  classical
  let γ (r : NontrivialZero) := r.val.im
  let A : ℝ := 4
  let d (t : ℝ) := 1/(10*(A+1)*(1+|t|))
  have hA : 0≤A := by unfold A; positivity
  have hd (t : ℝ) : 0<d t := by unfold d; positivity
  have hRe (r : NontrivialZero) : r.val.re = 1/2 :=
    xi_zero_re hGRH r
  have hT (T : ℝ) : ∃ t∈Icc T (T+1), ∀ r : NontrivialZero, d t≤|t-γ r| :=
    row_good_height γ hA (fun t => (principal_unweighted hGRH t).1)
      (fun t => (principal_unweighted hGRH t).2) T
  obtain ⟨lo,hi,hWin,hSign,hGap,hlo,hhi,hloabs,hhiabs⟩ :=
    exists_height_sequences (fun t => ∀ r : NontrivialZero, d t≤|t-γ r|) (fun T _ => hT T)
  have hExt (l u : ℝ) : ({r : NontrivialZero | l < γ r ∧ γ r < u}:Set (NontrivialZero)).Finite := by
    have hf := window_finite γ (show 0≤|l|+|u| by positivity)
      (by simpa [γ] using (principal_unweighted hGRH 0).1)
    apply hf.subset
    intro r hr
    change |γ r| ≤ |l|+|u|
    exact abs_le.mpr ⟨by linarith [(show l < γ r from hr.1),neg_abs_le l,abs_nonneg u],
      by linarith [(show γ r < u from hr.2),le_abs_self u,abs_nonneg l]⟩
  let T (n : ℕ) := (hExt (lo n) (hi n)).toFinset
  let E : NontrivialZero ↪ ℂ := ⟨Subtype.val, Subtype.val_injective⟩
  let S (n : ℕ) := (T n).map E
  have hTmem (n : ℕ) (r : NontrivialZero) : r∈T n ↔ lo n<γ r ∧ γ r<hi n :=
    (hExt (lo n) (hi n)).mem_toFinset
  have hSinside (n : ℕ) (p : ℂ) (hp : p∈S n) :
      (1/4:ℝ)<p.re ∧ p.re<2 ∧ lo n<p.im ∧ p.im<hi n := by
    obtain ⟨r,hr,rfl⟩ := Finset.mem_map.mp hp
    exact ⟨by change (1/4:ℝ)<r.val.re; rw [hRe]; norm_num,
      by change r.val.re<2; rw [hRe]; norm_num,(hTmem n r).mp hr⟩
  have hSZ (n : ℕ) (p : ℂ) (hp' : p ∈ Icc (1/4:ℝ) 2 ×ℂ Icc (lo n) (hi n)) :
      F₁ p=0 ↔ p∈S n := by
    constructor
    · intro hp0
      have hm := Complex.mem_reProdIm.mp hp'
      have hpPos : 0<p.re := lt_of_lt_of_le (by norm_num) hm.1.1
      have hξ := (F₁_zero_iff hpPos).mp hp0
      obtain ⟨r,hr⟩ := (xi_zeros_are_nontrivial_zeros p).mp hξ
      subst p
      have hne : r.val.im ≠ lo n ∧ r.val.im ≠ hi n := by
        constructor
        · intro h
          have h' := (hGap n).1 r
          change d (lo n)≤|lo n-r.val.im| at h'
          rw [h,sub_self,abs_zero] at h'
          exact (hd _).not_ge h'
        · intro h
          have h' := (hGap n).2 r
          change d (hi n)≤|hi n-r.val.im| at h'
          rw [h,sub_self,abs_zero] at h'
          exact (hd _).not_ge h'
      exact Finset.mem_map.mpr ⟨r,(hTmem n r).mpr
        ⟨lt_of_le_of_ne hm.2.1 hne.1.symm,lt_of_le_of_ne hm.2.2 hne.2⟩,rfl⟩
    · intro h
      obtain ⟨r,hr,rfl⟩ := Finset.mem_map.mp h
      exact (F₁_zero_iff r.property.2.1).mpr ((xi_zeros_are_nontrivial_zeros r.val).2 ⟨r,rfl⟩)
  let F := F₁
  have hFa : AnalyticOnNhd ℂ F univ :=
    F₁_entire
  have hF1 : F 1 ≠ 0 := F₁_1
  have hOrd (n : ℕ) (p : ℂ) (_ : p∈S n) : analyticOrderAt F p ≠ ⊤ := by
    apply hFa.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ (1:ℂ)) (mem_univ p)
    rw [(hFa 1 (mem_univ _)).analyticOrderAt_eq_zero.mpr hF1]
    exact ENat.zero_ne_top
  let w (r : NontrivialZero) : ℂ := (analyticOrderNatAt F r.val:ℂ)*K z r.val
  have hU := (principal_group_row hGRH 0).summable
  simp only [zero_sub,neg_sq] at hU
  have hO (r : NontrivialZero) : analyticOrderNatAt F r.val = analyticOrderNatAt riemannZeta r.val :=
    F₁_order r.property.2.1 r.property.2.2
  have hw : Summable w := residue_summable (fun r : NontrivialZero => r.val)
    (fun r : NontrivialZero => analyticOrderNatAt F r.val) hRe (by simpa only [hO] using hU) hz
  have hres : Tendsto (fun n => ∑ p ∈ S n, (analyticOrderNatAt F p:ℂ)*K z p) atTop (𝓝 (∑' r,w r)) := by
    apply Tendsto.congr _ (exhausting_sum γ w hw lo hi hlo hhi T hTmem)
    intro n
    unfold S
    rw [Finset.sum_map]
    rfl
  have hsep (n : ℕ) : lo n≤ -1 ∧ 1≤hi n :=
    ⟨by linarith [(hWin n).1.2,Nat.cast_nonneg (α:=ℝ) n],by linarith [(hWin n).2.1,Nat.cast_nonneg (α:=ℝ) n]⟩
  exact ⟨lo,hi,S,hlo,hhi,hloabs,hhiabs,hSign,hsep,hGap,hSinside,hSZ,hOrd,hres⟩

private theorem poly_growth :
    ∃ C : ℝ, 0≤C ∧ ∀ σ t : ℝ, σ∈Icc (1/4:ℝ) 2 → s σ t ≠ 1 →
      (∀ r : NontrivialZero, d₀ t ≤ ‖s σ t-r.val‖) →
      ‖logDeriv F₁ (s σ t)‖ ≤ C*(1+|t|)^3 := by
  let A : ℝ := 4
  let d (t : ℝ) := 1/(10*(A+1)*(1+|t|))
  have hA : 0≤A := by unfold A; positivity
  have hd (t : ℝ) : 0<d t := by unfold d; positivity
  let F := F₁
  obtain ⟨B,hB,hL⟩ := principal_log_bound hGRH
  have hNorm (σ t : ℝ) (hσ : σ∈Icc (1/4:ℝ) 2) : ‖s σ t‖≤2*(1+|t|) := by
    have hh := norm_add_le (σ:ℂ) ((t:ℂ)*I)
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
      Real.norm_eq_abs,abs_of_nonneg (by linarith [hσ.1])] at hh
    change ‖(σ:ℂ)+(t:ℂ)*I‖ ≤ _
    linarith only [abs_nonneg t,hσ.2,hh]
  let C := B*(3+40*(A+1))
  have hC : 0≤C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  have hGeneral (σ t : ℝ) (hσ : σ∈Icc (1/4:ℝ) 2) (h1' : s σ t≠1)
      (hDist : ∀ r : NontrivialZero, d t≤‖s σ t-r.val‖) :
      ‖logDeriv F (s σ t)‖ ≤ C*(1+|t|)^3 := by
    let u := 1+|t|
    have hu : 1≤u := by unfold u; linarith [abs_nonneg t]
    have hu2 : u ≤ u^2 := by nlinarith [sq_nonneg (u-1)]
    have h1 : 1≤u^3 := one_le_pow₀ hu
    have hu3 : u≤u^3 := by
      have h' := mul_le_mul_of_nonneg_left hu2 (show 0≤u by positivity)
      nlinarith
    have hh := hL (s σ t) (by rw [re_s]; exact hσ.1) h1' (d t) (hd t) hDist
    have h₂ := hNorm σ t hσ
    have hSq := pow_le_pow_left₀ (norm_nonneg _) h₂ 2
    have hQ : ‖s σ t‖^2 / d t ≤ (40*(A+1))*u^3 := by
      have h' := div_le_div_of_nonneg_right hSq (hd t).le
      apply h'.trans_eq
      unfold d u
      field_simp
      ring
    change _ ≤ C*u^3
    unfold C
    apply hh.trans
    have he : 1+‖s σ t‖+‖s σ t‖^2/d t ≤ 3*u^3 + (40*(A+1))*u^3 := by
      change ‖s σ t‖≤2*u at h₂
      linarith only [h1,hu3,h₂,hQ]
    convert mul_le_mul_of_nonneg_left he hB using 1 <;> ring
  exact hGeneral

def G₁ (s : ℂ) : ℂ := -logDeriv F₁ s + 1/(s-1)

private theorem left_continuous :
    Continuous (fun t => G₁ (s (1/4) t)) := by
  have hn (t : ℝ) : s (1/4) t-1≠0 := by
    intro h
    have h' := congrArg Complex.re h
    rw [sub_re,re_s,one_re,zero_re] at h'
    norm_num at h'
  have hcont : Continuous (fun t : ℝ => s (1/4) t) := by unfold s; fun_prop
  unfold G₁
  apply Continuous.add
  · apply GBLinnikMajorAnalyticLogDerivCont.negLogDeriv_continuous hcont
    · exact fun _ => F₁_entire _ (Set.mem_univ _)
    · intro t h
      have hpos : 0<(s (1/4) t).re := by rw [re_s]; norm_num
      obtain ⟨r,hr⟩ := (xi_zeros_are_nontrivial_zeros _).mp ((F₁_zero_iff hpos).mp h)
      have h' := xi_zero_re hGRH r
      rw [← hr,re_s] at h'
      norm_num at h'
  · exact continuous_const.div (hcont.sub continuous_const) hn

private theorem poly_data {z : ℂ} (hz : 0<z.re)
    (lo hi : ℕ → ℝ) (hSep : ∀ n, lo n≤ -1 ∧ 1≤hi n)
    (hGap : ∀ n, (∀ r : NontrivialZero, d₀ (lo n) ≤ |lo n-r.val.im|) ∧
      (∀ r : NontrivialZero, d₀ (hi n) ≤ |hi n-r.val.im|)) :
    ∃ C : ℝ, 0≤C ∧
      (∀ n t, t∈({lo n,hi n}:Set ℝ) → ∀ σ∈Icc (1/4:ℝ) 2,
        ‖G₁ (s σ t)‖ ≤ C*(1+|t|)^3) ∧
      Integrable (fun t : ℝ => G₁ (s (1/4) t)*K z (s (1/4) t)) := by
  let A : ℝ := 4
  have hA : 0≤A := by unfold A; positivity
  have hRe (r : NontrivialZero) : r.val.re=1/2 :=
    xi_zero_re hGRH r
  obtain ⟨C,hC,hGeneral⟩ := poly_growth hGRH
  have hH (n : ℕ) (t : ℝ) (ht : t∈({lo n,hi n}:Set ℝ)) (σ : ℝ)
      (hσ : σ∈Icc (1/4:ℝ) 2) : ‖G₁ (s σ t)‖ ≤ (C+2)*(1+|t|)^3 := by
    have hi' : (s σ t).im = t := by simp [s,mul_im]
    have ht' : 1≤|t| := by
      rw [Set.mem_insert_iff,Set.mem_singleton_iff] at ht
      rcases ht with rfl|rfl
      · linarith [(hSep n).1,neg_abs_le (lo n)]
      · linarith [(hSep n).2,le_abs_self (hi n)]
    have hs1 : s σ t≠1 := by
      intro h
      rw [h,one_im] at hi'
      simp [← hi'] at ht'
      norm_num at ht'
    have hG : ‖logDeriv F₁ (s σ t)‖ ≤ C*(1+|t|)^3 := by
      apply hGeneral σ t hσ hs1
      intro r
      have h := Complex.abs_im_le_norm (s σ t-r.val)
      rw [sub_im,hi'] at h
      apply le_trans _ h
      rw [Set.mem_insert_iff,Set.mem_singleton_iff] at ht
      rcases ht with rfl|rfl
      · exact (hGap n).1 r
      · exact (hGap n).2 r
    have hp : ‖(1:ℂ)/(s σ t-1)‖ ≤ 1 := by
      have h := Complex.abs_im_le_norm (s σ t-1)
      rw [sub_im,hi',one_im,sub_zero] at h
      rw [norm_div,norm_one,div_le_one (by linarith)]
      exact ht'.trans h
    have hu : 1 ≤ (1+|t|)^3 := one_le_pow₀ (by linarith [abs_nonneg t])
    unfold G₁
    apply (norm_add_le _ _).trans
    rw [norm_neg]
    nlinarith only [hG,hp,hu]
  have hDleft (t : ℝ) (r : NontrivialZero) : d₀ t≤‖s (1/4) t-r.val‖ := by
    have hh := Complex.abs_re_le_norm (s (1/4) t-r.val)
    rw [sub_re,re_s,hRe] at hh
    norm_num at hh
    apply le_trans _ hh
    change 1/(10*(A+1)*(1+|t|)) ≤ 1/4
    rw [div_le_iff₀ (by positivity)]
    have h := mul_nonneg hA (abs_nonneg t)
    nlinarith [abs_nonneg t]
  have hLG (t : ℝ) : ‖G₁ (s (1/4) t)‖ ≤ (C+2)*(1+|t|)^3 := by
    have hs1 : s (1/4) t≠1 := by
      intro h
      have h' := congrArg Complex.re h
      rw [re_s,one_re] at h'
      norm_num at h'
    have hG := hGeneral (1/4) t (by norm_num) hs1 (hDleft t)
    have hp : ‖(1:ℂ)/(s (1/4) t-1)‖ ≤ 2 := by
      have h := Complex.abs_re_le_norm (s (1/4) t-1)
      rw [sub_re,re_s,one_re] at h
      norm_num at h
      rw [norm_div,norm_one,div_le_iff₀ (by linarith)]
      linarith
    have hu : 1 ≤ (1+|t|)^3 := one_le_pow₀ (by linarith [abs_nonneg t])
    unfold G₁
    apply (norm_add_le _ _).trans
    rw [norm_neg]
    nlinarith only [hG,hp,hu]
  have hLeftI : Integrable (fun t : ℝ => G₁ (s (1/4) t)*K z (s (1/4) t)) :=
    vertical_integrable_of_poly (G:=G₁) hz (a:=1/4)
      (by norm_num) (by linarith : 0≤C+2) 3 (left_continuous hGRH) hLG
  exact ⟨C+2,by linarith,hH,hLeftI⟩


theorem actual_principal_shift {z : ℂ} (hz : 0<z.re) :
    (∑' n : ℕ, c chi n*Complex.exp (-((n+1:ℕ):ℂ)*z)) =
      K z 1-(∑' r : NontrivialZero, (analyticOrderNatAt riemannZeta r.val:ℂ)*K z r.val) +
      (1/(2*Real.pi):ℝ) • (∫ t : ℝ, G₁ (s (1/4) t)*K z (s (1/4) t)) := by
  obtain ⟨lo,hi,S,hlo,hhi,hloabs,hhiabs,hSign,hSep,hGap,hSinside,hSZ,hOrd,hres⟩ :=
    rect_data hGRH hz
  obtain ⟨C,hC,hH,hLeftI⟩ := poly_data hGRH hz lo hi hSep hGap
  have hRight (t : ℝ) : -logDeriv F₁ (s 2 t)+1/(s 2 t-1) = -logDeriv chi.LFunction (s 2 t) := by
    have hs : s 2 t≠1 := by
      intro h
      have h' := congrArg Complex.re h
      rw [re_s,one_re] at h'
      norm_num at h'
    have hL : chi.LFunction (s 2 t)≠0 := chi.LFunction_ne_zero_of_one_le_re
      (Or.inr hs) (by rw [re_s]; norm_num)
    rw [F₁_log_zeta hs hL]
    abel
  have e := exact_shift chi hz (a:=1/4) (b:=2) (by norm_num) (by norm_num) (by norm_num)
    F₁ 1 (F₁_entire.mono (subset_univ _)) F₁_1 lo hi hlo hhi hloabs hhiabs hSign S _
    hSZ hSinside hOrd hres hRight hC 3 hH hLeftI
  have hh (r : NontrivialZero) : analyticOrderNatAt F₁ r.val = analyticOrderNatAt riemannZeta r.val :=
    F₁_order r.property.2.1 r.property.2.2
  simpa only [one_mul, hh,G₁] using e

end
end GBLinnikMajorAnalyticContourPrincipal
#print axioms GBLinnikMajorAnalyticContourPrincipal.actual_principal_shift
