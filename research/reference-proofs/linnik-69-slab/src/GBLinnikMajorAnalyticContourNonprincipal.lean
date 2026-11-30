import GBLinnikMajorAnalyticContourZeroFamily
import GBLinnikMajorAnalyticLogDerivCont

open Complex Set Filter MeasureTheory Finset
open scoped Topology
namespace GBLinnikMajorAnalyticContourNonprincipal
open GBLinnikMajorAnalyticCompletedZeros GBLinnikMajorAnalyticCompletedZeros.Primitive
open GBLinnikMajorAnalyticHadamardInputs GBLinnikMajorAnalyticGlobalRow
open GBLinnikMajorAnalyticContourHeights GBLinnikMajorAnalyticContourZeroFamily
open GBLinnikMajorAnalyticContourVertical GBLinnikMajorAnalyticContourExhaust
open GBLinnikMajorAnalyticGammaLaplace GBLinnikMajorAnalyticPrimeShift
open GBLinnikWeilDirichletPrime (c s re_s)

noncomputable section
set_option maxHeartbeats 2500000

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (hp : χ.IsPrimitive) (hGRH : rightNonvanishing)
include hχ hp hGRH

lemma unweighted_row (t : ℝ) :
    Summable (fun i : zeros χ => 4/(4+(t-i.val.im)^2)) ∧
    (∑' i : zeros χ, 4/(4+(t-i.val.im)^2)) ≤ (2*(q:ℝ))*(2+|t|) := by
  have hh := primitive_group_row χ hχ hp hGRH t
  have hg (r : zeros χ) : 4/(4+(t-r.val.im)^2) ≤
      (GBLinnikMajorAnalyticRowsRepeated.multiplicity χ r:ℝ)*(4/(4+(t-r.val.im)^2)) := by
    have hp : (1:ℝ) ≤ GBLinnikMajorAnalyticRowsRepeated.multiplicity χ r := by
      exact_mod_cast (mult_eq_actual χ hχ hp hGRH r ▸ mult_pos χ hχ hp hGRH r)
    exact le_mul_of_one_le_left (by positivity) hp
  have hs := Summable.of_nonneg_of_le (fun _ => by positivity) hg hh.summable
  refine ⟨hs,?_⟩
  have h0 := GBLinnikWeilDecompAssembly.completion_row_upper χ hχ t
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have he := Real.log_le_sub_one_of_pos (show 0<(q:ℝ)*(|t|+4) by positivity)
  have hx := mul_nonneg hq.le (abs_nonneg t)
  calc
    _ ≤ _ := hs.tsum_le_tsum hg hh.summable
    _ = _ := hh.tsum_eq
    _ ≤ _ := by nlinarith only [h0,he,hx]


def d₀ (q : ℕ) (t : ℝ) : ℝ := 1/(10*(2*(q:ℝ)+1)*(1+|t|))

private theorem rect_data {z : ℂ} (hz : 0<z.re) :
    ∃ (lo hi : ℕ → ℝ) (S : ℕ → Finset ℂ),
      Tendsto lo atTop atBot ∧ Tendsto hi atTop atTop ∧
      Tendsto (fun n => |lo n|) atTop atTop ∧ Tendsto (fun n => |hi n|) atTop atTop ∧
      (∀ n, lo n < 0 ∧ 0 < hi n) ∧
      (∀ n, (∀ r : zeros χ, d₀ q (lo n) ≤ |lo n-r.val.im|) ∧
        (∀ r : zeros χ, d₀ q (hi n) ≤ |hi n-r.val.im|)) ∧
      (∀ n p, p∈S n → (1/4:ℝ)<p.re ∧ p.re<2 ∧ lo n<p.im ∧ p.im<hi n) ∧
      (∀ n p, p∈Icc (1/4:ℝ) 2 ×ℂ Icc (lo n) (hi n) → (χ.LFunction p=0 ↔ p∈S n)) ∧
      (∀ n p, p∈S n → analyticOrderAt χ.LFunction p ≠ ⊤) ∧
      Tendsto (fun n => ∑ p ∈ S n, (analyticOrderNatAt χ.LFunction p:ℂ)*K z p) atTop
        (𝓝 (∑' r : zeros χ, (analyticOrderNatAt χ.LFunction r.val:ℂ)*K z r.val)) := by
  classical
  let γ (r : zeros χ) := r.val.im
  let A : ℝ := 2*(q:ℝ)
  let d (t : ℝ) := 1/(10*(A+1)*(1+|t|))
  have hA : 0≤A := by unfold A; positivity
  have hd (t : ℝ) : 0<d t := by unfold d; positivity
  have hRe (r : zeros χ) : r.val.re = 1/2 :=
    GBLinnikMajorAnalyticHadamardInputs.zero_re χ hχ hp hGRH r
  have hT (T : ℝ) : ∃ t∈Icc T (T+1), ∀ r : zeros χ, d t≤|t-γ r| :=
    row_good_height γ hA (fun t => (unweighted_row χ hχ hp hGRH t).1)
      (fun t => (unweighted_row χ hχ hp hGRH t).2) T
  obtain ⟨lo,hi,hWin,hSign,hGap,hlo,hhi,hloabs,hhiabs⟩ :=
    exists_height_sequences (fun t => ∀ r : zeros χ, d t≤|t-γ r|) (fun T _ => hT T)
  have hExt (l u : ℝ) : ({r : zeros χ | l < γ r ∧ γ r < u}:Set (zeros χ)).Finite := by
    have hf := window_finite γ (show 0≤|l|+|u| by positivity)
      (by simpa [γ] using (unweighted_row χ hχ hp hGRH 0).1)
    apply hf.subset
    intro r hr
    change |γ r| ≤ |l|+|u|
    exact abs_le.mpr ⟨by linarith [(show l < γ r from hr.1),neg_abs_le l,abs_nonneg u],
      by linarith [(show γ r < u from hr.2),le_abs_self u,abs_nonneg l]⟩
  let T (n : ℕ) := (hExt (lo n) (hi n)).toFinset
  let E : zeros χ ↪ ℂ := ⟨Subtype.val, Subtype.val_injective⟩
  let S (n : ℕ) := (T n).map E
  have hTmem (n : ℕ) (r : zeros χ) : r∈T n ↔ lo n<γ r ∧ γ r<hi n :=
    (hExt (lo n) (hi n)).mem_toFinset
  have hSinside (n : ℕ) (p : ℂ) (hp : p∈S n) :
      (1/4:ℝ)<p.re ∧ p.re<2 ∧ lo n<p.im ∧ p.im<hi n := by
    obtain ⟨r,hr,rfl⟩ := Finset.mem_map.mp hp
    exact ⟨by change (1/4:ℝ)<r.val.re; rw [hRe]; norm_num,
      by change r.val.re<2; rw [hRe]; norm_num,(hTmem n r).mp hr⟩
  have hSZ (n : ℕ) (p : ℂ) (hp' : p ∈ Icc (1/4:ℝ) 2 ×ℂ Icc (lo n) (hi n)) :
      χ.LFunction p=0 ↔ p∈S n := by
    constructor
    · intro hp0
      have hm := Complex.mem_reProdIm.mp hp'
      have hpPos : 0<p.re := lt_of_lt_of_le (by norm_num) hm.1.1
      have hpLo : p.re<1 := lt_of_not_ge fun h => χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) h hp0
      let r : zeros χ := ⟨p, (completion_zero_iff χ hGRH hχ hp p).mpr ⟨hpPos,hpLo,hp0⟩⟩
      have hne : p.im ≠ lo n ∧ p.im ≠ hi n := by
        constructor
        · intro h
          have h' := (hGap n).1 r
          change d (lo n)≤|lo n-p.im| at h'
          rw [h,sub_self,abs_zero] at h'
          exact (hd _).not_ge h'
        · intro h
          have h' := (hGap n).2 r
          change d (hi n)≤|hi n-p.im| at h'
          rw [h,sub_self,abs_zero] at h'
          exact (hd _).not_ge h'
      exact Finset.mem_map.mpr ⟨r,(hTmem n r).mpr
        ⟨lt_of_le_of_ne hm.2.1 hne.1.symm,lt_of_le_of_ne hm.2.2 hne.2⟩,rfl⟩
    · intro h
      obtain ⟨r,hr,rfl⟩ := Finset.mem_map.mp h
      exact ((completion_zero_iff χ hGRH hχ hp r.val).mp r.property).2.2
  let F := χ.LFunction
  have hFa : AnalyticOnNhd ℂ F univ :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd isOpen_univ
  have hF1 : F 1 ≠ 0 := χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) (by norm_num)
  have hOrd (n : ℕ) (p : ℂ) (_ : p∈S n) : analyticOrderAt F p ≠ ⊤ := by
    apply hFa.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ (1:ℂ)) (mem_univ p)
    rw [(hFa 1 (mem_univ _)).analyticOrderAt_eq_zero.mpr hF1]
    exact ENat.zero_ne_top
  let w (r : zeros χ) : ℂ := (analyticOrderNatAt F r.val:ℂ)*K z r.val
  have hU := (primitive_group_row χ hχ hp hGRH 0).summable
  simp only [zero_sub,neg_sq,GBLinnikMajorAnalyticRowsRepeated.multiplicity] at hU
  have hw : Summable w := residue_summable (fun r : zeros χ => r.val)
    (fun r : zeros χ => analyticOrderNatAt F r.val) hRe hU hz
  have hres : Tendsto (fun n => ∑ p ∈ S n, (analyticOrderNatAt F p:ℂ)*K z p) atTop (𝓝 (∑' r,w r)) := by
    simpa [S,E,w] using exhausting_sum γ w hw lo hi hlo hhi T hTmem
  exact ⟨lo,hi,S,hlo,hhi,hloabs,hhiabs,hSign,hGap,hSinside,hSZ,hOrd,hres⟩

private theorem poly_growth :
    ∃ C : ℝ, 0≤C ∧ ∀ σ t : ℝ, σ∈Icc (1/4:ℝ) 2 →
      (∀ r : zeros χ, d₀ q t ≤ ‖s σ t-r.val‖) →
      ‖logDeriv χ.LFunction (s σ t)‖ ≤ C*(1+|t|)^3 := by
  let A : ℝ := 2*(q:ℝ)
  let d (t : ℝ) := 1/(10*(A+1)*(1+|t|))
  have hA : 0≤A := by unfold A; positivity
  have hd (t : ℝ) : 0<d t := by unfold d; positivity
  let F := χ.LFunction
  obtain ⟨B,hB,hL⟩ := primitive_log_bound χ hχ hp hGRH
  have hNorm (σ t : ℝ) (hσ : σ∈Icc (1/4:ℝ) 2) : ‖s σ t‖≤2*(1+|t|) := by
    have hh := norm_add_le (σ:ℂ) ((t:ℂ)*I)
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
      Real.norm_eq_abs,abs_of_nonneg (by linarith [hσ.1])] at hh
    change ‖(σ:ℂ)+(t:ℂ)*I‖ ≤ _
    linarith only [abs_nonneg t,hσ.2,hh]
  let C := B*(3+40*(A+1))
  have hC : 0≤C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  have hGeneral (σ t : ℝ) (hσ : σ∈Icc (1/4:ℝ) 2)
      (hDist : ∀ r : zeros χ, d t≤‖s σ t-r.val‖) :
      ‖logDeriv F (s σ t)‖ ≤ C*(1+|t|)^3 := by
    let u := 1+|t|
    have hu : 1≤u := by unfold u; linarith [abs_nonneg t]
    have hu2 : u ≤ u^2 := by nlinarith [sq_nonneg (u-1)]
    have h1 : 1≤u^3 := one_le_pow₀ hu
    have hu3 : u≤u^3 := by
      have h' := mul_le_mul_of_nonneg_left hu2 (show 0≤u by positivity)
      nlinarith
    have hh := hL (s σ t) (by rw [re_s]; exact hσ.1) (d t) (hd t) hDist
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

private theorem left_continuous :
    Continuous (fun t => -logDeriv χ.LFunction (s (1/4) t)) := by
  have hRe (r : zeros χ) : r.val.re = 1/2 :=
    GBLinnikMajorAnalyticHadamardInputs.zero_re χ hχ hp hGRH r
  let F := χ.LFunction
  have hFa : AnalyticOnNhd ℂ F univ :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd isOpen_univ
  apply GBLinnikMajorAnalyticLogDerivCont.negLogDeriv_continuous
  · unfold s; fun_prop
  · intro t
    exact hFa _ (Set.mem_univ _)
  · intro t h
    let p := s (1/4) t
    have h' := (completion_zero_iff χ hGRH hχ hp p).mpr
      ⟨by unfold p; rw [re_s]; norm_num,by unfold p; rw [re_s]; norm_num,h⟩
    have hcon := hRe ⟨p,h'⟩
    change (s (1/4) t).re=1/2 at hcon
    rw [re_s] at hcon
    norm_num at hcon


private theorem poly_data {z : ℂ} (hz : 0<z.re)
    (lo hi : ℕ → ℝ)
    (hGap : ∀ n, (∀ r : zeros χ, d₀ q (lo n) ≤ |lo n-r.val.im|) ∧
      (∀ r : zeros χ, d₀ q (hi n) ≤ |hi n-r.val.im|)) :
    ∃ C : ℝ, 0≤C ∧
      (∀ n t, t∈({lo n,hi n}:Set ℝ) → ∀ σ∈Icc (1/4:ℝ) 2,
        ‖logDeriv χ.LFunction (s σ t)‖ ≤ C*(1+|t|)^3) ∧
      Integrable (fun t : ℝ => -logDeriv χ.LFunction (s (1/4) t)*K z (s (1/4) t)) := by
  let A : ℝ := 2*(q:ℝ)
  have hA : 0≤A := by unfold A; positivity
  have hRe (r : zeros χ) : r.val.re=1/2 :=
    GBLinnikMajorAnalyticHadamardInputs.zero_re χ hχ hp hGRH r
  obtain ⟨C,hC,hGeneral⟩ := poly_growth χ hχ hp hGRH
  have hH (n : ℕ) (t : ℝ) (ht : t∈({lo n,hi n}:Set ℝ)) (σ : ℝ)
      (hσ : σ∈Icc (1/4:ℝ) 2) : ‖logDeriv χ.LFunction (s σ t)‖ ≤ C*(1+|t|)^3 := by
    apply hGeneral σ t hσ
    intro r
    have h := Complex.abs_im_le_norm (s σ t-r.val)
    have hi' : (s σ t).im = t := by simp [s,mul_im]
    rw [sub_im,hi'] at h
    apply le_trans _ h
    rw [Set.mem_insert_iff,Set.mem_singleton_iff] at ht
    rcases ht with rfl|rfl
    · exact (hGap n).1 r
    · exact (hGap n).2 r
  have hDleft (t : ℝ) (r : zeros χ) : d₀ q t≤‖s (1/4) t-r.val‖ := by
    have hh := Complex.abs_re_le_norm (s (1/4) t-r.val)
    rw [sub_re,re_s,hRe] at hh
    norm_num at hh
    apply le_trans _ hh
    change 1/(10*(A+1)*(1+|t|)) ≤ 1/4
    rw [div_le_iff₀ (by positivity)]
    have h := mul_nonneg hA (abs_nonneg t)
    nlinarith [abs_nonneg t]
  have hLeftC := left_continuous χ hχ hp hGRH
  have hLG (t : ℝ) : ‖-logDeriv χ.LFunction (s (1/4) t)‖ ≤ C*(1+|t|)^3 := by
    rw [norm_neg]
    exact hGeneral (1/4) t (by norm_num) (hDleft t)
  have hLeftI : Integrable (fun t : ℝ => -logDeriv χ.LFunction (s (1/4) t)*K z (s (1/4) t)) :=
    vertical_integrable_of_poly (G:=fun w => -logDeriv χ.LFunction w) hz (a:=1/4)
      (by norm_num) hC 3 hLeftC hLG
  exact ⟨C,hC,hH,hLeftI⟩

/-- The actual primitive nonprincipal exponential twist under GRH, with its
exact Γ residues and the left contour at real part 1/4. No abstract contour
hypotheses remain. The left integral is present explicitly, not estimated here. -/
theorem actual_nonprincipal_shift {z : ℂ} (hz : 0<z.re) :
    (∑' n : ℕ, c χ n*Complex.exp (-((n+1:ℕ):ℂ)*z)) =
      -(∑' r : zeros χ, (analyticOrderNatAt χ.LFunction r.val:ℂ)*K z r.val) +
      (1/(2*Real.pi):ℝ) • (∫ t : ℝ, -logDeriv χ.LFunction (s (1/4) t)*K z (s (1/4) t)) := by
  obtain ⟨lo,hi,S,hlo,hhi,hloabs,hhiabs,hSign,hGap,hSinside,hSZ,hOrd,hres⟩ :=
    rect_data χ hχ hp hGRH hz
  obtain ⟨C,hC,hH,hLeftI⟩ := poly_data χ hχ hp hGRH hz lo hi hGap
  have hFa : AnalyticOnNhd ℂ χ.LFunction univ :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd isOpen_univ
  have hF1 : χ.LFunction 1 ≠ 0 := χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) (by norm_num)
  have e := exact_shift χ hz (a:=1/4) (b:=2) (by norm_num) (by norm_num) (by norm_num)
    χ.LFunction 0 (hFa.mono (subset_univ _)) hF1 lo hi hlo hhi hloabs hhiabs hSign S _
    hSZ hSinside hOrd hres (fun t => by simp) hC 3
    (fun n t ht σ hσ => by simpa using hH n t ht σ hσ) (by simpa using hLeftI)
  simpa using e

end
end GBLinnikMajorAnalyticContourNonprincipal
#print axioms GBLinnikMajorAnalyticContourNonprincipal.actual_nonprincipal_shift
