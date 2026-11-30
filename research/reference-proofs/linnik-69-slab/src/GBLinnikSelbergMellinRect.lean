import GBLinnikMajorAnalyticContourNonprincipal
import GBLinnikMajorAnalyticContourPrincipal
import GBLinnikSelbergMellinResidue
import GBLinnikSelbergLogGoodHeight

open Complex Set Filter MeasureTheory Finset
open scoped Topology
noncomputable section
namespace GBLinnikSelbergMellinRect
open GBLinnikMajorAnalyticCompletedZeros GBLinnikMajorAnalyticCompletedZeros.Primitive
open GBLinnikMajorAnalyticGlobalRow GBLinnikMajorAnalyticHadamardInputs
open GBLinnikMajorAnalyticContourXiArch GBLinnikMajorAnalyticContourPrincipalData
open XiZeros GBLinnikMajorAnalyticXiCore GBLinnikMajorAnalyticXiRow
open GBLinnikMajorAnalyticContourHeights GBLinnikMajorAnalyticContourZeroFamily
open GBLinnikMajorAnalyticContourExhaust GBLinnikMajorAnalyticPrincipalBudget
open GBLinnikMajorAnalyticRowsRepeated GBLinnikMajorAnalyticPoissonMoments
open GBLinnikSelbergMellinPrime GBLinnikSelbergMellinResidue
open GBLinnikSelbergLogGoodHeight
set_option maxHeartbeats 1800000

private theorem unweighted_of_weighted {ι : Type*} (γ : ι→ℝ) (m : ι→ℕ)
    (hm : ∀ i, 0<m i) (t B A : ℝ)
    (h : HasSum (fun i => (m i:ℝ)*K (t-γ i)) A) (hAB : A≤B) :
    Summable (fun i => K (t-γ i)) ∧ (∑' i, K (t-γ i)) ≤ B := by
  have hpt (i : ι) : K (t-γ i) ≤ (m i:ℝ)*K (t-γ i) := by
    have hm' : (1:ℝ)≤m i := by exact_mod_cast hm i
    exact le_mul_of_one_le_left (K_nonneg _) hm'
  have hs := Summable.of_nonneg_of_le (fun _ => K_nonneg _) hpt h.summable
  exact ⟨hs,(hs.tsum_le_tsum hpt h.summable).trans (h.tsum_eq ▸ hAB)⟩

theorem nonprincipal {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (hp : χ.IsPrimitive) (hGRH : rightNonvanishing)
    {N δ : ℝ} (hN : 0<N) (hδ₀ : 0≤δ) (hδ₁ : δ≤1) :
    ∃ (lo hi : ℕ → ℝ) (S : ℕ → Finset ℂ),
      Tendsto lo atTop atBot ∧ Tendsto hi atTop atTop ∧
      Tendsto (fun n => |lo n|) atTop atTop ∧ Tendsto (fun n => |hi n|) atTop atTop ∧
      (∀ n, lo n < 0 ∧ 0 < hi n) ∧
      (∀ n, (∀ r : zeros χ, gap q 0 (lo n) ≤ |lo n-r.val.im|) ∧
        (∀ r : zeros χ, gap q 0 (hi n) ≤ |hi n-r.val.im|)) ∧
      (∀ n p, p∈S n → (1/4:ℝ)<p.re ∧ p.re<2 ∧ lo n<p.im ∧ p.im<hi n) ∧
      (∀ n p, p∈Icc (1/4:ℝ) 2 ×ℂ Icc (lo n) (hi n) → (χ.LFunction p=0 ↔ p∈S n)) ∧
      (∀ n p, p∈S n → analyticOrderAt χ.LFunction p ≠ ⊤) ∧
      Tendsto (fun n => ∑ p ∈ S n, (analyticOrderNatAt χ.LFunction p:ℂ)*kernel N δ p) atTop
        (𝓝 (∑' r : zeros χ, (analyticOrderNatAt χ.LFunction r.val:ℂ)*kernel N δ r.val)) := by
  classical
  let γ (r : zeros χ) := r.val.im
  let d (t : ℝ) := gap q 0 t
  have hd (t : ℝ) : 0<d t := by
    have hr := rowBudget_nonneg (q:=q) t
    unfold d gap
    positivity
  have hRe (r : zeros χ) : r.val.re = 1/2 :=
    GBLinnikMajorAnalyticHadamardInputs.zero_re χ hχ hp hGRH r
  have hUlog (t : ℝ) : Summable (fun i => K (t-γ i)) ∧
      (∑' i, K (t-γ i)) ≤ rowBudget q t := by
    apply unweighted_of_weighted γ (fun i => multiplicity χ i)
      (fun i => by simpa only [← mult_eq_actual χ hχ hp hGRH i, GBLinnikMajorAnalyticRowsRepeated.multiplicity] using mult_pos χ hχ hp hGRH i)
      t _ _ (primitive_group_row χ hχ hp hGRH t)
    exact GBLinnikWeilDecompAssembly.completion_row_upper χ hχ t
  have hT (T : ℝ) : ∃ t∈Icc T (T+1), ∀ r : zeros χ, d t≤|t-γ r| :=
    row_log_height γ q (c:=0) le_rfl (fun t => (hUlog t).1)
      (fun t => (hUlog t).2.trans_eq (add_zero _).symm) T
  obtain ⟨lo,hi,hWin,hSign,hGap,hlo,hhi,hloabs,hhiabs⟩ :=
    exists_height_sequences (fun t => ∀ r : zeros χ, d t≤|t-γ r|) (fun T _ => hT T)
  have hExt (l u : ℝ) : ({r : zeros χ | l < γ r ∧ γ r < u}:Set (zeros χ)).Finite := by
    have hf := window_finite γ (show 0≤|l|+|u| by positivity)
      (by simpa [γ,K] using (hUlog 0).1)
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
  let w (r : zeros χ) : ℂ := (analyticOrderNatAt F r.val:ℂ)*kernel N δ r.val
  have hU := (primitive_group_row χ hχ hp hGRH 0).summable
  simp only [zero_sub,neg_sq,GBLinnikMajorAnalyticRowsRepeated.multiplicity] at hU
  have hw : Summable w := residue_summable (fun r : zeros χ => r.val)
    (fun r : zeros χ => analyticOrderNatAt F r.val) hRe hU hN hδ₀ hδ₁
  have hres : Tendsto (fun n => ∑ p ∈ S n, (analyticOrderNatAt F p:ℂ)*kernel N δ p) atTop (𝓝 (∑' r,w r)) := by
    simpa [S,E,w] using exhausting_sum γ w hw lo hi hlo hhi T hTmem
  exact ⟨lo,hi,S,hlo,hhi,hloabs,hhiabs,hSign,hGap,hSinside,hSZ,hOrd,hres⟩


theorem principal (hGRH : rightNonvanishing)
    {N δ : ℝ} (hN : 0<N) (hδ₀ : 0≤δ) (hδ₁ : δ≤1) :
    ∃ (lo hi : ℕ → ℝ) (S : ℕ → Finset ℂ),
      Tendsto lo atTop atBot ∧ Tendsto hi atTop atTop ∧
      Tendsto (fun n => |lo n|) atTop atTop ∧ Tendsto (fun n => |hi n|) atTop atTop ∧
      (∀ n, lo n < 0 ∧ 0 < hi n) ∧
      (∀ n, lo n≤ -1 ∧ 1≤hi n) ∧
      (∀ n, (∀ r : NontrivialZero, gap 1 (32/15) (lo n) ≤ |lo n-r.val.im|) ∧
        (∀ r : NontrivialZero, gap 1 (32/15) (hi n) ≤ |hi n-r.val.im|)) ∧
      (∀ n p, p∈S n → (1/4:ℝ)<p.re ∧ p.re<2 ∧ lo n<p.im ∧ p.im<hi n) ∧
      (∀ n p, p∈Icc (1/4:ℝ) 2 ×ℂ Icc (lo n) (hi n) → (F₁ p=0 ↔ p∈S n)) ∧
      (∀ n p, p∈S n → analyticOrderAt F₁ p ≠ ⊤) ∧
      Tendsto (fun n => ∑ p ∈ S n, (analyticOrderNatAt F₁ p:ℂ)*kernel N δ p) atTop
        (𝓝 (∑' r : NontrivialZero, (analyticOrderNatAt F₁ r.val:ℂ)*kernel N δ r.val)) := by
  classical
  let γ (r : NontrivialZero) := r.val.im
  let d (t : ℝ) := gap 1 (32/15) t
  have hd (t : ℝ) : 0<d t := by
    have hr := rowBudget_nonneg (q:=1) t
    unfold d gap
    positivity
  have hRe (r : NontrivialZero) : r.val.re = 1/2 := xi_zero_re hGRH r
  have hUlog (t : ℝ) : Summable (fun i => K (t-γ i)) ∧
      (∑' i, K (t-γ i)) ≤ rowBudget 1 t+32/15 := by
    have hm (r : NontrivialZero) : 0 < analyticOrderNatAt riemannZeta r.val := by
      rw [← xi_order_eq_zeta r.property.2.1 r.property.2.2]
      exact (xiFamily).mult_pos r
    exact unweighted_of_weighted γ (fun i => analyticOrderNatAt riemannZeta i.val) hm
      t _ _ (principal_group_row hGRH t) (xi_row_budget t)
  have hT (T : ℝ) : ∃ t∈Icc T (T+1), ∀ r : NontrivialZero, d t≤|t-γ r| :=
    row_log_height γ 1 (c:=32/15) (by norm_num) (fun t => (hUlog t).1) (fun t => (hUlog t).2) T
  obtain ⟨lo,hi,hWin,hSign,hGap,hlo,hhi,hloabs,hhiabs⟩ :=
    exists_height_sequences (fun t => ∀ r : NontrivialZero, d t≤|t-γ r|) (fun T _ => hT T)
  have hExt (l u : ℝ) : ({r : NontrivialZero | l < γ r ∧ γ r < u}:Set (NontrivialZero)).Finite := by
    have hf := window_finite γ (show 0≤|l|+|u| by positivity)
      (by simpa [γ,K] using (hUlog 0).1)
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
  let w (r : NontrivialZero) : ℂ := (analyticOrderNatAt F r.val:ℂ)*kernel N δ r.val
  have hU := (principal_group_row hGRH 0).summable
  simp only [zero_sub,neg_sq] at hU
  have hO (r : NontrivialZero) : analyticOrderNatAt F r.val = analyticOrderNatAt riemannZeta r.val :=
    F₁_order r.property.2.1 r.property.2.2
  have hw : Summable w := residue_summable (fun r : NontrivialZero => r.val)
    (fun r : NontrivialZero => analyticOrderNatAt F r.val) hRe (by simpa only [hO] using hU) hN hδ₀ hδ₁
  have hres : Tendsto (fun n => ∑ p ∈ S n, (analyticOrderNatAt F p:ℂ)*kernel N δ p) atTop (𝓝 (∑' r,w r)) := by
    apply Tendsto.congr _ (exhausting_sum γ w hw lo hi hlo hhi T hTmem)
    intro n
    unfold S
    rw [Finset.sum_map]
    rfl
  have hsep (n : ℕ) : lo n≤ -1 ∧ 1≤hi n :=
    ⟨by linarith [(hWin n).1.2,Nat.cast_nonneg (α:=ℝ) n],by linarith [(hWin n).2.1,Nat.cast_nonneg (α:=ℝ) n]⟩
  exact ⟨lo,hi,S,hlo,hhi,hloabs,hhiabs,hSign,hsep,hGap,hSinside,hSZ,hOrd,hres⟩


end GBLinnikSelbergMellinRect
#print axioms GBLinnikSelbergMellinRect.nonprincipal
#print axioms GBLinnikSelbergMellinRect.principal
