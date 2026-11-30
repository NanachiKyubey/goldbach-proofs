import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwTripleMassSoundKernelGroup
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwTripleMassSoundGroupProf

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs
open scoped BigOperators
noncomputable section

/-- The fields of an evaluated profile used by the final sharp group estimate. -/
structure ProfileSharpOutputBound (N f zf yf : ℕ) (y scale : ℝ) (po : ProfOut)
    (w : ℕ → ℕ → ℝ) : Prop where
  indices : po.oneMed.map QBinOut.j = List.range' (zf+1) (yf-zf)
  amounts : ∀ b ∈ po.oneMed, b.amt = mulHiN (gridBinMassBoundsN inv128Val f b.j).2 b.valNoM
  bin : ∀ b ∈ po.oneMed, scale * (∑ q ∈ swBinPrimes f b.j, ∑ r ∈ profileSharpPrimes N y, w q r) ≤
    binPrimeMass f b.j * ((b.valNoM : ℝ)/(S18N : ℝ))
  zero : scale * (∑ q ∈ profileSharpPrimes N y, ∑ r ∈ (profileSharpPrimes N y).filter (fun r => q < r), w q r) ≤
    (po.zeroMed18 : ℝ)/(S18N : ℝ)

def groupProfileScore (k : ℕ) (c : FiniteCellCert) (g : SwitchGroupCert)
    (fsi yf cutF : ℕ) (po : ProfOut) : ℕ :=
  let yQ : RatQ := ⟨c.yBin,c.stepInv⟩
  let span := groupQSpan k yQ g
  let (fq,lq) := if !span.1 then (0,0) else ((span.2.1.num.toNat*fsi)/span.2.1.den,
    min yf ((span.2.2.1.num.toNat*fsi + span.2.2.1.den-1)/span.2.2.1.den))
  groupSharpFromProfRounded po fsi fq lq cutF span.2.2.2.1

theorem profileGroupRows_certified (hGRH : CitedPremises.UpstreamGRHPremise)
    {N f zf yf cutF k : ℕ} {c : FiniteCellCert} {g : SwitchGroupCert}
    {scale : ℝ} {po : ProfOut} {w : ℕ → ℕ → ℝ}
    (hf : 0 < f) (hd : f ∣ 128) (hz4 : 4*f ≤ zf) (hzy : zf ≤ yf) (hycap : yf ≤ 10001*f)
    (hscale : 0 ≤ scale) (hw : ∀ q r, 0 ≤ w q r)
    (hspan : let span := groupQSpan k ⟨c.yBin,c.stepInv⟩ g
      span.1 = true → span.2.1.WF ∧ span.2.2.1.WF ∧ (zf : ℝ)/f ≤ span.2.1.val ∧
        span.2.1.val ≤ span.2.2.1.val ∧ span.2.2.1.val ≤ (yf : ℝ)/f)
    (hout : ProfileSharpOutputBound N f zf yf (⟨c.yBin,c.stepInv⟩ : RatQ).val scale po w) :
    scale * profileGroupRows k c g N (Real.exp ((cutF : ℝ)/f)) w ≤
      (groupProfileScore k c g f yf cutF po : ℝ)/(S18N : ℝ) := by
  let yQ : RatQ := ⟨c.yBin,c.stepInv⟩
  let P := profileSharpPrimes N yQ.val
  let span := groupQSpan k yQ g
  let zs := Real.exp ((cutF : ℝ)/f)
  let mass := fun q => scale * ∑ r ∈ P, w q r
  let zero := scale * ∑ q ∈ P, ∑ r ∈ P.filter (fun r => q < r), w q r
  have hraw : scale * profileGroupRows k c g N zs w =
      (if span.2.2.2.1 then zero else 0) + (if span.1 then
        (∑ q ∈ swAllSharpPrimes span.2.1.val span.2.2.1.val, qRemoval zs q * mass q) / 2 else 0) := by
    change scale * ((if span.1 then _ else 0) + (if span.2.2.2.1 then _ else 0)) = _
    have hone : scale * profileOuterSum (swAllSharpPrimes span.2.1.val span.2.2.1.val) (fun _ => P) (qRemoval zs) w =
        ∑ q ∈ swAllSharpPrimes span.2.1.val span.2.2.1.val, qRemoval zs q * mass q := by
      unfold profileOuterSum
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      exact mul_left_comm _ _ _
    have hzero : scale * profileOuterSum P (fun q => P.filter (fun r => q < r)) (fun _ => 1) w = zero := by
      simp only [zero, profileOuterSum, one_mul]
    cases h : span.1 <;> cases h' : span.2.2.2.1 <;>
      simp only [Bool.false_eq_true, ↓reduceIte, zero_add, add_zero, mul_zero, mul_add] <;>
      linarith only [hone,hzero]
  rw [hraw]
  cases hone : span.1 with
  | false =>
    have he : groupProfileScore k c g f yf cutF po = (if span.2.2.2.1 then po.zeroMed18 else 0) := by
      change (let p := if !span.1 then (0,0) else _
              groupSharpFromProfRounded po f p.1 p.2 cutF span.2.2.2.1) = _
      simp only [hone, Bool.not_false, ↓reduceIte]
      exact groupSharpFromProfRounded_empty_span po f cutF span.2.2.2.1
    rw [he]
    cases hz : span.2.2.2.1 <;>
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Nat.cast_zero, zero_div]
    · exact le_rfl
    · exact hout.zero
  | true =>
    obtain ⟨hl,hh,hz,hlo,hhi⟩ := hspan hone
    let fq := (span.2.1.num.toNat*f)/span.2.1.den
    let lq := min yf ((span.2.2.1.num.toNat*f+span.2.2.1.den-1)/span.2.2.1.den)
    have he : groupProfileScore k c g f yf cutF po = groupSharpFromProfRounded po f fq lq cutF span.2.2.2.1 := by
      change (let p := if !span.1 then (0,0) else (fq,lq)
              groupSharpFromProfRounded po f p.1 p.2 cutF span.2.2.2.1) = _
      simp [hone]
    rw [he]
    simp only [↓reduceIte]
    exact groupSharpFromProfRounded_span_sound hGRH span.2.2.2.1 hl hh hf hd hz4 hzy hycap hz hlo hhi
      hout.indices hout.amounts mass zero
      (fun _ q _ => mul_nonneg hscale (Finset.sum_nonneg fun r _ => hw q r))
      (fun b hb => by simpa only [mass, ← Finset.mul_sum] using hout.bin b hb)
      (fun _ => hout.zero)

/-- Converts the traversal's zero-bin sum to the original strictly increasing prime triples. -/
theorem profileZeroMedium_of_bins {N f yf last : ℕ} {M y scale Z : ℝ}
    (hf : 0 < f) (hyf : 1 ≤ yf) (hy : (yf : ℝ)/f = y) (hy8 : 8 ≤ y)
    (hM : 0 < M) (hLast : Real.log M ≤ 3*((last : ℝ)/f)) (hc : 0 ≤ scale)
    (w : ℕ → ℕ → ℝ) (hw : ∀ q r, 0 ≤ w q r)
    (hs : ∀ (q r : ℕ), q.Prime → r.Prime → M < (q : ℝ)*r*r → w q r = 0)
    (hb : ∑ j ∈ Finset.Ico (yf+1) (max (yf+1) (last+1)),
      scale * (∑ q ∈ swBinPrimes f j, ∑ r ∈ profileRDomain N y q j yf, w q r) ≤ Z) :
    scale * (∑ q ∈ profileSharpPrimes N y, ∑ r ∈ (profileSharpPrimes N y).filter (fun r => q < r), w q r) ≤ Z := by
  have H := mul_le_mul_of_nonneg_left (profileZeroMedium_qbins (N := N) hf hyf hy hy8 hM hLast w hw hs) hc
  rw [← Finset.mul_sum] at hb
  refine H.trans ?_
  have he : Finset.Icc (yf+1) last = Finset.Ico (yf+1) (max (yf+1) (last+1)) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rwa [he]

/-- Recover the exact quadratic group score from the per-bin output of the single quadratic profile. -/
theorem quad_groupSharpCentreMass_certified (hGRH : CitedPremises.UpstreamGRHPremise)
    {N f zf yf cutF k : ℕ} {b : ℝ} {c : FiniteCellCert} {g : SwitchGroupCert} {po : ProfOut}
    (hm : c.mode = .quad) (h4 : c.primeLogSteps = 4) (hN : 2 ≤ N)
    (hH : harmonicSum 4 ≤ Real.log (N : ℝ)) (hb : 0 < b)
    (hf : 0 < f) (hd : f ∣ 128) (hz4 : 4*f ≤ zf) (hzy : zf ≤ yf) (hycap : yf ≤ 10001*f)
    (hspan : let span := groupQSpan k ⟨c.yBin,c.stepInv⟩ g
      span.1 = true → span.2.1.WF ∧ span.2.2.1.WF ∧ (zf : ℝ)/f ≤ span.2.1.val ∧
        span.2.1.val ≤ span.2.2.1.val ∧ span.2.2.1.val ≤ (yf : ℝ)/f)
    (hout : let y := (⟨c.yBin,c.stepInv⟩ : RatQ).val
      ProfileSharpOutputBound N f zf yf y (6*b) po
        (fun q r => (1/((q : ℝ)*r))*quadProfilePerQR N b (profileSharpPrimes N y) q r)) :
    groupSharpCentreMass k c g N (Real.exp ((cutF : ℝ)/f)) ≤
      (groupProfileScore k c g f yf cutF po : ℝ)/(S18N : ℝ) := by
  rw [quad_groupSharpCentreMass_eq k g _ hm h4 hN hb]
  exact profileGroupRows_certified hGRH hf hd hz4 hzy hycap (by positivity)
    (fun q r => mul_nonneg (by positivity) (quadProfilePerQR_nonneg hN hH hb.le _ q r)) hspan hout

/-- Linear profiles yield a weighted sum of scores. The factor for smoothing and the ratio of logs
    are kept explicit for the fixed-point weighting proof. -/
theorem linear_groupSharpCentreMass_certified (hGRH : CitedPremises.UpstreamGRHPremise)
    {N f zf yf cutF k : ℕ} {c : FiniteCellCert} {g : SwitchGroupCert}
    (hm : c.mode = .linear) (hN : 2 ≤ N) (hK : (c.primeLogSteps : ℝ)*Real.log 2 ≤ Real.log (N : ℝ))
    (hf : 0 < f) (hd : f ∣ 128) (hz4 : 4*f ≤ zf) (hzy : zf ≤ yf) (hycap : yf ≤ 10001*f)
    (hspan : let span := groupQSpan k ⟨c.yBin,c.stepInv⟩ g
      span.1 = true → span.2.1.WF ∧ span.2.2.1.WF ∧ (zf : ℝ)/f ≤ span.2.1.val ∧
        span.2.1.val ≤ span.2.2.1.val ∧ span.2.2.1.val ≤ (yf : ℝ)/f)
    (b : ℕ → ℝ) (po : ℕ → ProfOut)
    (hb : ∀ i ∈ Finset.range (c.primeLogSteps+1), 0 < b i)
    (hout : let y := (⟨c.yBin,c.stepInv⟩ : RatQ).val
      ∀ i ∈ Finset.range (c.primeLogSteps+1), ProfileSharpOutputBound N f zf yf y (2*b i) (po i)
        (fun q r => (1/((q : ℝ)*r))*linearProfilePerQR (profileLinearM N i) (profileSharpPrimes N y) q r)) :
    groupSharpCentreMass k c g N (Real.exp ((cutF : ℝ)/f)) ≤
      (∑ i ∈ Finset.range (c.primeLogSteps+1),
        linearProfileCoeff c.primeLogSteps (Real.log (N : ℝ)) i *
          ((linearProfileScale i ^ 2 * (Real.log (N : ℝ)/b i)) *
          ((groupProfileScore k c g f yf cutF (po i) : ℝ)/(S18N : ℝ)))) * Real.exp (2*(1/1000 : ℝ)) := by
  refine (linear_groupSharpCentreMass_le k g _ hm hN hK).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have hbi := hb i hi
  have hL : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hNR : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  let P := profileSharpPrimes N (⟨c.yBin,c.stepInv⟩ : RatQ).val
  have h := profileGroupRows_certified (cutF := cutF) hGRH hf hd hz4 hzy hycap (by positivity)
    (fun q r => mul_nonneg (by positivity) (linearProfilePerQR_nonneg (profileLinearM N i) P q r)) hspan (hout i hi)
  let coeff := linearProfileCoeff c.primeLogSteps (Real.log (N : ℝ)) i
  have hc : 0 ≤ coeff := linearProfileCoeff_nonneg hL hK i
  have hmult := mul_le_mul_of_nonneg_left h
    (show 0 ≤ coeff * (linearProfileScale i ^ 2 * (Real.log (N : ℝ)/b i)) * Real.exp (2*(1/1000 : ℝ)) by positivity)
  have hE : Real.exp (2*(1/1000 : ℝ)) = Real.exp (1/1000 : ℝ)^2 := by
    rw [two_mul, Real.exp_add, sq]
  dsimp only [coeff] at hmult
  rw [hE] at hmult ⊢
  dsimp only [P, profileLinearM] at hmult ⊢
  convert hmult using 1 <;> field_simp

end
end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
