import Conjectures.Goldbach.EstermannAlmostAllPolylog
open Filter Finset
namespace VaughanRangeBudget

theorem small_B_absorb {x B : ℝ} (hx : 1 ≤ x) (hB : 0 < B)
    (hSmall : B ≤ x ^ (2/5 : ℝ)) : x ^ (4/5 : ℝ) ≤ x / Real.sqrt B := by
  have hp : 0 < x := by linarith
  have hs : Real.sqrt B ≤ x ^ (1/5 : ℝ) := by
    calc
      _ ≤ Real.sqrt (x ^ (2/5 : ℝ)) := Real.sqrt_le_sqrt hSmall
      _ = _ := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hp.le]; norm_num
  apply (le_div_iff₀ (Real.sqrt_pos.2 hB)).mpr
  calc
    _ ≤ x ^ (4/5 : ℝ) * x ^ (1/5 : ℝ) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by rw [← Real.rpow_add hp]; norm_num

theorem eventual_total {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ B : ℝ, 0 < B → B ≤ (N:ℝ) ^ (2/5 : ℝ) →
    81000 * (Real.log N)^4 * ((N:ℝ)/Real.sqrt B) + Real.log N ≤ (N:ℝ)^η * (N:ℝ)/Real.sqrt B := by
  let A : ℝ := 81001
  have hA : 0 < A := by norm_num [A]
  have hh := (isLittleO_log_rpow_rpow_atTop (s := η) 4 hη).bound (inv_pos.mpr hA)
  have hnlog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1
  filter_upwards [eventually_ge_atTop (1:ℕ), hnlog,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hh] with N hN hLog h n hpos hsmall
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have href : 1 ≤ (N:ℝ) / Real.sqrt n :=
    (Real.one_le_rpow hn (by norm_num : (0:ℝ) ≤ 4/5)).trans (small_B_absorb hn hpos hsmall)
  change 1 ≤ Real.log (N:ℝ) at hLog
  have h0 : (0:ℝ) ≤ Real.log N := by linarith
  have hpow : 0 ≤ (N:ℝ)^η := by positivity
  have h4 : Real.log (N:ℝ) ^ (4:ℝ) = Real.log (N:ℝ) ^ (4:ℕ) := by exact Real.rpow_natCast _ 4
  rw [h4, Real.norm_of_nonneg (pow_nonneg h0 _), Real.norm_of_nonneg hpow] at h
  have hw : A * (Real.log N)^4 ≤ (N:ℝ)^η := by
    calc
      _ ≤ A * (A⁻¹ * (N:ℝ)^η) := mul_le_mul_of_nonneg_left h hA.le
      _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hA.ne', one_mul]
  have hpower : Real.log N ≤ (Real.log N)^4 := by
    exact (pow_one (Real.log N)).symm.trans_le (pow_le_pow_right₀ hLog (by decide : (1:ℕ) ≤ 4))
  have herror : Real.log N ≤ (Real.log N)^4 * ((N:ℝ) / Real.sqrt n) :=
    hpower.trans (le_mul_of_one_le_right (pow_nonneg h0 _) href)
  rw [mul_div_assoc]
  calc
    _ ≤ A * (Real.log N)^4 * ((N:ℝ)/Real.sqrt n) := by dsimp only [A]; linarith only [herror]
    _ ≤ _ := mul_le_mul_of_nonneg_right hw (by positivity)


open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open OAI.Problem337 OAI.Problem337.Vaughan
open scoped ArithmeticFunction

noncomputable def targetSum (N : ℕ) (x : ℝ) : ℂ :=
  ∑ m ∈ range N, (Λ m : ℂ) * Complex.exp (((2*Real.pi*(m:ℝ)*x:ℝ):ℂ)*Complex.I)

set_option maxHeartbeats 1000000 in
theorem range_translate {N : ℕ} (hN : 0 < N) (x : ℝ) :
    ‖targetSum N x‖ ≤ ‖weightedSum (Ioc 0 N) (fun k => VaughanBilinear.phase (x*k)) Λ‖ + Real.log N := by
  let f (k : ℕ) : ℂ := (Λ k : ℂ) * VaughanBilinear.phase (x*k)
  have hf₀ : f 0 = 0 := by simp [f]
  have hphase (k : ℕ) : (Λ k : ℂ) * Complex.exp (((2*Real.pi*(k:ℝ)*x:ℝ):ℂ)*Complex.I) = f k := by
    unfold f VaughanBilinear.phase
    congr 2
    push_cast
    ring
  have hRange : range N = insert 0 (Ioo 0 N) := by
    ext k
    simp only [mem_range, mem_insert, mem_Ioo]
    omega
  have hIoc : Ioc 0 N = insert N (Ioo 0 N) := by
    ext k
    simp only [mem_Ioc, mem_insert, mem_Ioo]
    omega
  have hzero : 0 ∉ Ioo 0 N := by simp
  have htail : N ∉ Ioo 0 N := by simp
  have he : targetSum N x = weightedSum (Ioc 0 N) (fun k => VaughanBilinear.phase (x*k)) Λ - f N := by
    unfold targetSum weightedSum
    simp_rw [hphase]
    change (∑ k ∈ range N, f k) = (∑ k ∈ Ioc 0 N, f k) - f N
    rw [hRange, hIoc, sum_insert hzero, sum_insert htail, hf₀, zero_add]
    abel
  have hel : ‖f N‖ ≤ Real.log N := by
    rw [show ‖f N‖ = Λ N by simp [f, VaughanBilinear.norm_phase,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]]
    exact ArithmeticFunction.vonMangoldt_le_log
  rw [he]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl hel)


end VaughanRangeBudget

namespace VaughanEffectiveApprox

/-- Switch to a Dirichlet approximant whose denominator controls both endpoint terms
of Vaughan's envelope at the effective denominator `B`. -/
theorem exists_approx {N q : ℕ} {a : ℤ} {x : ℝ} (hN : 2 ≤ N) (hq : 0 < q)
    (hqN : q^2 ≤ N) (ha : a.natAbs.Coprime q)
    (he : |x-(a:ℝ)/q| ≤ 1/((q:ℝ)*Real.sqrt (N:ℝ))) :
    let B := max (q:ℝ) ((q:ℝ)*(N:ℝ)*|x-(a:ℝ)/q|)
    ∃ b : ℤ, ∃ r : ℕ, 0 < r ∧ r ≤ N ∧ IsCoprime b (r:ℤ) ∧
      |x-(b:ℝ)/r| ≤ 1/(r:ℝ)^2 ∧ B ≤ 2*(r:ℝ) ∧ B*(r:ℝ) ≤ 2*(N:ℝ) := by
  let e := |x-(a:ℝ)/q|
  let B := max (q:ℝ) ((q:ℝ)*(N:ℝ)*e)
  change ∃ b : ℤ, ∃ r : ℕ, _ ∧ _ ∧ _ ∧ _ ∧ B ≤ _ ∧ B*_ ≤ _
  have qpos : (0:ℝ) < q := by exact_mod_cast hq
  have Npos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have qsq : (q:ℝ)^2 ≤ N := by exact_mod_cast hqN
  have sqpos := Real.sqrt_pos.mpr Npos
  have sqrt_sq := Real.sq_sqrt Npos.le
  have qsqrt := (Real.le_sqrt qpos.le Npos.le).mpr qsq
  have qB : (q:ℝ) ≤ B := le_max_left ..
  have Bpos : 0 < B := qpos.trans_le qB
  have Bsqrt : B ≤ Real.sqrt N := by
    refine max_le qsqrt ?_
    have h := (le_div_iff₀ (mul_pos qpos sqpos)).mp he
    change e*((q:ℝ)*Real.sqrt N) ≤ 1 at h
    calc
      (q:ℝ)*N*e = (e*(q*Real.sqrt N))*Real.sqrt N := by linear_combination -(q:ℝ)*e*sqrt_sq
      _ ≤ 1*Real.sqrt N := mul_le_mul_of_nonneg_right h sqpos.le
      _ = _ := one_mul _
  have Bsq : B*B ≤ (N:ℝ) := by nlinarith only [mul_self_le_mul_self Bpos.le Bsqrt,sqrt_sq]
  have prod : (q:ℝ)*B ≤ N := (mul_le_mul_of_nonneg_right qB Bpos.le).trans Bsq
  have cop : IsCoprime a (q:ℤ) := ha.cast.of_isCoprime_of_dvd_left Int.dvd_natAbs_self
  by_cases small : (N:ℝ)*e ≤ 2
  · refine ⟨a,q,hq,?_,cop,?_,?_,?_⟩
    · have h₁ : 1 ≤ q := hq
      nlinarith only [hqN,h₁,Nat.mul_le_mul_right q h₁]
    · exact he.trans (one_div_le_one_div_of_le (sq_pos_of_pos qpos)
        (by simpa [pow_two] using mul_le_mul_of_nonneg_left qsqrt qpos.le))
    · apply max_le <;> nlinarith only [qpos,mul_le_mul_of_nonneg_left small qpos.le]
    · nlinarith only [prod,Npos]
  · have far : 2 < (N:ℝ)*e := lt_of_not_ge small
    have Beq : B = (q:ℝ)*N*e := by
      apply max_eq_right
      nlinarith only [mul_lt_mul_of_pos_left far qpos,qpos]
    have Btwo : 2 ≤ B := by
      have hq1 : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q from hq)
      rw [Beq]; nlinarith only [mul_lt_mul_of_pos_left far qpos,hq1]
    let M := ⌊2*(N:ℝ)/B⌋₊
    have floor_hi : 2*(N:ℝ)/B < (M:ℝ)+1 := Nat.lt_floor_add_one _
    have floor_lo : (M:ℝ) ≤ 2*(N:ℝ)/B := Nat.floor_le (by positivity)
    have span : 2*(N:ℝ) < ((M:ℝ)+1)*B := (div_lt_iff₀ Bpos).mp floor_hi
    have gap : 2*(q:ℝ) < (M:ℝ)+1 := lt_of_mul_lt_mul_right (by nlinarith only [prod,span]) Bpos.le
    have Mpos : 0 < M := by
      by_contra! hz
      have hM : M=0 := by omega
      rw [hM] at gap; push_cast at gap
      have hq1 : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q from hq)
      linarith
    have MN : M ≤ N := by
      have hi : 2*(N:ℝ)/B ≤ (N:ℝ) := (div_le_iff₀ Bpos).mpr (by nlinarith only [mul_le_mul_of_nonneg_right Btwo Npos.le])
      exact_mod_cast floor_lo.trans hi
    obtain ⟨s,hs,hrM⟩ := Real.exists_rat_abs_sub_le_and_den_le x Mpos
    let r := s.den
    let b := s.num
    have rpos : (0:ℝ) < r := by exact_mod_cast s.pos
    have mpos : 0 < (M:ℝ)+1 := by positivity
    rw [Rat.cast_def] at hs
    change |x-(b:ℝ)/r| ≤ 1/(((M:ℝ)+1)*r) at hs
    have approx := (le_div_iff₀ (mul_pos mpos rpos)).mp hs
    have hdet : a*(r:ℤ) ≠ b*(q:ℤ) := by
      intro h
      have hdiv : (q:ℤ) ∣ (r:ℤ) := cop.symm.dvd_of_dvd_mul_left (h ▸ dvd_mul_left _ _)
      have hqr : q ≤ r := Nat.le_of_dvd s.pos (by exact_mod_cast hdiv)
      have eqfrac : (a:ℝ)/q = (b:ℝ)/r := (div_eq_div_iff qpos.ne' rpos.ne').mpr (by exact_mod_cast h)

      have hsmall : e*(((M:ℝ)+1)*(q:ℝ)) ≤ 1 := by
        apply le_trans _ approx
        change |x-(a:ℝ)/q| * _ ≤ _
        rw [eqfrac]
        gcongr

      rw [Beq] at span
      nlinarith only [span,mul_le_mul_of_nonneg_right hsmall Npos.le,Npos]
    have hdet₁ : (1:ℝ) ≤ |(a:ℝ)*r - (b:ℝ)*q| := by
      have hpos := abs_pos.mpr (sub_ne_zero.mpr hdet)
      exact_mod_cast (show (1:ℤ) ≤ |a*(r:ℤ)-b*(q:ℤ)| by omega)
    have triangle : |(a:ℝ)*r - (b:ℝ)*q| ≤ e*((q:ℝ)*r) + (q:ℝ)/((M:ℝ)+1) := by
      have ident : (a:ℝ)*r - (b:ℝ)*q = ((a:ℝ)/q - (b:ℝ)/r)*((q:ℝ)*r) := by
        field_simp
      rw [ident,abs_mul,abs_of_pos (mul_pos qpos rpos)]
      calc
        _ ≤ (e + |x-(b:ℝ)/r|)*((q:ℝ)*r) := by
          apply mul_le_mul_of_nonneg_right _ (mul_pos qpos rpos).le
          simpa only [e,abs_sub_comm ((a:ℝ)/q) x] using abs_sub_le ((a:ℝ)/q) x ((b:ℝ)/r)
        _ ≤ (e + 1/(((M:ℝ)+1)*r))*((q:ℝ)*r) := by gcongr
        _ = _ := by field_simp
    have half : (q:ℝ)/((M:ℝ)+1) ≤ 1/2 := (div_le_iff₀ mpos).mpr (by linarith)
    have mass : 1 ≤ 2*(e*((q:ℝ)*r)) := by linarith only [hdet₁.trans triangle,half]
    refine ⟨b,r,s.pos,hrM.trans MN,s.isCoprime_num_den,?_,?_,?_⟩
    · apply hs.trans (one_div_le_one_div_of_le (sq_pos_of_pos rpos) ?_)
      have hr : (r:ℝ) ≤ M := by exact_mod_cast hrM
      rw [pow_two]; gcongr; linarith
    · have hNr : (N:ℝ) ≤ 2*B*r := by
        rw [Beq]; nlinarith only [mul_le_mul_of_nonneg_right mass Npos.le]
      exact le_of_mul_le_mul_left (a := B) (by nlinarith only [Bsq,hNr]) Bpos
    · have hr : (r:ℝ) ≤ M := by exact_mod_cast hrM
      nlinarith only [mul_le_mul_of_nonneg_right hr Bpos.le,(le_div_iff₀ Bpos).mp floor_lo]

end VaughanEffectiveApprox

namespace VaughanEffectiveBudget

open Filter

/-- Uniform absorption of the three Vaughan terms on the effective denominator range. -/
theorem budget (η : ℝ) (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ B r : ℝ,
      1 ≤ B → 1 ≤ r → B ≤ 2*r → B*r ≤ 2*(N : ℝ) → B ≤ (N : ℝ)^(2/5 : ℝ) →
      16200 * (Real.log N)^4 * ((N : ℝ)/Real.sqrt r + (N : ℝ)^(4/5 : ℝ) +
        Real.sqrt ((N : ℝ)*r)) + Real.log N ≤ (N : ℝ)^η*(N : ℝ)/Real.sqrt B := by
  have hcoeff := ((isLittleO_log_rpow_rpow_atTop (4 : ℝ) hη).const_mul_left (81000 : ℝ)).add
    (isLittleO_log_rpow_atTop hη)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
    ((hcoeff.comp_tendsto (tendsto_natCast_atTop_atTop (R := ℝ))).bound one_pos)
  refine ⟨N₀, ?_⟩
  intro N hN hN2 B r hB hr hBr hproduct hcap
  let x : ℝ := N
  have hx1 : 1 ≤ x := by change (1 : ℝ) ≤ (N : ℝ); exact_mod_cast (show 1 ≤ N by omega)
  have hx : 0 < x := zero_lt_one.trans_le hx1
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  have hrpos : 0 < r := zero_lt_one.trans_le hr
  have hrootB := Real.sqrt_pos.mpr hBpos
  have hrootR := Real.sqrt_pos.mpr hrpos
  let scale := x / Real.sqrt B
  have hfirst : x / Real.sqrt r ≤ 2 * scale := by
    change x / Real.sqrt r ≤ 2 * (x / Real.sqrt B)
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hrootB).mpr
    have hs : Real.sqrt B ≤ 2 * Real.sqrt r := by
      apply (sq_le_sq₀ hrootB.le (by positivity)).mp
      rw [mul_pow, Real.sq_sqrt hBpos.le, Real.sq_sqrt hrpos.le]
      linarith
    calc x / Real.sqrt r * Real.sqrt B ≤ x / Real.sqrt r * (2 * Real.sqrt r) := by gcongr
         _ = 2*x := by field_simp
  have hmiddle : x^(4/5 : ℝ) ≤ scale := by
    apply (le_div_iff₀ hrootB).mpr
    have hs : Real.sqrt B ≤ x^(1/5 : ℝ) := by
      calc Real.sqrt B ≤ Real.sqrt (x^(2/5 : ℝ)) := Real.sqrt_le_sqrt hcap
           _ = x^(1/5 : ℝ) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx.le]; norm_num
    calc x^(4/5 : ℝ) * Real.sqrt B ≤ x^(4/5 : ℝ) * x^(1/5 : ℝ) := by gcongr
         _ = x := by rw [← Real.rpow_add hx]; norm_num
  have hlast : Real.sqrt (x*r) ≤ 2 * scale := by
    change Real.sqrt (x*r) ≤ 2 * (x / Real.sqrt B)
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hrootB).mpr
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hx.le hrpos.le), Real.sq_sqrt hBpos.le]
    change B*r ≤ 2*x at hproduct
    nlinarith [mul_le_mul_of_nonneg_left hproduct hx.le, sq_nonneg x]
  have hsum : x/Real.sqrt r + x^(4/5 : ℝ) + Real.sqrt (x*r) ≤ 5*scale := by linarith
  have hscale : 1 ≤ scale := (Real.one_le_rpow hx1 (by norm_num : (0 : ℝ) ≤ 4/5)).trans hmiddle
  have hlog := Real.log_nonneg hx1
  have hsmall := hN₀ N hN
  change ‖81000 * Real.log x ^ (4 : ℝ) + Real.log x‖ ≤ 1 * ‖x ^ η‖ at hsmall
  norm_num only [Real.rpow_ofNat, one_mul, Real.norm_of_nonneg (by positivity : 0 ≤ 81000*(Real.log x)^4+Real.log x),
    Real.norm_of_nonneg (Real.rpow_nonneg hx.le η)] at hsmall
  change 16200*(Real.log x)^4*(x/Real.sqrt r + x^(4/5 : ℝ) + Real.sqrt (x*r)) + Real.log x ≤ x^η*x/Real.sqrt B
  calc _ ≤ 16200*(Real.log x)^4*(5*scale) + Real.log x*scale :=
         by have h₁ := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 16200*(Real.log x)^4)
            have h₂ := le_mul_of_one_le_right hlog hscale
            linarith only [h₁,h₂]
       _ = (81000*(Real.log x)^4 + Real.log x)*scale := by ring
       _ ≤ x^η*scale := mul_le_mul_of_nonneg_right hsmall (zero_le_one.trans hscale)
       _ = _ := (mul_div_assoc ..).symm

end VaughanEffectiveBudget

open Filter Finset
open scoped ArithmeticFunction
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.OAI.Problem337.Vaughan

set_option maxHeartbeats 1000000 in
theorem VaughanSmallRangeVerified :
    ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N q : ℕ, N₀ ≤ N → 2 ≤ N → ∀ a : ℤ, ∀ x : ℝ,
      0 < q → q^2 ≤ N → Nat.Coprime a.natAbs q →
      let e := |x-(a:ℝ)/(q:ℝ)|
      let B := max (q:ℝ) ((q:ℝ)*(N:ℝ)*e)
      e ≤ 1/((q:ℝ)*Real.sqrt N) → B ≤ (N:ℝ)^(2/5:ℝ) →
      ‖VaughanRangeBudget.targetSum N x‖ ≤ (N:ℝ)^η * (N:ℝ) / Real.sqrt B := by
  intro η hη
  obtain ⟨M,hM⟩ := eventually_atTop.mp eventually_vonMangoldt_sum_log_bound
  obtain ⟨K,hK⟩ := VaughanEffectiveBudget.budget η hη
  refine ⟨max M K,?_⟩
  intro N q hNK hN a x hq hp hc
  dsimp only
  let B := max (q:ℝ) ((q:ℝ)*(N:ℝ)*|x-(a:ℝ)/(q:ℝ)|)
  intro he hSmall
  have hB : 1 ≤ B := le_trans (by exact_mod_cast (show 1 ≤ q from hq)) (le_max_left _ _)
  obtain ⟨b,r,hr,hrN,hco,hRa,hFirst,hLast⟩ := VaughanEffectiveApprox.exists_approx hN hq hp hc he
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r from hr)
  refine (VaughanRangeBudget.range_translate (by omega) x).trans ?_
  calc
    _ ≤ 16200 * (Real.log N)^4 * approximationEnvelope N r + Real.log N :=
      by linarith only [hM N ((le_max_left _ _).trans hNK) x b r hr hco hRa hrN]
    _ ≤ _ := hK N ((le_max_right _ _).trans hNK) hN B r hB hr' hFirst hLast hSmall
set_option maxHeartbeats 1000000 in
theorem Conjectures.Cuts.Task1194558edf8f32823d60acd7 : (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 x5 : ℕ), x3 ≤ x4 → (2 : ℕ) ≤ x4 → ∀ (x8 : ℤ) (x9 : ℝ), (0 : ℕ) < x5 → x5 ^ (2 : ℕ) ≤ x4 → x8.natAbs.Coprime x5 → |x9 - ↑x8 / ↑x5| ≤ (1 : ℝ) / (↑x5 * √↑x4) → Max.max (↑x5) (↑x5 * ↑x4 * |x9 - ↑x8 / ↑x5|) ≤ ↑x4 ^ (2 / 5 : ℝ) → ‖∑ x15 ∈ Finset.range x4, ↑(ArithmeticFunction.vonMangoldt x15) * Complex.exp (↑((2 : ℝ) * Real.pi * ↑x15 * x9) * Complex.I)‖ ≤ ↑x4 ^ x1 * ↑x4 / √(Max.max (↑x5) (↑x5 * ↑x4 * |x9 - ↑x8 / ↑x5|))) := by
  exact VaughanSmallRangeVerified
