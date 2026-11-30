import Mathlib
import Conjectures.Cuts.Task6a8e353356cd9be8910d6a57
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Goldbach.ZetaTruncatedExplicitPsi
import Conjectures.Goldbach.ZetaZeroCountExplicit

section

section
namespace MertensWeightedSecant

noncomputable abbrev ordinateMass (z : ℂ) : ℝ := (analyticOrderNatAt riemannZeta z : ℝ)/|z.im|^2
noncomputable abbrev countBound (j : ℕ) : ℝ := 2*(0.694*j+5)/(2:ℝ)^j

/-- Partition an arbitrary finite set of zeros by dyadic height. The positive
multiplier f can incorporate a secant slope, a cutoff, or the constant one. -/
theorem finite_shell_majorant (Z : Finset ℂ) (x W : ℝ) (hW : 0 ≤ W)
    (k : ℕ → ℕ) (f : ℂ → ℝ) (g : ℕ → ℝ)
    (hlo : ∀ z ∈ Z, 4 < |z.im|) (hhi : ∀ z ∈ Z, |z.im| ≤ (2:ℝ)^100)
    (hf : ∀ z ∈ Z, 0 ≤ f z) (hg : ∀ j ∈ Finset.Ico 2 100, 0 ≤ g j)
    (hdecay : ∀ j ∈ Finset.Ico 2 100, ∀ z ∈ Z, |z.im| ≤ (2:ℝ)^(j+1) →
      x^(z.re-1) ≤ W/(2:ℝ)^(k j))
    (hweight : ∀ j ∈ Finset.Ico 2 100, ∀ z ∈ Z, |z.im| ≤ (2:ℝ)^(j+1) → f z ≤ g j)
    (hmass : ∀ j ∈ Finset.Ico 2 100, ∀ F : Finset ℂ, F ⊆ Z →
        (∀ z ∈ F, (2:ℝ)^j < |z.im|) → ∑ z ∈ F, ordinateMass z ≤ countBound j) :
    (∑ z ∈ Z, ordinateMass z*x^(z.re-1)*f z) ≤
      W*∑ j ∈ Finset.Ico 2 100, (countBound j / (2:ℝ)^(k j))*g j := by
  classical
  let P := fun j : ℕ => Z.filter (fun z => |z.im| ≤ (2:ℝ)^j)
  let F := fun z : ℂ => ordinateMass z*x^(z.re-1)*f z
  let S := fun j : ℕ => ∑ z ∈ P j,F z
  have hbase : S 2 = 0 := by
    have h : P 2 = ∅ := Finset.filter_eq_empty_iff.mpr (fun z hz => by
      rw [show (2:ℝ)^2 = 4 by norm_num]
      exact not_le_of_gt (hlo z hz))
    simp [S,h]
  have htop : P 100 = Z := Finset.filter_eq_self.mpr hhi
  have hstep (j : ℕ) (hj : j∈Finset.Ico 2 100) :
      S (j+1)-S j ≤ W*((countBound j / (2:ℝ)^(k j))*g j) := by
    let A := P j
    let B := P (j+1)
    have hsub : A ⊆ B := by
      intro z hz
      obtain ⟨hzZ,h⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨hzZ,h.trans (pow_le_pow_right₀ (by norm_num) (by omega))⟩
    let E := B \ A
    have mem (z : ℂ) (hz : z∈E) : z∈Z ∧ (2:ℝ)^j < |z.im| ∧ |z.im| ≤ (2:ℝ)^(j+1) := by
      obtain ⟨hB,hA⟩ := Finset.mem_sdiff.mp hz
      obtain ⟨hZ,hh⟩ := Finset.mem_filter.mp hB
      exact ⟨hZ,lt_of_not_ge (fun h => hA (Finset.mem_filter.mpr ⟨hZ,h⟩)),hh⟩
    have hsum := Finset.sum_sdiff (f:=F) hsub
    have hcap := hmass j hj E (fun z hz => (mem z hz).1) (fun z hz => (mem z hz).2.1)
    let c := (W/(2:ℝ)^(k j))*g j
    have hc : 0 ≤ c := mul_nonneg (div_nonneg hW (by positivity)) (hg j hj)
    have each (z : ℂ) (hz : z ∈ E) : F z ≤ c*ordinateMass z := by
      obtain ⟨hZ,_,hhi'⟩ := mem z hz
      have hm : 0 ≤ ordinateMass z := by unfold ordinateMass; positivity
      have hdec := hdecay j hj z hZ hhi'
      have hwt := hweight j hj z hZ hhi'
      have hh := mul_le_mul hdec hwt (hf z hZ) (div_nonneg hW (by positivity))
      dsimp only [F,c]
      linarith only [mul_le_mul_of_nonneg_left hh hm]
    calc S (j+1)-S j = ∑ z∈E, F z := by change (∑ z∈B,F z)-(∑ z∈A,F z)=_; dsimp only [E]; linarith only [hsum]
         _ ≤ ∑ z∈E,c*ordinateMass z := Finset.sum_le_sum each
         _ ≤ c*countBound j := by rw [←Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hcap hc
         _ = _ := by dsimp only [c]; ring
  have htel : ∑ j ∈ Finset.Ico 2 100, (S (j+1)-S j) = S 100-S 2 := by
    rw [Finset.sum_Ico_eq_sub _ (by decide),Finset.sum_range_sub,Finset.sum_range_sub]
    ring
  have h := Finset.sum_le_sum hstep
  rw [htel,hbase,sub_zero,←Finset.mul_sum] at h
  simpa only [S,F,htop] using h

end MertensWeightedSecant

end
end

section

namespace MertensWeightedSecant

def shellK (j : ℕ) : ℕ := 299900000 / (694 * (694*j+944))

def shellWeightRat (j : ℕ) : ℚ :=
  (694*(j:ℚ)+5000)/(500*(2:ℚ)^(j+shellK j))

noncomputable def shellWeight (j : ℕ) : ℝ :=
  (694*(j:ℝ)+5000)/(500*(2:ℝ)^(j+shellK j))

private theorem weight_cast (j : ℕ) : ((shellWeightRat j : ℚ) : ℝ) = shellWeight j := by
  simp [shellWeightRat, shellWeight]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem shellMassRat :
    (∑ j ∈ Finset.Ico 2 100, shellWeightRat j) ≤ (1754 / 10^15 : ℚ) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem shellSlopeRat :
    (∑ j ∈ Finset.Ico 2 100, shellWeightRat j * min ((2:ℚ)^(j+1)) 1000000) ≤
      (1700 / 10^9 : ℚ) := by
  decide +kernel

/-- Normalized absolute mass of the dyadic zero shells at log x = 3000. -/
theorem shellMassSum :
    (∑ j ∈ Finset.Ico 2 100, shellWeight j) ≤ (1.754e-12 : ℝ) := by
  have h := (Rat.cast_le (K:=ℝ)).mpr shellMassRat
  push_cast [weight_cast] at h
  convert h using 1 <;> norm_num

/-- Normalized contribution to a secant of relative width 2e-6. -/
theorem shellSlopeSum :
    (∑ j ∈ Finset.Ico 2 100, shellWeight j * min ((2:ℝ)^(j+1)) 1000000) ≤
      (1.700e-6 : ℝ) := by
  have h := (Rat.cast_le (K:=ℝ)).mpr shellSlopeRat
  push_cast [weight_cast] at h
  convert h using 1 <;> norm_num

theorem shellWeight_eq (j : ℕ) :
    shellWeight j = (2*(0.694*(j:ℝ)+5)/(2:ℝ)^j)/(2:ℝ)^(shellK j) := by
  unfold shellWeight
  rw [pow_add]
  field_simp
  <;> ring

end MertensWeightedSecant

end

section

namespace MertensWeightedSecant

open Real

noncomputable def shellDen (j : ℕ) : ℝ := 10*(0.694*((j:ℝ)+1)+1/4)

/-- The logarithmic zero-free denominator admits this rational dyadic bound. -/
theorem log_shell {y : ℝ} {j : ℕ} (hj : 2 ≤ j) (hy : |y| ≤ (2 : ℝ)^(j+1)) :
    10 * log (|y|+2) ≤ shellDen j := by
  let G := (2 : ℝ)^(j+1)
  have hG : (8 : ℝ) ≤ G := by
    calc (8 : ℝ) = 2^3 := by norm_num
         _ ≤ G := pow_le_pow_right₀ (by norm_num) (by omega)
  have hGp : 0 < G := by linarith
  have heq : G+2 = G*(1+2/G) := by field_simp
  have hs := log_le_sub_one_of_pos (show 0 < 1+2/G by positivity)
  have hq : 2/G ≤ (1/4 : ℝ) := (div_le_iff₀ hGp).2 (by linarith)
  have hlog : log G ≤ 0.694*((j:ℝ)+1) := by
    dsimp [G]; rw [log_pow]; push_cast
    have hjp : (0 : ℝ) ≤ (j:ℝ)+1 := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left
      (by linarith only [log_two_lt_d9] : log (2:ℝ) ≤ 0.694) hjp]
  have hw := log_le_log (show 0 < |y|+2 by positivity) (show |y|+2 ≤ G+2 by dsimp [G]; linarith)
  change log (|y|+2) ≤ log (G+2) at hw
  rw [heq, log_mul hGp.ne' (by positivity : (1+2/G)≠0)] at hw
  unfold shellDen
  linarith only [hlog,hs,hq,hw]

theorem shellK_bound (j : ℕ) : (shellK j:ℝ)*0.694*shellDen j ≤ 2999 := by
  have h : shellK j * (694*(694*j+944)) ≤ 299900000 :=
    Nat.div_mul_le_self _ _
  have h' : (shellK j:ℝ)*(694*(694*(j:ℝ)+944)) ≤ 299900000 := by exact_mod_cast h
  unfold shellDen
  linarith only [h']

/-- On each finite dyadic shell the verified strip gives a fourth-power
decay in log x, while retaining the exact dyadic coefficient at 3000. -/
theorem zero_band_power {x : ℝ} (hx : 0<x) (hL : 2999≤Real.log x)
    {j : ℕ} (hj : j∈Finset.Ico 2 100) {z : ℂ} (hγ : |z.im| ≤ (2:ℝ)^(j+1))
    (hstrip : z.re ≤ 1 - 1/(10*Real.log (|z.im|+2))) :
    x^(z.re-1) ≤ (3000/Real.log x)^4/(2:ℝ)^(shellK j) := by
  let L := log x
  let D := shellDen j
  let u := L/2999
  have hL' : 2999 ≤ L := hL
  have hD : 0 < D := by unfold D shellDen; positivity
  have hu1 : 1 ≤ u := (one_le_div (by norm_num)).2 hL'
  have hu : 0 < u := zero_lt_one.trans_le hu1
  have hl0 : 0 < L := by linarith only [hL']
  obtain ⟨hj2,hj100⟩ := Finset.mem_Ico.mp hj
  have hj' : (j:ℝ) < 100 := by exact_mod_cast hj100
  have hfour : 4*D ≤ 2999 := by dsimp [D,shellDen]; linarith
  have h0 : 0 < 10*log (|z.im|+2) :=
    mul_pos (by norm_num) (log_pos (by linarith [abs_nonneg z.im]))
  have hr := one_div_le_one_div_of_le h0 (log_shell hj2 hγ)
  have hz := mul_le_mul_of_nonneg_right (hstrip.trans (sub_le_sub_left hr 1)) hl0.le
  have hh := mul_le_mul_of_nonneg_right hfour (sub_nonneg.mpr hu1)
  have hh' := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hu) (show 0 ≤ 4*D by positivity)
  have heq : 2999*(u-1)=L-2999 := by dsimp [u]; ring
  have hkp := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (show log 2 ≤ 0.694 by linarith only [log_two_lt_d9])
      (Nat.cast_nonneg (shellK j) (α:=ℝ))) hD.le
  have hkk : (shellK j:ℝ)*0.694*D ≤ 2999 := shellK_bound j
  have hlog : 4*log u + (shellK j:ℝ)*log 2 ≤ L / D := by
    apply (le_div_iff₀ hD).2
    linarith only [hh,hh',heq,hkp,hkk]
  have hE : log x*(z.re-1) ≤ -(4*log u + (shellK j:ℝ)*log 2) := by
    rw [div_eq_mul_one_div] at hlog
    change (z.re*L ≤ (1-1/D)*L) at hz
    change L*(z.re-1) ≤ _
    linarith only [hlog,hz]
  rw [Real.rpow_def_of_pos hx]
  apply (exp_le_exp.mpr hE).trans
  rw [exp_neg, exp_add, show (4:ℝ)*log u=(4:ℕ)*log u by norm_num, exp_nat_mul,
    exp_log hu, exp_nat_mul, exp_log (by norm_num : (0:ℝ)<2), mul_inv_rev, ← inv_pow u 4]
  have hi : u⁻¹ = 2999/L := by dsimp [u]; rw [inv_div]
  rw [hi]
  change ((2:ℝ)^(shellK j))⁻¹*(2999/L)^4 ≤ (3000/L)^4/(2:ℝ)^(shellK j)
  calc
    _ ≤ ((2:ℝ)^(shellK j))⁻¹ * (3000/L)^4 := by gcongr <;> norm_num
    _ = _ := by ring

end MertensWeightedSecant


end

section

namespace MertensDyadic
open Complex SchoenfeldRH

theorem tail_mass (t : ℝ) (ht : 3 ≤ t) (F : Finset ℂ)
    (hF : ∀ z ∈ F, 0 < z.re ∧ z.re < 1 ∧ riemannZeta z = 0 ∧ t < |z.im|) :
    ∑ z ∈ F, (analyticOrderNatAt riemannZeta z : ℝ) / |z.im|^2 ≤ 2*(Real.log t+5)/t := by
  classical
  let X := F.subtype (fun z : ℂ => 0 < z.re ∧ z.re < 1 ∧ riemannZeta z = 0)
  have hh (j : UnconditionalZeroTail.CriticalZero) (hj : j ∈ X) : t < |j.val.im| :=
    (hF j.val (Finset.mem_subtype.mp hj)).2.2.2
  have h := UnconditionalZeroTail.transported_tail riemannXi differentiable_riemannXi
    (fun s h0 h1 => riemannXi_eq_mul_completedRiemannZeta h0 h1)
    riemannXi_zero_re_mem xiConst two_mul_xiConst_lt t ht
    (fun _ h => hasSum_hadamard_riemannXi h) (re_logDeriv_riemannXi_le (by linarith)) X hh
  have hs : (∑ z ∈ X, (analyticOrderNatAt riemannZeta z.val : ℝ)/|z.val.im|^2) =
      ∑ z ∈ F, (analyticOrderNatAt riemannZeta z : ℝ)/|z.im|^2 := by
    unfold X
    apply Finset.sum_subtype_of_mem (fun z : ℂ => (analyticOrderNatAt riemannZeta z : ℝ)/|z.im|^2)
    intro z hz
    exact ⟨(hF z hz).1,(hF z hz).2.1,(hF z hz).2.2.1⟩
  rwa [hs] at h

end MertensDyadic

end

section

namespace MertensLowZero

open Complex SchoenfeldRH

private abbrev Z := {s : ℂ // riemannXi s = 0}

private noncomputable def k (s : ℂ) : ℝ := (1 / (1 - s) + 1 / s).re

private theorem k_floor (s : Z) : 1 / (1 + s.1.im ^ 2) ≤ k s.1 := by
  obtain ⟨h₀, h₁⟩ := riemannXi_zero_re_mem s.2
  have est (u : ℝ) (hp : 0 < u) (hu : u ≤ 1) :
      u / (1 + s.1.im ^ 2) ≤ u / (u ^ 2 + s.1.im ^ 2) := by
    apply div_le_div_of_nonneg_left hp.le (by positivity)
    nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hu)]
  have hs := est s.1.re h₀ h₁.le
  have ht := est (1 - s.1.re) (by linarith) (by linarith)
  unfold k
  simp only [one_div, Complex.add_re, Complex.inv_re, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, zero_sub,
    ← pow_two, neg_sq]
  calc
    _ = (1 - s.1.re)/(1 + s.1.im^2) + s.1.re/(1 + s.1.im^2) := by ring
    _ ≤ _ := add_le_add ht hs

theorem mult_pos (s : {z : ℂ // riemannXi z = 0}) : 0 < analyticOrderNatAt riemannXi s.1 := by
  have hd : AnalyticOnNhd ℂ riemannXi Set.univ := differentiable_riemannXi.differentiableOn.analyticOnNhd isOpen_univ
  have h₀ : analyticOrderAt riemannXi (1 : ℂ) = 0 :=
    (hd 1 (Set.mem_univ _)).analyticOrderAt_eq_zero.mpr (by rw [riemannXi_one]; norm_num)
  have hfin := hd.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ
    (Set.mem_univ (1 : ℂ)) (Set.mem_univ s.1) (by rw [h₀]; simp)
  have hne := analyticOrderAt_ne_zero.mpr ⟨hd s.1 (Set.mem_univ _), s.2⟩
  apply Nat.pos_of_ne_zero
  intro he
  exact hne (by rw [← ENat.natCast_toNat hfin, ← show analyticOrderNatAt riemannXi s.1 =
    (analyticOrderAt riemannXi s.1).toNat from rfl, he, Nat.cast_zero])

theorem weighted_budget (F : Finset {s : ℂ // riemannXi s = 0}) :
    ∑ s ∈ F, (analyticOrderNatAt riemannXi s.1 : ℝ) * (1 / (1 + s.1.im ^ 2)) < 1 / 20 := by
  have hh := hasSum_hadamard_riemannXi (s := 1) (by rw [riemannXi_one]; norm_num)
  rw [deriv_div_riemannXi_one] at hh
  have hr : HasSum (fun s : Z => (analyticOrderNatAt riemannXi s.1 : ℝ) * k s.1)
      (2 * xiConst) := by
    convert Complex.hasSum_re hh using 1
    · funext s
      simp only [k, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
    · simp; ring
  have hn (s : Z) : 0 ≤ k s.1 := le_trans (by positivity) (k_floor s)
  calc
    _ ≤ ∑ s ∈ F, (analyticOrderNatAt riemannXi s.1 : ℝ) * k s.1 := by
      apply Finset.sum_le_sum
      intro s _
      exact mul_le_mul_of_nonneg_left (k_floor s) (Nat.cast_nonneg _)
    _ ≤ 2 * xiConst := sum_le_hasSum F (fun s _ => mul_nonneg (Nat.cast_nonneg _) (hn s)) hr
    _ < _ := two_mul_xiConst_lt

private theorem sum_budget (F : Finset Z) :
    ∑ s ∈ F, 1 / (1 + s.1.im ^ 2) < 1 / 20 := by
  apply lt_of_le_of_lt _ (weighted_budget F)
  exact Finset.sum_le_sum fun s _ =>
    le_mul_of_one_le_left (by positivity) (by exact_mod_cast mult_pos s)

/-- Unconditional: every zero of the completed xi function has ordinate squared > 39.
    Both reflected zeros contribute to the positive Hadamard kernel at s=1. -/
theorem xi_im_sq_gt_39 {s : ℂ} (hz : riemannXi s = 0) : 39 < s.im ^ 2 := by
  classical
  let z : Z := ⟨s, hz⟩
  let w : Z := ⟨1 - s, by rw [riemannXi_one_sub, hz]⟩
  have hs := sum_budget {z}
  simp only [Finset.sum_singleton] at hs
  change 1 / (1 + s.im ^ 2) < 1 / 20 at hs
  have hp : 0 < 1 + s.im ^ 2 := by positivity
  have h19 := (div_lt_div_iff₀ hp (by norm_num : (0 : ℝ) < 20)).mp hs
  have hd : z ≠ w := by
    intro h
    have hi := congrArg (fun a : Z => a.1.im) h
    change s.im = (1 - s).im at hi
    simp only [Complex.sub_im, Complex.one_im, zero_sub] at hi
    have h0 : s.im = 0 := by linarith
    rw [h0] at h19
    norm_num at h19
  have h := sum_budget {z, w}
  rw [Finset.sum_pair hd] at h
  change 1 / (1 + s.im ^ 2) + 1 / (1 + (1 - s).im ^ 2) < 1 / 20 at h
  simp only [Complex.sub_im, Complex.one_im, zero_sub, neg_sq] at h
  rw [← add_div] at h
  have := (div_lt_div_iff₀ hp (by norm_num : (0 : ℝ) < 20)).mp h
  linarith

/-- Uniform reciprocal-square mass, with multiplicities. -/
theorem ordinate_square_budget (F : Finset {s : ℂ // riemannXi s = 0}) :
    ∑ s ∈ F, (analyticOrderNatAt riemannXi s.1 : ℝ) / s.1.im ^ 2 < 2/39 := by
  have hlocal (s : Z) : 1 / s.1.im ^ 2 ≤ (40/39) * (1 / (1+s.1.im^2)) := by
    have h39 := xi_im_sq_gt_39 s.2
    have hp : 0 < s.1.im^2 := by linarith
    rw [mul_one_div, div_le_div_iff₀ hp (by positivity)]
    linarith
  calc
    _ ≤ ∑ s ∈ F, (40/39) * ((analyticOrderNatAt riemannXi s.1 : ℝ) * (1/(1+s.1.im^2))) := by
      apply Finset.sum_le_sum
      intro s _
      calc
        _ = (analyticOrderNatAt riemannXi s.1 : ℝ) * (1/s.1.im^2) := by ring
        _ ≤ _ := by
          simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left (hlocal s) (Nat.cast_nonneg (analyticOrderNatAt riemannXi s.1))
    _ < (40/39) * (1/20) := by
      rw [← Finset.mul_sum]
      exact mul_lt_mul_of_pos_left (weighted_budget F) (by norm_num)
    _ = _ := by norm_num

private theorem xi_zero {s : ℂ} (h₀ : 0 < s.re) (h₁ : s.re < 1) (hz : riemannZeta s = 0) :
    riemannXi s = 0 := by
  have h0 : s ≠ 0 := by rintro rfl; simp at h₀
  have h1 : s ≠ 1 := by rintro rfl; simp at h₁
  rw [riemannZeta_def_of_ne_zero h0] at hz
  have hΛ : completedRiemannZeta s = 0 :=
    (div_eq_zero_iff.mp hz).resolve_right (Gammaℝ_ne_zero_of_re_pos h₀)
  rw [riemannXi_eq_mul_completedRiemannZeta h0 h1, hΛ, mul_zero, zero_div]

/-- An off-line nontrivial zeta zero belongs to a quartet. Hence none has squared
    ordinate at most 79. No zero census and no RH hypothesis enter this estimate. -/
theorem off_line_im_sq_gt_79 {s : ℂ} (h₀ : 0 < s.re) (h₁ : s.re < 1)
    (hz : riemannZeta s = 0) (hoff : s.re ≠ 1/2) : 79 < s.im ^ 2 := by
  classical
  have hξ := xi_zero h₀ h₁ hz
  have hξc : riemannXi (starRingEnd ℂ s) = 0 := by
    apply xi_zero (by simpa using h₀) (by simpa using h₁)
    rw [riemannZeta_conj, hz, map_zero]
  let a : Z := ⟨s, hξ⟩
  let b : Z := ⟨starRingEnd ℂ s, hξc⟩
  let c : Z := ⟨1-s, by rw [riemannXi_one_sub, hξ]⟩
  let d : Z := ⟨1-starRingEnd ℂ s, by rw [riemannXi_one_sub, hξc]⟩
  have hn : s.im ≠ 0 := by
    intro h
    have := xi_im_sq_gt_39 hξ
    rw [h] at this; norm_num at this
  have hdistinct : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
    repeat' constructor
    all_goals
      intro h
      have hr := congrArg (fun z : Z => z.1.re) h
      have hi := congrArg (fun z : Z => z.1.im) h
      dsimp [a,b,c,d] at hr hi
      first | exact hn (by linarith only [hi]) | exact hoff (by linarith only [hr])
  obtain ⟨hab,hac,had,hbc,hbd,hcd⟩ := hdistinct
  have hh := sum_budget {a,b,c,d}
  simp [hab,hac,had,hbc,hbd,hcd] at hh
  simp only [← one_div] at hh
  change 1/(1+s.im^2) +
    (1/(1+(starRingEnd ℂ s).im^2) +
    (1/(1+(1-s).im^2) + 1/(1+(1-starRingEnd ℂ s).im^2))) < 1/20 at hh
  simp only [Complex.conj_im, Complex.sub_im, Complex.one_im, zero_sub, neg_neg, neg_sq] at hh
  have h : 4/(1+s.im^2) < 1/20 := by convert hh using 1 <;> ring
  have := (div_lt_div_iff₀ (by positivity : 0 < 1+s.im^2) (by norm_num : (0:ℝ)<20)).mp h
  linarith

end MertensLowZero

end

section

namespace MertensWeightedSecant
open Real

theorem spectral_shell_counts (Z : Finset ℂ)
    (hZ : ∀ z ∈ Z, 0 < z.re ∧ z.re < 1 ∧ riemannZeta z = 0)
    (j : ℕ) (hj : j ∈ Finset.Ico 2 100) (F : Finset ℂ) (hsub : F ⊆ Z)
    (hh : ∀ z ∈ F, (2:ℝ)^j < |z.im|) : ∑ z ∈ F, ordinateMass z ≤ countBound j := by
  have ht : (3:ℝ) ≤ 2^j := (by norm_num : (3:ℝ) ≤ 2^2).trans
    (pow_le_pow_right₀ (by norm_num) (Finset.mem_Ico.mp hj).1)
  have h := MertensDyadic.tail_mass _ ht F (fun z hz => by
    obtain ⟨ha,hb,hζ⟩ := hZ z (hsub hz)
    exact ⟨ha,hb,hζ,hh z hz⟩)
  rw [Real.log_pow] at h
  apply h.trans
  unfold countBound
  rw [mul_comm (0.694:ℝ) (j:ℝ)]
  gcongr
  linarith [Real.log_two_lt_d9]

theorem zero_height_four (z : ℂ) (h : 0 < z.re ∧ z.re < 1 ∧ riemannZeta z = 0) :
    4 < |z.im| := by
  have hξ := (XiZetaOrder.zero_iff Complex.riemannXi
    (fun _ hs0 hs1 => Complex.riemannXi_eq_mul_completedRiemannZeta hs0 hs1) z ⟨h.1,h.2.1⟩).mp h.2.2
  have h39 := MertensLowZero.xi_im_sq_gt_39 hξ
  by_contra! hh
  have u := pow_le_pow_left₀ (abs_nonneg z.im) hh 2
  rw [sq_abs] at u
  linarith

theorem weighted_spectrum {x : ℝ} (hx : 0 < x) (hL : 2999 ≤ log x)
    (Z : Finset ℂ) (hZ : ∀ z ∈ Z, 0 < z.re ∧ z.re < 1 ∧ riemannZeta z = 0)
    (hT : ∀ z ∈ Z, |z.im| ≤ (2:ℝ)^100)
    (hstrip : ∀ z ∈ Z, z.re ≤ 1-1/(10*log (|z.im|+2))) :
    (∑ z ∈ Z, ordinateMass z * x^(z.re-1)) ≤ (3000/log x)^4*1.754e-12 ∧
    (∑ z ∈ Z, ordinateMass z * x^(z.re-1) * min |z.im| 1000000) ≤
      (3000/log x)^4*1.700e-6 := by
  have hdec (j : ℕ) (hj : j∈Finset.Ico 2 100) (z : ℂ) (hz : z∈Z) (hi : |z.im| ≤ (2:ℝ)^(j+1)) :=
    zero_band_power hx hL hj hi (hstrip z hz)
  have heq (j : ℕ) : countBound j / (2:ℝ)^(shellK j) = shellWeight j :=
    (shellWeight_eq j).symm
  have h0 := fun z hz => zero_height_four z (hZ z hz)
  constructor
  · have h := finite_shell_majorant Z x ((3000/log x)^4) (by positivity) shellK
      (fun _ => 1) (fun _ => 1) h0 hT (fun _ _ => by norm_num) (fun _ _ => by norm_num)
      hdec (fun _ _ _ _ _ => le_rfl) (spectral_shell_counts Z hZ)
    simp only [heq,mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left shellMassSum (by positivity))
  · have h := finite_shell_majorant Z x ((3000/log x)^4) (by positivity) shellK
      (fun z => min |z.im| 1000000) (fun j => min ((2:ℝ)^(j+1)) 1000000) h0 hT
      (fun _ _ => le_min (abs_nonneg _) (by norm_num))
      (fun _ _ => le_min (by positivity) (by norm_num))
      hdec (fun _ _ _ _ hi => min_le_min_right _ hi) (spectral_shell_counts Z hZ)
    simp only [heq] at h
    exact h.trans (mul_le_mul_of_nonneg_left shellSlopeSum (by positivity))

end MertensWeightedSecant

end

section

namespace MertensHighPsi

open Finset ArithmeticFunction Real

/-- First discrete integral of the Chebyshev function, with the normalization
of the truncated explicit formula. -/
noncomputable def integratedPsi (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (x - (n : ℝ)) * vonMangoldt n

private lemma psi_one_Icc (x : ℝ) :
    Chebyshev.psi x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, vonMangoldt n := by
  unfold Chebyshev.psi
  rfl

/-- Every secant slope of the first integral lies between the two endpoint values
of ψ, even when a summation bound is an integer. -/
theorem secant_bounds {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    (v - u) * Chebyshev.psi u ≤ integratedPsi v - integratedPsi u ∧
    integratedPsi v - integratedPsi u ≤ (v - u) * Chebyshev.psi v := by
  classical
  let U := Finset.Icc 1 ⌊u⌋₊
  let V := Finset.Icc 1 ⌊v⌋₊
  have incl : U ⊆ V := Finset.Icc_subset_Icc le_rfl (Nat.floor_mono huv)
  have above {n : ℕ} (hn : n ∈ V) (hnu : n ∉ U) : u < (n : ℝ) := by
    by_contra! h
    exact hnu (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1, Nat.le_floor h⟩)
  rw [psi_one_Icc, psi_one_Icc]
  change (v-u) * (∑ n ∈ U, vonMangoldt n) ≤
      (∑ n ∈ V, (v-(n:ℝ))*vonMangoldt n) - (∑ n ∈ U, (u-(n:ℝ))*vonMangoldt n) ∧
    (∑ n ∈ V, (v-(n:ℝ))*vonMangoldt n) - (∑ n ∈ U, (u-(n:ℝ))*vonMangoldt n) ≤
      (v-u) * (∑ n ∈ V, vonMangoldt n)
  constructor
  · rw [le_sub_iff_add_le, Finset.mul_sum, ← Finset.sum_add_distrib]
    calc
      _ = ∑ n ∈ U, (v-(n:ℝ))*vonMangoldt n := by
        apply Finset.sum_congr rfl
        intro n _; ring
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg incl (fun n hn _ =>
        mul_nonneg (sub_nonneg.mpr ((Nat.le_floor_iff (hu.trans huv)).mp
          (Finset.mem_Icc.mp hn).2)) (vonMangoldt_nonneg))
  · have hn : (∑ n ∈ U, -((u-(n:ℝ))*vonMangoldt n)) ≤
        ∑ n ∈ V, -((u-(n:ℝ))*vonMangoldt n) :=
      Finset.sum_le_sum_of_subset_of_nonneg incl (fun n hn hnu =>
        neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr (above hn hnu).le) vonMangoldt_nonneg))
    rw [Finset.sum_neg_distrib, Finset.sum_neg_distrib, neg_le_neg_iff] at hn
    have he : (∑ n ∈ V, (v-(n:ℝ))*vonMangoldt n) -
        (v-u) * (∑ n ∈ V, vonMangoldt n) = ∑ n ∈ V, (u-(n:ℝ))*vonMangoldt n := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro n _; ring
    linarith only [he, hn]

/-- Three integrated error bounds with a common budget give a pointwise ψ estimate. -/
theorem desmooth_three {x h : ℝ} (hh : 0 < h) (hxh : 0 ≤ x-h)
    (hm : |integratedPsi (x-h) - (x-h)^2/2| ≤ h^2)
    (hz : |integratedPsi x - x^2/2| ≤ h^2)
    (hp : |integratedPsi (x+h) - (x+h)^2/2| ≤ h^2) :
    |Chebyshev.psi x - x| ≤ 5*h/2 := by
  have left := (secant_bounds hxh (show x-h ≤ x by linarith)).2
  have right := (secant_bounds (show 0 ≤ x by linarith) (show x ≤ x+h by linarith)).1
  obtain ⟨hm₁, hm₂⟩ := abs_le.mp hm
  obtain ⟨hz₁, hz₂⟩ := abs_le.mp hz
  obtain ⟨hp₁, hp₂⟩ := abs_le.mp hp
  apply abs_le.mpr
  constructor
  · by_contra! hb
    nlinarith only [left, hm₂, hz₁, mul_pos hh (sub_pos.mpr hb)]
  · by_contra! hb
    nlinarith only [right, hz₁, hp₂, mul_pos hh (sub_pos.mpr hb)]

/-- Uniform de-smoothing from an integrated prime-number estimate with a fixed starting point. -/
theorem psi_of_integrated_high_sharp
    (hA : ∀ y : ℝ, 0 < y → 999999 ≤ Real.log y →
      |integratedPsi y - y^2/2| ≤ y^2 / (Real.log y)^5)
    {x : ℝ} (hx : 0 < x) (hxL : 1000000 ≤ Real.log x) :
    |Chebyshev.psi x - x| ≤ (2.5e-7 : ℝ) * x / Real.log x := by
  let L := Real.log x
  let h := x / (10*L^2)
  change 1000000 ≤ L at hxL
  have hL : 0 < L := by linarith
  have hh : 0 < h := div_pos hx (by positivity)
  have hid : h * (10*L^2) = x := div_mul_cancel₀ x (by positivity)
  have hhalf : h ≤ x/2 := by
    have h2 : (2:ℝ) ≤ 10*L^2 := by nlinarith only [hxL, sq_nonneg (L-2)]
    nlinarith only [mul_le_mul_of_nonneg_left h2 hh.le, hid]
  have localBound {y : ℝ} (hlo : x/2 ≤ y) (hhi : y ≤ 2*x) :
      |integratedPsi y - y^2/2| ≤ h^2 := by
    have hy : 0 < y := by linarith
    have hlg : L-1 ≤ Real.log y := by
      have hl2 : Real.log (2 : ℝ) ≤ 1 := by
        linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
      have hlog := Real.log_le_log (by positivity : 0 < x/2) hlo
      rw [Real.log_div hx.ne' (by norm_num)] at hlog
      change Real.log x - 1 ≤ Real.log y
      linarith only [hl2, hlog]
    have hyl : 999999 ≤ Real.log y := by linarith
    apply (hA y hy hyl).trans
    have hlhalf : L/2 ≤ Real.log y := by linarith
    apply (div_le_iff₀ (show 0 < (Real.log y)^5 by positivity)).mpr
    have hsq := pow_le_pow_left₀ hy.le hhi 2
    have hpow := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (show 0 ≤ L/2 by positivity) hlhalf 5) (sq_nonneg h)
    have hiden : 100 * h^2 * L^4 = x^2 := by rw [← hid]; ring
    have hscale := mul_le_mul_of_nonneg_left (show 12800 ≤ L by linarith)
      (sq_nonneg x)
    nlinarith only [hsq, hpow, hscale, hiden, congrArg (fun z : ℝ => z*L) hiden]
  have hm := localBound (y := x-h) (by linarith) (by linarith)
  have hz := localBound (y := x) (by linarith) (by linarith)
  have hp := localBound (y := x+h) (by linarith) (by linarith)
  apply (desmooth_three hh (by linarith) hm hz hp).trans
  change 5 * h / 2 ≤ (2.5e-7 : ℝ) * x / L
  apply (le_div_iff₀ hL).mpr
  rw [← hid]
  have he := mul_le_mul_of_nonneg_left hxL (mul_nonneg hh.le hL.le)
  nlinarith only [he]

theorem psi_of_integrated_high
    (hA : ∀ y : ℝ, 0 < y → 999999 ≤ Real.log y →
      |integratedPsi y - y^2/2| ≤ y^2 / (Real.log y)^5)
    {x : ℝ} (hx : 0 < x) (hxL : 1000000 ≤ Real.log x) :
    |Chebyshev.psi x - x| ≤ (2.5e-6 : ℝ) * x / Real.log x := by
  apply (psi_of_integrated_high_sharp hA hx hxL).trans
  apply div_le_div_of_nonneg_right _ (by linarith)
  exact mul_le_mul_of_nonneg_right (by norm_num) hx.le

end MertensHighPsi

end

section

namespace MertensWeightedSecant
open Real Finset

noncomputable abbrev cutHeight : ℝ := 2^100

def ZeroSet (Z : Finset ℂ) : Prop := ∀ z : ℂ, z ∈ Z ↔
  0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ cutHeight ∧ riemannZeta z = 0

theorem cutoff_remainder_from_hundred (x : ℝ) (hx : 0 < x) (hL : 100 ≤ log x) :
    2*(log cutHeight + 5)/cutHeight + 4/x ≤ (1e-26 : ℝ) := by
  have hlog2 : log (2 : ℝ) ≤ 0.694 := by linarith only [log_two_lt_d9]
  have hxlarge : (2 : ℝ)^100 ≤ x := by
    rw [← exp_log hx]
    calc (2:ℝ)^100 ≤ exp 1^100 := pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
         _ = exp 100 := by rw [← exp_nat_mul]; norm_num
         _ ≤ exp (log x) := exp_le_exp.mpr (by linarith)
  have h4 : 4/x ≤ 4/(2:ℝ)^100 := div_le_div_of_nonneg_left (by norm_num) (by positivity) hxlarge
  unfold cutHeight
  rw [log_pow]; norm_num only [Nat.cast_ofNat]
  linarith only [hlog2,h4]

theorem cutoff_remainder (x : ℝ) (hx : 0 < x) (hL : 2999 ≤ log x) :
    2*(log cutHeight + 5)/cutHeight + 4/x ≤ (1e-26 : ℝ) :=
  cutoff_remainder_from_hundred x hx (by linarith only [hL])

theorem integrated_of_spectral_mass {x B : ℝ} (hx : 0<x) (hL : 100 ≤ log x)
    (hγ : ∀ z : ℂ, 0 < z.re → z.re < 1 → riemannZeta z = 0 → 0 < |z.im|)
    (hmass : ∀ Z : Finset ℂ, ZeroSet Z →
      (∑ z ∈ Z, ((analyticOrderNatAt riemannZeta z:ℝ)/|z.im|^2)*x^(z.re-1))
        ≤ B) :
    |MertensHighPsi.integratedPsi x-x^2/2| ≤ x^2*(B+1e-26) := by
  classical
  have hx2 : 2 ≤ x := by linarith only [log_le_sub_one_of_pos hx,hL]
  obtain ⟨Z,hZ,he⟩ := Conjectures.Goldbach.ZetaTruncatedExplicitPsi x cutHeight hx2
    (by norm_num [cutHeight])
  let zeroTerm := fun y : ℝ => fun z : ℂ => (analyticOrderNatAt riemannZeta z:ℂ)*(y:ℂ)^(z+1)/(z*(z+1))
  let S := ∑ z ∈ Z, zeroTerm x z
  have hs : ‖S‖ ≤ x^2*(B) := by
    dsimp only [S]
    apply (norm_sum_le _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (hmass Z hZ) (sq_nonneg x))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro z hz
    obtain ⟨hz0,hz1,_,hz3⟩ := (hZ z).mp hz
    have him := hγ z hz0 hz1 hz3
    have hden : |z.im|^2 ≤ ‖z‖*‖z+1‖ := by
      rw [sq]; exact mul_le_mul (Complex.abs_im_le_norm z)
        (by simpa using Complex.abs_im_le_norm (z+1)) him.le (norm_nonneg z)
    have hid : x^(z.re+1) = x^(z.re-1)*x^2 := by
      rw [sq,←mul_assoc,←Real.rpow_add_one hx.ne',sub_add_cancel,←Real.rpow_add_one hx.ne']
    dsimp only [zeroTerm]
    rw [norm_div,norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_cpow_eq_rpow_re_of_pos hx,
      Complex.add_re,Complex.one_re,hid]
    apply (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos him) hden).trans_eq
    ring
  change ‖(MertensHighPsi.integratedPsi x:ℂ)-(((x^2/2:ℝ):ℂ)-S)‖ ≤ _ at he
  have hreal : |MertensHighPsi.integratedPsi x-x^2/2| ≤
      (2*x^2*(log cutHeight+5)/cutHeight+4*x) + x^2*(B) := by
    calc _ = ‖(MertensHighPsi.integratedPsi x:ℂ)-((x^2/2:ℝ):ℂ)‖ := by
           rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
         _ = ‖((MertensHighPsi.integratedPsi x:ℂ)-(((x^2/2:ℝ):ℂ)-S))-S‖ := by congr 1; abel
         _ ≤ _ := (norm_sub_le _ _).trans (add_le_add he hs)
  have hr := mul_le_mul_of_nonneg_right (cutoff_remainder_from_hundred x hx hL) (sq_nonneg x)
  have hi : (4/x)*x^2 = 4*x := by field_simp
  nlinarith only [hreal,hr,hi]


theorem integrated_from_shell_mass {x : ℝ} (hx : 0<x) (hL : 2999 ≤ log x)
    (hγ : ∀ z : ℂ, 0 < z.re → z.re < 1 → riemannZeta z = 0 → 0 < |z.im|)
    (hmass : ∀ Z : Finset ℂ, ZeroSet Z →
      (∑ z ∈ Z, ((analyticOrderNatAt riemannZeta z:ℝ)/|z.im|^2)*x^(z.re-1))
        ≤ (3000/log x)^4*1.754e-12) :
    |MertensHighPsi.integratedPsi x-x^2/2| ≤ x^2*((3000/log x)^4*1.754e-12+1e-26) :=
  integrated_of_spectral_mass hx (by linarith only [hL]) hγ hmass

end MertensWeightedSecant

end

section

namespace MertensWeightedSecant
open Real MertensHighPsi

/-- The lower secant uses the first integral at x and at (1-2.7e-6)x. -/
theorem lower_psi_of_normalized_area
    (area : ∀ y : ℝ, 0 < y → 2999 ≤ log y →
      |integratedPsi y-y^2/2| ≤ y^2*((3000/log y)^4*1.754e-12+1e-26))
    {x : ℝ} (hx : 0 < x) (hL : 3000 ≤ log x) :
    x-Chebyshev.psi x ≤ 2.7e-6*x := by
  let h := (2.7e-6:ℝ)*x
  have hh : 0 < h := by unfold h; positivity
  have hsmall : h ≤ x/2 := by unfold h; linarith
  have localBound (y : ℝ) (hylo : x/2 ≤ y) (hyhi : y ≤ x) :
      |integratedPsi y-y^2/2| ≤ h^2/4 := by
    have hy : 0 < y := by linarith
    have hly := log_le_log (by positivity : 0 < x/2) hylo
    rw [log_div hx.ne' (by norm_num)] at hly
    have hl : 2999 ≤ log y := by linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))]
    have hp : 0 < log y := by linarith
    have hr : 3000/log y ≤ 1.001 := (div_le_iff₀ hp).mpr (by linarith)
    have hr4 := pow_le_pow_left₀ (div_nonneg (by norm_num) hp.le) hr 4
    have hc : (3000/log y)^4*1.754e-12+1e-26 ≤ 1.80e-12 := by linarith
    have he := mul_le_mul (pow_le_pow_left₀ hy.le hyhi 2) hc (by positivity) (sq_nonneg x)
    refine (area y hy hl).trans (he.trans ?_)
    unfold h
    nlinarith only [sq_nonneg x]
  have hleft := (secant_bounds (u:=x-h) (v:=x) (by linarith) (by linarith)).2
  have hm := (abs_le.mp (localBound (x-h) (by linarith) (by linarith))).2
  have hz := (abs_le.mp (localBound x (by linarith) le_rfl)).1
  change x-Chebyshev.psi x ≤ h
  by_contra! hc
  nlinarith only [hleft,hm,hz,mul_pos hh (sub_pos.mpr hc)]

end MertensWeightedSecant

end

section

section
namespace MertensStechkin

noncomputable def shift (s : ℝ) : ℝ := (1 + Real.sqrt (1+4*s^2))/2
noncomputable def weight : ℝ := 1 / Real.sqrt 5
noncomputable def paired (s b y : ℝ) : ℝ :=
  (s-b)/((s-b)^2+y^2) + (s-1+b)/((s-1+b)^2+y^2)

theorem weight_pos : 0 < weight := by unfold weight; positivity

theorem shift_id {s : ℝ} (hs : 1 < s) :
    1 < shift s ∧ shift s*(shift s-1)=s^2 ∧ (2*shift s-1)^2=1+4*s^2 ∧
    weight*(2*shift s-1) ≤ s := by
  let d := Real.sqrt (1+4*s^2)
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hd2 : d^2 = 1+4*s^2 := Real.sq_sqrt (by positivity)
  have hs0 : 0 < s := by linarith
  have hd1 : 1 < d := by
    by_contra! h
    have h2 := (sq_le_sq₀ hd0 (by norm_num : (0:ℝ) ≤ 1)).2 h
    nlinarith [sq_pos_of_pos hs0]
  have h5 : (Real.sqrt 5)^2=5 := Real.sq_sqrt (by norm_num)
  have h5p : 0 < Real.sqrt 5 := by positivity
  have hsd : d ≤ s*Real.sqrt 5 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,h5,hd2]
    nlinarith [sq_nonneg (s-1)]
  have hshift : shift s = (1+d)/2 := rfl
  rw [hshift]
  constructor
  · linarith
  constructor
  · nlinarith only [hd2]
  constructor
  · convert hd2 using 1 <;> ring
  · rw [show 2*((1+d)/2)-1=d by ring]
    unfold weight
    rw [one_div_mul_eq_div]
    exact (div_le_iff₀ h5p).mpr hsd

private def denom (s b y : ℝ) := ((s-b)^2+y^2)*((s-1+b)^2+y^2)
private def q (s b : ℝ) := s*(s-1)+b*(1-b)

private theorem denom_pos {s b y : ℝ} (hs : 1<s) (hb : 0≤b) (hb' : b≤1) :
    0 < denom s b y := by
  have h₁ : 0 < s-b := by linarith
  have h₂ : 0 < s-1+b := by linarith
  unfold denom
  positivity

private theorem paired_eq {s b y : ℝ} (hs : 1<s) (hb : 0≤b) (hb' : b≤1) :
    paired s b y = (2*s-1)*(q s b+y^2)/denom s b y := by
  have h₁ : 0 < s-b := by linarith
  have h₂ : 0 < s-1+b := by linarith
  have d₁ : 0 < (s-b)^2+y^2 := by positivity
  have d₂ : 0 < (s-1+b)^2+y^2 := by positivity
  unfold paired q denom
  field_simp
  ring

private theorem denom_eq (s b y : ℝ) :
    denom s b y = (q s b-y^2)^2+(2*s-1)^2*y^2 := by
  unfold q denom
  ring

/-- The symmetrized contribution of each pair of zeros is nonnegative. -/
theorem paired_nonneg {s b y : ℝ} (hs : 1<s) (hb : 0≤b) (hb' : b≤1) :
    0 ≤ paired s b y - weight * paired (shift s) b y := by
  obtain ⟨ht,hprod,hsq,hwt⟩ := shift_id hs
  have hs0 : 0 < s := by linarith
  let v := b*(1-b)
  let Q := q s b
  let x := y^2
  have hv : 0 ≤ v := mul_nonneg hb (by linarith)
  have hq : Q = s*(s-1)+v := rfl
  have hQ : 0 ≤ Q := by rw [hq]; positivity
  have hx : 0 ≤ x := sq_nonneg _
  have hqt : q (shift s) b = Q+s := by
    unfold q; rw [hprod,hq]; dsimp [v]; ring
  have hcert : (Q+x)*denom (shift s) b y - (Q+s+x)*denom s b y =
      s*(Q*(Q+s)+((2*s+1)*(s-1)+6*v)*x+x^2) := by
    rw [denom_eq,denom_eq,hqt,hsq]
    change (Q+x)*((Q+s-x)^2+(1+4*s^2)*x) - (Q+s+x)*((Q-x)^2+(2*s-1)^2*x) = _
    rw [hq]; ring
  have hnn : 0 ≤ (Q+x)*denom (shift s) b y - (Q+s+x)*denom s b y := by
    rw [hcert]; positivity
  have hr : (Q+s+x)/denom (shift s) b y ≤ (Q+x)/denom s b y :=
    (div_le_div_iff₀ (denom_pos ht hb hb') (denom_pos hs hb hb')).2 (by linarith)
  have hratio : 0 ≤ (Q+s+x)/denom (shift s) b y := by
    exact div_nonneg (by positivity) (denom_pos ht hb hb').le
  have hw : weight*(2*shift s-1) ≤ 2*s-1 := by linarith
  rw [sub_nonneg,paired_eq hs hb hb',paired_eq ht hb hb',hqt,mul_div_assoc,
    mul_div_assoc,←mul_assoc]
  exact mul_le_mul hw hr hratio (by linarith)

/-- At a zero's own ordinate one full distinguished reciprocal survives the difference. -/
theorem paired_isolate {s b : ℝ} (hs : 1<s) (hb : 0≤b) (hb' : b≤1) :
    1/(s-b) ≤ paired s b 0 - weight * paired (shift s) b 0 := by
  obtain ⟨ht,hprod,_,hwt⟩ := shift_id hs
  have h₁ : 0 < s-b := by linarith
  have h₂ : 0 < s-1+b := by linarith
  have t₁ : 0 < shift s-b := by linarith
  have t₂ : 0 < shift s-1+b := by linarith
  have hv := mul_nonneg hb (show 0 ≤ 1-b by linarith)
  have hq : (shift s-b)*(shift s-1+b) = s^2+b*(1-b) := by
    linear_combination hprod
  have hmul : weight*(2*shift s-1)*(s-1+b) ≤ (shift s-b)*(shift s-1+b) := by
    calc
      _ ≤ s*(s-1+b) := mul_le_mul_of_nonneg_right hwt h₂.le
      _ ≤ _ := by rw [hq]; nlinarith [mul_nonneg (by linarith : 0 ≤ s) (show 0≤1-b by linarith)]
  have hid (a : ℝ) (ha : 0<a) : a/(a^2+(0:ℝ)^2) = 1/a := by field_simp; ring
  unfold paired
  rw [hid _ h₁,hid _ h₂,hid _ t₁,hid _ t₂]
  have hbound : weight*(1/(shift s-b)+1/(shift s-1+b)) ≤ 1/(s-1+b) := by
    have hid' : 1/(shift s-b)+1/(shift s-1+b) =
        (2*shift s-1)/((shift s-b)*(shift s-1+b)) := by field_simp; ring
    rw [hid',←mul_div_assoc]
    apply (div_le_div_iff₀ (mul_pos t₁ t₂) h₂).2
    simpa only [one_mul] using hmul
  linarith only [hbound]

end MertensStechkin

end
end

section

namespace MertensStechkin

open Complex SchoenfeldRH

abbrev Root := {z : ℂ // riemannXi z = 0}
def atHeight (s t : ℝ) : ℂ := ⟨s,t⟩
noncomputable def xiRate (s t : ℝ) := (logDeriv riemannXi (atHeight s t)).re
noncomputable def completion (s t : ℝ) :=
  (1 / atHeight s t).re + (1 / (atHeight s t - 1)).re -
    Real.log Real.pi / 2 + (digamma (atHeight s t / 2)).re / 2
noncomputable def zetaRate (s t : ℝ) := (-logDeriv riemannZeta (atHeight s t)).re
noncomputable def contrast (s t : ℝ) := zetaRate s t - weight * zetaRate (shift s) t

theorem xi_conjugate (s : ℂ) : riemannXi (starRingEnd ℂ s) = starRingEnd ℂ (riemannXi s) := by
  have two_conj : starRingEnd ℂ (2:ℂ) = 2 := by
    calc starRingEnd ℂ (2:ℂ) = starRingEnd ℂ (1+1) := congrArg _ (by norm_num)
         _ = 1+1 := by rw [map_add,map_one]
         _ = (2:ℂ) := by norm_num
  rcases eq_or_ne s 0 with rfl | h0
  · simp [riemannXi_zero,two_conj]
  rcases eq_or_ne s 1 with rfl | h1
  · simp [riemannXi_one,two_conj]
  have h0' : starRingEnd ℂ s ≠ 0 := by simpa using h0
  have h1' : starRingEnd ℂ s ≠ 1 := by
    intro h
    exact h1 (by simpa using congrArg (starRingEnd ℂ) h)
  rw [riemannXi_eq_mul_completedRiemannZeta h0' h1', riemannXi_eq_mul_completedRiemannZeta h0 h1,
    completedRiemannZeta_conj]
  simp [two_conj]

private theorem xi_deriv_conjugate (s : ℂ) :
    deriv riemannXi (starRingEnd ℂ s) = starRingEnd ℂ (deriv riemannXi s) := by
  have he : ((starRingEnd ℂ) ∘ riemannXi ∘ (starRingEnd ℂ)) = riemannXi := by
    funext z
    simp [Function.comp_def, xi_conjugate]
  have h := congrFun (deriv_conj_conj (f := riemannXi)) (starRingEnd ℂ s)
  rw [he] at h
  simpa [Function.comp_def] using h

private theorem xi_deriv_reflect (s : ℂ) : deriv riemannXi (1-s) = -deriv riemannXi s := by
  have hd := (differentiable_riemannXi (1-s)).hasDerivAt.comp s
    ((hasDerivAt_const s (1 : ℂ)).sub (hasDerivAt_id s))
  have he : riemannXi ∘ (fun w : ℂ => 1-w) = riemannXi := funext riemannXi_one_sub
  change HasDerivAt (riemannXi ∘ (fun w : ℂ => 1-w)) _ s at hd
  rw [he] at hd
  have h := hd.deriv
  simp only [zero_sub, mul_neg, mul_one] at h
  rw [h, neg_neg]

private theorem reflected (s : ℂ) :
    (deriv riemannXi (1-starRingEnd ℂ s) / riemannXi (1-starRingEnd ℂ s)).re =
      -(deriv riemannXi s / riemannXi s).re := by
  rw [xi_deriv_reflect, riemannXi_one_sub, xi_deriv_conjugate, xi_conjugate,
    neg_div, ← map_div₀, Complex.neg_re, Complex.conj_re]

/-- Evaluate the Hadamard identity at points reflected across the critical line.
The constant and the regularizing terms cancel before any terms are selected. -/
theorem paired_hadamard {s : ℝ} (hs : 1 < s) (t : ℝ) :
    HasSum (fun z : Root => (analyticOrderNatAt riemannXi z.val : ℝ) *
      paired s z.val.re (t-z.val.im)) (2 * xiRate s t) := by
  let u := atHeight s t
  let v := 1-starRingEnd ℂ u
  have hu : riemannXi u ≠ 0 := fun h => (not_lt_of_ge hs.le) (riemannXi_zero_re_mem h).2
  have hv : riemannXi v ≠ 0 := by simpa [v,riemannXi_one_sub,xi_conjugate] using hu
  have H := Complex.hasSum_re ((hasSum_hadamard_riemannXi hu).sub (hasSum_hadamard_riemannXi hv))
  convert H using 1
  · funext z
    simp only [Pi.sub_apply, Complex.sub_re, Complex.mul_re, Complex.natCast_re,
      Complex.natCast_im, zero_mul, sub_zero, Complex.add_re]
    unfold paired
    simp only [u,v,atHeight,one_div,Complex.inv_re,Complex.normSq_apply,
      Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,
      Complex.conj_im,Complex.conj_re,zero_sub,neg_neg]
    ring_nf
  · simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re]
    rw [show (deriv riemannXi v / riemannXi v).re = -(deriv riemannXi u / riemannXi u).re
      from reflected u]
    unfold xiRate
    rw [logDeriv_apply]
    dsimp only [u]
    ring

private theorem rate_decomposition {s : ℝ} (hs : 1<s) (t : ℝ) :
    zetaRate s t = completion s t - xiRate s t := by
  have h := congrArg Complex.re (logDeriv_riemannZeta_eq (s := atHeight s t) hs)
  simp only [Complex.sub_re, Complex.add_re, Complex.div_ofNat_re, Complex.ofReal_re] at h
  unfold zetaRate completion xiRate
  rw [Complex.neg_re, logDeriv_apply,logDeriv_apply]
  linarith only [h]

theorem paired_budget {s : ℝ} (hs : 1<s) (t : ℝ) (F : Finset Root) :
    (∑ z ∈ F, (analyticOrderNatAt riemannXi z.val : ℝ) *
       (paired s z.val.re (t-z.val.im) - weight * paired (shift s) z.val.re (t-z.val.im)))
      ≤ 2 * (xiRate s t - weight * xiRate (shift s) t) := by
  have ht := (shift_id hs).1
  have hh := (paired_hadamard hs t).sub ((paired_hadamard ht t).mul_left weight)
  have H : HasSum (fun z : Root => (analyticOrderNatAt riemannXi z.val : ℝ) *
       (paired s z.val.re (t-z.val.im) - weight * paired (shift s) z.val.re (t-z.val.im)))
       (2 * (xiRate s t - weight * xiRate (shift s) t)) := by
    convert hh using 1
    · funext z; ring
    · ring
  exact sum_le_hasSum F (fun z _ => mul_nonneg (Nat.cast_nonneg _)
    (paired_nonneg hs (riemannXi_zero_re_mem z.property).1.le
      (riemannXi_zero_re_mem z.property).2.le)) H

theorem contrast_bound {s : ℝ} (hs : 1<s) (t : ℝ) :
    contrast s t ≤ completion s t - weight * completion (shift s) t := by
  have h := paired_budget hs t ∅
  simp only [Finset.sum_empty] at h
  rw [contrast, rate_decomposition hs, rate_decomposition (shift_id hs).1]
  linarith only [h]

/-- At the height of an off-line zero, retain both reflected zeros. -/
theorem isolate_contrast {s : ℝ} (hs : 1<s) {ρ : ℂ} (hz : riemannXi ρ = 0)
    (hb : 1/2 < ρ.re) :
    contrast s ρ.im + 1/(s-ρ.re) ≤ completion s ρ.im - weight * completion (shift s) ρ.im := by
  classical
  let z : Root := ⟨ρ,hz⟩
  let w : Root := ⟨1-starRingEnd ℂ ρ, by rw [riemannXi_one_sub,xi_conjugate,hz,map_zero]⟩
  have ha : z ≠ w := by
    intro he
    have hh := congrArg (fun j : Root => j.val.re) he
    change ρ.re = (1-starRingEnd ℂ ρ).re at hh
    simp only [Complex.sub_re, Complex.one_re, Complex.conj_re] at hh
    linarith
  have H := paired_budget hs ρ.im {z,w}
  simp only [Finset.sum_insert (by simpa using ha : z ∉ ({w} : Finset Root)), Finset.sum_singleton] at H
  let B := fun (b : ℝ) => paired s b 0 - weight * paired (shift s) b 0
  have hwim : w.val.im = ρ.im := by simp [w]
  have hwre : w.val.re = 1-ρ.re := by simp [w]
  have hb' := riemannXi_zero_re_mem hz
  have hiso : 1/(s-ρ.re) ≤ B ρ.re := paired_isolate hs hb'.1.le hb'.2.le
  have symmP (a b : ℝ) : paired a (1-b) 0 = paired a b 0 := by
    unfold paired
    rw [show a-(1-b)=a-1+b by ring,show a-1+(1-b)=a-b by ring,add_comm]
  have hzre : z.val.re = ρ.re := rfl
  have hzim : z.val.im = ρ.im := rfl
  rw [hwim,hwre,hzre,hzim,sub_self,symmP,symmP] at H
  have hweight : 0 ≤ B ρ.re := (div_nonneg zero_le_one (by linarith only [hs,hb'.2]) : 0 ≤ 1/(s-ρ.re)).trans hiso
  have hmult (a : Root) : (1:ℝ) ≤ (analyticOrderNatAt riemannXi a.val : ℝ) := by
    exact_mod_cast MertensLowZero.mult_pos a
  change (analyticOrderNatAt riemannXi z.val : ℝ) * B ρ.re +
    (analyticOrderNatAt riemannXi w.val : ℝ) * B ρ.re ≤ _ at H
  have hpz := le_mul_of_one_le_left hweight (hmult z)
  have hpw := le_mul_of_one_le_left hweight (hmult w)
  rw [contrast, rate_decomposition hs,rate_decomposition (shift_id hs).1]
  linarith only [hiso,H,hpz,hpw]

end MertensStechkin
end

section

namespace MertensStechkin

open Complex

noncomputable def D (σ t : ℝ) : ℝ := (-logDeriv riemannZeta (⟨σ,t⟩ : ℂ)).re

/-- Fourier coefficients of the nonnegative fourth-degree polynomial. -/
def weighted (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  47 * f 0 + 80 * f t + 49 * f (2*t) + 20 * f (3*t) + 4 * f (4*t)

theorem polynomial_identity (t : ℝ) :
    weighted Real.cos t = 2 * (1 + Real.cos t)^2 * (1 + 4 * Real.cos t)^2 := by
  have h4 : Real.cos (4*t) = 2 * (2 * Real.cos t ^ 2 - 1)^2 - 1 := by
    rw [show 4*t = 2*(2*t) by ring, Real.cos_two_mul, Real.cos_two_mul]
  unfold weighted
  rw [Real.cos_zero, Real.cos_two_mul, Real.cos_three_mul, h4]
  ring

private noncomputable def term (σ t : ℝ) (n : ℕ) : ℝ :=
  (LSeries.term (fun m : ℕ => (ArithmeticFunction.vonMangoldt m : ℂ)) ⟨σ,t⟩ n).re

private theorem term_factor (σ t : ℝ) {n : ℕ} (hn : n ≠ 0) :
    term σ t n = ArithmeticFunction.vonMangoldt n * Real.exp (-σ * Real.log n) *
      Real.cos (t * Real.log n) := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hlog : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
    simpa using (Complex.ofReal_log (Nat.cast_nonneg (α := ℝ) n)).symm
  have hre : (Complex.log (n : ℂ)).re = Real.log (n : ℝ) := congrArg Complex.re hlog
  have him : (Complex.log (n : ℂ)).im = 0 := congrArg Complex.im hlog
  rw [term, LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg,
      Complex.cpow_def_of_ne_zero hnC]
  simp [Complex.mul_re, Complex.mul_im, Complex.exp_re, hre, him, mul_comm, mul_assoc]

private theorem term_sum {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    HasSum (term σ t) (D σ t) := by
  have hs : 1 < (⟨σ,t⟩ : ℂ).re := hσ
  rw [D, logDeriv_apply, ← neg_div,
    ← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]
  exact Complex.hasSum_re (ArithmeticFunction.LSeriesSummable_vonMangoldt hs).hasSum

private theorem term_nonneg (σ τ κ t : ℝ) (hστ : σ ≤ τ) (hκ : κ ≤ 1) (n : ℕ) :
    0 ≤ weighted (fun y => term σ y n - κ * term τ y n) t := by
  by_cases hn : n = 0
  · subst n
    simp [weighted, term]
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hL := Real.log_nonneg hnR
  have hle : Real.exp (-τ * Real.log n) ≤ Real.exp (-σ * Real.log n) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hστ) hL)
  have hkm : κ * Real.exp (-τ * Real.log n) ≤ Real.exp (-τ * Real.log n) :=
    mul_le_of_le_one_left (Real.exp_pos _).le hκ
  have hp : 0 ≤ weighted Real.cos (t * Real.log n) := by rw [polynomial_identity]; positivity
  have hh := mul_nonneg (mul_nonneg (ArithmeticFunction.vonMangoldt_nonneg (n := n))
    (sub_nonneg.mpr (hkm.trans hle))) hp
  apply le_trans hh
  apply le_of_eq
  simp [weighted, term_factor _ _ hn, mul_assoc]
  ring

/-- Positivity of the difference of the two weighted logarithmic derivatives.
The argument even allows negative κ; only its upper bound is used. -/
theorem contrast_nonneg {σ τ κ : ℝ} (hσ : 1 < σ) (hστ : σ ≤ τ) (hκ : κ ≤ 1) (t : ℝ) :
    0 ≤ weighted (fun y => D σ y - κ * D τ y) t := by
  have H (y : ℝ) : HasSum (fun n => term σ y n - κ * term τ y n) (D σ y - κ * D τ y) :=
    (term_sum hσ y).sub ((term_sum (hσ.trans_le hστ) y).mul_left κ)
  have hsum := (((((H 0).mul_left 47).add ((H t).mul_left 80)).add
    ((H (2*t)).mul_left 49)).add ((H (3*t)).mul_left 20)).add ((H (4*t)).mul_left 4)
  unfold weighted
  rw [← hsum.tsum_eq]
  exact tsum_nonneg (term_nonneg σ τ κ t hστ hκ)

end MertensStechkin

end

section

namespace MertensStechkin
open Complex Real

theorem weight_bounds : (4/9 : ℝ) ≤ weight ∧ weight ≤ 1/2 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ)≤5)
  have hp := Real.sqrt_pos.2 (by norm_num : (0:ℝ)<5)
  have h1 : Real.sqrt 5 ≤ 9/4 := by nlinarith
  have h2 : 2 ≤ Real.sqrt 5 := by nlinarith
  unfold weight
  constructor
  · apply (le_div_iff₀ hp).2; linarith
  · apply (div_le_iff₀ hp).2; linarith

/-- The degree-four polynomial isolates the nearest off-line zero after the
    Stechkin difference. The two analytic bounds appear explicitly here. -/
theorem degree_four_region
    (hreal : ∀ {s : ℝ}, 1<s → s≤4/3 → contrast s 0 ≤ 1/(s-1)-1/5)
    (hcomp : ∀ {s t : ℝ}, 1<s → s≤4/3 → 14≤|t| →
      completion s t - weight * completion (shift s) t ≤
        (1-weight)*Real.log (|t|/(2*Real.pi))/2 + 18/t^2)
    {ρ : ℂ} (hz : riemannXi ρ = 0) (hb : 1/2 < ρ.re) (ht : 14 ≤ |ρ.im|) :
    ρ.re ≤ 1-1/(10*Real.log |ρ.im|) := by
  let t := ρ.im
  let L := Real.log |t|
  have htab : 0 < |t| := by change 14 ≤ |t| at ht; linarith
  have hL1 : 1 ≤ L :=
    (Real.le_log_iff_exp_le htab).2 ((by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 14).trans ht)
  have hL : 0 < L := by linarith
  let s := 1+1/(3*L)
  have hs : 1<s := by
    have hd : 0<1/(3*L) := by positivity
    dsimp only [s]; linarith
  have hs' : s≤4/3 := by
    have h' : 1/(3*L) ≤ 1/3 := by
      apply (div_le_div_iff₀ (by positivity : 0<3*L) (by norm_num : (0:ℝ)<3)).2
      linarith
    dsimp only [s]; linarith
  have hshift := shift_id hs
  have hst : s ≤ shift s := by
    by_contra! hh
    have hsq := mul_self_le_mul_self (by linarith [hshift.1] : 0 ≤ shift s) hh.le
    nlinarith only [hsq,hshift.1,hshift.2.1]
  have hw := weight_bounds
  have hlower : 0 ≤ 1-weight := by linarith
  have hc (k : ℝ) (hk : 1 ≤ k) (hk' : k≤4) :
      completion s (k*t)-weight*completion (shift s) (k*t) ≤
        (1-weight)*L/2+18/(k*14)^2 := by
    have hkp : 0 < k := by linarith
    have habs : |k*t|=k*|t| := by rw [abs_mul,abs_of_pos hkp]
    have h14 : 14 ≤ |k*t| := by
      rw [habs]; exact ht.trans (le_mul_of_one_le_left htab.le hk)
    have hlog : Real.log (|k*t|/(2*Real.pi)) ≤ L := by
      apply Real.log_le_log (div_pos (by linarith) (by positivity))
      rw [habs]; apply (div_le_iff₀ (by positivity : 0<2*Real.pi)).2
      calc k*|t| ≤ (2*Real.pi)*|t| := by
             exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_gt_three]) htab.le
           _ = _ := mul_comm _ _
    have hsq : (k*14)^2 ≤ (k*t)^2 := by
      have := pow_le_pow_left₀ (by positivity : 0≤k*14)
        (mul_le_mul_of_nonneg_left ht hkp.le) 2
      simpa only [mul_pow,sq_abs] using this
    calc _ ≤ _ := hcomp hs hs' h14
         _ ≤ _ := add_le_add
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog hlower) (by norm_num))
            (div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq)
  have h1 := hc 1 (by norm_num) (by norm_num)
  norm_num only [one_mul] at h1
  have hi := isolate_contrast hs hz hb
  change contrast s t + 1/(s-ρ.re) ≤ completion s t - weight*completion (shift s) t at hi
  have h1' := hi.trans h1
  have h2 := (contrast_bound hs (2*t)).trans (hc 2 (by norm_num) (by norm_num))
  have h3 := (contrast_bound hs (3*t)).trans (hc 3 (by norm_num) (by norm_num))
  have h4 := (contrast_bound hs (4*t)).trans (hc 4 (by norm_num) (by norm_num))
  have h0 := hreal hs hs'
  have hpos : 0 ≤ weighted (contrast s) t :=
    contrast_nonneg hs hst (by linarith : weight≤1) t
  unfold weighted at hpos
  have hmain : 80*(1/(s-ρ.re)) ≤ 47*(1/(s-1)) +
      153/2*((1-weight)*L) := by
    linarith only [hpos,h0,h1',h2,h3,h4]
  have hinv : 1/(s-1)=3*L := by dsimp [s]; field_simp <;> ring
  rw [hinv] at hmain
  have hwl := mul_le_mul_of_nonneg_right hw.1 hL.le
  have hden : 0<s-ρ.re := by linarith only [hs,(SchoenfeldRH.riemannXi_zero_re_mem hz).2]
  have hfinal : 80/(s-ρ.re) ≤ 367/2 * L := by
    rw [show 80/(s-ρ.re) = 80*(1/(s-ρ.re)) by ring]
    nlinarith only [hmain,hwl]
  have hmul := (div_le_iff₀ hden).mp hfinal
  have hprod : (s-1)*L = 1/3 := by dsimp [s]; field_simp <;> ring
  have hu : 1/(10*L) ≤ 1-ρ.re := by
    apply (div_le_iff₀ (by positivity : 0<10*L)).2
    nlinarith only [hmul,hprod]
  change ρ.re ≤ 1 - 1/(10*L)
  linarith only [hu]

end MertensStechkin
end

section

namespace MertensStechkin

open Complex

def StirlingBound : Prop := ∀ {w : ℂ}, 0 < w.re → 1/2 ≤ |w.im| →
  ‖Complex.digamma w - Complex.log w + (1/2 : ℂ)/w‖ ≤ 3/w.im^2

/-- Adapted from the Apache-2.0 `ZetaZeroCountExplicit`, checkout 860e05d, with
signed ordinates and the full range of the source's vertical Stirling bound. -/
theorem abs_digamma_re_sub_log_le (hSt : StirlingBound) {a t : ℝ}
    (ha : 1 / 2 ≤ a) (ha' : a ≤ 3 / 2) (ht : 1/2 ≤ |t|) :
    |(Complex.digamma ((a : ℂ) + t * I)).re - Real.log t| ≤ 9 / (2 * t ^ 2) := by
  let w : ℂ := (a : ℂ) + t * I
  have ha0 : 0 < a := by linarith
  have ht0 : t ≠ 0 := by intro hh; norm_num [hh] at ht
  have ht2pos : 0 < t^2 := sq_pos_of_ne_zero ht0
  have hre : w.re = a := by simp [w]
  have him : w.im = t := by simp [w]
  have hw : 0 < w.re := by simpa [hre] using ha0
  have hD : 0 < a ^ 2 + t ^ 2 := by positivity
  have hmain := hSt hw (by simpa [him] using ht)
  rw [him] at hmain
  have hlogre : (Complex.log w).re = Real.log (a ^ 2 + t ^ 2) / 2 := by
    rw [Complex.log_re, show ‖w‖ = Real.sqrt (a ^ 2 + t ^ 2) by
      rw [Complex.norm_eq_sqrt_sq_add_sq, hre, him], Real.log_sqrt hD.le]
  have hinvre : ((1 / 2 : ℂ) / w).re = a / (2 * (a ^ 2 + t ^ 2)) := by
    rw [show (1 / 2 : ℂ) / w = ((1 / 2 : ℝ) : ℂ) * w⁻¹ by push_cast; ring,
      Complex.re_ofReal_mul, Complex.inv_re, Complex.normSq_apply, hre, him]
    field_simp
  have hR : |(Complex.digamma w).re - Real.log (a ^ 2 + t ^ 2) / 2 +
      a / (2 * (a ^ 2 + t ^ 2))| ≤ 3 / t ^ 2 := by
    have h := (Complex.abs_re_le_norm _).trans hmain
    simpa only [Complex.add_re, Complex.sub_re, hlogre, hinvre] using h
  have hlog : 0 ≤ Real.log (a ^ 2 + t ^ 2) / 2 - Real.log t ∧
      Real.log (a ^ 2 + t ^ 2) / 2 - Real.log t ≤ 9 / (8 * t ^ 2) := by
    have he : a ^ 2 + t ^ 2 = t ^ 2 * (1 + a ^ 2 / t ^ 2) := by
      field_simp
      ring
    rw [he, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have hl0 : 0 ≤ Real.log (1 + a ^ 2 / t ^ 2) :=
      Real.log_nonneg (le_add_of_nonneg_right (by positivity))
    have hl1 := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + a ^ 2 / t ^ 2)
    have ha2 : a ^ 2 ≤ 9 / 4 := by nlinarith
    have hq : a ^ 2 / t ^ 2 ≤ (9 / 4) / t ^ 2 :=
      div_le_div_of_nonneg_right ha2 (sq_nonneg t)
    ring_nf at hq hl0 hl1 ⊢
    constructor <;> linarith
  have hi : 0 ≤ a / (2 * (a ^ 2 + t ^ 2)) ∧
      a / (2 * (a ^ 2 + t ^ 2)) ≤ 3 / (4 * t ^ 2) := by
    constructor
    · positivity
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg (by linarith : 0 ≤ 3 / 2 - a) (sq_nonneg t)]
  rw [abs_le] at hR ⊢
  change -(9 / (2 * t ^ 2)) ≤ (Complex.digamma w).re - Real.log t ∧
    (Complex.digamma w).re - Real.log t ≤ 9 / (2 * t ^ 2)
  have ht2 : 0 < t ^ 2 := by positivity
  ring_nf at hR hlog hi ⊢
  constructor <;> nlinarith [hR.1, hR.2, hlog.1, hlog.2, hi.1, hi.2,
    sq_nonneg t⁻¹]

noncomputable def completionAt (σ t : ℝ) : ℝ :=
  (1 / (⟨σ,t⟩:ℂ)).re + (1 / ((⟨σ,t⟩:ℂ)-1)).re - Real.log Real.pi/2 +
    (Complex.digamma ((⟨σ,t⟩:ℂ)/2)).re/2

private theorem completion_bounds (hSt : StirlingBound) {a t : ℝ} (ha : 1 ≤ a)
    (ha' : a ≤ 3) (ht : 14 ≤ |t|) :
    Real.log (|t| / (2*Real.pi))/2 - 9/t^2 ≤ completionAt a t ∧
    completionAt a t ≤ Real.log (|t| / (2*Real.pi))/2 + (9+2*a-1)/t^2 := by
  have ht0 : t ≠ 0 := by intro h; norm_num [h] at ht
  have ht2 : 0 < t^2 := sq_pos_of_ne_zero ht0
  have hg := abs_digamma_re_sub_log_le hSt (a:=a/2) (t:=t/2) (by linarith)
    (by linarith) (by rw [abs_div]; norm_num; linarith)
  have harg : (((a/2 : ℝ):ℂ) + ((t/2 : ℝ):ℂ) * I) = (⟨a,t⟩:ℂ)/2 := by
    apply Complex.ext <;> simp [Complex.div_ofNat_re, Complex.div_ofNat_im]
  rw [harg, ← Real.log_abs (t/2), abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)] at hg
  have hlog : Real.log (|t|/(2*Real.pi)) = Real.log (|t|/2) - Real.log Real.pi := by
    rw [← Real.log_div (by positivity : |t|/2 ≠ 0) Real.pi_pos.ne']; congr 1; ring
  have hrec (r : ℝ) : (1/(⟨r,t⟩:ℂ)).re = r/(r^2+t^2) := by
    simp [one_div, Complex.inv_re, Complex.normSq_apply, pow_two]
  have hsub : ((⟨a,t⟩:ℂ)-1) = (⟨a-1,t⟩:ℂ) := by apply Complex.ext <;> simp
  have hu (r : ℝ) (hr : 0 ≤ r) : 0 ≤ r/(r^2+t^2) ∧ r/(r^2+t^2) ≤ r/t^2 :=
    ⟨by positivity, div_le_div_of_nonneg_left hr ht2 (by linarith only [sq_nonneg r])⟩
  have hga := abs_le.mp hg
  have hnum : 9/(2*(t/2)^2) = 18/t^2 := by ring
  rw [hnum] at hga
  unfold completionAt
  rw [hsub, hrec, hrec, hlog]
  have h₁ := hu a (by linarith)
  have h₂ := hu (a-1) (by linarith)
  have hadd : (9+2*a-1)/t^2 = 9/t^2 + a/t^2 + (a-1)/t^2 := by ring
  rw [hadd]
  have h18 : 18/t^2 = 2*(9/t^2) := by ring
  rw [h18] at hga
  constructor <;> linarith only [hga.1,hga.2,h₁.1,h₁.2,h₂.1,h₂.2]

theorem completion_difference_of_stirling (hSt : StirlingBound) {σ τ κ t : ℝ}
    (hs₁ : 1 ≤ σ) (hs₂ : σ ≤ 2) (ht₁ : 1 ≤ τ) (ht₂ : τ ≤ 3)
    (hk₁ : 0 ≤ κ) (hk₂ : κ ≤ 1/2) (ht : 14 ≤ |t|) :
    completionAt σ t - κ*completionAt τ t ≤
      (1-κ)*Real.log (|t|/(2*Real.pi))/2 + 18/t^2 := by
  have hs := (completion_bounds hSt hs₁ (by linarith) ht).2
  have hτ := (completion_bounds hSt ht₁ ht₂ ht).1
  have hm := mul_le_mul_of_nonneg_left hτ hk₁
  have hb : (9+2*σ-1)/t^2 ≤ 12/t^2 := div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
  have hκ : κ * (9/t^2) ≤ (1/2) * (9/t^2) := mul_le_mul_of_nonneg_right hk₂ (by positivity)
  have h18 : 12/t^2 + (1/2)*(9/t^2) ≤ 18/t^2 := by
    rw [show 12/t^2 + (1/2)*(9/t^2) = (33/2)/t^2 by ring]
    exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
  nlinarith only [hs,hm,hb,hκ,h18]

/-- Explicit completion factor in the differenced pole budget. -/
theorem completion_difference {σ τ κ t : ℝ}
    (hs₁ : 1 ≤ σ) (hs₂ : σ ≤ 2) (ht₁ : 1 ≤ τ) (ht₂ : τ ≤ 3)
    (hk₁ : 0 ≤ κ) (hk₂ : κ ≤ 1/2) (ht : 14 ≤ |t|) :
    completionAt σ t - κ*completionAt τ t ≤
      (1-κ)*Real.log (|t|/(2*Real.pi))/2 + 18/t^2 :=
  completion_difference_of_stirling
    (fun {_} hw ht => Conjectures.Goldbach.ZetaZeroCountExplicitAux.TernaryGoldbach.RSBounds.BacklundZeta23.StirlingVert.digamma_stirling hw ht)
    hs₁ hs₂ ht₁ ht₂ hk₁ hk₂ ht

end MertensStechkin

end

section

namespace MertensZeroRegion

open Complex SchoenfeldRH

abbrev XiZero := {z : ℂ // riemannXi z = 0}

private theorem inv_re_nonneg {z : ℂ} (h : 0 ≤ z.re) : 0 ≤ (1 / z).re := by
  rw [one_div, Complex.inv_re]
  exact div_nonneg h (Complex.normSq_nonneg _)

/-- The positive terms in the real Hadamard identity bound any finite subsum of poles. -/
theorem xi_pole_budget {s : ℂ} (hs : 1 < s.re) (F : Finset XiZero) :
    ∑ z ∈ F, (analyticOrderNatAt riemannXi z.val : ℝ) * (1 / (s - z.val)).re ≤
      (deriv riemannXi s / riemannXi s).re + xiConst := by
  have hξ : riemannXi s ≠ 0 := fun h => (not_lt_of_ge hs.le) (riemannXi_zero_re_mem h).2
  have hsum := Complex.hasSum_re (hasSum_hadamard_riemannXi hξ)
  have hfull : HasSum (fun z : XiZero => (analyticOrderNatAt riemannXi z.val : ℝ) *
      ((1 / (s - z.val)).re + (1 / z.val).re))
      ((deriv riemannXi s / riemannXi s).re + xiConst) := by
    simpa only [Complex.mul_re, Complex.add_re, Complex.natCast_re, Complex.natCast_im,
      Complex.ofReal_re, zero_mul, sub_zero] using hsum
  have h₁ (z : XiZero) : 0 ≤ (1 / (s - z.val)).re :=
    inv_re_nonneg (by simp only [Complex.sub_re]; linarith [(riemannXi_zero_re_mem z.property).2])
  have h₂ (z : XiZero) : 0 ≤ (1 / z.val).re :=
    inv_re_nonneg (riemannXi_zero_re_mem z.property).1.le
  calc
    _ ≤ ∑ z ∈ F, (analyticOrderNatAt riemannXi z.val : ℝ) *
        ((1 / (s - z.val)).re + (1 / z.val).re) := by
      exact Finset.sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (h₂ z)) (Nat.cast_nonneg _))
    _ ≤ _ := sum_le_hasSum F (fun z _ => mul_nonneg (Nat.cast_nonneg _) (add_nonneg (h₁ z) (h₂ z))) hfull

/-- A local upper bound for the logarithmic derivative of zeta, with the selected
    zero contributions kept on the left. -/
theorem zeta_pole_budget {s : ℂ} (hs : 1 < s.re) (F : Finset XiZero) :
    (-logDeriv riemannZeta s).re +
        ∑ z ∈ F, (analyticOrderNatAt riemannXi z.val : ℝ) * (1 / (s-z.val)).re ≤
      (1 / s).re + (1 / (s - 1)).re - Real.log Real.pi / 2 +
        (digamma (s / 2)).re / 2 + xiConst := by
  have h := congrArg Complex.re (logDeriv_riemannZeta_eq hs)
  simp only [Complex.sub_re, Complex.add_re, Complex.div_ofNat_re, Complex.ofReal_re] at h
  rw [Complex.neg_re, logDeriv_apply]
  linarith only [h, xi_pole_budget hs F]

end MertensZeroRegion

end

section

/-!
The classical de la Vallée Poussin positivity inequality, specialized to ζ.
The termwise argument follows `GoldbachZeroFree.logDerivative_three_nonneg`
in the Apache-2.0 `goldbach-proofs` repository, at revision 860e05d.
-/

namespace MertensZeta

open Complex

private noncomputable def term (σ t : ℝ) (n : ℕ) : ℝ :=
  (LSeries.term (fun m : ℕ => (ArithmeticFunction.vonMangoldt m : ℂ)) ⟨σ, t⟩ n).re

private theorem term_factor (σ t : ℝ) {n : ℕ} (hn : n ≠ 0) :
    term σ t n = ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) *
      ((n : ℂ) ^ (-(t : ℂ) * I)).re := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hnR : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hs : -(⟨σ, t⟩ : ℂ) = ((-σ : ℝ) : ℂ) + (-(t : ℂ) * I) := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  rw [term, LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg, hs,
    Complex.cpow_add _ _ hnC, ← Complex.ofReal_natCast, ← Complex.ofReal_cpow hnR,
    Complex.ofReal_natCast, ← mul_assoc, ← Complex.ofReal_mul]
  simp [Complex.mul_re]

private theorem positive_terms (σ t : ℝ) (n : ℕ) :
    0 ≤ 3 * term σ 0 n + 4 * term σ t n + term σ (2 * t) n := by
  by_cases hn : n = 0
  · subst n
    simp [term]
  let z := (n : ℂ) ^ (-(t : ℂ) * I)
  let w := ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ)
  have hz : ‖z‖ = 1 := by
    dsimp only [z]
    rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
    simp [Complex.mul_re]
  have hd : (n : ℂ) ^ (-((2 * t : ℝ) : ℂ) * I) = z ^ 2 := by
    rw [show -((2 * t : ℝ) : ℂ) * I = (2 : ℂ) * (-(t : ℂ) * I) by push_cast; ring]
    exact Complex.cpow_ofNat_mul (n : ℂ) 2 (-(t : ℂ) * I)
  have hnorm : z.re * z.re + z.im * z.im = 1 := by
    simpa [← Complex.sq_norm, hz] using (Complex.normSq_apply z).symm
  have hpoly : 0 ≤ 3 + 4 * z.re + (z ^ 2).re := by
    rw [pow_two, Complex.mul_re]
    nlinarith only [hnorm, sq_nonneg (1 + z.re)]
  have hw : 0 ≤ w := mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
  simp only [term_factor _ _ hn, hd, ofReal_zero, neg_zero, zero_mul, cpow_zero,
    one_re, mul_one]
  change 0 ≤ 3 * w + 4 * (w * z.re) + w * (z ^ 2).re
  calc
    0 ≤ w * (3 + 4 * z.re + (z ^ 2).re) := mul_nonneg hw hpoly
    _ = _ := by ring

private theorem sum_term {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    HasSum (term σ t) (-logDeriv riemannZeta (⟨σ, t⟩ : ℂ)).re := by
  have hs : 1 < (⟨σ, t⟩ : ℂ).re := hσ
  rw [logDeriv_apply, ← neg_div, ← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]
  exact Complex.hasSum_re (ArithmeticFunction.LSeriesSummable_vonMangoldt hs).hasSum

/-- Positivity of the weighted logarithmic derivatives at heights `0`, `t` and `2*t`. -/
theorem zeta_three_four_one {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (-logDeriv riemannZeta (⟨σ, 0⟩ : ℂ)).re +
      4 * (-logDeriv riemannZeta (⟨σ, t⟩ : ℂ)).re +
      (-logDeriv riemannZeta (⟨σ, 2 * t⟩ : ℂ)).re := by
  have h₀ := (sum_term hσ 0).mul_left 3
  have h₁ := (sum_term hσ t).mul_left 4
  have h₂ := sum_term hσ (2 * t)
  rw [← ((h₀.add h₁).add h₂).tsum_eq]
  exact tsum_nonneg (positive_terms σ t)

end MertensZeta

end

section

namespace MertensStechkin

open Complex SchoenfeldRH

private theorem real_digamma {a : ℝ} (ha : 1/2 < a) (h1 : a ≤ 1) :
    (digamma (a : ℂ)).re ≤ 1 - 1/a - Real.eulerMascheroniConstant := by
  let f (k : ℕ) := 1/((k:ℝ)+1) - 1/((k:ℝ)+a)
  have hsC := Complex.hasSum_re (P4.hasSum_digamma (w := (a:ℂ)) ha)
  have hs : HasSum f ((digamma (a:ℂ)).re + Real.eulerMascheroniConstant) := by
    convert hsC using 1
    · ext k
      rw [show 1/((k:ℂ)+1) - 1/((k:ℂ)+(a:ℂ)) = ((f k : ℝ):ℂ) by
        dsimp [f]; push_cast; rfl] <;> rfl
    · simp [digamma_one]
  have hneg (k : ℕ) : f k ≤ 0 := by
    have hk0 : 0 < (k:ℝ) + a := by have := k.cast_nonneg (α:=ℝ); linarith
    exact sub_nonpos.mpr (one_div_le_one_div_of_le hk0 (by linarith only [h1]))
  have hh := sum_le_hasSum ({0}:Finset ℕ) (f:=fun k => -f k) (fun k _ => neg_nonneg.mpr (hneg k)) hs.neg
  simp [f] at hh
  rw [one_div]
  linarith only [hh]

/-- At the real Fourier frequency the negative constant survives the Euler and
Hadamard estimates. This also bounds the differenced logarithmic derivative. -/
theorem difference_at_zero {σ τ κ : ℝ} (hs : 1 < σ) (hs₂ : σ ≤ 2)
    (ht : 1 < τ) (hk : 0 ≤ κ) :
    (-logDeriv riemannZeta (⟨σ,0⟩ : ℂ)).re - κ * (-logDeriv riemannZeta (⟨τ,0⟩ : ℂ)).re
      ≤ 1/(σ-1) - 1/5 := by
  have hpos₀ := MertensZeta.zeta_three_four_one ht 0
  simp only [mul_zero] at hpos₀
  have hpos : 0 ≤ (-logDeriv riemannZeta (⟨τ,0⟩ : ℂ)).re := by linarith only [hpos₀]
  have h := MertensZeroRegion.zeta_pole_budget (s := (σ:ℂ)) hs ∅
  have hg := real_digamma (a:=σ/2) (by linarith) (by linarith)
  have hpi : 1 ≤ Real.log Real.pi :=
    (Real.le_log_iff_exp_le Real.pi_pos).2 (Real.exp_one_lt_three.le.trans Real.pi_gt_three.le)
  have hrec (r : ℝ) : (1/(r:ℂ)).re = 1/r := by norm_cast
  rw [show (σ:ℂ)-1 = ((σ-1:ℝ):ℂ) by push_cast; rfl,
      show (σ:ℂ)/2 = ((σ/2:ℝ):ℂ) by push_cast; rfl,
      hrec σ, hrec (σ-1)] at h
  simp only [Finset.sum_empty, add_zero] at h
  have hid : 1/(σ/2) = 2/σ := by ring
  rw [hid] at hg
  rw [show 2/σ = 2*(1/σ) by ring] at hg
  change (-logDeriv riemannZeta (σ:ℂ)).re - κ * (-logDeriv riemannZeta (⟨τ,0⟩ : ℂ)).re ≤ _
  linarith only [h, hg, hpi, Real.one_half_lt_eulerMascheroniConstant,
    two_mul_xiConst_lt, mul_nonneg hk hpos]

end MertensStechkin

end

section

namespace MertensLowZero

open Complex SchoenfeldRH

private theorem deriv_reflect (s : ℂ) : deriv riemannXi (1-s) = -deriv riemannXi s := by
  have hd := (differentiable_riemannXi (1-s)).hasDerivAt.comp s
    ((hasDerivAt_const s (1 : ℂ)).sub (hasDerivAt_id s))
  have he : riemannXi ∘ (fun w : ℂ => 1 - w) = riemannXi := funext riemannXi_one_sub
  change HasDerivAt (riemannXi ∘ (fun w : ℂ => 1 - w)) _ s at hd
  rw [he] at hd
  have h := hd.deriv
  simp only [zero_sub, mul_neg, mul_one] at h
  rw [h, neg_neg]

/-- A centered, second-order pole sum. Subtraction at reflected points cancels the
    regularizing terms before any summation or rearrangement of zeros. -/
theorem centered_moment (a : ℝ) (ha : 0 < a)
    (hs : riemannXi (1/2 + (a : ℂ)) ≠ 0) :
    HasSum (fun z : {w : ℂ // riemannXi w = 0} =>
      (analyticOrderNatAt riemannXi z.val : ℂ) / ((a : ℂ)^2 - (z.val - 1/2)^2))
      ((deriv riemannXi (1/2 + (a : ℂ)) / riemannXi (1/2 + (a : ℂ))) / (a : ℂ)) := by
  let s : ℂ := 1/2 + (a : ℂ)
  have hh : riemannXi s ≠ 0 := hs
  have hr : riemannXi (1-s) ≠ 0 := by rwa [riemannXi_one_sub]
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have H := ((hasSum_hadamard_riemannXi hh).sub
    (hasSum_hadamard_riemannXi hr)).div_const (2*(a : ℂ))
  convert H using 1
  · funext z
    have h1 : s - z.val ≠ 0 := sub_ne_zero.mpr (fun h => hh (h ▸ z.property))
    have h2 : 1-s-z.val ≠ 0 := sub_ne_zero.mpr (fun h => hr (h ▸ z.property))
    have hz : z.val ≠ 0 := riemannXi_zero_ne_zero z.property
    have he : (a : ℂ)^2 - (z.val - 1/2)^2 = -((s-z.val)*(1-s-z.val)) := by dsimp [s]; ring
    rw [he]
    field_simp [h1,h2,hz,ha']
    dsimp [s]
    ring
  · rw [riemannXi_one_sub, deriv_reflect, neg_div]
    dsimp [s]
    ring

end MertensLowZero

end

section

namespace MertensLowZero

open SchoenfeldRH Complex

abbrev XiZeros := {z : ℂ // riemannXi z = 0}

noncomputable def gapKernel (z : ℂ) : ℝ :=
  (1 / ((0.25 : ℂ) - (z-1/2)^2) - 1 / ((90.25 : ℂ) - (z-1/2)^2)).re

/-- The difference of two regularized moments of all zeros has this exact value. -/
theorem gap_sum :
    HasSum (fun z : XiZeros => (analyticOrderNatAt riemannXi z.1 : ℝ) * gapKernel z.1)
      (2 * xiConst - (deriv riemannXi (10 : ℂ) / riemannXi 10).re / 9.5) := by
  have h1 : riemannXi 1 ≠ 0 := by rw [riemannXi_one]; norm_num
  have h10 : riemannXi (10 : ℂ) ≠ 0 := by
    intro h
    have hh := (riemannXi_zero_re_mem h).2
    norm_num at hh
  have A : HasSum (fun z : XiZeros => (analyticOrderNatAt riemannXi z.1 : ℂ) /
      ((0.25 : ℂ) - (z.1-1/2)^2)) (2 * (xiConst : ℂ)) := by
    convert centered_moment (1/2) (by norm_num) (by norm_num; exact h1) using 1
    · funext z; norm_num
    · norm_num [deriv_div_riemannXi_one]; ring
  have B : HasSum (fun z : XiZeros => (analyticOrderNatAt riemannXi z.1 : ℂ) /
      ((90.25 : ℂ) - (z.1-1/2)^2)) ((deriv riemannXi 10 / riemannXi 10) / (9.5 : ℝ)) := by
    convert centered_moment 9.5 (by norm_num) (by norm_num; exact h10) using 1
    · funext z; norm_num
    · norm_num
  convert Complex.hasSum_re (A.sub B) using 1
  · funext z
    simp only [gapKernel, div_eq_mul_inv, one_mul, Complex.sub_re, Complex.mul_re,
      Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, mul_sub]
  · rw [Complex.sub_re, Complex.div_ofReal]
    simp


end MertensLowZero

end

section

section

namespace LowZeroKernelNumerics

/-- Real part of the two resolvents used in the difference of xi kernels. -/
theorem real_inv_product (A B c : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ((⟨A, c⟩ : ℂ)⁻¹ * (⟨B, c⟩ : ℂ)⁻¹).re =
      (A * B - c ^ 2) / ((A ^ 2 + c ^ 2) * (B ^ 2 + c ^ 2)) := by
  have hAc : 0 < A ^ 2 + c ^ 2 := by positivity
  have hBc : 0 < B ^ 2 + c ^ 2 := by positivity
  simp only [Complex.mul_re, Complex.inv_re, Complex.inv_im, Complex.normSq_apply]
  simp only [← sq]
  field_simp

/-- A positive lower bound, uniform in the height, with a rational constant. -/
theorem rational_lower {A B c : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hAB : 129 * c ^ 2 ≤ A * B) (hAc : 39 * c ^ 2 ≤ A ^ 2)
    (hBc : 360 * c ^ 2 ≤ B ^ 2) :
    (0.964 : ℝ) / (A * B) ≤ ((⟨A, c⟩ : ℂ)⁻¹ * (⟨B, c⟩ : ℂ)⁻¹).re := by
  rw [real_inv_product A B c hA hB]
  have posAB := mul_pos hA hB
  have posD : 0 < (A ^ 2 + c ^ 2) * (B ^ 2 + c ^ 2) := by positivity
  apply (div_le_div_iff₀ posAB posD).2
  have huu : A ^ 2 + c ^ 2 ≤ 40 / 39 * A ^ 2 := by linarith only [hAc]
  have hvv : B ^ 2 + c ^ 2 ≤ 361 / 360 * B ^ 2 := by linarith only [hBc]
  have hd := mul_le_mul huu hvv (by positivity) (by positivity)
  have hn : (128 / 129 : ℝ) * (A * B) ≤ A * B - c ^ 2 := by linarith only [hAB]
  calc
    (0.964 : ℝ) * ((A ^ 2 + c ^ 2) * (B ^ 2 + c ^ 2)) ≤ _ :=
      mul_le_mul_of_nonneg_left hd (by norm_num)
    _ = (0.964 * (40 / 39) * (361 / 360) : ℝ) * (A * B) ^ 2 := by ring
    _ ≤ (128 / 129 : ℝ) * (A * B) ^ 2 :=
      mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
    _ = ((128 / 129 : ℝ) * (A * B)) * (A * B) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hn posAB.le

/-- For a zero with squared height above 39 the kernel is positive.
At height at most 14 a quartet contributes more than 0.00617. -/
theorem two_point_kernel (g u : ℝ) (hg : 39 < g ^ 2) (hu : u ^ 2 ≤ 1 / 4) :
    let y := g ^ 2
    let A := y + 1 / 4 - u ^ 2
    let B := y + 90.25 - u ^ 2
    let c := 2 * g * u
    let K := 90 * ((⟨A, c⟩ : ℂ)⁻¹ * (⟨B, c⟩ : ℂ)⁻¹).re
    0 < K ∧ (y ≤ 196 → (0.00617 : ℝ) / 4 < K) := by
  intro y A B c K
  have hy : 39 < y := hg
  have hlA : y ≤ A := by dsimp [A]; linarith only [hu]
  have hlB : y + 90 ≤ B := by dsimp [B]; linarith only [hu]
  have hpA : 0 < A := by linarith only [hlA, hy]
  have hpB : 0 < B := by linarith only [hlB, hy]
  have hc : c ^ 2 ≤ y := by
    dsimp [c, y]
    nlinarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg g)]
  have hab : 129 * c ^ 2 ≤ A * B := by
    have := mul_le_mul_of_nonneg_right (show (129 : ℝ) ≤ B by linarith only [hlB, hy]) hpA.le
    nlinarith only [this, hc, hlA]
  have hac : 39 * c ^ 2 ≤ A ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_right (hy.le.trans hlA) hpA.le, hc, hlA]
  have hbc : 360 * c ^ 2 ≤ B ^ 2 := by
    have hs := pow_le_pow_left₀ (show 0 ≤ y + 90 by linarith only [hy]) hlB 2
    nlinarith only [hs, sq_nonneg (y - 90), hc]
  have h := rational_lower hpA hpB hab hac hbc
  have hb : 90 * ((0.964 : ℝ) / (A * B)) ≤ K := by
    exact mul_le_mul_of_nonneg_left h (by norm_num)
  refine ⟨lt_of_lt_of_le (by positivity) hb, ?_⟩
  intro h196
  have huA : A ≤ 196.25 := by dsimp [A]; linarith only [h196, sq_nonneg u]
  have huB : B ≤ 286.25 := by dsimp [B]; linarith only [h196, sq_nonneg u]
  have huAB := mul_le_mul huA huB hpB.le (by norm_num)
  calc
    (0.00617 : ℝ) / 4 < 90 * (0.964 / (196.25 * 286.25)) := by norm_num
    _ ≤ 90 * (0.964 / (A * B)) := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by norm_num) (mul_pos hpA hpB) huAB) (by norm_num)
    _ ≤ K := hb

/-- The difference of the two real xi kernels, in their complex-coordinate form. -/
theorem complex_kernel (s : ℂ) (hu : (s.re - 1/2)^2 ≤ 1/4) (hg : 39 < s.im^2) :
    let D := ((1:ℂ)/((0.25:ℂ)-(s-1/2)^2) - (1:ℂ)/((90.25:ℂ)-(s-1/2)^2)).re
    0 < D ∧ (s.im^2 ≤ 196 → (0.00617:ℝ)/4 < D) := by
  let u := 1/2 - s.re
  let A := s.im^2 + 1/4 - u^2
  let B := s.im^2 + 90.25 - u^2
  let c := 2 * s.im * u
  let z : ℂ := ⟨A, c⟩
  let w : ℂ := ⟨B, c⟩
  have hu' : u^2 ≤ 1/4 := by dsimp [u]; nlinarith only [hu]
  have hz : z ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    change A = 0 at hh
    dsimp [A] at hh
    linarith only [hg, hu', hh]
  have hw : w ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    change B = 0 at hh
    dsimp [B] at hh
    linarith only [hg, hu', hh]
  have heqz : (0.25:ℂ)-(s-1/2)^2=z := by
    apply Complex.ext <;>
      norm_num [z,A,c,u, pow_two, Complex.mul_re, Complex.mul_im] <;> ring
  have heqw : (90.25:ℂ)-(s-1/2)^2=w := by
    apply Complex.ext <;>
      norm_num [w,B,c,u, pow_two, Complex.mul_re, Complex.mul_im] <;> ring
  have hdiff : w-z=90 := by
    apply Complex.ext <;> norm_num [w,z,A,B] <;> ring
  have hid : 1/z - 1/w = (90:ℂ) * (z⁻¹*w⁻¹) := by
    rw [div_sub_div _ _ hz hw, one_mul, mul_one, hdiff, div_eq_mul_inv, mul_inv_rev]
    ring
  have hre : (1/z - 1/w).re = 90 * (z⁻¹*w⁻¹).re := by rw [hid]; norm_num [Complex.mul_re]
  dsimp only
  rw [heqz,heqw,hre]
  exact two_point_kernel s.im u hg hu'

end LowZeroKernelNumerics

end
end

section

namespace MertensLowZero

open Complex SchoenfeldRH

private theorem xi_of_critical (s : ℂ) (h₀ : 0 < s.re) (h₁ : s.re < 1)
    (h : riemannZeta s = 0) : riemannXi s = 0 := by
  have h0 : s ≠ 0 := by rintro rfl; simp at h₀
  have h1 : s ≠ 1 := by rintro rfl; simp at h₁
  rw [riemannZeta_def_of_ne_zero h0] at h
  have hΛ := (div_eq_zero_iff.mp h).resolve_right (Gammaℝ_ne_zero_of_re_pos h₀)
  rw [riemannXi_eq_mul_completedRiemannZeta h0 h1, hΛ, mul_zero, zero_div]

private theorem normalized_re (z : XiZeros) : (z.1.re - 1/2)^2 ≤ 1/4 := by
  obtain ⟨ha,hb⟩ := riemannXi_zero_re_mem z.2
  nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hb.le)]

/-- Every nontrivial zeta zero of ordinate at most 14 in magnitude is on the
    critical line. The proof uses two unconditional real evaluations of xi. -/
theorem re_eq_half_of_im_sq_le_196_of_gap
    (small : 2 * xiConst - (deriv riemannXi (10 : ℂ) / riemannXi 10).re / 9.5 < 0.00617)
    {s : ℂ} (h₀ : 0 < s.re) (h₁ : s.re < 1)
    (hz : riemannZeta s = 0) (hy : s.im^2 ≤ 196) : s.re = 1/2 := by
  classical
  by_contra hoff
  have hξ := xi_of_critical s h₀ h₁ hz
  have hξc : riemannXi (starRingEnd ℂ s) = 0 := by
    apply xi_of_critical _ (by simpa using h₀) (by simpa using h₁)
    rw [riemannZeta_conj, hz, map_zero]
  let a : XiZeros := ⟨s, hξ⟩
  let b : XiZeros := ⟨starRingEnd ℂ s, hξc⟩
  let c : XiZeros := ⟨1-s, by rw [riemannXi_one_sub, hξ]⟩
  let d : XiZeros := ⟨1-starRingEnd ℂ s, by rw [riemannXi_one_sub, hξc]⟩
  have hn : s.im ≠ 0 := by
    intro h
    have := xi_im_sq_gt_39 hξ
    rw [h] at this; norm_num at this
  have hdistinct : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
    repeat' constructor
    all_goals
      intro h
      have hr := congrArg (fun z : XiZeros => z.1.re) h
      have hi := congrArg (fun z : XiZeros => z.1.im) h
      dsimp [a,b,c,d] at hr hi
      first | exact hn (by linarith only [hi]) | exact hoff (by linarith only [hr])
  obtain ⟨hab,hac,had,hbc,hbd,hcd⟩ := hdistinct
  let F : Finset XiZeros := {a,b,c,d}
  have hpos (z : XiZeros) : 0 < gapKernel z.1 :=
    (LowZeroKernelNumerics.complex_kernel z.1 (normalized_re z) (xi_im_sq_gt_39 z.2)).1
  have hcap (z : XiZeros) (hzF : z ∈ F) : z.val.im^2 ≤ 196 := by
    simp [F] at hzF
    rcases hzF with rfl | rfl | rfl | rfl <;> simpa [a,b,c,d] using hy
  have lower : ∑ z ∈ F, (0.00617 : ℝ)/4 ≤
      ∑ z ∈ F, (analyticOrderNatAt riemannXi z.1 : ℝ) * gapKernel z.1 := by
    apply Finset.sum_le_sum
    intro z hzF
    apply le_trans ((LowZeroKernelNumerics.complex_kernel z.1
      (normalized_re z) (xi_im_sq_gt_39 z.2)).2 (hcap z hzF)).le
    exact le_mul_of_one_le_left (hpos z).le (by exact_mod_cast mult_pos z)
  have upper := sum_le_hasSum F (f := fun z : XiZeros =>
      (analyticOrderNatAt riemannXi z.1 : ℝ) * gapKernel z.1)
    (fun z _ => mul_nonneg (Nat.cast_nonneg _) (hpos z).le) gap_sum
  have hcalc : ∑ z ∈ F, (0.00617 : ℝ)/4 = 0.00617 := by
    simp [F,hab,hac,had,hbc,hbd,hcd]; norm_num
  rw [hcalc] at lower
  linarith only [lower.trans upper, small]

end MertensLowZero

end

section

namespace MertensLowZero

open Real Finset Filter
open scoped Topology
namespace RealMoments

/- Harmonic trapezoid enclosure adapted from SmallRangeInputs.MertensGamma,
   Conjectures.Goldbach.MertensSmallRangeCert (Severin189, PR 4835).
   Only the elementary enclosure is needed; truncation at 32 suffices here. -/
private noncomputable def lower (n : ℕ) : ℝ :=
  (harmonic n : ℝ) - Real.log n - (1 / 2) / n

private noncomputable def upper (n : ℕ) : ℝ :=
  lower n + (1 / 8) * ((1 : ℝ) / n) ^ 2

private lemma log_trapezoid (x : ℝ) (hx : 0 < x) :
    (1 / 2) / x + (1 / 2) / (x+1) - (1 / 8) * ((1/x)^2 - (1/(x+1))^2) ≤
      Real.log ((x+1)/x) ∧
    Real.log ((x+1)/x) ≤ (1 / 2) / x + (1 / 2) / (x+1) := by
  let t : ℝ := 1/(2*x+1)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hs : t < 1 := (div_lt_one (by positivity : 0 < 2*x+1)).2 (by linarith)
  have hid : (1+t)/(1-t) = (x+1)/x := by dsimp [t]; field_simp; ring
  have hL := Real.sum_range_le_log_div ht hs 1
  have hU := Real.log_div_le_sum_range_add ht hs 0
  rw [hid] at hL hU
  simp at hL hU
  have htpos : 0 < 1-t^2 := by nlinarith [mul_pos (sub_pos.mpr hs) (show 0 < 1+t by linarith)]
  have hid' : t/(1-t^2) = ((1/2)/x + (1/2)/(x+1))/2 := by
    apply (div_eq_iff htpos.ne').2
    dsimp [t]
    field_simp
    ring
  constructor
  · apply le_trans (b := 2*t)
    · dsimp [t]
      field_simp
      nlinarith
    · linarith only [hL]
  · rw [hid'] at hU
    linarith only [hU]

private lemma steps (n : ℕ) (hn : 0 < n) :
    lower n ≤ lower (n+1) ∧ upper (n+1) ≤ upper n := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  obtain ⟨h₁,h₂⟩ := log_trapezoid (n : ℝ) hnR
  rw [Real.log_div (by positivity) hnR.ne'] at h₁ h₂
  simp only [upper, lower, harmonic_succ]
  push_cast
  simp only [div_eq_mul_inv] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁,h₂]

theorem enclosure (N : ℕ) (hN : 0 < N) :
    lower N ≤ Real.eulerMascheroniConstant ∧ Real.eulerMascheroniConstant ≤ upper N := by
  have hL : Tendsto lower atTop (𝓝 Real.eulerMascheroniConstant) := by
    change Tendsto (fun n : ℕ => (harmonic n : ℝ) - Real.log n - (1/2)/n) _ _
    simpa only [sub_zero] using Real.tendsto_harmonic_sub_log.sub
      (tendsto_const_div_atTop_nhds_zero_nat (1/2 : ℝ))
  have hU : Tendsto upper atTop (𝓝 Real.eulerMascheroniConstant) := by
    change Tendsto (fun n : ℕ => lower n + 1/8*((1:ℝ)/n)^2) _ _
    simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] using hL.add ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2 |>.const_mul (1/8 : ℝ))
  have hb : ∀ k, N ≤ k → lower N ≤ lower k ∧ upper k ≤ upper N := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact ⟨le_rfl,le_rfl⟩
    | succ k hk ih =>
      have h := steps k (hN.trans_le hk)
      exact ⟨ih.1.trans h.1, h.2.trans ih.2⟩
  constructor
  · apply ge_of_tendsto hL
    filter_upwards [eventually_ge_atTop N] with k hk using (hb k hk).1
  · apply le_of_tendsto hU
    filter_upwards [eventually_ge_atTop N] with k hk using (hb k hk).2

private theorem gamma_hi : eulerMascheroniConstant < 0.57726 := by
  have he := (enclosure 32 (by decide)).2
  have hr : harmonic 32 ≤ (4058496 / 1000000 : ℚ) := by rw [harmonic]; decide +kernel
  have hh := (Rat.cast_le (K := ℝ)).2 hr
  push_cast at hh
  have hl : log (32 : ℝ) = 5 * log 2 := by
    rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]; norm_num
  norm_num only [lower, upper, Nat.cast_ofNat] at he
  rw [hl] at he
  linarith only [he, hh, Real.log_two_gt_d9]

private theorem log_pi_lo : (1.14467 : ℝ) < log π := by
  have h1 : (1 - 1/(102/100:ℝ)) ≤ Real.log (102/100) := by
    simpa using Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 102/100 by norm_num)
  have h2 : (2:ℝ)^33 * (102/100) ≤ Real.pi ^ 20 :=
    (by norm_num : (2:ℝ)^33 * (102/100) ≤ (3.1415:ℝ)^20).trans
      (pow_le_pow_left₀ (by norm_num) Real.pi_gt_d4.le 20)
  have h3 := Real.log_le_log (by positivity) h2
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h3
  push_cast at h3
  linarith only [h1,h3,Real.log_two_gt_d9]

private theorem log_pi_hi : log π < (1.145 : ℝ) := by
  have h1 := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1022/1000 by norm_num)
  have h2 : Real.pi ^ 20 ≤ (2:ℝ)^33 * (1022/1000) :=
    (pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d4.le 20).trans (by norm_num)
  have h3 := Real.log_le_log (by positivity) h2
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h3
  push_cast at h3
  linarith only [h1,h3,Real.log_two_lt_d9]

open ArithmeticFunction in
private theorem zeta10_lo : -(0.00075 : ℝ) ≤ (deriv riemannZeta 10 / riemannZeta 10).re := by
  have h10 : 1 < (10 : ℂ).re := by norm_num
  have h := LSeriesSummable_vonMangoldt h10
  have hh := Complex.hasSum_re h.hasSum
  change HasSum _ ((LSeries (fun n : ℕ => (vonMangoldt n : ℂ)) 10).re) at hh
  rw [LSeries_vonMangoldt_eq_deriv_riemannZeta_div h10, neg_div, Complex.neg_re] at hh
  let f (n : ℕ) : ℝ := vonMangoldt n / (n : ℝ)^10
  have hR : HasSum f (-(deriv riemannZeta 10 / riemannZeta 10).re) := by
    convert hh using 1
    funext n
    rw [LSeries.term_of_ne_zero' (by norm_num : (10:ℂ) ≠ 0)]
    change _ = ((vonMangoldt n : ℂ) / (n:ℂ)^((10:ℕ):ℂ)).re
    rw [Complex.cpow_natCast]
    have e : ((f n : ℝ) : ℂ) = (vonMangoldt n : ℂ) / (n:ℂ)^(10:ℕ) := by simp [f]
    exact congrArg Complex.re e
  let g (n : ℕ) : ℝ := ((1/(5:ℝ)^7) * (1/(n:ℝ)^2) +
    (if n=2 then 0.7/(2:ℝ)^10 else 0)) + (if n=3 then 2/(3:ℝ)^10 else 0) +
    (if n=4 then 4/(4:ℝ)^10 else 0)
  have hg := (((hasSum_zeta_two.mul_left (1/(5:ℝ)^7)).add
    (hasSum_ite_eq (2:ℕ) (0.7/(2:ℝ)^10))).add (hasSum_ite_eq (3:ℕ) (2/(3:ℝ)^10))).add
    (hasSum_ite_eq (4:ℕ) (4/(4:ℝ)^10))
  have hpoint (n : ℕ) : f n ≤ g n := by
    have hΛ := vonMangoldt_le_log (n:=n)
    by_cases ha : n ≤ 4
    · interval_cases n <;> norm_num [f,g,vonMangoldt_apply_prime Nat.prime_two] at * <;>
        first | linarith only [Real.log_two_lt_d9]
              | linarith only [hΛ, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
              | linarith only [hΛ, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
    have hn : (5:ℝ) ≤ n := by exact_mod_cast (show 5 ≤ n by omega)
    have hp : 0 < (n:ℝ) := by linarith
    have hΛn : vonMangoldt n ≤ n := by linarith [Real.log_le_sub_one_of_pos hp]
    simp only [g, if_neg (show n ≠ 2 by omega), if_neg (show n ≠ 3 by omega),
      if_neg (show n ≠ 4 by omega), add_zero]
    unfold f
    calc
      _ ≤ (n:ℝ) / (n:ℝ)^10 := div_le_div_of_nonneg_right hΛn (by positivity)
      _ = (1/(n:ℝ)^7) * (1/(n:ℝ)^2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_left₀ (by norm_num) hn 7)) (by positivity)
  have hg' : HasSum g ((1/(5:ℝ)^7)*(π^2/6) + 0.7/(2:ℝ)^10 + 2/(3:ℝ)^10 + 4/(4:ℝ)^10) := hg
  have hh' := hR.summable.tsum_le_tsum hpoint hg'.summable
  rw [hR.tsum_eq,hg'.tsum_eq] at hh'
  have hπ : π^2 ≤ (3.1416:ℝ)^2 := pow_le_pow_left₀ pi_pos.le Real.pi_lt_d4.le 2
  linarith only [hh',hπ]

end RealMoments

theorem twice_xiConst_strong_lt : 2 * SchoenfeldRH.xiConst < 0.0463 := by
  have h4 : log (4 * π) = 2 * log 2 + log π := by
    rw [Real.log_mul (by norm_num) Real.pi_pos.ne', show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  unfold SchoenfeldRH.xiConst
  linarith only [RealMoments.gamma_hi, RealMoments.log_pi_lo, Real.log_two_gt_d9, h4]

theorem twice_xiConst_lt : 2 * SchoenfeldRH.xiConst < 0.046716 :=
  twice_xiConst_strong_lt.trans (by norm_num)

theorem xi10_strong_gt : (0.0411:ℝ) <
    (deriv Complex.riemannXi (10:ℂ) / Complex.riemannXi 10).re / (9.5:ℝ) := by
  have h := congrArg Complex.re (SchoenfeldRH.logDeriv_riemannZeta_eq
    (s:=10) (by norm_num))
  have hψ : Complex.digamma 5 = ((25/12 : ℝ) - Real.eulerMascheroniConstant : ℂ) := by
    convert Complex.digamma_nat_add_one 4 using 1 <;>
      norm_num [harmonic,Finset.sum_range_succ]
  norm_num [hψ, Complex.sub_re, Complex.add_re, Complex.div_ofNat_re] at h
  apply (lt_div_iff₀ (by norm_num : (0:ℝ) < 9.5)).2
  have hxi : (deriv Complex.riemannXi 10 / Complex.riemannXi 10).re =
      (deriv riemannZeta 10 / riemannZeta 10).re + 1/10 + 1/9 - Real.log Real.pi/2 +
      (25/12 - Real.eulerMascheroniConstant)/2 := by linarith only [h]
  rw [hxi]
  linarith only [RealMoments.gamma_hi, RealMoments.log_pi_hi, RealMoments.zeta10_lo]

theorem xi10_gt : (0.04065:ℝ) <
    (deriv Complex.riemannXi (10:ℂ) / Complex.riemannXi 10).re / (9.5:ℝ) :=
  (by norm_num : (0.04065 : ℝ) < 0.0411).trans xi10_strong_gt

end MertensLowZero

end

section

namespace MertensLowZero

/-- Every nontrivial zeta zero with |Im s| ≤ 14 is on the critical line. -/
theorem re_eq_half_of_im_sq_le_196 {s : ℂ} (h₀ : 0 < s.re) (h₁ : s.re < 1)
    (hz : riemannZeta s = 0) (hy : s.im^2 ≤ 196) : s.re = 1/2 := by
  apply re_eq_half_of_im_sq_le_196_of_gap _ h₀ h₁ hz hy
  linarith only [twice_xiConst_lt, xi10_gt]

end MertensLowZero

end

section

namespace MertensStechkin

open Complex SchoenfeldRH

/-- A numerically specified classical zero-free region for all nontrivial zeros.
Finite low ordinates use the separately proved height-14 result. -/
theorem zeta_region_ten {z : ℂ} (h0 : 0 < z.re) (h1 : z.re < 1)
    (hz : riemannZeta z = 0) :
    z.re ≤ 1-1/(10*Real.log (|z.im|+2)) := by
  have he := (XiZetaOrder.zero_iff riemannXi
    (fun _ a b => riemannXi_eq_mul_completedRiemannZeta a b) z ⟨h0,h1⟩).mp hz
  have hl : 1/2 ≤ Real.log (|z.im|+2) := by
    have h := Real.log_le_log (by norm_num : (0:ℝ)<2)
      (show 2 ≤ |z.im|+2 by linarith [abs_nonneg z.im])
    linarith [Real.log_two_gt_d9]
  have hsmall : (1/2:ℝ) ≤ 1-1/(10*Real.log (|z.im|+2)) := by
    have h' : 1/(10*Real.log (|z.im|+2)) ≤ 1/2 := by
      apply (div_le_iff₀ (by linarith : 0<10*Real.log (|z.im|+2))).2
      linarith
    linarith
  by_cases hb : z.re ≤ 1/2
  · exact hb.trans hsmall
  have ht : 14 ≤ |z.im| := by
    by_contra! hh
    have hsq := pow_le_pow_left₀ (abs_nonneg z.im) hh.le 2
    rw [sq_abs] at hsq
    have hb' := MertensLowZero.re_eq_half_of_im_sq_le_196 h0 h1 hz
      (by norm_num at hsq; linarith)
    exact hb hb'.le
  have near := degree_four_region (ρ := z) (fun {s} hs hs' => by
      have hsmall' := difference_at_zero hs (le_trans hs' (by norm_num))
        (shift_id hs).1 weight_pos.le
      exact hsmall') (fun {s y} hs hs' hy => by
        have hshift := shift_id hs
        have hτ : shift s ≤ 3 := by
          by_contra! hn
          have hsq := pow_le_pow_left₀ (by linarith : 0 ≤ s) hs' 2
          nlinarith only [hsq,hshift.2.1, mul_nonneg (sub_nonneg.mpr hn.le)
            (show 0 ≤ shift s+2 by linarith [hshift.1])]
        exact completion_difference hs.le (le_trans hs' (by norm_num)) hshift.1.le hτ
          weight_pos.le weight_bounds.2 hy) he (lt_of_not_ge hb) ht
  have ht0 : 0 < |z.im| := by linarith
  have hlog : 0 < Real.log |z.im| := Real.log_pos (by linarith)
  have hinc := Real.log_le_log ht0 (show |z.im| ≤ |z.im|+2 by linarith)
  exact near.trans (sub_le_sub_left
    (div_le_div_of_nonneg_left zero_le_one (by positivity : 0<10*Real.log |z.im|)
      (mul_le_mul_of_nonneg_left hinc (by norm_num))) 1)
end MertensStechkin
end

section

namespace MertensWeightedSecant
open Real

def StrongRegion : Prop := ∀ z : ℂ, 0 < z.re → z.re < 1 → riemannZeta z = 0 →
  z.re ≤ 1-1/(10*log (|z.im|+2))

theorem normalized_area (region : StrongRegion) (x : ℝ) (hx : 0 < x) (hL : 2999 ≤ log x) :
    |MertensHighPsi.integratedPsi x-x^2/2| ≤ x^2*((3000/log x)^4*1.754e-12+1e-26) := by
  apply integrated_from_shell_mass hx hL
  · intro z a b c
    linarith only [zero_height_four z ⟨a,b,c⟩]
  · intro Z hZ
    have hcrit (z : ℂ) (hz : z∈Z) : 0 < z.re ∧ z.re < 1 ∧ riemannZeta z = 0 := by
      obtain ⟨a,b,_,c⟩ := (hZ z).mp hz
      exact ⟨a,b,c⟩
    have hstrip (z : ℂ) (hz : z ∈ Z) := region z (hcrit z hz).1 (hcrit z hz).2.1 (hcrit z hz).2.2
    exact (weighted_spectrum hx hL Z hcrit (fun z hz => ((hZ z).mp hz).2.2.1) hstrip).1

theorem lower_psi (region : StrongRegion) {x : ℝ} (hx : 0 < x) (hL : 3000 ≤ log x) :
    x-Chebyshev.psi x ≤ 2.7e-6*x :=
  lower_psi_of_normalized_area (normalized_area region) hx hL

theorem normalized_area_unconditional (x : ℝ) (hx : 0 < x) (hL : 2999 ≤ log x) :
    |MertensHighPsi.integratedPsi x-x^2/2| ≤ x^2*((3000/log x)^4*1.754e-12+1e-26) :=
  normalized_area (fun _ => MertensStechkin.zeta_region_ten) x hx hL

theorem lower_psi_unconditional {x : ℝ} (hx : 0 < x) (hL : 3000 ≤ log x) :
    x-Chebyshev.psi x ≤ 2.7e-6*x :=
  lower_psi_of_normalized_area normalized_area_unconditional hx hL

end MertensWeightedSecant

end

section

namespace OrdinateDigamma
open Filter Topology Finset Real

noncomputable def term (a b : ℝ) (k : ℕ) :=
  1 / ((k:ℝ)+1) - ((k:ℝ)+a) / (((k:ℝ)+a)^2+b^2)

private theorem tail {a b K : ℝ} {k : ℕ} (hk : 0 < (k:ℝ))
    (ha : 1 ≤ a) (ha' : a ≤ 2) (hK : 0 ≤ K) (hb : b^2 ≤ K*k) :
    term a b k ≤ (K+1)/k - (K+1)/((k:ℝ)+1) := by
  let X : ℝ := (k:ℝ)+a
  have hX : 0 < X := by dsimp [X]; linarith
  have hkX : (k:ℝ) ≤ X := by dsimp [X]; linarith
  have hnum : (a-1)*X+b^2 ≤ (K+1)*X := by
    linarith only [mul_le_mul_of_nonneg_right (show a-1 ≤ 1 by linarith) hX.le,
      hb, mul_le_mul_of_nonneg_left hkX hK]
  have hD : 0 < X^2+b^2 := by positivity
  have hkp : 0 < (k:ℝ)+1 := by positivity
  calc
    _ = ((a-1)*X+b^2)/(((k:ℝ)+1)*(X^2+b^2)) := by
      change 1/((k:ℝ)+1) - X/(X^2+b^2) = _
      field_simp [hD.ne',hkp.ne']
      dsimp [X]
      ring
    _ ≤ ((K+1)*X)/(((k:ℝ)+1)*(X^2+b^2)) := by gcongr
    _ ≤ ((K+1)*X)/(((k:ℝ)+1)*X^2) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      gcongr; exact le_add_of_nonneg_right (sq_nonneg _)
    _ = (K+1)/(((k:ℝ)+1)*X) := by field_simp
    _ ≤ (K+1)/(((k:ℝ)+1)*k) := by
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hkX hkp.le)
    _ = _ := by field_simp; ring

/-- The real parts of the Gauss series have harmonic initial mass and telescoping tail. -/
theorem gauss_real_le {a b y : ℝ} (ha : 1 ≤ a) (ha' : a ≤ 2)
    (hy : HasSum (term a b) y) :
    y ≤ Real.log (|b|+2) + 3 := by
  let N : ℕ := ⌈|b|⌉₊+1
  have hN : 1 ≤ N := Nat.le_add_left _ _
  have hNr : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : 0 < (N:ℝ) := by linarith
  have hbN : |b| ≤ (N:ℝ) := by
    dsimp [N]; push_cast; linarith [Nat.le_ceil |b|]
  have hNtop : (N:ℝ) ≤ |b|+2 := by
    dsimp [N]; push_cast; linarith [Nat.ceil_lt_add_one (abs_nonneg b)]
  have hhead : ∑ k ∈ range N, term a b k ≤ ((harmonic N : ℚ):ℝ) := by
    rw [harmonic]
    push_cast
    apply sum_le_sum
    intro k _
    unfold term
    rw [one_div]
    have hka : 0 ≤ (k:ℝ)+a := by positivity
    have hq := div_nonneg hka (by positivity : 0 ≤ ((k:ℝ)+a)^2+b^2)
    linarith only [hq]
  have hpart (k : ℕ) (hk : N ≤ k) :
      ∑ j ∈ range k, term a b j ≤ ((harmonic N:ℚ):ℝ)+(N+1)/(N:ℝ)-(N+1)/(k:ℝ) := by
    induction k, hk using Nat.le_induction with
    | base => simpa using hhead
    | succ k hk ih =>
      have hNk : (N:ℝ) ≤ k := by exact_mod_cast hk
      have hb : b^2 ≤ (N:ℝ)*k := by
        calc
          _ = |b| * |b| := by rw [← sq_abs b, pow_two]
          _ ≤ _ := mul_le_mul hbN (hbN.trans hNk) (abs_nonneg _) hNpos.le
      have hs := tail (lt_of_lt_of_le hNpos hNk) ha ha' hNpos.le hb
      rw [sum_range_succ]
      push_cast
      linarith only [ih,hs]
  have hlim : y ≤ ((harmonic N:ℚ):ℝ)+(N+1)/(N:ℝ) := by
    apply le_of_tendsto hy.tendsto_sum_nat
    filter_upwards [eventually_ge_atTop N] with k hk
    exact (hpart k hk).trans (sub_le_self _ (by positivity))
  have hrat : ((N:ℝ)+1)/N ≤ 2 := (div_le_iff₀ hNpos).2 (by linarith)
  have hg := harmonic_le_one_add_log N
  have hnlog := Real.log_le_log hNpos hNtop
  linarith only [hlim, hrat,hg,hnlog]

/-- The series at a single shifted argument suffices, including the boundary Re z = 1/2. -/
theorem digamma_le_of_series {z : ℂ} (hz : 0 < z.re) (hz' : z.re ≤ 1)
    (hs : HasSum (fun k : ℕ => 1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + (z+1)))
      (Complex.digamma (z+1) - Complex.digamma 1)) :
    (Complex.digamma z).re ≤ Real.log (|z.im|+2)+3 := by
  let u := z+1
  have ha : 1 ≤ u.re := by simp [u]; linarith
  have ha' : u.re ≤ 2 := by change (z+1).re ≤ _; simp; linarith
  have hT : HasSum (term u.re u.im) ((Complex.digamma u - Complex.digamma 1).re) := by
    apply (Complex.hasSum_re hs).congr_fun
    intro n
    symm
    change (1 / ((n : ℂ) + 1) - 1 / ((n : ℂ) + u)).re = _
    have h1 : (1 / ((n:ℂ)+1)).re = 1 / ((n:ℝ)+1) := by
      calc
        _ = (((1/((n:ℝ)+1) : ℝ):ℂ)).re := by
          simp only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_add,Complex.ofReal_natCast]
        _ = _ := Complex.ofReal_re _
    rw [Complex.sub_re,h1]
    congr 1
    simp [Complex.inv_re,Complex.normSq_apply,pow_two,div_eq_mul_inv]
  have h := gauss_real_le ha ha' hT
  have hne (n : ℕ) : z ≠ -(n:ℂ) := by
    intro he; rw [he] at hz; simp at hz; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hnon : 0 ≤ (z⁻¹).re := by
    rw [Complex.inv_re]; exact div_nonneg hz.le (Complex.normSq_nonneg _)
  have hgamma := Real.one_half_lt_eulerMascheroniConstant
  simp only [u, Complex.add_im,Complex.one_im,add_zero,Complex.sub_re, Complex.digamma_one,
    Complex.neg_re, Complex.ofReal_re, Complex.digamma_apply_add_one z hne,Complex.add_re] at h
  linarith only [h,hnon,hgamma]

end OrdinateDigamma

end

section

namespace MertensZeroRegion

open Complex SchoenfeldRH

private def point (σ t : ℝ) : ℂ := ⟨σ,t⟩
private noncomputable def D (σ t : ℝ) := (-logDeriv riemannZeta (point σ t)).re
private noncomputable def height (t : ℝ) := Real.log (|t| + 2)

private theorem inv_re_point (σ t : ℝ) :
    (1 / point σ t).re = σ / (σ ^ 2 + t ^ 2) := by
  simp [point, one_div, Complex.inv_re, Complex.normSq_apply, pow_two]

private theorem inv_re_shift (σ t : ℝ) :
    (1 / (point σ t - 1)).re = (σ-1) / ((σ-1)^2+t^2) := by
  have h : point σ t - 1 = point (σ-1) t := by apply Complex.ext <;> simp [point]
  rw [h, inv_re_point]

private theorem height_nonneg (t : ℝ) : 0 ≤ height t :=
  Real.log_nonneg (by linarith [abs_nonneg t])

private theorem height_twice (t : ℝ) : height (2*t) ≤ 1 + height t := by
  have h := Real.log_le_log (by positivity : 0 < |2*t|+2)
    (show |2*t|+2 ≤ 2*(|t|+2) by rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith)
  rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity : |t|+2 ≠ 0)] at h
  unfold height
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

private theorem analytic_bound {σ : ℝ} (hs : 1 < σ) (hs₂ : σ ≤ 2) (t : ℝ)
    (F : Finset XiZero) :
    D σ t + ∑ z ∈ F, (analyticOrderNatAt riemannXi z.val : ℝ) * (1 / (point σ t-z.val)).re ≤
      3 + height t / 2 + (σ-1)/((σ-1)^2+t^2) := by
  let z := point σ t / 2
  have hz : z.re = σ/2 := by simp [z, point, Complex.div_ofNat_re]
  have hzim : z.im = t/2 := by simp [z, point, Complex.div_ofNat_im]
  have hg := OrdinateDigamma.digamma_le_of_series (z := z) (by rw [hz]; linarith)
    (by rw [hz]; linarith) (SchoenfeldRH.P4.hasSum_digamma (by simp [hz]; linarith))
  have hlog : Real.log (|z.im|+2) ≤ height t := by
    unfold height
    apply Real.log_le_log (by positivity)
    rw [hzim, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [abs_nonneg t]
  have hbase : σ/(σ^2+t^2) ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0<σ^2+t^2)).2
    nlinarith only [sq_nonneg t, mul_nonneg (sub_nonneg.mpr hs.le) (by linarith : 0 ≤ σ)]
  have h := zeta_pole_budget (s := point σ t) hs F
  rw [inv_re_point, inv_re_shift] at h
  have hpi := Real.log_nonneg (le_trans (by norm_num : (1:ℝ) ≤ 3) Real.pi_gt_three.le)
  change (digamma (point σ t / 2)).re ≤ Real.log (|z.im|+2)+3 at hg
  unfold D
  linarith only [h,hg,hlog,hbase,hpi,two_mul_xiConst_lt]

private theorem pole_le_one {σ t : ℝ} (_hs : 1 < σ) (hs₂ : σ ≤ 2) (ht : 1 ≤ |t|) :
    (σ-1)/((σ-1)^2+t^2) ≤ 1 := by
  have ht' : 1 ≤ t^2 := by
    have h := mul_self_le_mul_self (by norm_num : (0:ℝ)≤1) ht
    simpa [← sq, sq_abs] using h
  apply (div_le_iff₀ (by nlinarith only [ht',sq_nonneg (σ-1)] : 0 < (σ-1)^2+t^2)).2
  nlinarith only [sq_nonneg (σ-1), ht', hs₂]

/-- A de la Vallée Poussin region with an explicit radius. Only unconditional
    Hadamard, gamma and Euler-series identities enter this bound. -/
theorem xi_zero_region {ρ : ℂ} (hr : riemannXi ρ = 0) (ht : 1 ≤ |ρ.im|) :
    ρ.re ≤ 1 - 1 / (462 + 35 * Real.log (|ρ.im|+2)) := by
  classical
  let t := ρ.im
  let H := 33 + (5/2:ℝ) * height t
  have hH : 33 ≤ H := by dsimp [H]; linarith only [height_nonneg t]
  have hHp : 0 < H := by linarith only [hH]
  let δ := 1/(2*H)
  let σ := 1 + δ
  have hd : 0 < δ := by dsimp [δ]; positivity
  have hd' : δ ≤ 1 := by dsimp [δ]; apply (div_le_iff₀ (by positivity : 0<2*H)).2; linarith
  have hs : 1 < σ := by dsimp [σ]; linarith
  have hs₂ : σ ≤ 2 := by dsimp [σ]; linarith
  have h₀ := analytic_bound hs hs₂ 0 ∅
  simp only [Finset.sum_empty, add_zero, zero_pow (by decide : 2 ≠ 0)] at h₀
  have hp0 : (σ-1)/(σ-1)^2 = 1/δ := by dsimp [σ]; field_simp [hd.ne']; ring
  rw [hp0] at h₀
  have hl0 : height 0 ≤ 1 := by
    simp only [height, abs_zero, zero_add]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have h₁ := analytic_bound hs hs₂ t {⟨ρ,hr⟩}
  simp only [Finset.sum_singleton] at h₁
  have hβ := (riemannXi_zero_re_mem hr).2
  have hden : 0 < σ-ρ.re := by linarith
  have heq : (1 / (point σ t - ρ)).re = 1/(σ-ρ.re) := by
    have h : point σ t - ρ = ((σ-ρ.re:ℝ):ℂ) := by apply Complex.ext <;> simp [point,t]
    rw [h, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
  rw [heq] at h₁
  have hm : (1:ℝ) ≤ (analyticOrderNatAt riemannXi ρ : ℝ) := by
    exact_mod_cast MertensLowZero.mult_pos (⟨ρ,hr⟩ : XiZero)
  have hterm := le_mul_of_one_le_left (show 0 ≤ 1/(σ-ρ.re) by positivity) hm
  have hp1 := pole_le_one hs hs₂ ht
  have h₂ := analytic_bound hs hs₂ (2*t) ∅
  simp only [Finset.sum_empty, add_zero] at h₂
  have ht₂ : 1 ≤ |2*t| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
    change 1 ≤ |t| at ht
    linarith
  have hp2 := pole_le_one hs hs₂ ht₂
  have hpos : 0 ≤ 3*D σ 0 + 4*D σ t + D σ (2*t) := MertensZeta.zeta_three_four_one hs t
  have hess : 4/(σ-ρ.re) ≤ 3/δ + H := by
    dsimp only [H]
    change (σ-1)/((σ-1)^2+t^2) ≤ 1 at hp1
    rw [show 4/(σ-ρ.re) = 4*(1/(σ-ρ.re)) by ring, show 3/δ = 3*(1/δ) by ring]
    linarith only [h₀,h₁,h₂,hl0,hterm,hp1,hp2,height_twice t,hpos]
  have hrate : 3/δ = 6*H := by dsimp [δ]; field_simp <;> ring
  rw [hrate] at hess
  have mulBound := (div_le_iff₀ hden).mp hess
  have hprod : δ*H = 1/2 := by dsimp [δ]; field_simp <;> ring
  have hfinal : 1/(14*H) ≤ 1-ρ.re := by
    apply (div_le_iff₀ (by positivity : 0<14*H)).2
    dsimp only [σ] at mulBound
    nlinarith only [mulBound,hprod]
  have hident : 14*H = 462 + 35*Real.log (|ρ.im|+2) := by dsimp [H,height,t]; ring
  rw [hident] at hfinal
  linarith only [hfinal]

end MertensZeroRegion

end

section


section

namespace HighPsiSpectrum

open Real

theorem power_saving_numbers {l : ℝ} (hl : 999999 ≤ l) :
    8 * log l ≤ l/(462 + 35*log (l^8+2)) ∧
    8 * log l ≤ l ∧ 19 + 16*log l ≤ l^3 := by
  have hl₀ : 0 < l := by linarith
  let s := sqrt l
  have hs₀ : 0 < s := sqrt_pos.mpr hl₀
  have hs₂ : s^2=l := sq_sqrt hl₀.le
  have hs : 999 ≤ s := by nlinarith [sq_nonneg (s-999)]
  have h99 : log 1000 ≤ 7 := by
    apply (log_le_iff_le_exp (by norm_num)).2
    calc (1000 : ℝ) ≤ (2.71 : ℝ) ^ 7 := by norm_num
         _ ≤ exp 1 ^ 7 := pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
         _ = _ := by norm_num
  have hh := log_le_sub_one_of_pos (show 0 < s/1000 by positivity)
  rw [Real.log_div hs₀.ne' (by norm_num)] at hh
  have hls : log s = log l/2 := Real.log_sqrt hl₀.le
  have hlog : log l ≤ s/65 := by linarith
  have hp : 0 ≤ log l := log_nonneg (by linarith)
  have hsq := mul_le_mul hlog hlog hp (by positivity : 0 ≤ s/65)
  have h8 : 2 ≤ l^8 := by
    calc (2 : ℝ) ≤ 2^8 := by norm_num
         _ ≤ l^8 := pow_le_pow_left₀ (by norm_num) (by linarith) _
  have hT : log (l^8+2) ≤ 1+8*log l := by
    calc _ ≤ log (2*l^8) := log_le_log (by positivity) (by linarith)
         _ = log 2 + 8*log l := by rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; norm_num
         _ ≤ _ := by linarith [log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))]
  have hTp := log_nonneg (by linarith : 1 ≤ l^8+2)
  have hsn := mul_nonneg (sub_nonneg.mpr hs) hs₀.le
  have left : 8 * log l * (462 + 35 * log (l^8+2)) ≤ l := by
    calc _ ≤ 8 * log l * (462 + 35*(1+8*log l)) := by gcongr
         _ ≤ l := by nlinarith only [hsn, hs₂, hlog, hsq]
  refine ⟨(le_div_iff₀ (by linarith)).2 left, (by nlinarith only [hsn,hs₂,hlog]), ?_⟩
  have hc : (2:ℝ)^2 ≤ l^2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have hlarge : 20 ≤ l^2 := by nlinarith [sq_nonneg (l-1)]
  nlinarith only [mul_le_mul_of_nonneg_right hlarge hl₀.le,log_le_sub_one_of_pos hl₀,hl]

theorem high_from_finite_spectrum
    (hsmall : ∀ z : ℂ, 0 < z.re → z.re < 1 → riemannZeta z = 0 → 6 < |z.im|)
    (hregion : ∀ z : ℂ, 0 < z.re → z.re < 1 → riemannZeta z = 0 →
        z.re ≤ 1 - 1/(462+35*log (|z.im|+2)))
    (hmass : ∀ Z : Finset ℂ, (∀ z ∈ Z, 0 < z.re ∧ z.re < 1 ∧ riemannZeta z = 0 ∧
          3 < |z.im|) → ∑ z ∈ Z, (analyticOrderNatAt riemannZeta z : ℝ)/|z.im|^2 ≤ 5)
    (hEF : ∀ x T : ℝ, 2 ≤ x → 3 ≤ T → ∃ Z : Finset ℂ,
        (∀ z : ℂ, z ∈ Z ↔ 0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ T ∧ riemannZeta z = 0) ∧
        ‖((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (x-(n:ℝ))*ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) -
         (((x^2/2:ℝ):ℂ)- ∑ z ∈ Z, (analyticOrderNatAt riemannZeta z : ℂ) *
          (x:ℂ)^(z+1)/(z*(z+1)))‖ ≤ 2*x^2*(log T+5)/T+4*x)
    {y : ℝ} (hy : 0 < y) (hyL : 999999 ≤ log y) :
    |(∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (y-(n : ℝ))*ArithmeticFunction.vonMangoldt n) - y^2/2|
        ≤ y^2/(log y)^5 := by
  classical
  let l := log y
  let T := l^8
  have hL : 999999 ≤ l := hyL
  have hl : 0 < l := by linarith
  have hT : 3 ≤ T := by
    calc (3 : ℝ) ≤ 2^8 := by norm_num
         _ ≤ l^8 := pow_le_pow_left₀ (by norm_num) (by linarith) _
  have ht : 0 < T := by linarith
  have hlogT : log T = 8 * log l := by unfold T; rw [Real.log_pow]; norm_num
  have ⟨hnum,hpow,hcube⟩ := power_saving_numbers hL
  have hy2 : 2 ≤ y := by
    have hh := Real.log_le_sub_one_of_pos hy
    dsimp [l] at hL
    linarith
  have hExp : exp (8*log l) = T := by
    rw [← hlogT, exp_log ht]
  have hyl : T ≤ y := by rw [←hExp, ←exp_log hy]; exact exp_le_exp.mpr hpow
  obtain ⟨Z,hZ,hE⟩ := hEF y T hy2 hT
  let term := fun z : ℂ => (analyticOrderNatAt riemannZeta z : ℂ) *
    (y:ℂ)^(z+1)/(z*(z+1))
  have hmem {z : ℂ} (hz : z ∈ Z) := (hZ z).mp hz
  have hm := hmass Z (fun z hz => by
    obtain ⟨za,zb,_,zz⟩ := hmem hz
    exact ⟨za,zb,zz,by linarith [hsmall z za zb zz]⟩)
  have hterm (z : ℂ) (hz : z ∈ Z) :
      ‖term z‖ ≤ (y^2/T) * ((analyticOrderNatAt riemannZeta z : ℝ)/|z.im|^2) := by
    obtain ⟨za,zb,zzT,zz⟩ := hmem hz
    have hzi : 0 < |z.im| := by linarith [hsmall z za zb zz]
    have hdz : 0 < 462+35*log (|z.im|+2) := by
      linarith [log_nonneg (show 1 ≤ |z.im|+2 by linarith)]
    have hq : 462+35*log (|z.im|+2) ≤ 462+35*log (T+2) := by
      gcongr
    have hbound := (hregion z za zb zz).trans
      (sub_le_sub_left (one_div_le_one_div_of_le hdz hq) 1)
    have hgap := mul_le_mul_of_nonneg_left hbound hl.le
    have hbreak : l*(z.re+1) ≤ 2*l-8*log l := by
      change 8*log l ≤ l/(462+35*log (T+2)) at hnum
      rw [div_eq_mul_one_div] at hnum
      linarith only [hnum,hgap]
    have hypow : y^(z.re+1) ≤ y^2/T := by
      rw [Real.rpow_def_of_pos hy]
      apply (exp_le_exp.mpr hbreak).trans_eq
      rw [Real.exp_sub,hExp, two_mul, exp_add,exp_log hy]
      ring
    have hden : |z.im|^2 ≤ ‖z‖*‖z+1‖ := by
      rw [pow_two]
      exact mul_le_mul (Complex.abs_im_le_norm z)
        (by simpa using Complex.abs_im_le_norm (z+1)) hzi.le (norm_nonneg _)
    dsimp only [term]
    rw [norm_div,norm_mul,norm_mul,Complex.norm_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos hy,Complex.add_re,Complex.one_re]
    calc _ ≤ ((analyticOrderNatAt riemannZeta z : ℝ)*(y^2/T))/|z.im|^2 :=
           div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hypow (by positivity))
             (by positivity) hden
         _ = _ := by ring
  have hS : ‖∑ z ∈ Z, term z‖ ≤ (y^2/T)*5 := by
    calc _ ≤ ∑ z ∈ Z, ‖term z‖ := norm_sum_le _ _
         _ ≤ ∑ z ∈ Z, (y^2/T) * ((analyticOrderNatAt riemannZeta z : ℝ)/|z.im|^2) :=
           Finset.sum_le_sum hterm
         _ ≤ _ := by rw [←Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hm (by positivity)
  let A : ℝ := ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (y - (n:ℝ))*ArithmeticFunction.vonMangoldt n
  let B : ℝ := y^2/2
  let C : ℂ := ∑ z ∈ Z, term z
  change ‖(A:ℂ)-((B:ℂ)-C)‖ ≤ _ at hE
  change ‖C‖ ≤ _ at hS
  have htriangle : |A-B| ≤ 2*y^2*(log T+5)/T+4*y+(y^2/T)*5 := by
    calc |A-B| = ‖(A:ℂ)-(B:ℂ)‖ := by rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
         _ = ‖((A:ℂ)-((B:ℂ)-C))-C‖ := by congr 1; abel
         _ ≤ _ := (norm_sub_le ..).trans (add_le_add hE hS)
  apply htriangle.trans
  rw [hlogT]
  have hyy : y ≤ y^2/T := (le_div_iff₀ ht).2 (by nlinarith [mul_le_mul_of_nonneg_left hyl hy.le])
  have hsum : 2*y^2*(8*log l+5)/T+4*y+(y^2/T)*5 ≤ (y^2/T)*l^3 := by
    calc _ ≤ 2*y^2*(8*log l+5)/T+4*(y^2/T)+(y^2/T)*5 := by gcongr
         _ = (y^2/T)*(19+16*log l) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left hcube (by positivity)
  refine hsum.trans_eq ?_
  change (y^2/l^8)*l^3=y^2/l^5
  field_simp

end HighPsiSpectrum

end
end

section

namespace HighPsiSpectrum
open Real Complex SchoenfeldRH

private theorem finite_ordinate_mass (Z : Finset ℂ)
    (hZ : ∀ z ∈ Z, 0 < z.re ∧ z.re < 1 ∧ riemannZeta z = 0 ∧ 3 < |z.im|) :
    ∑ z ∈ Z, (analyticOrderNatAt riemannZeta z : ℝ) / |z.im| ^ 2 ≤ 5 := by
  classical
  let F := Z.subtype (fun z : ℂ => 0 < z.re ∧ z.re < 1 ∧ riemannZeta z = 0)
  have hf (j : UnconditionalZeroTail.CriticalZero) (hj : j ∈ F) : 3 < |j.val.im| :=
    (hZ j.val (Finset.mem_subtype.mp hj)).2.2.2
  have h := UnconditionalZeroTail.transported_tail riemannXi differentiable_riemannXi
    (fun s h0 h1 => riemannXi_eq_mul_completedRiemannZeta h0 h1)
    riemannXi_zero_re_mem xiConst two_mul_xiConst_lt 3 (by norm_num)
    (fun _ h => hasSum_hadamard_riemannXi h)
    (re_logDeriv_riemannXi_le (by norm_num)) F hf
  have hsub : (∑ z ∈ F, (analyticOrderNatAt riemannZeta z.val : ℝ)/|z.val.im|^2) =
      ∑ z ∈ Z, (analyticOrderNatAt riemannZeta z : ℝ)/|z.im|^2 := by
    unfold F
    apply Finset.sum_subtype_of_mem (fun z : ℂ => (analyticOrderNatAt riemannZeta z : ℝ)/|z.im|^2)
    intro z hz
    exact ⟨(hZ z hz).1,(hZ z hz).2.1,(hZ z hz).2.2.1⟩
  rw [hsub] at h
  linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (3 : ℝ))]

theorem integratedPsi_high
    (hsmall : ∀ z : ℂ, 0 < z.re → z.re < 1 → riemannZeta z = 0 → 6 < |z.im|)
    (hregion : ∀ z : ℂ, 0 < z.re → z.re < 1 → riemannZeta z = 0 →
        z.re ≤ 1 - 1/(462+35*Real.log (|z.im|+2)))
    {y : ℝ} (hy : 0 < y) (hyL : 999999 ≤ Real.log y) :
    |(∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (y-(n : ℝ))*ArithmeticFunction.vonMangoldt n) - y^2/2|
        ≤ y^2/(Real.log y)^5 :=
  high_from_finite_spectrum hsmall hregion finite_ordinate_mass
    Conjectures.Goldbach.ZetaTruncatedExplicitPsi hy hyL

/-- The local Hadamard budget supplies the small-ordinate premise. -/
theorem integratedPsi_high_of_region
    (hregion : ∀ z : ℂ, 0 < z.re → z.re < 1 → riemannZeta z = 0 →
        z.re ≤ 1 - 1/(462+35*Real.log (|z.im|+2)))
    {y : ℝ} (hy : 0 < y) (hyL : 999999 ≤ Real.log y) :
    |(∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (y-(n : ℝ))*ArithmeticFunction.vonMangoldt n) - y^2/2|
        ≤ y^2/(Real.log y)^5 := by
  refine integratedPsi_high ?_ hregion hy hyL
  intro z h₀ h₁ hz
  have hξ := (XiZetaOrder.zero_iff riemannXi
    (fun w a b => riemannXi_eq_mul_completedRiemannZeta a b) z ⟨h₀,h₁⟩).mp hz
  have hs := MertensLowZero.xi_im_sq_gt_39 hξ
  by_contra! hn
  have hu := pow_le_pow_left₀ (abs_nonneg z.im) hn 2
  rw [sq_abs] at hu
  linarith

end HighPsiSpectrum

end

section

namespace MertensTailWork

open Real

private theorem exp50_budget : (20200 : ℝ) ≤ 1e-9 * exp 50 := by
  have h : (2 : ℝ) ^ 50 ≤ exp 50 := by
    calc
      _ ≤ exp 1 ^ 50 := by
        exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) _
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  norm_num at h
  linarith only [h]

/-- For the entire assigned range, prime powers use at most 1e-9 of the coefficient. -/
theorem psi_sub_theta_explicit (x : ℝ) (hx : exp 100 < x) :
    0 ≤ Chebyshev.psi x - Chebyshev.theta x ∧
    Chebyshev.psi x - Chebyshev.theta x ≤ 1e-9 * x / log x := by
  have hx2 : (2 : ℝ) ≤ x := by linarith only [hx, add_one_le_exp (100 : ℝ)]
  have hx0 := (exp_pos 100).trans hx
  have hL : (100 : ℝ) < log x := by simpa using log_lt_log (exp_pos _) hx
  have hlog : 0 < log x := by linarith
  let a := exp ((log x - 100) / 4)
  have ha : 0 ≤ a := (exp_pos _).le
  have hlin : (log x - 100) / 4 + 1 ≤ a := add_one_le_exp _
  have h1 : log x ≤ 100 * a := by linarith only [hL,hlin]
  have h2 : 2 + 2 * log x ≤ 202 * a := by linarith only [hL,hlin]
  have hid : exp 50 * a * a = sqrt x := by
    dsimp [a]
    rw [← exp_add, ← exp_add, show 50 + (log x - 100) / 4 + (log x - 100) / 4 = log x / 2 by ring,
      exp_half, exp_log hx0]
  have hpoly : (2 + 2 * log x) * log x ≤ 1e-9 * sqrt x := by
    calc
      _ ≤ (202 * a) * (100 * a) := mul_le_mul h2 h1 hlog.le (by positivity)
      _ = (20200 : ℝ) * (a * a) := by ring
      _ ≤ (1e-9 * exp 50) * (a * a) := mul_le_mul_of_nonneg_right exp50_budget (by positivity)
      _ = _ := by rw [← hid]; ring
  have hroot : x ^ (1 / 3 : ℝ) ≤ sqrt x := by
    rw [sqrt_eq_rpow]; exact rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hl4 : log (4 : ℝ) ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num,log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  obtain ⟨hlo,hhi⟩ := Conjectures.Goldbach.ExplicitPsiSubTheta_aux.bound hx2
  refine ⟨hlo, (le_div_iff₀ hlog).2 ?_⟩
  calc
    (Chebyshev.psi x - Chebyshev.theta x) * log x
      ≤ (log 4 * sqrt x + 2 * x ^ (1 / 3 : ℝ) * log x) * log x := by gcongr
    _ ≤ (2 * sqrt x + 2 * sqrt x * log x) * log x := by gcongr
    _ = ((2 + 2 * log x) * log x) * sqrt x := by ring
    _ ≤ (1e-9 * sqrt x) * sqrt x := mul_le_mul_of_nonneg_right hpoly (sqrt_nonneg _)
    _ = 1e-9 * x := by rw [mul_assoc, mul_self_sqrt hx0.le]

theorem theta_tail_of_psi_tail
    (hψ : ∀ x : ℝ, exp 100 < x → |Chebyshev.psi x - x| ≤ (2.899e-6 : ℝ) * x / log x) :
    ∀ x : ℝ, exp 100 < x → |Chebyshev.theta x - x| ≤ (2.9e-6 : ℝ) * x / log x := by
  intro x hx
  obtain ⟨hp,hε⟩ := psi_sub_theta_explicit x hx
  obtain ⟨h₁,h₂⟩ := abs_le.mp (hψ x hx)
  have hx0 := (exp_pos 100).trans hx
  have hL : (100 : ℝ) < log x := by simpa using Real.log_lt_log (exp_pos _) hx
  have hlog : 0 < log x := by linarith
  have hnon : 0 ≤ x / log x := div_nonneg hx0.le hlog.le
  rw [mul_div_assoc] at h₁ h₂ hε ⊢
  apply abs_le.mpr
  constructor <;> linarith only [h₁,h₂,hp,hε,hnon]

end MertensTailWork

end

section

namespace MertensHighPsi

open Real

/-- The high-range integrated estimate supplies the full one-in-a-million theta
coefficient past the specified logarithmic threshold. -/
theorem theta_of_integrated_high
    (hA : ∀ y : ℝ, 0 < y → 999999 ≤ log y →
      |integratedPsi y - y^2/2| ≤ y^2 / (log y)^5)
    {x : ℝ} (hx : 0 < x) (hL : 1000000 ≤ log x) :
    |Chebyshev.theta x - x| ≤ (1e-6 : ℝ) * x / log x := by
  have h100 : exp 100 < x := (lt_log_iff_exp_lt hx).mp (by linarith only [hL])
  obtain ⟨hn, hd⟩ := MertensTailWork.psi_sub_theta_explicit x h100
  obtain ⟨hψl,hψu⟩ := abs_le.mp (psi_of_integrated_high_sharp hA hx hL)
  have hnrat : 0 ≤ x / log x := div_nonneg hx.le (by linarith only [hL])
  rw [mul_div_assoc] at hd hψl hψu ⊢
  apply abs_le.mpr
  constructor <;> linarith only [hd, hn, hψl, hψu, hnrat]

private theorem inverse_high {x : ℝ} (hx : 0 < x) (hL : 1000000 ≤ log x) :
    1 / x ≤ (1e-6 : ℝ) / log x := by
  have hpos : 0 < log x := by linarith
  have hs : (log x)^3 / 6 ≤ x := by
    convert Real.pow_div_factorial_le_exp (log x) hpos.le 3 using 1 <;>
      norm_num [Nat.factorial, exp_log hx]
  have hsq : (6000000 : ℝ) ≤ (log x)^2 := by
    nlinarith only [hL, sq_nonneg (log x-10)]
  apply (div_le_div_iff₀ hx hpos).mpr
  nlinarith only [hs, mul_le_mul_of_nonneg_right hsq hpos.le]

/-- This has the strict prime sum and the exact constant of the frozen problem.
Only the initial logarithmic threshold differs. -/
theorem strict_mertens_of_integrated_high
    (hA : ∀ y : ℝ, 0 < y → 999999 ≤ log y →
      |integratedPsi y - y^2/2| ≤ y^2 / (log y)^5)
    {x : ℝ} (hx : 0 < x) (hL : 1000000 ≤ log x) :
    log (log x) + (Real.eulerMascheroniConstant + ∑' p : Nat.Primes,
      (log (1 - 1 / ((p : ℕ) : ℝ)) + 1 / ((p : ℕ) : ℝ)))
      - 2964e-9 / log x ≤
      ∑ p ∈ Finset.range ⌈x⌉₊ with Nat.Prime p, (1 : ℝ) / p := by
  have hp : 0 < log x := by linarith
  have hx2 : 2 ≤ x := by linarith only [hL, Real.log_le_sub_one_of_pos hx]
  have h := Conjectures.Cuts.Task6a8e353356cd9be8910d6a57 x (1e-6 : ℝ) hx2
    (by linarith) (by norm_num) (fun t ht =>
      theta_of_integrated_high hA (hx.trans_le ht) (hL.trans (log_le_log hx ht)))
  have hsecond : 3 * (1e-6 : ℝ) / (2 * log x ^ 2) ≤ (1e-7 : ℝ) / log x := by
    apply (div_le_div_iff₀ (by positivity) hp).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hL hp.le]
  have htotal : (1e-6 : ℝ) / log x + 3 * (1e-6 : ℝ) / (2 * log x ^ 2) + 1 / x
      ≤ 2964e-9 / log x := by
    calc
      _ ≤ (1e-6 : ℝ) / log x + 1e-7 / log x + 1e-6 / log x :=
        by linarith only [hsecond, inverse_high hx hL]
      _ ≤ _ := by
        rw [← add_div, ← add_div]
        exact div_le_div_of_nonneg_right (by norm_num) hp.le
  linarith only [(abs_le.mp h).1, htotal]

end MertensHighPsi

end

section

namespace MertensTailWork

open Real

private theorem inverse_endpoint_budget (x : ℝ) (hx : Real.exp 100 < x) :
    1 / x ≤ (1e-8 : ℝ) / log x := by
  have hp := (Real.exp_pos 100).trans hx
  have hL : (100 : ℝ) < log x := by simpa using Real.log_lt_log (Real.exp_pos _) hx
  have hlog : 0 < log x := by linarith
  have h32 : (200000000 : ℝ) ≤ Real.exp 32 := by
    calc
      (200000000 : ℝ) ≤ 2 ^ 32 := by norm_num
      _ ≤ Real.exp 1 ^ 32 := by
        exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) _
      _ = Real.exp 32 := by rw [← Real.exp_nat_mul]; norm_num
  apply (div_le_div_iff₀ hp hlog).2
  calc
    1 * log x ≤ 2 * Real.exp (log x - 32) := by linarith [Real.add_one_le_exp (log x - 32)]
    _ ≤ ((1e-8 : ℝ) * Real.exp 32) * Real.exp (log x - 32) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      linarith only [h32]
    _ = (1e-8 : ℝ) * x := by
      rw [mul_assoc, ← Real.exp_add, show (32 : ℝ) + (log x - 32) = log x by ring, Real.exp_log hp]

theorem strict_mertens_from_theta
    (hθ : ∀ t : ℝ, Real.exp 100 < t → |Chebyshev.theta t - t| ≤ (2.9e-6 : ℝ) * t / log t) :
    (∀ (x1 : ℝ), Real.exp (100 : ℝ) < x1 → Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x3 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x3 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x3 : ℕ) : ℝ))) - 2964e-9 / Real.log x1 ≤ ∑ x3 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x3, (1 : ℝ) / (↑x3 : ℝ)) := by
  intro x hx
  have hL : (100 : ℝ) < log x := by simpa using Real.log_lt_log (Real.exp_pos _) hx
  have hlog : 0 < log x := by linarith
  have hx2 : (2 : ℝ) ≤ x := by linarith only [hx, Real.add_one_le_exp (100 : ℝ)]
  have h := Conjectures.Cuts.Task6a8e353356cd9be8910d6a57 x (2.9e-6 : ℝ) hx2
    (by linarith) (by norm_num) (fun t ht => hθ t (hx.trans_le ht))
  have ha : 3 * (2.9e-6 : ℝ) / (2 * log x ^ 2) ≤ (4.35e-8 : ℝ) / log x := by
    apply (div_le_div_iff₀ (by positivity) hlog).2
    nlinarith only [mul_le_mul_of_nonneg_right hL.le hlog.le]
  have hb := inverse_endpoint_budget x hx
  have htotal : (2.9e-6 : ℝ) / log x + 3 * (2.9e-6 : ℝ) / (2 * log x ^ 2) + 1 / x ≤ 2964e-9 / log x := by
    calc
      _ ≤ (2.9e-6 : ℝ) / log x + (4.35e-8 : ℝ) / log x + 1e-8 / log x := by gcongr
      _ ≤ _ := by rw [← add_div, ← add_div]; exact div_le_div_of_nonneg_right (by norm_num) hlog.le
  linarith only [(abs_le.mp h).1, htotal]

end MertensTailWork

end

section

namespace MertensHighRange

open Complex SchoenfeldRH

private theorem xi_of_zeta_zero {z : ℂ} (h0 : 0 < z.re) (h1 : z.re < 1)
    (hz : riemannZeta z = 0) : riemannXi z = 0 :=
  (XiZetaOrder.zero_iff riemannXi
      (fun _ hs0 hs1 => riemannXi_eq_mul_completedRiemannZeta hs0 hs1) z ⟨h0,h1⟩).mp hz

private theorem ordinate {z : ℂ} (hz : riemannXi z = 0) : 6 < |z.im| := by
  have h := MertensLowZero.xi_im_sq_gt_39 hz
  by_contra! hle
  have hs := mul_self_le_mul_self (abs_nonneg z.im) hle
  nlinarith only [h,hs,sq_abs z.im]

theorem integrated {y : ℝ} (hy : 0 < y) (hL : 999999 ≤ Real.log y) :
    |MertensHighPsi.integratedPsi y - y^2/2| ≤ y^2/(Real.log y)^5 :=
  HighPsiSpectrum.integratedPsi_high
    (fun _ h0 h1 hz => ordinate (xi_of_zeta_zero h0 h1 hz))
    (fun _ h0 h1 hz => by
      have h := xi_of_zeta_zero h0 h1 hz
      exact MertensZeroRegion.xi_zero_region h ((by norm_num : (1:ℝ) ≤ 6).trans (ordinate h).le))
    hy hL

theorem theta {x : ℝ} (hx : 0 < x) (hL : 1000000 ≤ Real.log x) :
    |Chebyshev.theta x - x| ≤ (1e-6 : ℝ) * x / Real.log x :=
  MertensHighPsi.theta_of_integrated_high (fun _ => integrated) hx hL

theorem strict_mertens {x : ℝ} (hx : 0 < x) (hL : 1000000 ≤ Real.log x) :
    Real.log (Real.log x) + (Real.eulerMascheroniConstant +
      ∑' p : Nat.Primes, (Real.log (1-1/((p:ℕ):ℝ)) + 1/((p:ℕ):ℝ))) -
        2964e-9/Real.log x ≤ ∑ p ∈ Finset.range ⌈x⌉₊ with Nat.Prime p, (1:ℝ)/p :=
  MertensHighPsi.strict_mertens_of_integrated_high (fun _ => integrated) hx hL

/-- A fixed relative theta estimate on the finite residual interval closes the
    original theorem. The upper endpoint is already covered by the unconditional tail. -/
theorem frozen_of_middle_relative
    (middle : ∀ x : ℝ, Real.exp 100 < x → Real.log x < 1000000 →
      |Chebyshev.theta x - x| ≤ (2.9e-12 : ℝ) * x)
    (x : ℝ) (hx : Real.exp 100 < x) :
    Real.log (Real.log x) + (Real.eulerMascheroniConstant +
      ∑' p : Nat.Primes, (Real.log (1-1/((p:ℕ):ℝ)) + 1/((p:ℕ):ℝ))) -
        2964e-9/Real.log x ≤ ∑ p ∈ Finset.range ⌈x⌉₊ with Nat.Prime p, (1:ℝ)/p := by
  apply MertensTailWork.strict_mertens_from_theta _ x hx
  intro t ht
  have hp := (Real.exp_pos 100).trans ht
  have hl : 100 < Real.log t := by simpa using Real.log_lt_log (Real.exp_pos _) ht
  have hlp : 0 < Real.log t := by linarith
  by_cases hm : Real.log t < 1000000
  · apply (middle t ht hm).trans
    apply (le_div_iff₀ hlp).2
    calc
      _ ≤ ((2.9e-12 : ℝ) * t) * 1000000 :=
          mul_le_mul_of_nonneg_left hm.le (by positivity)
      _ = _ := by ring
  · apply (theta hp (le_of_not_gt hm)).trans
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hp.le) hlp.le

end MertensHighRange


end

section

open Real Finset MeasureTheory Filter Topology
open scoped Interval
open ArithmeticFunction hiding log
open MertensHighPsi GoldbachMertensSource

namespace WeightedSecondAbel

noncomputable def Q (x : ℝ) := integratedPsi x - x^2/2
noncomputable def r (x : ℝ) := Chebyshev.psi x - x
noncomputable abbrev K := GoldbachMertensSum.g
noncomputable def J (t : ℝ) : ℝ :=
  -(2/log t + 3/(log t)^2 + 2/(log t)^3)/t^3

private theorem kernel_deriv {t : ℝ} (ht : 2 ≤ t) : HasDerivAt K (J t) t := by
  have h : t ≠ 0 := by linarith
  have hl := (log_pos (by linarith : 1 < t)).ne'
  unfold K GoldbachMertensSum.g J
  convert (((hasDerivAt_log h).add_const 1).div
    (((hasDerivAt_id t).pow 2).mul ((hasDerivAt_log h).pow 2))
    (mul_ne_zero (pow_ne_zero 2 h) (pow_ne_zero 2 hl))) using 1
  · funext u
    dsimp
  · simp only [Pi.pow_apply,Pi.mul_apply,id_eq]
    norm_num
    field_simp [h,hl]
    <;> ring

theorem J_nonpos {t : ℝ} (ht : 2 ≤ t) : J t ≤ 0 := by
  have h : 0 < t := by linarith
  have hl : 0 < log t := log_pos (by linarith)
  unfold J
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)

theorem J_cont {a b : ℝ} (ha : 2 ≤ a) : ContinuousOn J (Set.Icc a b) := by
  intro t ht
  have ht0 : t ≠ 0 := by linarith [ht.1]
  have hlog : log t ≠ 0 := (log_pos (by linarith [ht.1] : 1 < t)).ne'
  unfold J
  exact ContinuousAt.continuousWithinAt (by
    fun_prop (disch := first | assumption | exact pow_ne_zero _ ht0 | exact pow_ne_zero _ hlog))

private theorem p_cont {a b : ℝ} (ha : 0 ≤ a) : ContinuousOn integratedPsi (Set.Icc a b) := by
  let f := fun t : ℝ => ∑ n ∈ Finset.Icc 1 ⌊b⌋₊, max (t-(n:ℝ)) 0 * vonMangoldt n
  have hf : Continuous f := by dsimp [f]; fun_prop
  apply hf.continuousOn.congr
  intro t ht
  have ht0 := ha.trans ht.1
  have hsub : Finset.Icc 1 ⌊t⌋₊ ⊆ Finset.Icc 1 ⌊b⌋₊ :=
    Finset.Icc_subset_Icc le_rfl (Nat.floor_mono ht.2)
  calc
    _ = ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, max (t-(n:ℝ)) 0 * vonMangoldt n := by
      apply sum_congr rfl
      intro n hn
      rw [max_eq_left (sub_nonneg.mpr ((Nat.le_floor_iff ht0).mp (mem_Icc.mp hn).2))]
    _ = f t := by
      apply sum_subset hsub
      intro n hn hnt
      have hnt' : t < (n:ℝ) := by
        by_contra! hh
        exact hnt (mem_Icc.mpr ⟨(mem_Icc.mp hn).1,Nat.le_floor hh⟩)
      rw [max_eq_right (sub_nonpos.mpr hnt'.le),zero_mul]

private theorem p_right {x : ℝ} (hx : 0 ≤ x) :
    HasDerivWithinAt integratedPsi (Chebyshev.psi x) (Set.Ioi x) x := by
  let f := fun t : ℝ => (t-x)*Chebyshev.psi x + integratedPsi x
  have hf : HasDerivAt f (Chebyshev.psi x) x := by
    dsimp only [f]
    simpa using (((hasDerivAt_id x).sub_const x).mul_const (Chebyshev.psi x)).add_const (integratedPsi x)
  apply hf.hasDerivWithinAt.congr_of_eventuallyEq _ (by simp [f])
  have right : Set.Ioi x ∈ 𝓝[>] x := self_mem_nhdsWithin
  have left : Set.Iio ((⌊x⌋₊:ℝ)+1) ∈ 𝓝[>] x :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (Nat.lt_floor_add_one x))
  filter_upwards [right,left] with t ht ht'
  change x < t at ht
  change t < (⌊x⌋₊:ℝ)+1 at ht'
  have hfloor : ⌊t⌋₊ = ⌊x⌋₊ := by
    apply le_antisymm _ (Nat.floor_mono ht.le)
    apply Nat.lt_succ_iff.mp
    exact (Nat.floor_lt (hx.trans ht.le)).mpr (by simpa using ht')
  have hpsi : Chebyshev.psi t = Chebyshev.psi x := by simp [Chebyshev.psi,hfloor]
  obtain ⟨lo,hi⟩ := secant_bounds hx ht.le
  rw [hpsi] at hi
  dsimp [f]
  linarith only [lo,hi]

private theorem Q_right {x : ℝ} (hx : 0 ≤ x) :
    HasDerivWithinAt Q (r x) (Set.Ioi x) x := by
  have hsq : HasDerivAt (fun t : ℝ => t^2/2) x x := by
    convert ((hasDerivAt_id x).pow 2).div_const 2 using 1 <;> simp
  exact (p_right hx).sub hsq.hasDerivWithinAt

theorem Q_cont {a b : ℝ} (ha : 0 ≤ a) : ContinuousOn Q (Set.Icc a b) :=
  (p_cont ha).sub ((continuous_id.pow 2).div_const 2).continuousOn

theorem integrated_by_parts {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (∫ t in a..b, r t*K t) =
      Q b*K b - Q a*K a - ∫ t in a..b, Q t*J t := by
  have hc : ContinuousOn Q (Set.Icc a b) := Q_cont (by linarith)
  have hq : ContinuousOn Q (Set.uIcc a b) := Set.uIcc_of_le hab ▸ hc
  have hk : ContinuousOn K (Set.uIcc a b) :=
    Set.uIcc_of_le hab ▸ GoldbachMertensSum.g_continuousOn ha
  have hr : IntervalIntegrable r volume a b :=
    Chebyshev.psi_mono.intervalIntegrable.sub (continuous_id.intervalIntegrable a b)
  have hj : IntervalIntegrable J volume a b := (J_cont ha).intervalIntegrable_of_Icc hab
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDeriv_right
    hq hk (u' := r) (v' := J) (fun x hx => Q_right (by
      rw [min_eq_left hab] at hx; linarith only [hx.1,ha]))
    (fun x hx => (kernel_deriv (by
      rw [min_eq_left hab] at hx; linarith only [hx.1,ha])).hasDerivWithinAt) hr hj
  linarith only [h]

private theorem first_abel {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    E₂Λ b - E₂Λ a = r b*GoldbachMertensSum.w b - r a*GoldbachMertensSum.w a +
      ∫ t in a..b, r t*K t := by
  have hc := GoldbachMertensSum.g_continuousOn (b:=b) ha
  have hdiff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ GoldbachMertensSum.w t :=
    fun _ ht => (GoldbachMertensSum.w_hasDerivAt (ha.trans ht.1)).differentiableAt
  have hderiv : IntegrableOn (deriv GoldbachMertensSum.w) (Set.Icc a b) := by
    apply (hc.neg.congr ?_).integrableOn_Icc
    intro t ht
    exact (GoldbachMertensSum.w_hasDerivAt (ha.trans ht.1)).deriv
  have hform := sum_mul_eq_sub_sub_integral_mul vonMangoldt (show 0 ≤ a by linarith)
    hab hdiff hderiv
  rw [← intervalIntegral.integral_of_le hab] at hform
  simp_rw [← Chebyshev.psi_eq_sum_Icc] at hform
  have hint : (∫ t in a..b, deriv GoldbachMertensSum.w t * Chebyshev.psi t) =
      -(∫ t in a..b, Chebyshev.psi t*K t) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    change deriv GoldbachMertensSum.w t * Chebyshev.psi t = -(Chebyshev.psi t*K t)
    rw [(GoldbachMertensSum.w_hasDerivAt (ha.trans ht.1)).deriv]
    ring
  rw [hint] at hform
  have hpsum : IntervalIntegrable (fun t => Chebyshev.psi t*K t) volume a b :=
    Chebyshev.psi_mono.intervalIntegrable.mul_continuousOn (Set.uIcc_of_le hab ▸ hc)
  have htsum : IntervalIntegrable (fun t => t*K t) volume a b :=
    GoldbachMertensSmooth.baseline_integrable ha hab
  have hrint : (∫ t in a..b, r t*K t) = (∫ t in a..b, Chebyshev.psi t*K t) -
      ∫ t in a..b, t*K t := by
    simp only [r, sub_mul]
    exact intervalIntegral.integral_sub hpsum htsum
  have hsum : (∑ n ∈ Finset.Ioc 0 ⌊a⌋₊, vonMangoldt n / ((n:ℝ)*log n)) +
      (∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, vonMangoldt n / ((n:ℝ)*log n)) =
      ∑ n ∈ Finset.Ioc 0 ⌊b⌋₊, vonMangoldt n / ((n:ℝ)*log n) := by
    rw [← sum_union (Ioc_disjoint_Ioc_of_le (le_refl ⌊a⌋₊)),
      Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) (Nat.floor_mono hab)]
  have hsum' : (∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, GoldbachMertensSum.w n * vonMangoldt n) =
      ∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, vonMangoldt n / ((n:ℝ)*log n) := by
    apply sum_congr rfl
    intro n _; unfold GoldbachMertensSum.w; ring
  rw [hsum'] at hform
  have baseline := GoldbachMertensSmooth.baseline ha hab
  change b*GoldbachMertensSum.w b-a*GoldbachMertensSum.w a +
    (∫ t in a..b,t*K t) = _ at baseline
  rw [hrint]
  unfold E₂Λ r
  linarith only [hform,hsum,baseline]

/-- Signed second-order Abel summation. The finite endpoint includes a possible
von Mangoldt jump, since the derivative used above is the right derivative. -/
theorem finite_identity {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    E₂Λ a = E₂Λ b + r a*GoldbachMertensSum.w a + Q a*K a -
      r b*GoldbachMertensSum.w b - Q b*K b + ∫ t in a..b, Q t*J t := by
  linarith only [first_abel ha hab, integrated_by_parts ha hab]

end WeightedSecondAbel

end

section

namespace WeightedSecondAbel
open Real MeasureTheory Filter Topology Asymptotics
open MertensHighPsi GoldbachMertensSource

private theorem elementary_size {t : ℝ} (ht : 2 ≤ t) :
    |r t| ≤ 8*t ∧ |Q t| ≤ 8*t^2 := by
  have htp : 0 < t := by linarith
  have hs := Real.sqrt_nonneg t
  have hrp := Real.sqrt_pos.mpr htp
  have hsq := Real.sq_sqrt htp.le
  have hslog : log t ≤ 2*sqrt t := by
    calc
      log t = log ((sqrt t)^2) := congrArg log hsq.symm
      _ = 2*log (sqrt t) := by rw [Real.log_pow]; norm_num
      _ ≤ _ := by linarith only [log_le_sub_one_of_pos hrp]
  have hp : Chebyshev.psi t ≤ 7*t := by
    have h4 := log_le_sub_one_of_pos (by norm_num : 0<(4:ℝ))
    nlinarith only [Chebyshev.psi_le (by linarith : 1≤t),
      mul_le_mul_of_nonneg_right h4 htp.le, mul_le_mul_of_nonneg_left hslog hs, hsq]
  have h0 : integratedPsi 0 = 0 := by simp [integratedPsi]
  obtain ⟨lo,hi⟩ := secant_bounds (u:=0) le_rfl htp.le
  have hP0 : 0 ≤ integratedPsi t := by simpa [h0] using lo
  have hP1 : integratedPsi t ≤ t*Chebyshev.psi t := by simpa [h0] using hi
  constructor
  · unfold r
    apply abs_le.mpr
    constructor <;> linarith only [hp,Chebyshev.psi_nonneg t,htp]
  · unfold Q
    apply abs_le.mpr
    constructor <;> nlinarith only [hP0, hP1, sq_nonneg t, mul_le_mul_of_nonneg_left hp htp.le]

private theorem boundary :
    Tendsto (fun t => E₂Λ t - (r t*GoldbachMertensSum.w t + Q t*K t)) atTop (𝓝 0) := by
  have hzero : Tendsto E₂Λ atTop (𝓝 0) := (isLittleO_one_iff ℝ).mp E₂Λ.bound'
  have hsmall : Tendsto (fun t => r t*GoldbachMertensSum.w t + Q t*K t) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a:=fun t : ℝ => 24 / log t)
    · filter_upwards [eventually_ge_atTop (exp 2)] with t ht
      have ht2 : 2 ≤ t := by linarith only [ht, add_one_le_exp (2:ℝ)]
      have htp : 0 < t := by linarith
      have hl2 : 2 ≤ log t := by simpa using log_le_log (exp_pos 2) ht
      have hl : 0 < log t := by linarith
      obtain ⟨hr,hq⟩ := elementary_size ht2
      have hden : 0 ≤ GoldbachMertensSum.w t := by unfold GoldbachMertensSum.w; positivity
      have hk : 0 ≤ K t := by unfold K GoldbachMertensSum.g; positivity
      rw [Real.norm_eq_abs]
      calc
        _ ≤ |r t| * GoldbachMertensSum.w t + |Q t| * K t := by
          simpa only [abs_mul,abs_of_nonneg hden,abs_of_nonneg hk] using
            abs_add_le (r t*GoldbachMertensSum.w t) (Q t*K t)
        _ ≤ 8*t*GoldbachMertensSum.w t + (8*t^2)*K t :=
          by linarith only [mul_le_mul_of_nonneg_right hr hden, mul_le_mul_of_nonneg_right hq hk]
        _ ≤ _ := by
          have ew : 8*t*GoldbachMertensSum.w t = 8/log t := by
            unfold GoldbachMertensSum.w; field_simp
          have ek : (8*t^2)*K t = 8*(log t+1)/(log t)^2 := by
            unfold K GoldbachMertensSum.g; field_simp
          rw [ew,ek]
          field_simp
          nlinarith only [mul_le_mul_of_nonneg_right hl2 hl.le, hl2]
    · simpa [div_eq_mul_inv] using (tendsto_const_nhds (x:=(24:ℝ))).mul
        (Real.tendsto_log_atTop.inv_tendsto_atTop)
  simpa using hzero.sub hsmall

/-- Removal of the remote endpoint requires no convergence hypothesis on the
integral. Its improper limit is a consequence of the finite identity. -/
theorem integral_limit {a : ℝ} (ha : 2 ≤ a) :
    Tendsto (fun b => ∫ t in a..b, Q t*J t) atTop
      (𝓝 (E₂Λ a-r a*GoldbachMertensSum.w a-Q a*K a)) := by
  have h : Tendsto (fun b => E₂Λ a-r a*GoldbachMertensSum.w a-Q a*K a -
      (E₂Λ b - (r b*GoldbachMertensSum.w b+Q b*K b))) atTop
      (𝓝 (E₂Λ a-r a*GoldbachMertensSum.w a-Q a*K a)) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x:=E₂Λ a-r a*GoldbachMertensSum.w a-Q a*K a)).sub boundary
  apply h.congr'
  filter_upwards [eventually_ge_atTop a] with b hb
  linarith only [finite_identity ha hb]

theorem improper_identity {a : ℝ} (ha : 2 ≤ a)
    (hi : IntegrableOn (fun t => Q t*J t) (Set.Ioi a)) :
    E₂Λ a = r a*GoldbachMertensSum.w a + Q a*K a + ∫ t in Set.Ioi a, Q t*J t := by
  have ht := tendsto_nhds_unique (integral_limit ha)
    (intervalIntegral_tendsto_integral_Ioi a hi tendsto_id)
  linarith only [ht]

/-- A uniform one-sided bound on finite signed integrals passes to the endpoint. -/
theorem lower_of_integral_bound {a C : ℝ} (ha : 2 ≤ a)
    (hC : ∀ b : ℝ, a ≤ b → -C ≤ ∫ t in a..b, Q t*J t) :
    r a*GoldbachMertensSum.w a + Q a*K a - C ≤ E₂Λ a := by
  have hl := ge_of_tendsto (integral_limit ha)
    ((eventually_ge_atTop a).mono (fun b hb => hC b hb))
  linarith only [hl]

end WeightedSecondAbel

end

section

namespace WeightedSecondAbel
open Real MeasureTheory
open GoldbachMertensSource

/-- Merge the finite-height shell estimate with the already controlled infinite tail. -/
theorem fourth_from_band {t : ℝ} (ht : 0 < t) (hL : 3000 ≤ log t)
    (hband : log t ≤ 1000000 →
      |Q t| ≤ t^2*((3000/log t)^4*1.754e-12+1e-26))
    (htail : 1000000 ≤ log t → |Q t| ≤ t^2/(log t)^5) :
    |Q t| ≤ 143*t^2/(log t)^4 := by
  have hp : 0 < log t := by linarith
  by_cases hm : log t ≤ 1000000
  · apply (hband hm).trans
    have hpow := pow_le_pow_left₀ hp.le hm 4
    have hfactor : (3000/log t)^4*1.754e-12+1e-26 ≤ 143/(log t)^4 := by
      rw [div_pow]
      field_simp
      nlinarith only [hpow]
    calc
      _ ≤ t^2*(143/(log t)^4) := mul_le_mul_of_nonneg_left hfactor (sq_nonneg t)
      _ = _ := by ring
  · apply (htail (le_of_not_ge hm)).trans
    have hf : 1/(log t)^5 ≤ 143/(log t)^4 := by
      calc
        1/(log t)^5 = (1/log t)/(log t)^4 := by ring
        _ ≤ _ := div_le_div_of_nonneg_right ((div_le_iff₀ hp).mpr (by linarith)) (by positivity)
    calc
      _ = t^2*(1/(log t)^5) := by ring
      _ ≤ t^2*(143/(log t)^4) := mul_le_mul_of_nonneg_left hf (sq_nonneg t)
      _ = _ := by ring

private theorem derivative_fourth {D t : ℝ} (ht : 2 ≤ t) :
    HasDerivAt (fun y : ℝ => D*2.002/(4*(log y)^4))
      (-(D*2.002/(t*(log t)^5))) t := by
  have hp : 0 < t := by linarith
  have hl : 0 < log t := log_pos (by linarith)
  change HasDerivAt (fun y : ℝ => D*2.002/(4*(log y)^4)) _ t
  have hd : HasDerivAt (fun y : ℝ => 4*(log y)^4) (16*(log t)^3/t) t := by
    convert (((hasDerivAt_log hp.ne').pow 4).const_mul 4) using 1 <;>
      try first | rfl | (funext z; rfl) | (norm_num; ring)
  convert (hasDerivAt_const t (D*2.002)).fun_div hd
    (show (4:ℝ)*(log t)^4 ≠ 0 by positivity) using 1 <;>
    try rfl
  field_simp [hl.ne',hp.ne']
  <;> ring

/-- The one-sided weighted error, with all finite and limiting integrals eliminated.
The constant 2.002 bounds the exact logarithmic derivative coefficient for log t≥2000. -/
theorem lower_fourth_2000 {a D : ℝ} (ha : 0 < a) (haL : 2000 ≤ log a) (hD : 0 ≤ D)
    (hQ : ∀ t ≥ a, |Q t| ≤ D*t^2/(log t)^4) :
    r a*GoldbachMertensSum.w a + Q a*K a - D*2.002/(4*(log a)^4) ≤ E₂Λ a := by
  have ha2 : 2 ≤ a := by linarith only [haL, log_le_sub_one_of_pos ha]
  apply lower_of_integral_bound ha2
  intro b hb
  let F := fun t : ℝ => -(D*2.002/(t*(log t)^5))
  have hfcont : ContinuousOn F (Set.Icc a b) := by
    intro t ht
    have htn : t ≠ 0 := (ha.trans_le ht.1).ne'
    have hln : log t ≠ 0 := (log_pos (by linarith [ht.1] : 1 < t)).ne'
    dsimp [F]
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := first | assumption |
      exact mul_ne_zero htn (pow_ne_zero _ hln)))
  have hFint : IntervalIntegrable F volume a b := hfcont.intervalIntegrable_of_Icc hb
  have hQint : IntervalIntegrable (fun t => Q t*J t) volume a b :=
    ((Q_cont ha.le).mul (J_cont ha2)).intervalIntegrable_of_Icc hb
  have horder : (∫ t in a..b, F t) ≤ ∫ t in a..b, Q t*J t := by
    apply intervalIntegral.integral_mono_on hb hFint hQint
    intro t ht
    have hp := ha.trans_le ht.1
    have hL := haL.trans (log_le_log ha ht.1)
    have hl : 0 < log t := by linarith
    have he : 2+3/log t+2/(log t)^2 ≤ (2.002:ℝ) := by
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_right hL hl.le, hL]
    have hid : (D*t^2/(log t)^4)*J t =
        -(D/(t*(log t)^5))*(2+3/log t+2/(log t)^2) := by
      unfold J; field_simp
    calc
      _ = -(D/(t*(log t)^5))*2.002 := by dsimp [F]; ring
      _ ≤ -(D/(t*(log t)^5))*(2+3/log t+2/(log t)^2) :=
        mul_le_mul_of_nonpos_left he (neg_nonpos.mpr (by positivity))
      _ = _ := hid.symm
      _ ≤ _ := mul_le_mul_of_nonpos_right ((le_abs_self _).trans (hQ t ht.1))
        (J_nonpos (ha2.trans ht.1))
  have hFTC : (∫ t in a..b, F t) = D*2.002/(4*(log b)^4) - D*2.002/(4*(log a)^4) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f:=fun y : ℝ => D*2.002/(4*(log y)^4)) _ hFint
    intro t ht
    rw [Set.uIcc_of_le hb] at ht
    exact derivative_fourth (ha2.trans ht.1)
  have hp : 0 ≤ D*2.002/(4*(log b)^4) := by positivity
  linarith only [horder, hFTC, hp]

theorem lower_fourth {a D : ℝ} (ha : 0 < a) (haL : 3000 ≤ log a) (hD : 0 ≤ D)
    (hQ : ∀ t ≥ a, |Q t| ≤ D*t^2/(log t)^4) :
    r a*GoldbachMertensSum.w a + Q a*K a - D*2.002/(4*(log a)^4) ≤ E₂Λ a :=
  lower_fourth_2000 ha (by linarith only [haL]) hD hQ

/-- A numerical endpoint and a single fourth-power envelope suffice for the frozen budget. -/
theorem mangoldt_lower_3000 {a : ℝ} (ha : 0 < a) (hL : 3000 ≤ log a)
    (hr : -(2.701e-6:ℝ)*a ≤ r a) (hQ : ∀ t ≥ a, |Q t| ≤ 143*t^2/(log t)^4) :
    -(2.71e-6:ℝ)/log a ≤ E₂Λ a := by
  have h := lower_fourth ha hL (by norm_num : 0 ≤ (143:ℝ)) hQ
  have hp : 0 < log a := by linarith
  have hrw : -(2.701e-6:ℝ)/log a ≤ r a*GoldbachMertensSum.w a := by
    have he : r a*GoldbachMertensSum.w a = (r a/a)/log a := by
      unfold GoldbachMertensSum.w; ring
    rw [he]
    exact div_le_div_of_nonneg_right ((le_div_iff₀ ha).mpr hr) hp.le
  have hK : 0 ≤ K a := by unfold K GoldbachMertensSum.g; positivity
  have hqsmall : -(1e-11:ℝ)/log a ≤ Q a*K a := by
    calc
      _ ≤ -(143*a^2/(log a)^4)*K a := by
        have ek : -(143*a^2/(log a)^4)*K a = -143*(log a+1)/(log a)^6 := by
          unfold K GoldbachMertensSum.g; field_simp <;> ring
        rw [ek]
        have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3000) hL 4
        apply (div_le_div_iff₀ hp (by positivity)).mpr
        have hsq := mul_le_mul_of_nonneg_right hpow (sq_nonneg (log a))
        have hL1 := mul_le_mul_of_nonneg_right hL hp.le
        nlinarith only [hsq,hL1,hp]
      _ ≤ _ := mul_le_mul_of_nonneg_right (abs_le.mp (hQ a le_rfl)).1 hK
  have hint : (143:ℝ)*2.002/(4*(log a)^4) ≤ 3e-9/log a := by
    apply (div_le_div_iff₀ (by positivity) hp).mpr
    have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3000) hL 3
    nlinarith only [mul_le_mul_of_nonneg_right hpow hp.le, hp]
  have hh : -(2.71e-6:ℝ)/log a ≤ -(2.701e-6:ℝ)/log a - 1e-11/log a - 3e-9/log a := by
    rw [← sub_div, ← sub_div]; exact div_le_div_of_nonneg_right (by norm_num) hp.le
  apply hh.trans
  apply le_trans _ h
  simpa only [sub_eq_add_neg,neg_div] using sub_le_sub (add_le_add hrw hqsmall) hint

/-- Pass to the strict prime sum and the coefficient of the frozen statement. -/
theorem strict_lower_3000 {a : ℝ} (ha : 0 < a) (hL : 3000 ≤ log a)
    (hr : -(2.701e-6:ℝ)*a ≤ r a) (hQ : ∀ t ≥ a, |Q t| ≤ 143*t^2/(log t)^4) :
    log (log a) + (eulerMascheroniConstant + ∑' p : Nat.Primes,
      (log (1 - 1/((p:ℕ):ℝ)) + 1/((p:ℕ):ℝ))) - 2964e-9/log a ≤
      ∑ p ∈ Finset.range ⌈a⌉₊ with Nat.Prime p, (1:ℝ)/p := by
  have hp : 0 < log a := by linarith
  have hpos (n : ℕ) : 0 ≤ M_eq_f n := by
    unfold M_eq_f
    by_cases hn : n.Prime
    · simp [hn]
    · simp only [hn,not_false_eq_true,ite_true]
      exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg
        (mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _))
  have hcmp := M_eq_f.HasSum.summable.sum_le_tsum (Finset.Ioc 0 ⌊a⌋₊) (fun n _ => hpos n)
  rw [M_eq_f.HasSum.tsum_eq] at hcmp
  have hE : -(2.71e-6:ℝ)/log a ≤ E₂p a := (mangoldt_lower_3000 ha hL hr hQ).trans
    (by linarith only [hcmp,E₂Λ_sub_E₂p_eq a])
  have hs : (log a)^5 / 120 ≤ a := by
    convert pow_div_factorial_le_exp (log a) hp.le 5 using 1 <;> norm_num [Nat.factorial,exp_log ha]
  have hcor : 1/a ≤ (1e-8:ℝ)/log a := by
    apply (div_le_div_iff₀ ha hp).mpr
    have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3000) hL 4
    nlinarith only [hs,mul_le_mul_of_nonneg_right hpow hp.le,hp]
  have hc := (ExplicitReciprocalTail.strict_endpoints a ha).2
  change log (log a) + ExplicitReciprocalTail.mertensConstant - _ ≤ ExplicitReciprocalTail.strictSum a
  rw [ExplicitReciprocalTail.constant_eq]
  change -(2.71e-6:ℝ)/log a ≤ ExplicitReciprocalTail.primeSum a - log (log a) - M at hE
  have hbudget : (1e-8:ℝ)/log a ≤ 2964e-9/log a + (-2.71e-6)/log a := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) hp.le
  linarith only [hE,hc,hcor,hbudget]

end WeightedSecondAbel

end

section

namespace MertensMiddleBand
open Real

theorem strict_mertens {x : ℝ} (hx : 0 < x) (hL : 3000 ≤ log x) :
    log (log x) + (eulerMascheroniConstant +
       ∑' p : Nat.Primes, (log (1 - 1 / ((p : ℕ) : ℝ)) + 1 / ((p : ℕ) : ℝ))) -
       2964e-9 / log x ≤ ∑ p ∈ Finset.range ⌈x⌉₊ with Nat.Prime p, (1 : ℝ) / p := by
  apply WeightedSecondAbel.strict_lower_3000 hx hL
  · unfold WeightedSecondAbel.r
    linarith only [MertensWeightedSecant.lower_psi_unconditional hx hL,hx]
  · intro t ht
    have hp := hx.trans_le ht
    have hLt := hL.trans (log_le_log hx ht)
    apply WeightedSecondAbel.fourth_from_band hp hLt
    · intro _
      exact MertensWeightedSecant.normalized_area_unconditional t hp (by linarith only [hLt])
    · intro h
      exact MertensHighRange.integrated hp (by linarith only [h])

end MertensMiddleBand
end

section

namespace WeightedSecondAbel
open Real Finset MeasureTheory GoldbachMertensSource

private theorem derivative_first {D t : ℝ} (ht : 2 ≤ t) :
    HasDerivAt (fun y : ℝ => D*2.031/log y)
      (-(D*2.031/(t*(log t)^2))) t := by
  have hp : 0 < t := by linarith
  have hl := (log_pos (by linarith : 1<t)).ne'
  convert (hasDerivAt_const t (D*2.031)).fun_div (hasDerivAt_log hp.ne') hl using 1 <;>
    first | rfl | (field_simp; ring)

/-- Signed second-order Abel estimate using just one power of log in the
majorant for the first integrated error. -/
theorem lower_first_power {a D : ℝ} (ha : 0<a) (haL : 100 ≤ log a) (hD : 0≤D)
    (hQ : ∀ t ≥ a, |Q t| ≤ D*t^2/log t) :
    r a*GoldbachMertensSum.w a + Q a*K a - D*2.031/log a ≤ E₂Λ a := by
  have ha2 : 2 ≤ a := by linarith only [haL, log_le_sub_one_of_pos ha]
  apply lower_of_integral_bound ha2
  intro b hb
  let F := fun t : ℝ => -(D*2.031/(t*(log t)^2))
  have hfcont : ContinuousOn F (Set.Icc a b) := by
    intro t ht
    have htn := (ha.trans_le ht.1).ne'
    have hln := (log_pos (by linarith [ht.1] : 1<t)).ne'
    dsimp [F]
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := first | assumption |
      exact mul_ne_zero htn (pow_ne_zero _ hln)))
  have hFi : IntervalIntegrable F volume a b := hfcont.intervalIntegrable_of_Icc hb
  have hQi : IntervalIntegrable (fun t => Q t*J t) volume a b :=
    ((Q_cont ha.le).mul (J_cont ha2)).intervalIntegrable_of_Icc hb
  have order : (∫ t in a..b, F t) ≤ ∫ t in a..b, Q t*J t := by
    apply intervalIntegral.integral_mono_on hb hFi hQi
    intro t ht
    have hp := ha.trans_le ht.1
    have hL := haL.trans (log_le_log ha ht.1)
    have hl : 0 < log t := by linarith
    have he : 2+3/log t+2/(log t)^2 ≤ (2.031:ℝ) := by
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_right hL hl.le, hL]
    have hid : (D*t^2/log t)*J t =
        -(D/(t*(log t)^2))*(2+3/log t+2/(log t)^2) := by
      unfold J; field_simp <;> ring
    calc
      _ = -(D/(t*(log t)^2))*2.031 := by dsimp [F]; ring
      _ ≤ -(D/(t*(log t)^2))*(2+3/log t+2/(log t)^2) :=
        mul_le_mul_of_nonpos_left he (neg_nonpos.mpr (by positivity))
      _ = _ := hid.symm
      _ ≤ _ := mul_le_mul_of_nonpos_right ((le_abs_self _).trans (hQ t ht.1)) (J_nonpos (ha2.trans ht.1))
  have hFTC : (∫ t in a..b, F t) = D*2.031/log b - D*2.031/log a := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun y : ℝ => D*2.031/log y) _ hFi
    intro t ht
    rw [Set.uIcc_of_le hb] at ht
    exact derivative_first (ha2.trans ht.1)
  have hl := haL.trans (log_le_log ha hb)
  have hp : 0 ≤ D*2.031/log b := div_nonneg (by positivity) (by linarith)
  linarith only [order,hFTC,hp]

/-- The inclusive Mangoldt lower bound, expressed in the normalized units of the task. -/
theorem mangoldt_of_first_budget {x D δ : ℝ} (hx : 0 < x) (hL : 100 ≤ log x)
    (hD : 0 ≤ D) (hr : x-Chebyshev.psi x ≤ δ*x)
    (hQ : ∀ t ≥ x, |Q t| ≤ D*t^2/log t)
    (hbudget : δ+2.051*D ≤ 2.95e-6) :
    -(2.95e-6:ℝ)/log x ≤ E₂Λ x := by
  have hp : 0 < log x := by linarith only [hL]
  have h := lower_first_power hx hL hD hQ
  have hrw : -δ/log x ≤ r x*GoldbachMertensSum.w x := by
    have eq : r x*GoldbachMertensSum.w x = (r x/x)/log x := by
      unfold GoldbachMertensSum.w; ring
    rw [eq]
    apply div_le_div_of_nonneg_right _ hp.le
    apply (le_div_iff₀ hx).mpr
    unfold r; linarith only [hr]
  have hk : 0 ≤ K x := by unfold K GoldbachMertensSum.g; positivity
  have hq : -(0.02*D)/log x ≤ Q x*K x := by
    calc
      _ ≤ -(D*x^2/log x)*K x := by
        have eq : -(D*x^2/log x)*K x = -D*(log x+1)/(log x)^3 := by
          unfold K GoldbachMertensSum.g; field_simp <;> ring
        rw [eq]
        have hb : (log x+1)*log x ≤ 0.02*(log x)^3 := by
          nlinarith only [mul_le_mul_of_nonneg_right hL hp.le,
            mul_le_mul_of_nonneg_right hL (sq_nonneg (log x)), hp]
        apply (div_le_div_iff₀ hp (pow_pos hp 3)).mpr
        nlinarith only [mul_le_mul_of_nonneg_left hb hD]
      _ ≤ _ := mul_le_mul_of_nonneg_right (abs_le.mp (hQ x le_rfl)).1 hk
  have hb : -(2.95e-6:ℝ)/log x ≤ -δ/log x + -(0.02*D)/log x - (D*2.031)/log x := by
    rw [← add_div, ← sub_div]
    apply div_le_div_of_nonneg_right _ hp.le
    linarith only [hbudget]
  exact (hb.trans (sub_le_sub_right (add_le_add hrw hq) _)).trans h

theorem mangoldt_floor {x : ℝ} (hx : 0<x) (hL : 100≤log x)
    (hr : x-Chebyshev.psi x ≤ (2.7e-6:ℝ)*x)
    (hQ : ∀ t ≥ x, |Q t| ≤ (1.2e-7:ℝ)*t^2/log t) :
    -(2.95e-6:ℝ)/log x ≤ E₂Λ x :=
  mangoldt_of_first_budget hx hL (by norm_num) hr hQ (by norm_num)

theorem strict_of_mangoldt {x : ℝ} (hx : 0 < x) (hL : 100 ≤ log x)
    (hE : -(2.95e-6:ℝ)/log x ≤ E₂Λ x) :
    log (log x) + (eulerMascheroniConstant + ∑' p : Nat.Primes,
      (log (1-1/((p:ℕ):ℝ)) + 1/((p:ℕ):ℝ))) - 2964e-9/log x ≤
      ∑ p ∈ Finset.range ⌈x⌉₊ with Nat.Prime p, (1:ℝ)/p := by
  have hp : 0 < log x := by linarith
  have hpos (n : ℕ) : 0 ≤ M_eq_f n := by
    unfold M_eq_f
    by_cases hn : n.Prime
    · simp [hn]
    · simp only [hn,not_false_eq_true,ite_true]
      exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg
        (mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _))
  have hs := M_eq_f.HasSum.summable.sum_le_tsum (Ioc 0 ⌊x⌋₊) (fun n _ => hpos n)
  rw [M_eq_f.HasSum.tsum_eq] at hs
  have hprime : -(2.95e-6:ℝ)/log x ≤ E₂p x := hE.trans (by
    linarith only [hs,E₂Λ_sub_E₂p_eq x])
  have hpow : (log x)^8/40320 ≤ x := by
    convert pow_div_factorial_le_exp (log x) hp.le 8 using 1 <;> norm_num [Nat.factorial,exp_log hx]
  have hcor : 1/x ≤ (1e-8:ℝ)/log x := by
    apply (div_le_div_iff₀ hx hp).mpr
    have hseven := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤100) hL 7
    nlinarith only [hpow,mul_le_mul_of_nonneg_right hseven hp.le,hp]
  have hc := (ExplicitReciprocalTail.strict_endpoints x hx).2
  change log (log x)+ExplicitReciprocalTail.mertensConstant-_ ≤ ExplicitReciprocalTail.strictSum x
  rw [ExplicitReciprocalTail.constant_eq]
  change _ ≤ ExplicitReciprocalTail.primeSum x-log (log x)-M at hprime
  have hbudget : (1e-8:ℝ)/log x ≤ 2964e-9/log x + (-2.95e-6)/log x := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) hp.le
  linarith only [hprime,hc,hcor,hbudget]

theorem first_from_floor_areas {t : ℝ} (ht : 0<t) (hL : 100≤log t)
    (hband : log t<3000 → |Q t| ≤ (4e-11:ℝ)*t^2) :
    |Q t| ≤ (1.2e-7:ℝ)*t^2/log t := by
  have hp : 0 < log t := by linarith
  by_cases hm : log t<3000
  · apply (hband hm).trans
    have hc : (4e-11:ℝ) ≤ 1.2e-7/log t :=
      (le_div_iff₀ hp).mpr (by linarith only [hm])
    calc
      _ ≤ (1.2e-7/log t)*t^2 := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
      _ = _ := by ring
  · have high : 3000≤log t := le_of_not_gt hm
    have hq : |Q t| ≤ 143*t^2/(log t)^4 := by
      apply fourth_from_band ht high
      · intro _
        exact MertensWeightedSecant.normalized_area_unconditional t ht (by linarith only [high])
      · intro he
        exact MertensHighRange.integrated ht (by linarith only [he])
    apply hq.trans
    have hc : (143:ℝ)/(log t)^4 ≤ 1.2e-7/log t := by
      apply (div_le_div_iff₀ (pow_pos hp 4) hp).mpr
      have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3000) high 3
      nlinarith only [mul_le_mul_of_nonneg_right hpow hp.le,hp]
    calc
      _ = (143/(log t)^4)*t^2 := by ring
      _ ≤ (1.2e-7/log t)*t^2 := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
      _ = _ := by ring

/-- The two unresolved analytic estimates need only hold on the finite log interval
100<L<3000. Every other step, including the infinite tail, is unconditional. -/
theorem frozen_of_floor_inputs
    (hψ : ∀ t : ℝ, exp 100 < t → log t < 3000 →
      t-Chebyshev.psi t ≤ (2.7e-6:ℝ)*t)
    (harea : ∀ t : ℝ, exp 100 < t → log t < 3000 → |Q t| ≤ (4e-11:ℝ)*t^2)
    (x : ℝ) (hx : exp 100 < x) :
    log (log x) + (eulerMascheroniConstant + ∑' p : Nat.Primes,
      (log (1-1/((p:ℕ):ℝ)) + 1/((p:ℕ):ℝ))) - 2964e-9/log x ≤
      ∑ p ∈ Finset.range ⌈x⌉₊ with Nat.Prime p, (1:ℝ)/p := by
  have hp := (exp_pos 100).trans hx
  have hL : 100 < log x := (lt_log_iff_exp_lt hp).mpr hx
  by_cases hm : log x < 3000
  · apply strict_of_mangoldt hp hL.le
    apply mangoldt_floor hp hL.le (hψ x hx hm)
    intro t ht
    exact first_from_floor_areas (hp.trans_le ht) (hL.le.trans (log_le_log hp ht))
      (harea t (hx.trans_le ht))
  · exact MertensMiddleBand.strict_mertens hp (le_of_not_gt hm)

end WeightedSecondAbel

end

section

open Complex Set

namespace MertensWeightedSecant

/-- Retaining the difference of the two explicit formulae saves a factor
of the ordinate in each low-frequency contribution. -/
theorem zero_secant_low {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {z : ℂ} (hβ : 0 ≤ z.re) (hγ : 0 < |z.im|) :
    ‖((b : ℂ) ^ (z+1) - (a : ℂ) ^ (z+1)) / (z*(z+1))‖ ≤
      (b-a) * b ^ z.re / |z.im| := by
  have hne : z ≠ -1 := by
    intro hz
    simp [hz] at hγ
  let f := fun y : ℝ => (y : ℂ) ^ (z+1) / (z+1)
  have hd (y : ℝ) (hy : y ∈ Icc a b) :
      HasDerivWithinAt f ((y : ℂ)^z) (Icc a b) y :=
    (hasDerivAt_ofReal_cpow_const' (ha.trans_le hy.1).ne' hne).hasDerivWithinAt
  have hnorm (y : ℝ) (hy : y ∈ Ico a b) : ‖(y : ℂ)^z‖ ≤ b ^ z.re := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (ha.trans_le hy.1)]
    exact Real.rpow_le_rpow (ha.trans_le hy.1).le hy.2.le hβ
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hd hnorm b (right_mem_Icc.mpr hab)
  have hzn : 0 < ‖z‖ := hγ.trans_le (abs_im_le_norm z)
  have heq : ((b : ℂ)^(z+1) - (a : ℂ)^(z+1))/(z*(z+1)) = (f b - f a) / z := by
    simp only [f, div_eq_mul_inv, mul_inv_rev]
    ring
  rw [heq, norm_div]
  calc
    _ ≤ (b ^ z.re * (b-a)) / ‖z‖ := div_le_div_of_nonneg_right h hzn.le
    _ ≤ _ := by
      rw [mul_comm (b ^ z.re)]
      exact div_le_div_of_nonneg_left
        (mul_nonneg (sub_nonneg.mpr hab) (Real.rpow_nonneg (ha.trans_le hab).le _)) hγ (abs_im_le_norm z)

/-- The complementary high-ordinate bound retains the inverse square. -/
theorem zero_secant_high {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {z : ℂ} (hβ : 0 ≤ z.re) (hγ : 0 < |z.im|) :
    ‖((b : ℂ) ^ (z+1) - (a : ℂ) ^ (z+1)) / (z*(z+1))‖ ≤
      (2 * b ^ (z.re+1)) / |z.im|^2 := by
  have hb := ha.trans_le hab
  have hden : |z.im|^2 ≤ ‖z‖*‖z+1‖ := by
    rw [sq]
    exact mul_le_mul (abs_im_le_norm z) (by simpa using abs_im_le_norm (z+1)) hγ.le (norm_nonneg _)
  have hnum : ‖(b : ℂ)^(z+1) - (a : ℂ)^(z+1)‖ ≤ 2 * b^(z.re+1) := by
    apply (norm_sub_le _ _).trans
    rw [Complex.norm_cpow_eq_rpow_re_of_pos ha, Complex.norm_cpow_eq_rpow_re_of_pos hb]
    simp only [Complex.add_re, Complex.one_re]
    linarith only [Real.rpow_le_rpow ha.le hab (show 0 ≤ z.re+1 by linarith)]
  rw [norm_div,norm_mul]
  exact div_le_div₀ (mul_nonneg (by norm_num) (Real.rpow_nonneg hb.le _))
    hnum (sq_pos_of_pos hγ) hden

end MertensWeightedSecant

end

section

open Complex Finset Real

namespace MertensWeightedSecant

noncomputable def zeroTerm (y : ℝ) (z : ℂ) : ℂ :=
  (analyticOrderNatAt riemannZeta z : ℂ) * (y : ℂ) ^ (z+1) / (z*(z+1))

private theorem finite_bound (a b T : ℝ) (ha : 2 ≤ a) (hab : a ≤ b) (hT : 3 ≤ T)
    (hγ : ∀ z : ℂ, 0 < z.re → z.re < 1 → riemannZeta z = 0 → 0 < |z.im|) :
    ∃ Z : Finset ℂ, (∀ z : ℂ, z ∈ Z ↔ 0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ T ∧ riemannZeta z = 0) ∧
      |(MertensHighPsi.integratedPsi b - MertensHighPsi.integratedPsi a) - (b^2-a^2)/2| ≤
      (∑ z ∈ Z, (analyticOrderNatAt riemannZeta z : ℝ) *
        min ((b-a)*b^z.re/|z.im|) (2*b^(z.re+1)/|z.im|^2)) +
        (2*b^2*(Real.log T+5)/T+4*b) + (2*a^2*(Real.log T+5)/T+4*a) := by
  classical
  obtain ⟨Z,hZ,hb⟩ := Conjectures.Goldbach.ZetaTruncatedExplicitPsi b T (ha.trans hab) hT
  obtain ⟨Z',hZ',haE⟩ := Conjectures.Goldbach.ZetaTruncatedExplicitPsi a T ha hT
  have eqZ : Z' = Z := by ext z; exact (hZ' z).trans (hZ z).symm
  subst Z'
  refine ⟨Z,hZ,?_⟩
  let S := fun y : ℝ => ∑ z ∈ Z, zeroTerm y z
  let err := fun y : ℝ => (MertensHighPsi.integratedPsi y : ℂ) - ((y^2/2 : ℝ) - S y)
  change ‖err b‖ ≤ _ at hb
  change ‖err a‖ ≤ _ at haE
  have hsum : ‖S b-S a‖ ≤ ∑ z ∈ Z, (analyticOrderNatAt riemannZeta z : ℝ) *
        min ((b-a)*b^z.re/|z.im|) (2*b^(z.re+1)/|z.im|^2) := by
    dsimp only [S]
    rw [← Finset.sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro z hz
    obtain ⟨hb0,hb1,_,hzeta⟩ := (hZ z).mp hz
    have hi := hγ z hb0 hb1 hzeta
    have low := zero_secant_low (by linarith : 0<a) hab hb0.le hi
    have high := zero_secant_high (by linarith : 0<a) hab hb0.le hi
    have hzid : zeroTerm b z - zeroTerm a z = (analyticOrderNatAt riemannZeta z : ℂ) *
        (((b:ℂ)^(z+1)-(a:ℂ)^(z+1))/(z*(z+1))) := by unfold zeroTerm; ring
    rw [hzid,norm_mul,Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (le_min low high) (Nat.cast_nonneg _)
  set A := (MertensHighPsi.integratedPsi b-MertensHighPsi.integratedPsi a) - (b^2-a^2)/2
  have hid : (A : ℂ) = (err b-err a) - (S b-S a) := by
    dsimp [A, err]
    push_cast
    ring
  have hh := (norm_sub_le (err b-err a) (S b-S a)).trans
    (add_le_add ((norm_sub_le (err b) (err a)).trans (add_le_add hb haE)) hsum)
  rw [← hid, Complex.norm_real, Real.norm_eq_abs] at hh
  linarith only [hh]

/-- One-sided pointwise psi estimate obtained by subtracting the explicit
formulae before splitting zeros into shells. -/
theorem lower_psi_from_finite_spectrum (x h T : ℝ) (hh : 0 < h) (ha : 2 ≤ x-h)
    (hT : 3 ≤ T)
    (hγ : ∀ z : ℂ, 0 < z.re → z.re < 1 → riemannZeta z = 0 → 0 < |z.im|) :
    ∃ Z : Finset ℂ, (∀ z : ℂ, z ∈ Z ↔ 0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ T ∧ riemannZeta z = 0) ∧
      h*(x-Chebyshev.psi x) ≤ h^2/2 +
        (∑ z ∈ Z, (analyticOrderNatAt riemannZeta z : ℝ) *
          min (h*x^z.re/|z.im|) (2*x^(z.re+1)/|z.im|^2)) +
          (2*x^2*(Real.log T+5)/T+4*x) + (2*(x-h)^2*(Real.log T+5)/T+4*(x-h)) := by
  obtain ⟨Z,hZ,H⟩ := finite_bound (x-h) x T ha (by linarith) hT hγ
  have hs := (MertensHighPsi.secant_bounds (by linarith : 0 ≤ x-h) (show x-h ≤ x by linarith)).2
  rw [sub_sub_cancel] at H hs
  refine ⟨Z,hZ,?_⟩
  nlinarith only [(abs_le.mp H).1,hs]

end MertensWeightedSecant

end

section

namespace MertensCountedBand
open Real Finset MertensWeightedSecant

noncomputable abbrev step2200 : ℝ := 2.7e-6

private theorem reduced_min {x g : ℝ} (hx : 0 < x) (hg : 0 < g) (b : ℝ) :
    min ((step2200*x)*x^b/g) (2*x^(b+1)/g^2) =
      ((step2200*x)*x) * (x^(b-1)/g^2 * min g (2/step2200)) := by
  have hp : x^b = x^(b-1)*x := by
    rw [← Real.rpow_add_one hx.ne', sub_add_cancel]
  let c := ((step2200*x)*x)*(x^(b-1)/g^2)
  have hc : 0 ≤ c := by dsimp [c,step2200]; positivity
  have h1 : (step2200*x)*x^b/g = c*g := by
    rw [hp]; dsimp [c]; field_simp
  have h2 : 2*x^(b+1)/g^2 = c*(2/step2200) := by
    rw [Real.rpow_add_one hx.ne',hp]; dsimp [c,step2200]; ring
  rw [h1,h2,← mul_min_of_nonneg _ _ hc]
  unfold c
  ring

/-- From the two-sided ordinate powers inside the finite spectral sum,
only a *lower* estimate on psi is needed for the one-sided Mertens bound. -/
theorem lower_psi_of_slope {x S : ℝ} (hx : 0<x) (hL : 100 ≤ log x)
    (hγ : ∀ z : ℂ, 0 < z.re → z.re < 1 → riemannZeta z = 0 → 0 < |z.im|)
    (hspectrum : ∀ Z : Finset ℂ, ZeroSet Z →
      (∑ z ∈ Z, ((analyticOrderNatAt riemannZeta z : ℝ)/|z.im|^2)*x^(z.re-1) *
        min |z.im| (2/step2200)) ≤ S) :
    x-Chebyshev.psi x ≤ (1.350001e-6+S)*x := by
  let h := step2200*x
  have hh : 0 < h := mul_pos (by norm_num [step2200]) hx
  have hxhi : 50 < x := by linarith only [hL,log_le_sub_one_of_pos hx]
  have hl : 2 ≤ x-h := by dsimp [h,step2200]; linarith
  obtain ⟨Z,hZ,H⟩ := lower_psi_from_finite_spectrum x h cutHeight hh hl (by norm_num [cutHeight]) hγ
  have heq : (∑ z ∈ Z, (analyticOrderNatAt riemannZeta z : ℝ) *
      min (h*x^z.re/|z.im|) (2*x^(z.re+1)/|z.im|^2)) =
      h*x*(∑ z ∈ Z, ((analyticOrderNatAt riemannZeta z : ℝ)/|z.im|^2)*x^(z.re-1) *
        min |z.im| (2/step2200)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z hz
    obtain ⟨hz1,hz2,_,hz3⟩ := (hZ z).mp hz
    rw [show min (h*x^z.re/|z.im|) (2*x^(z.re+1)/|z.im|^2) = _ from
      reduced_min hx (hγ z hz1 hz2 hz3) z.re]
    dsimp only [h]
    ring
  rw [heq] at H
  let E := 2*x^2*(log cutHeight+5)/cutHeight+4*x
  have hcp : 0 ≤ (log cutHeight+5)/cutHeight := by
    exact div_nonneg (by linarith [log_nonneg (show 1 ≤ cutHeight by norm_num [cutHeight])])
      (by norm_num [cutHeight])
  have hsq : (x-h)^2 ≤ x^2 := sq_le_sq₀ (by linarith) hx.le |>.mpr (by linarith)
  have hside : 2*(x-h)^2*(log cutHeight+5)/cutHeight+4*(x-h) ≤ E := by
    dsimp [E]
    nlinarith only [mul_le_mul_of_nonneg_right hsq hcp,hh]
  have hx2 : 0 < x^2 := sq_pos_of_pos hx
  have hE : E ≤ 1e-26*x^2 := by
    have hr := mul_le_mul_of_nonneg_right (cutoff_remainder_from_hundred x hx (by linarith)) hx2.le
    have hi : (4/x)*x^2 = 4*x := by field_simp
    dsimp [E]
    nlinarith only [hr,hi]
  have hsp := mul_le_mul_of_nonneg_left (hspectrum Z hZ) (mul_nonneg hh.le hx.le)
  have hn : 0 ≤ x^2 := sq_nonneg _
  apply le_of_mul_le_mul_left (a:=h) _ hh
  change h*(x-Chebyshev.psi x) ≤ h*((1.350001e-6+S)*x)
  dsimp only [E] at hside hE
  dsimp only [h,step2200] at H hsp hside ⊢
  nlinarith only [H,hsp,hside,hE,hn]


theorem lower_psi_of_counted {x : ℝ} (hx : 0<x) (hL : 2200 ≤ log x)
    (hγ : ∀ z : ℂ, 0 < z.re → z.re < 1 → riemannZeta z = 0 → 0 < |z.im|)
    (hspectrum : ∀ Z : Finset ℂ, ZeroSet Z →
      (∑ z ∈ Z, ((analyticOrderNatAt riemannZeta z : ℝ)/|z.im|^2)*x^(z.re-1) *
        min |z.im| (2/step2200)) ≤ (1.549e-6 : ℝ)) :
    x-Chebyshev.psi x ≤ (2.90e-6 : ℝ)*x := by
  have h := lower_psi_of_slope hx (by linarith only [hL]) hγ hspectrum
  linarith only [h,hx]

end MertensCountedBand
end

section

namespace MertensRefinedBand
open Real MertensWeightedSecant

def spectrumAt (x : ℝ) : Prop := ∀ Z : Finset ℂ, ZeroSet Z →
    (∑ z ∈ Z, ((analyticOrderNatAt riemannZeta z:ℝ)/|z.im|^2)*x^(z.re-1)) ≤ 2.4e-12 ∧
    (∑ z ∈ Z, ((analyticOrderNatAt riemannZeta z:ℝ)/|z.im|^2)*x^(z.re-1)*
      min |z.im| (2/(2.7e-6:ℝ))) ≤ 1.58e-6

private theorem height_pos (z : ℂ) (h0 : 0 < z.re) (h1 : z.re < 1) (hz : riemannZeta z = 0) :
    0 < |z.im| := by linarith only [zero_height_four z ⟨h0,h1,hz⟩]

theorem strict_of_spectrum {K : ℝ} (hK : 100 ≤ K)
    (spectral : ∀ t : ℝ, 0 < t → K ≤ log t → log t < 3000 → spectrumAt t)
    {x : ℝ} (hx : 0 < x) (hL : K ≤ log x) :
    log (log x) + (eulerMascheroniConstant +
       ∑' p : Nat.Primes, (log (1 - 1 / ((p : ℕ) : ℝ)) + 1 / ((p : ℕ) : ℝ))) -
       2964e-9 / log x ≤ ∑ p ∈ Finset.range ⌈x⌉₊ with Nat.Prime p, (1 : ℝ) / p := by
  by_cases high : 3000 ≤ log x
  · exact MertensMiddleBand.strict_mertens hx high
  have h100 := hK.trans hL
  apply WeightedSecondAbel.strict_of_mangoldt hx h100
  apply WeightedSecondAbel.mangoldt_of_first_budget (D := 8e-9) (δ := 1.350001e-6+1.58e-6)
    hx h100 (by norm_num)
  · exact MertensCountedBand.lower_psi_of_slope hx h100 height_pos
      (fun Z hz => (spectral x hx hL (lt_of_not_ge high) Z hz).2)
  · intro t ht
    have hp := hx.trans_le ht
    have hLt := hL.trans (log_le_log hx ht)
    have hlog := hK.trans hLt
    have hpos : 0 < log t := by linarith only [hlog]
    by_cases mid : log t < 3000
    · have h := integrated_of_spectral_mass (B := 2.4e-12) hp hlog height_pos
          (fun Z hz => (spectral t hp hLt mid Z hz).1)
      apply h.trans
      have he : 2.4e-12+1e-26 ≤ 8e-9/log t := (le_div_iff₀ hpos).mpr (by linarith only [mid])
      calc _ ≤ t^2*(8e-9/log t) := mul_le_mul_of_nonneg_left he (sq_nonneg t)
           _ = _ := by ring
    · have htop := le_of_not_gt mid
      have h : |WeightedSecondAbel.Q t| ≤ 143*t^2/(log t)^4 := by
        apply WeightedSecondAbel.fourth_from_band hp htop
        · intro _
          exact normalized_area_unconditional t hp (by linarith only [htop])
        · intro he
          exact MertensHighRange.integrated hp (by linarith only [he])
      apply h.trans
      have he : 143/(log t)^4 ≤ 8e-9/log t := by
        apply (div_le_div_iff₀ (pow_pos hpos 4) hpos).mpr
        have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3000) htop 3
        nlinarith only [mul_le_mul_of_nonneg_right hh hpos.le,hpos]
      calc _ = (143/(log t)^4)*t^2 := by ring
           _ ≤ (8e-9/log t)*t^2 := mul_le_mul_of_nonneg_right he (sq_nonneg t)
           _ = _ := by ring
  · norm_num

end MertensRefinedBand
end

section

namespace MertensCountedBand

def subLogMilli : ℕ → ℕ
  | 0 => 118 | 1 => 224 | 2 => 319 | 3 => 406
  | 4 => 486 | 5 => 560 | 6 => 629 | _ => 694

def gridQ (n : ℕ) : ℚ := (2:ℚ)^(n/8)*(8+(Nat.mod n 8 : ℕ))/8
def upperQ (n : ℕ) : ℚ := (2:ℚ)^(n/8)*(9+(Nat.mod n 8 : ℕ))/8
def logCapQ (n : ℕ) : ℚ :=
  (693148/1000000:ℚ)*(n/8 : ℕ) + (subLogMilli (Nat.mod n 8):ℚ)/1000
def denQ (n : ℕ) : ℚ := 10*(logCapQ n + 2/upperQ n)
def bandK (n : ℕ) : ℕ := ⌊(2200:ℚ)/(693148/1000000 * denQ n)⌋₊
def residualQ (n : ℕ) : ℚ := 2200/denQ n - (693148/1000000:ℚ)*bandK n
def offWeightQ (n : ℕ) : ℚ := 1 / ((2:ℚ)^(bandK n)*(1+residualQ n/4)^4)
def onWeightQ : ℚ := 1/(2:ℚ)^1000
def countCapQ (n : ℕ) : ℚ :=
  (((upperQ n-gridQ n)*max 0 (logCapQ n-18/10))/(314/100)+8/10*logCapQ n+20)/(gridQ n)^2
def bandWeightQ (n : ℕ) : ℚ := countCapQ n*(offWeightQ n+onWeightQ)/2

noncomputable def grid (n : ℕ) : ℝ := gridQ n
noncomputable def upper (n : ℕ) : ℝ := upperQ n
noncomputable def logCap (n : ℕ) : ℝ := logCapQ n
noncomputable def den (n : ℕ) : ℝ := denQ n
noncomputable def offWeight (n : ℕ) : ℝ := offWeightQ n
noncomputable def onWeight : ℝ := onWeightQ
noncomputable def countCap (n : ℕ) : ℝ := countCapQ n
noncomputable def bandWeight (n : ℕ) : ℝ := bandWeightQ n

theorem grid_eq (n : ℕ) : grid n = (2:ℝ)^(n/8)*(8+(Nat.mod n 8 : ℕ))/8 := by
  simp [grid,gridQ]
theorem upper_eq (n : ℕ) : upper n = (2:ℝ)^(n/8)*(9+(Nat.mod n 8 : ℕ))/8 := by
  simp [upper,upperQ]
theorem logCap_eq (n : ℕ) : logCap n = 0.693148*(n/8 : ℕ)+(subLogMilli (Nat.mod n 8):ℝ)/1000 := by
  simp [logCap,logCapQ] <;> norm_num
theorem den_eq (n : ℕ) : den n = 10*(logCap n+2/upper n) := by
  simp [den,denQ,logCap,upper]
theorem offWeight_eq (n : ℕ) : offWeight n =
    1/((2:ℝ)^(bandK n)*(1+(2200/den n-0.693148*(bandK n:ℝ))/4)^4) := by
  simp [offWeight,offWeightQ,residualQ,den]; norm_num
theorem onWeight_eq : onWeight = 1/(2:ℝ)^1000 := by simp [onWeight,onWeightQ]
theorem countCap_eq (n : ℕ) : countCap n =
    (((upper n-grid n)*max 0 (logCap n-1.8))/3.14+0.8*logCap n+20)/(grid n)^2 := by
  simp [countCap,countCapQ,upper,grid,logCap]; norm_num
theorem bandWeight_eq (n : ℕ) : bandWeight n = countCap n*(offWeight n+onWeight)/2 := by
  simp [bandWeight,bandWeightQ,countCap,offWeight,onWeight]

end MertensCountedBand
end

section

namespace MertensOffsetBand
open MertensCountedBand

def bandDenQ (n : ℕ) : ℚ := max 2 ((97/10)*(logCapQ n-143/100))

/-- For an ordinate-dependent zero-free denominator d and a log x threshold K,
round K/d down to a power of two and use a fourth-power bound on the residual. -/
def bits (K : ℕ) (d : ℚ) : ℕ := ⌊(K:ℚ)/(693148/1000000*d)⌋₊
def residual (K : ℕ) (d : ℚ) : ℚ := K/d-(693148/1000000:ℚ)*bits K d
def decayQ (K : ℕ) (d : ℚ) : ℚ := 1/((2:ℚ)^(bits K d)*(1+residual K d/4)^4)
def weightQ (K : ℕ) (n : ℕ) : ℚ := countCapQ n*(decayQ K (bandDenQ n)+onWeightQ)/2

noncomputable def bandDen (n : ℕ) : ℝ := bandDenQ n
noncomputable def off (K : ℕ) (n : ℕ) : ℝ := decayQ K (bandDenQ n)
noncomputable def weight (K : ℕ) (n : ℕ) : ℝ := weightQ K n

theorem bandDen_eq (n : ℕ) : bandDen n = max 2 (9.7*(logCap n-1.43)) := by
  simp [bandDen,bandDenQ,logCap]; norm_num

theorem weight_eq (K n : ℕ) : weight K n = countCap n*(off K n+onWeight)/2 := by
  simp [weight,weightQ,countCap,off,onWeight]

private def rounded (q : ℚ) : ℚ := (⌈q*10^25⌉ : ℤ)/(10^25 : ℚ)
private theorem le_rounded (q : ℚ) : q ≤ rounded q :=
  (le_div_iff₀ (by norm_num)).2 (Int.le_ceil _)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 9000000 in
private theorem rounded_mass :
    (∑ n ∈ Finset.Ico 16 800, rounded (weightQ 1944 n)) ≤ (24/10^13 : ℚ) := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 9000000 in
private theorem rounded_slope :
    (∑ n ∈ Finset.Ico 16 800, rounded (weightQ 1944 n * min (upperQ n) (20000000/27))) ≤
      (1549/10^9 : ℚ) := by
  decide +kernel

theorem mass_sum : (∑ n ∈ Finset.Ico 16 800, weight 1944 n) ≤ (2.4e-12 : ℝ) := by
  have h := (Finset.sum_le_sum (fun n (_ : n∈Finset.Ico 16 800) =>
    le_rounded (weightQ 1944 n))).trans rounded_mass
  have hr := (Rat.cast_le (K:=ℝ)).mpr h
  push_cast at hr
  change (∑ n ∈ Finset.Ico 16 800, (weightQ 1944 n:ℝ)) ≤ _
  convert hr using 1 <;> norm_num

theorem slope_sum :
    (∑ n ∈ Finset.Ico 16 800, weight 1944 n * min (upper n) (2/2.7e-6)) ≤ (1.549e-6 : ℝ) := by
  have h := (Finset.sum_le_sum (fun n (_ : n∈Finset.Ico 16 800) =>
    le_rounded (weightQ 1944 n * min (upperQ n) (20000000/27)))).trans rounded_slope
  have hr := (Rat.cast_le (K:=ℝ)).mpr h
  push_cast at hr
  change (∑ n ∈ Finset.Ico 16 800, (weightQ 1944 n:ℝ)*min (upperQ n:ℝ) (2/2.7e-6)) ≤ _
  convert hr using 1 <;> norm_num

end MertensOffsetBand

end

section

namespace MertensStechkin

open Complex Real SchoenfeldRH

private theorem log_two_pi_lower : (1.835:ℝ) ≤ Real.log (2*Real.pi) := by
  have hπ : (2:ℝ)*3*(157/150) ≤ 2*Real.pi := by linarith only [Real.pi_gt_d2]
  have h := Real.log_le_log (by norm_num : 0 < (2:ℝ)*3*(157/150)) hπ
  rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)] at h
  have hδ := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<157/150)
  norm_num at hδ
  linarith only [h,hδ,Real.log_two_gt_d9,Real.log_three_gt_d9]

private theorem weight_sharp_lower : (0.447:ℝ) ≤ weight := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have hp := Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<5)
  have hu : Real.sqrt 5 ≤ 2.237 := by nlinarith only [hs,sq_nonneg (Real.sqrt 5-2.237)]
  unfold weight
  exact (le_div_iff₀ hp).mpr (by linarith only [hu])

/-- The degree-four polynomial isolates the nearest off-line zero after the
    Stechkin difference. The two analytic bounds appear explicitly here. -/
private theorem degree_four_offset
    (hreal : ∀ {s : ℝ}, 1<s → s≤4/3 → contrast s 0 ≤ 1/(s-1)-1/5)
    (hcomp : ∀ {s t : ℝ}, 1<s → s≤4/3 → 14≤|t| →
      completion s t - weight * completion (shift s) t ≤
        (1-weight)*Real.log (|t|/(2*Real.pi))/2 + 18/t^2)
    {ρ : ℂ} (hz : riemannXi ρ = 0) (hb : 1/2 < ρ.re) (ht : 14 ≤ |ρ.im|) :
    ρ.re ≤ 1-1/(9.7*(Real.log |ρ.im|-1.43)) := by
  let t := ρ.im
  let L := Real.log |t|-1.43
  have htab : 0 < |t| := by change 14 ≤ |t| at ht; linarith
  have hL1 : 1 ≤ L := by
    have h := Real.log_le_log (by norm_num : (0:ℝ)<12) (show (12:ℝ)≤|t| by linarith only [ht])
    rw [show (12:ℝ)=3*2^2 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    dsimp only [L]
    linarith only [h,Real.log_two_gt_d9,Real.log_three_gt_d9]
  have hL : 0 < L := by linarith
  let s := 1+1/(3*L)
  have hs : 1<s := by
    have hd : 0<1/(3*L) := by positivity
    dsimp only [s]; linarith
  have hs' : s≤4/3 := by
    have h' : 1/(3*L) ≤ 1/3 := by
      apply (div_le_div_iff₀ (by positivity : 0<3*L) (by norm_num : (0:ℝ)<3)).2
      linarith
    dsimp only [s]; linarith
  have hshift := shift_id hs
  have hst : s ≤ shift s := by
    by_contra! hh
    have hsq := mul_self_le_mul_self (by linarith [hshift.1] : 0 ≤ shift s) hh.le
    nlinarith only [hsq,hshift.1,hshift.2.1]
  have hw := weight_bounds
  have hlower : 0 ≤ 1-weight := by linarith
  have hc (k : ℝ) (hk : 1 ≤ k) :
      completion s (k*t)-weight*completion (shift s) (k*t) ≤
        (1-weight)*(L+Real.log k-0.405)/2+18/(k*14)^2 := by
    have hkp : 0 < k := by linarith
    have habs : |k*t|=k*|t| := by rw [abs_mul,abs_of_pos hkp]
    have h14 : 14 ≤ |k*t| := by
      rw [habs]; exact ht.trans (le_mul_of_one_le_left htab.le hk)
    have hlog : Real.log (|k*t|/(2*Real.pi)) ≤ L+Real.log k-0.405 := by
      rw [Real.log_div (by positivity : |k*t|≠0) (by positivity), habs, Real.log_mul hkp.ne' htab.ne']
      dsimp only [L]
      linarith only [log_two_pi_lower]
    have hsq : (k*14)^2 ≤ (k*t)^2 := by
      have := pow_le_pow_left₀ (by positivity : 0≤k*14)
        (mul_le_mul_of_nonneg_left ht hkp.le) 2
      simpa only [mul_pow,sq_abs] using this
    calc _ ≤ _ := hcomp hs hs' h14
         _ ≤ _ := add_le_add
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog hlower) (by norm_num))
            (div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq)
  have h1 := hc 1 (by norm_num)
  norm_num only [one_mul, Real.log_one, add_zero] at h1
  have hi := isolate_contrast hs hz hb
  change contrast s t + 1/(s-ρ.re) ≤ completion s t - weight*completion (shift s) t at hi
  have h1' := hi.trans h1
  have h2 := (contrast_bound hs (2*t)).trans (hc 2 (by norm_num))
  have h3 := (contrast_bound hs (3*t)).trans (hc 3 (by norm_num))
  have h4 := (contrast_bound hs (4*t)).trans (hc 4 (by norm_num))
  have h0 := hreal hs hs'
  have hpos : 0 ≤ weighted (contrast s) t :=
    contrast_nonneg hs hst (by linarith : weight≤1) t
  unfold weighted at hpos
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    simpa only [Nat.cast_ofNat, show (2:ℝ)^2 = 4 by norm_num] using Real.log_pow (2:ℝ) 2
  have hoff : 49*Real.log 2+20*Real.log 3+4*Real.log 4 ≤ 153*0.405 := by
    linarith only [hlog4,Real.log_two_lt_d9,Real.log_three_lt_d9]
  have hoff' := mul_le_mul_of_nonneg_left hoff hlower
  have hmain : 80*(1/(s-ρ.re)) ≤ 47*(1/(s-1)) +
      153/2*((1-weight)*L) := by
    linarith only [hpos,h0,h1',h2,h3,h4,hoff']
  have hinv : 1/(s-1)=3*L := by dsimp [s]; field_simp <;> ring
  rw [hinv] at hmain
  have hwl := mul_le_mul_of_nonneg_right weight_sharp_lower hL.le
  have hden : 0<s-ρ.re := by linarith only [hs,(SchoenfeldRH.riemannXi_zero_re_mem hz).2]
  have hfinal : 80/(s-ρ.re) ≤ 183.3045 * L := by
    rw [show 80/(s-ρ.re) = 80*(1/(s-ρ.re)) by ring]
    nlinarith only [hmain,hwl]
  have hmul := (div_le_iff₀ hden).mp hfinal
  have hprod : (s-1)*L = 1/3 := by dsimp [s]; field_simp <;> ring
  have hu : 1/(9.7*L) ≤ 1-ρ.re := by
    apply (div_le_iff₀ (by positivity : 0<9.7*L)).2
    nlinarith only [hmul,hprod]
  change ρ.re ≤ 1 - 1/(9.7*L)
  linarith only [hu]


/-- Global zero-free region retaining the four frequency offsets. The floor covers
zeros on the critical line, including the certified low-ordinate interval. -/
theorem zeta_region_offset {z : ℂ} (h0 : 0 < z.re) (h1 : z.re < 1)
    (hz : riemannZeta z = 0) :
    z.re ≤ 1 - 1 / max 2 ((9.7:ℝ)*(Real.log |z.im|-1.43)) := by
  have he := (XiZetaOrder.zero_iff riemannXi
    (fun _ h0 h1 => riemannXi_eq_mul_completedRiemannZeta h0 h1) z ⟨h0,h1⟩).mp hz
  by_cases hb : z.re ≤ 1/2
  · have hd := le_max_left (2:ℝ) (9.7*(Real.log |z.im|-1.43))
    have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) hd
    linarith only [hb,h]
  have ht : 14 ≤ |z.im| := by
    by_contra! hh
    have hsq := pow_le_pow_left₀ (abs_nonneg z.im) hh.le 2
    rw [sq_abs] at hsq
    have hb' := MertensLowZero.re_eq_half_of_im_sq_le_196 h0 h1 hz
      (by norm_num at hsq; linarith)
    exact hb hb'.le
  have near := degree_four_offset (ρ := z) (fun {s} hs hs' => by
      have hsmall' := difference_at_zero hs (le_trans hs' (by norm_num))
        (shift_id hs).1 weight_pos.le
      exact hsmall') (fun {s y} hs hs' hy => by
        have hshift := shift_id hs
        have hτ : shift s ≤ 3 := by
          by_contra! hn
          have hsq := pow_le_pow_left₀ (by linarith : 0 ≤ s) hs' 2
          nlinarith only [hsq,hshift.2.1, mul_nonneg (sub_nonneg.mpr hn.le)
            (show 0 ≤ shift s+2 by linarith [hshift.1])]
        exact completion_difference hs.le (le_trans hs' (by norm_num)) hshift.1.le hτ
          weight_pos.le weight_bounds.2 hy) he (lt_of_not_ge hb) ht
  have hu := Real.log_le_log (by norm_num : (0:ℝ)<12) (show (12:ℝ)≤|z.im| by linarith only [ht])
  rw [show (12:ℝ)=3*2^2 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow] at hu
  norm_num only [Nat.cast_ofNat] at hu
  have hp : 0 < (9.7:ℝ)*(Real.log |z.im|-1.43) := by linarith only [hu,Real.log_two_gt_d9,Real.log_three_gt_d9]
  exact near.trans (sub_le_sub_left (one_div_le_one_div_of_le hp (le_max_right _ _)) 1)

end MertensStechkin
end

section

namespace MertensCountedBand

open Real

private theorem subLog_upper (r : ℕ) (hr : r<8) :
    log ((9+(r:ℝ))/8) ≤ (subLogMilli r:ℝ)/1000 := by
  let t : ℝ := (subLogMilli r:ℝ)/1000
  have hpos : 0 < (9+(r:ℝ))/8 := by positivity
  apply (log_le_iff_le_exp hpos).2
  apply le_trans _ (sum_le_exp_of_nonneg (show 0 ≤ t by dsimp [t]; positivity) 7)
  dsimp [t]
  interval_cases r <;> norm_num [subLogMilli,Finset.sum_range_succ,Nat.factorial]

theorem log_upper_le (n : ℕ) : log (upper n) ≤ logCap n := by
  have hr := subLog_upper (Nat.mod n 8) (Nat.mod_lt _ (by decide))
  have hid : upper n = (2:ℝ)^(n/8)*((9+(Nat.mod n 8:ℕ))/8) := by rw [upper_eq]; ring
  rw [hid,log_mul (by positivity) (by positivity),log_pow,logCap_eq]
  have hlog := mul_le_mul_of_nonneg_left
    (show log 2 ≤ 0.693148 by linarith only [log_two_lt_d9]) (Nat.cast_nonneg (n/8) (α:=ℝ))
  linarith only [hlog,hr]

private theorem positive_upper (n : ℕ) : 0 < upper n := by rw [upper_eq]; positivity

private theorem positive_den (n : ℕ) : 0 < den n := by
  rw [den_eq,logCap_eq]
  have hu := positive_upper n
  positivity

private theorem step_height (n : ℕ) {y : ℝ} (hy : |y| ≤ upper n) :
    10*log (|y|+2) ≤ den n := by
  let G := upper n
  have hp : 0 < G := positive_upper n
  have hlog := log_le_log (show 0 < |y|+2 by positivity) (show |y|+2 ≤ G+2 by
    change |y|+2 ≤ upper n+2; linarith)
  have he : G+2 = G*(1+2/G) := by field_simp
  rw [he,log_mul hp.ne' (by positivity)] at hlog
  have haux := log_le_sub_one_of_pos (show 0<1+2/G by positivity)
  rw [den_eq]
  change 10*log (|y|+2) ≤ 10*(logCap n+2/G)
  have hcap : log G ≤ logCap n := log_upper_le n
  linarith only [hlog,hcap,haux]

private theorem residual_nonneg (n : ℕ) : 0 ≤ 2200/den n-0.693148*(bandK n:ℝ) := by
  have hd := positive_den n
  have hdq : 0 < denQ n := (Rat.cast_pos (K:=ℝ)).mp hd
  have hn : (bandK n:ℚ) ≤ (2200:ℚ)/(693148/1000000*denQ n) :=
    Nat.floor_le (by positivity)
  have hq := (Rat.cast_le (K:=ℝ)).mpr hn
  push_cast at hq
  change (bandK n:ℝ) ≤ 2200/(693148/1000000 * den n) at hq
  have hh := (le_div_iff₀ (by positivity : 0<693148/1000000*den n)).mp hq
  apply sub_nonneg.mpr
  apply (le_div_iff₀ hd).2
  linarith only [hh]

theorem off_weight_bound {x : ℝ} (hx : 0<x) (hL : 2200≤log x)
    {z : ℂ} (n : ℕ) (hγ : |z.im| ≤ upper n)
    (hstrip : z.re ≤ 1-1/(10*log (|z.im|+2))) :
    x^(z.re-1) ≤ offWeight n := by
  let c : ℝ := 0.693148
  let k := bandK n
  let s := 2200/den n-c*(k:ℝ)
  have hs : 0 ≤ s := residual_nonneg n
  have hD := positive_den n
  have hlogpos : 0 < 10*log (|z.im|+2) := by
    apply mul_pos (by norm_num) (log_pos (by linarith [abs_nonneg z.im]))
  have hh := one_div_le_one_div_of_le hlogpos (step_height n hγ)
  have hz := mul_le_mul_of_nonneg_right (hstrip.trans (sub_le_sub_left hh 1))
    (show 0 ≤ log x by linarith)
  have hl := mul_le_mul_of_nonneg_right hL (inv_nonneg.mpr hD.le)
  have hL' : log x*(z.re-1) ≤ -(2200/den n) := by
    rw [one_div] at hz
    rw [div_eq_mul_inv]
    linarith only [hz,hl]
  have hk : (2:ℝ)^k ≤ exp (c*(k:ℝ)) := by
    rw [mul_comm, exp_nat_mul]
    apply pow_le_pow_left₀ (by norm_num)
    exact (log_le_iff_le_exp (by norm_num : 0<(2:ℝ))).mp
      (by dsimp [c]; linarith only [log_two_lt_d9])
  have h1 : 0 ≤ 1+s/4 := by linarith
  have ht := pow_le_pow_left₀ h1 (by linarith only [add_one_le_exp (s/4)] : 1+s/4 ≤ exp (s/4)) 4
  have h4 : exp (s/4)^4 = exp s := by rw [←exp_nat_mul]; congr 1; push_cast; ring
  rw [h4] at ht
  have he := mul_le_mul hk ht (pow_nonneg h1 _) (exp_pos _).le
  rw [← exp_add,show c*(k:ℝ)+s=2200/den n by dsimp [s]; ring] at he
  rw [rpow_def_of_pos hx]
  apply (exp_le_exp.mpr hL').trans
  rw [exp_neg, offWeight_eq]
  change (exp (2200/den n))⁻¹ ≤ 1/((2:ℝ)^k*(1+s/4)^4)
  rw [←one_div]
  apply one_div_le_one_div_of_le _ he
  exact mul_pos (by positivity) (pow_pos (by linarith) _)

theorem on_weight_bound {x : ℝ} (hx : 0<x) (hL : 2200≤log x)
    {b : ℝ} (hb : b ≤ 1/2) : x^(b-1) ≤ onWeight := by
  have hl := mul_le_mul_of_nonneg_right hb (show 0 ≤ log x by linarith)
  have h : log x*(b-1) ≤ -(1000*log 2) := by linarith only [hl,hL,log_two_lt_d9]
  rw [rpow_def_of_pos hx,onWeight_eq]
  apply (exp_le_exp.mpr h).trans_eq
  rw [exp_neg, show 1000*log 2=(1000:ℕ)*log 2 by norm_num,exp_nat_mul,
    exp_log (by norm_num : 0<(2:ℝ)),one_div]

end MertensCountedBand

end

section

section
namespace MertensCountedBand

/-- A partition by ordinate windows (g,G], including both boundary cases.
The cut points may have arbitrary positive unequal spacing. -/
theorem sum_bands (Z : Finset ℂ) (cut : ℕ → ℝ) (f : ℂ → ℝ) (budget : ℕ → ℝ)
    (hlo : ∀ z ∈ Z, cut 16 < |z.im|) (hhi : ∀ z ∈ Z, |z.im| ≤ cut 800)
    (hmono : ∀ n ∈ Finset.Ico 16 800, cut n ≤ cut (n+1))
    (hband : ∀ n ∈ Finset.Ico 16 800,
      ∑ z ∈ Z.filter (fun z => cut n < |z.im| ∧ |z.im| ≤ cut (n+1)), f z ≤ budget n) :
    (∑ z ∈ Z, f z) ≤ ∑ n ∈ Finset.Ico 16 800, budget n := by
  classical
  let P := fun j : ℕ => Z.filter (fun z => |z.im| ≤ cut j)
  let S := fun j : ℕ => ∑ z ∈ P j, f z
  have h0 : S 16 = 0 := by
    have h : P 16 = ∅ := Finset.filter_eq_empty_iff.mpr (fun z hz => not_le_of_gt (hlo z hz))
    simp [S,h]
  have ht : P 800 = Z := Finset.filter_eq_self.mpr hhi
  have hstep (n : ℕ) (hn : n ∈ Finset.Ico 16 800) : S (n+1)-S n ≤ budget n := by
    have incl : P n ⊆ P (n+1) := by
      intro z hz
      obtain ⟨hzZ,ha⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨hzZ,ha.trans (hmono n hn)⟩
    have he : P (n+1) \ P n = Z.filter (fun z => cut n < |z.im| ∧ |z.im| ≤ cut (n+1)) := by
      ext z
      simp only [P,Finset.mem_sdiff,Finset.mem_filter]
      constructor
      · rintro ⟨⟨hz,hb⟩,ha⟩
        exact ⟨hz,lt_of_not_ge (fun hg => ha ⟨hz,hg⟩),hb⟩
      · rintro ⟨hz,ha,hb⟩
        exact ⟨⟨hz,hb⟩,fun hh => (not_le_of_gt ha) hh.2⟩
    have hs := Finset.sum_sdiff (f:=f) incl
    rw [he] at hs
    dsimp [S]
    linarith only [hs,hband n hn]
  have htel : ∑ j ∈ Finset.Ico 16 800, (S (j+1)-S j) = S 800-S 16 := by
    rw [Finset.sum_Ico_eq_sub _ (by decide),Finset.sum_range_sub,Finset.sum_range_sub]
    ring
  have h := Finset.sum_le_sum hstep
  rw [htel,h0,sub_zero] at h
  simpa only [S,ht] using h

end MertensCountedBand

end
end

section
section
namespace MertensCountedBand
open Real

private theorem log_two_pi_ge : (1.8 : ℝ) ≤ log (2*π) := by
  apply (Real.le_log_iff_exp_le (by positivity)).2
  have hexp : exp (1.8:ℝ) ≤ 6.28 := by
    apply le_of_pow_le_pow_left₀ (by decide : (5:ℕ) ≠ 0) (by norm_num)
    calc exp (1.8:ℝ)^5 = exp (9:ℝ) := by rw [←exp_nat_mul]; norm_num
         _ = exp 1^9 := by norm_num
         _ ≤ (2.72:ℝ)^9 := pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_d9]) _
         _ ≤ 6.28^5 := by norm_num
  linarith only [hexp, pi_gt_d2]

/-- The max includes the small bins below 2π where the main term of the
zero count decreases. -/
theorem rational_count_cap {g G ell : ℝ} (hg : 0 < g) (hG : g ≤ G)
    (hl : log G ≤ ell) :
    (2*((G-g)/(2*π)*log (G/(2*π))+0.2*(log g+log G)+10))/g^2 ≤
      (((G-g)*max 0 (ell-1.8))/3.14 + 0.8*ell+20)/g^2 := by
  have hGp : 0 < G := hg.trans_le hG
  have hπ : 0 < π := pi_pos
  have hlg := (log_le_log hg hG).trans hl
  have hlog : log (G/(2*π)) ≤ max 0 (ell-1.8) := by
    rw [Real.log_div hGp.ne' (by positivity)]
    exact (sub_le_sub hl log_two_pi_ge).trans (le_max_right ..)
  have hquot : (G-g)/π ≤ (G-g)/3.14 :=
    div_le_div_of_nonneg_left (sub_nonneg.mpr hG) (by norm_num) pi_gt_d2.le
  have hpart : 2*((G-g)/(2*π)*log (G/(2*π))) ≤ (G-g)*max 0 (ell-1.8)/3.14 := by
    calc _ = (G-g)/π*log (G/(2*π)) := by field_simp
         _ ≤ (G-g)/π * max 0 (ell-1.8) :=
           mul_le_mul_of_nonneg_left hlog (div_nonneg (sub_nonneg.mpr hG) hπ.le)
         _ ≤ (G-g)/3.14 * max 0 (ell-1.8) :=
           mul_le_mul_of_nonneg_right hquot (le_max_left ..)
         _ = _ := by ring
  apply div_le_div_of_nonneg_right _ (sq_nonneg g)
  linarith only [hpart,hl,hlg]

end MertensCountedBand
end
end

section

namespace MertensCountedBand

theorem grid_start : grid 16 = 4 := by norm_num [grid_eq]

theorem grid_end : grid 800 = (2:ℝ)^100 := by norm_num [grid_eq]

theorem grid_next (n : ℕ) : grid (n+1) = upper n := by
  rw [grid_eq,upper_eq]
  have parts (k : ℕ) : Nat.mod k 8 + 8*(k/8) = k := Nat.mod_add_div k 8
  have small (k : ℕ) : Nat.mod k 8 < 8 := Nat.mod_lt k (by decide)
  have a := parts n
  have b := parts (n+1)
  have c := small n
  have d := small (n+1)
  by_cases hi : Nat.mod n 8 = 7
  · have hdiv : (n+1)/8 = n/8+1 := by omega
    have hmod : Nat.mod (n+1) 8 = 0 := by omega
    rw [hdiv,hmod,hi,pow_succ]
    push_cast
    ring
  · have hdiv : (n+1)/8 = n/8 := by omega
    have hmod : Nat.mod (n+1) 8 = Nat.mod n 8+1 := by omega
    rw [hdiv,hmod]
    push_cast
    ring

theorem grid_le_upper (n : ℕ) : grid n ≤ upper n := by
  rw [grid_eq,upper_eq]
  gcongr <;> norm_num

theorem grid_mono : Monotone grid := monotone_nat_of_le_succ (fun n => by
  rw [grid_next]; exact grid_le_upper n)

theorem grid_ge_four {n : ℕ} (hn : n∈Finset.Ico 16 800) : 4 ≤ grid n := by
  simpa only [grid_start] using grid_mono (Finset.mem_Ico.mp hn).1

end MertensCountedBand

end

section

namespace MertensCountedBand
open Finset Real

/-- Number of zeros in a positive-ordinate band, with their full multiplicities.
Both endpoint errors from the accepted Rosser bound are retained. -/
theorem positive_band_count {a b : ℝ} (ha : 3 ≤ a) (hab : a ≤ b)
    (F : Finset ℂ)
    (hf : ∀ z ∈ F, 0 < z.re ∧ z.re < 1 ∧ a < z.im ∧ z.im ≤ b ∧ riemannZeta z = 0) :
    (∑ z ∈ F, (analyticOrderNatAt riemannZeta z : ℝ)) ≤
      (b-a)/(2*π)*log (b/(2*π)) + 0.2*(log a+log b) + 10 := by
  classical
  obtain ⟨A,hA,ea⟩ := Conjectures.Goldbach.ZetaZeroCountExplicit a ha
  obtain ⟨B,hB,eb⟩ := Conjectures.Goldbach.ZetaZeroCountExplicit b (ha.trans hab)
  have hsep : Disjoint F A := Finset.disjoint_left.mpr (fun {z} hf' ha' =>
    (not_lt_of_ge ((hA z).mp ha').2.2.2.1) (hf z hf').2.2.1)
  have hsub : F∪A ⊆ B := by
    intro z hz
    rw [hB]
    rcases Finset.mem_union.mp hz with hzF|hzA
    · obtain ⟨h0,h1,hi,hj,hz⟩ := hf z hzF
      exact ⟨h0,h1,by linarith,hj,hz⟩
    · obtain ⟨h0,h1,hi,hj,hz⟩ := (hA z).mp hzA
      exact ⟨h0,h1,hi,hj.trans hab,hz⟩
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun z:ℂ =>
    (analyticOrderNatAt riemannZeta z : ℝ)) hsub (fun _ _ _ => by positivity)
  rw [Finset.sum_union hsep] at hsum
  push_cast at ea eb
  have h0 : 0 < a := by linarith
  have h1 : 0 < b := h0.trans_le hab
  let d := 2*π
  have hd : 0 < d := by dsimp [d]; positivity
  have ha' : a/(d*exp 1) = (a/d)/(exp 1) := by ring
  have hb' : b/(d*exp 1) = (b/d)/(exp 1) := by ring
  have hlog := mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (div_pos h1 h0)) h0.le
  rw [log_div h1.ne' h0.ne'] at hlog
  have hmult : a*(b/a-1) = b-a := by field_simp
  rw [hmult] at hlog
  have hdiff :
      b/d*log (b/(d*exp 1)) - a/d*log (a/(d*exp 1)) ≤ (b-a)/d * log (b/d) := by
    rw [ha', hb', log_div (div_pos h1 hd).ne' (exp_pos _).ne',
      log_div (div_pos h0 hd).ne' (exp_pos _).ne', log_exp,
      log_div h0.ne' hd.ne',log_div h1.ne' hd.ne']
    apply le_of_mul_le_mul_left (a:=d) _ hd
    field_simp [hd.ne']
    linarith only [hlog]
  dsimp [d] at hdiff
  linarith only [(abs_le.mp ea).1,(abs_le.mp eb).2,hsum,hdiff]

end MertensCountedBand

end

section

namespace MertensCountedBand

open Complex Finset Real SchoenfeldRH MertensWeightedSecant

private def flip (z : ℂ) := 1-z
private theorem flip_flip (z : ℂ) : flip (flip z) = z := by unfold flip; ring
private theorem flip_inj : Function.Injective flip := fun x y h => by
  simpa only [flip_flip] using congrArg flip h
private theorem flip_re (z : ℂ) : (flip z).re = 1-z.re := by simp [flip]
private theorem flip_im (z : ℂ) : (flip z).im = -z.im := by simp [flip]

private theorem flipped_strip {z : ℂ} (h : 0 < z.re ∧ z.re < 1) :
    0 < (flip z).re ∧ (flip z).re < 1 := by rw [flip_re]; constructor <;> linarith [h.1,h.2]

private theorem flip_zero {z : ℂ} (hs : 0 < z.re ∧ z.re < 1) (hz : riemannZeta z = 0) :
    riemannZeta (flip z) = 0 := by
  have eqv (w : ℂ) (h : 0 < w.re ∧ w.re < 1) := XiZetaOrder.zero_iff riemannXi
    (fun _ h0 h1 => riemannXi_eq_mul_completedRiemannZeta h0 h1) w h
  apply (eqv _ (flipped_strip hs)).mpr
  simpa only [flip, riemannXi_one_sub] using (eqv z hs).mp hz

/-- The functional equation and the simple affine change of variables preserve multiplicity. -/
private theorem flip_order {z : ℂ} (hs : 0 < z.re ∧ z.re < 1) :
    analyticOrderNatAt riemannZeta (flip z) = analyticOrderNatAt riemannZeta z := by
  have ord (w : ℂ) (h : 0 < w.re ∧ w.re < 1) := XiZetaOrder.order_eq riemannXi
    (fun _ h0 h1 => riemannXi_eq_mul_completedRiemannZeta h0 h1) differentiable_riemannXi w h
  rw [ord _ (flipped_strip hs), ord _ hs]
  have hd : HasDerivAt flip (-1 : ℂ) z := by
    exact (hasDerivAt_id z).const_sub (1:ℂ)
  have ha : AnalyticAt ℂ flip z := by unfold flip; fun_prop
  have hc := analyticOrderAt_comp_of_deriv_ne_zero (f:=riemannXi) ha (by rw [hd.deriv]; norm_num)
  have he : riemannXi ∘ flip = riemannXi := funext riemannXi_one_sub
  rw [he] at hc
  exact congrArg ENat.toNat hc.symm

private theorem flip_mass {z : ℂ} (hs : 0 < z.re ∧ z.re < 1) :
    ordinateMass (flip z) = ordinateMass z := by
  simp only [ordinateMass, flip_order hs, flip_im, abs_neg]

/-- Converting negative ordinates to positive ones using `1-z` suffices for a band in `|Im z|`. -/
theorem two_sign_count {g G : ℝ} (hg : 3 ≤ g) (hGG : g ≤ G) (F : Finset ℂ)
    (hf : ∀ z ∈ F, 0 < z.re ∧ z.re < 1 ∧ g < |z.im| ∧ |z.im| ≤ G ∧ riemannZeta z = 0) :
    (∑ z ∈ F, (analyticOrderNatAt riemannZeta z : ℝ)) ≤
      2*((G-g)/(2*π)*Real.log (G/(2*π)) + 0.2*(Real.log g+Real.log G) + 10) := by
  classical
  let P := F.filter (fun z => 0 < z.im)
  let N := F.filter (fun z => ¬ 0 < z.im)
  have hp := positive_band_count hg hGG P (fun z hz => by
    obtain ⟨hF,hpos⟩ := Finset.mem_filter.mp hz
    simpa only [abs_of_pos hpos] using hf z hF)
  have hn := positive_band_count hg hGG (N.image flip) (fun w hw => by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hF,hneg⟩ := Finset.mem_filter.mp hz
    obtain ⟨h0,h1,hg',hG',hz'⟩ := hf z hF
    obtain ⟨h0',h1'⟩ := flipped_strip ⟨h0,h1⟩
    rw [abs_of_nonpos (le_of_not_gt hneg)] at hg' hG'
    exact ⟨h0',h1',by simpa only [flip_im] using hg',by simpa only [flip_im] using hG',flip_zero ⟨h0,h1⟩ hz'⟩)
  rw [Finset.sum_image (g:=flip) (fun _ _ _ _ h => flip_inj h)] at hn
  have hsame : (∑ z ∈ N, (analyticOrderNatAt riemannZeta (flip z):ℝ)) =
      ∑ z ∈ N, (analyticOrderNatAt riemannZeta z:ℝ) := by
    apply sum_congr rfl
    intro z hz
    have h := hf z (Finset.mem_filter.mp hz).1
    rw [flip_order ⟨h.1,h.2.1⟩]
  rw [hsame] at hn
  have hsplit := Finset.sum_filter_add_sum_filter_not F (fun z => 0 < z.im)
    (fun z => (analyticOrderNatAt riemannZeta z : ℝ))
  change (∑ z ∈ P, _) + (∑ z ∈ N, _) = _ at hsplit
  linarith only [hp,hn,hsplit]

theorem ordinate_mass_le {g G : ℝ} (hg : 3 ≤ g) (hGG : g ≤ G) (F : Finset ℂ)
    (hf : ∀ z ∈ F, 0 < z.re ∧ z.re < 1 ∧ g < |z.im| ∧ |z.im| ≤ G ∧ riemannZeta z = 0) :
    (∑ z ∈ F, ordinateMass z) ≤
      (2*((G-g)/(2*π)*Real.log (G/(2*π)) + 0.2*(Real.log g+Real.log G) + 10))/g^2 := by
  calc _ ≤ ∑ z ∈ F, (analyticOrderNatAt riemannZeta z:ℝ)/g^2 := by
          apply sum_le_sum
          intro z hz
          exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos (by linarith))
            (pow_le_pow_left₀ (by linarith) (hf z hz).2.2.1.le 2)
       _ ≤ _ := by rw [←sum_div]; exact div_le_div_of_nonneg_right (two_sign_count hg hGG F hf) (sq_nonneg _)

noncomputable def band (Z : Finset ℂ) (g G : ℝ) : Finset ℂ := by
  classical
  exact Z.filter (fun z => g < |z.im| ∧ |z.im| ≤ G)

/-- The average weight on a full band contains at most one large-real-part contribution per pair. -/
theorem paired_band_bound (Z : Finset ℂ) (hZ : ZeroSet Z) (g G x A R : ℝ)
    (hA : ∀ z ∈ band Z g G, x^(z.re-1) ≤ A)
    (hR : ∀ z ∈ band Z g G, z.re ≤ 1/2 → x^(z.re-1) ≤ R) :
    (∑ z ∈ band Z g G, ordinateMass z*x^(z.re-1)) ≤
      ((A+R)/2)*(∑ z ∈ band Z g G, ordinateMass z) := by
  classical
  let F := band Z g G
  let w := fun z : ℂ => ordinateMass z*x^(z.re-1)
  have crit (z : ℂ) (hz : z ∈ F) := (hZ z).mp (Finset.mem_filter.mp hz).1
  have hflip (z : ℂ) (hz : z ∈ F) : flip z ∈ F := by
    obtain ⟨h₀,h₁,hT,hζ⟩ := crit z hz
    have hs := flipped_strip ⟨h₀,h₁⟩
    have hh : |(flip z).im| = |z.im| := by rw [flip_im,abs_neg]
    refine Finset.mem_filter.mpr ⟨(hZ _).mpr ⟨hs.1,hs.2,by simpa only [hh] using hT,flip_zero ⟨h₀,h₁⟩ hζ⟩, ?_⟩
    simpa only [hh] using (Finset.mem_filter.mp hz).2
  have hperm : (∑ z ∈ F, w (flip z)) = ∑ z ∈ F, w z := by
    exact Finset.sum_bij' (fun z _ => flip z) (fun z _ => flip z) hflip hflip
      (fun z _ => flip_flip z) (fun z _ => flip_flip z) (fun _ _ => rfl)
  have hpair (z : ℂ) (hz : z ∈ F) : w z + w (flip z) ≤ (A+R)*ordinateMass z := by
    have h := crit z hz
    have hf := hflip z hz
    have he : x^(z.re-1)+x^((flip z).re-1) ≤ A+R := by
      by_cases hb : z.re ≤ 1/2
      · linarith only [hR z hz hb,hA _ hf]
      · have hlow : (flip z).re ≤ 1/2 := by rw [flip_re]; linarith
        linarith only [hA z hz,hR _ hf hlow]
    dsimp only [w]
    rw [flip_mass ⟨h.1,h.2.1⟩,←mul_add,mul_comm (A+R)]
    exact mul_le_mul_of_nonneg_left he (by unfold ordinateMass; positivity)
  have hs := sum_le_sum hpair
  rw [sum_add_distrib,hperm,←mul_sum] at hs
  change (∑ z ∈ F,w z) ≤ ((A+R)/2)*(∑ z ∈ F,ordinateMass z)
  linarith only [hs]

end MertensCountedBand

end

section

namespace MertensOffsetBand

open Real Finset MertensCountedBand MertensWeightedSecant

/-- The same certified exponential approximation works for any positive
rational strip denominator and any nonnegative logarithmic cutoff. -/
theorem power_decay {x b : ℝ} (hx : 0 < x) (K : ℕ) (hL : (K:ℝ) ≤ log x)
    (d : ℚ) (hd : 0 < d) (hb : b ≤ 1-1/(d:ℝ)) :
    x^(b-1) ≤ (decayQ K d : ℝ) := by
  let c : ℝ := 0.693148
  let k := bits K d
  let s := (K:ℝ)/(d:ℝ)-c*(k:ℝ)
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hn : (k:ℚ) ≤ (K:ℚ)/(693148/1000000*d) := Nat.floor_le (by positivity)
  have hr := (Rat.cast_le (K:=ℝ)).mpr hn
  push_cast at hr
  have hden : (0:ℝ) < 693148/1000000*(d:ℝ) := by positivity
  have hh := (le_div_iff₀ hden).mp hr
  have hs : 0 ≤ s := by
    apply sub_nonneg.mpr
    apply (le_div_iff₀ hd').2
    dsimp [c]
    linarith only [hh]
  have hlog : 0 ≤ log x := (Nat.cast_nonneg K).trans hL
  have hz := mul_le_mul_of_nonneg_right hb hlog
  have hdiv := mul_le_mul_of_nonneg_right hL (inv_nonneg.mpr hd'.le)
  have hmain : log x*(b-1) ≤ -((K:ℝ)/(d:ℝ)) := by
    rw [one_div] at hz
    rw [div_eq_mul_inv]
    linarith only [hz,hdiv]
  have h2 : (2:ℝ)^k ≤ exp (c*(k:ℝ)) := by
    rw [mul_comm,exp_nat_mul]
    apply pow_le_pow_left₀ (by norm_num)
    apply (log_le_iff_le_exp (by norm_num : 0 < (2:ℝ))).mp
    dsimp [c]; linarith only [log_two_lt_d9]
  have hp : 0 < 1+s/4 := by linarith
  have h4 := pow_le_pow_left₀ hp.le (by linarith only [add_one_le_exp (s/4)] : 1+s/4 ≤ exp (s/4)) 4
  rw [show exp (s/4)^4 = exp s by rw [←exp_nat_mul]; congr 1; push_cast; ring] at h4
  have he := mul_le_mul h2 h4 (pow_nonneg hp.le _) (exp_pos _).le
  rw [←exp_add,show c*(k:ℝ)+s = (K:ℝ)/(d:ℝ) by dsimp [s]; ring] at he
  rw [rpow_def_of_pos hx]
  apply (exp_le_exp.mpr hmain).trans
  rw [exp_neg,←one_div]
  have hbound := one_div_le_one_div_of_le (mul_pos (by positivity : 0 < (2:ℝ)^k) (pow_pos hp _)) he
  apply hbound.trans_eq
  simp only [decayQ,residual,k,s,c]
  push_cast
  norm_num

private theorem on_bound {x b : ℝ} (hx : 0 < x) (hL : 1944 ≤ log x) (hb : b ≤ 1/2) :
    x^(b-1) ≤ onWeight := by
  have hl := mul_le_mul_of_nonneg_right hb (show 0≤log x by linarith)
  have h : log x*(b-1) ≤ -(1000*log 2) := by linarith only [hl,hL,log_two_lt_d9]
  rw [rpow_def_of_pos hx,onWeight_eq]
  apply (exp_le_exp.mpr h).trans_eq
  rw [exp_neg,show 1000*log 2=(1000:ℕ)*log 2 by norm_num,exp_nat_mul,
    exp_log (by norm_num : 0<(2:ℝ)),one_div]

private theorem off_bound {x : ℝ} (hx : 0<x) (hL : 1944 ≤ log x) (n : ℕ)
    (z : ℂ) (ha : 0 < z.re) (hb : z.re < 1) (hz : riemannZeta z=0)
    (hi : |z.im| ≤ upper n) : x^(z.re-1) ≤ off 1944 n := by
  have h₀ := zero_height_four z ⟨ha,hb,hz⟩
  have hlog := (log_le_log (by linarith : 0 < |z.im|) hi).trans (log_upper_le n)
  have hden : max 2 (9.7*(log |z.im|-1.43)) ≤ bandDen n := by
    rw [bandDen_eq]; gcongr
  have hp : 0 < max 2 (9.7*(log |z.im|-1.43)) :=
    lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hd : 0 < bandDenQ n := (Rat.cast_pos (K:=ℝ)).mp (hp.trans_le hden)
  apply power_decay hx 1944 hL (bandDenQ n) hd
  exact (MertensStechkin.zeta_region_offset ha hb hz).trans
    (sub_le_sub_left (one_div_le_one_div_of_le hp hden) 1)

/-- Aggregate a nonnegative spectral multiplier against the same ordinate
mass estimates and critical-line symmetry on the 784 counted bands. -/
private theorem sum_majorant {x : ℝ} (hx : 0 < x) (hL : 1944 ≤ log x)
    (Z : Finset ℂ) (hZ : ZeroSet Z) (f : ℂ → ℝ) (B : ℕ → ℝ)
    (hB : ∀ n ∈ Finset.Ico 16 800, 0 ≤ B n)
    (hle : ∀ n ∈ Finset.Ico 16 800, ∀ z ∈ band Z (grid n) (upper n), f z ≤ B n) :
    (∑ z ∈ Z, ordinateMass z*x^(z.re-1)*f z) ≤
      ∑ n ∈ Finset.Ico 16 800, weight 1944 n*B n := by
  classical
  have crit {z : ℂ} (hz : z ∈ Z) : 0 < z.re ∧ z.re < 1 ∧ riemannZeta z=0 := by
    obtain ⟨h₁,h₂,_,h₃⟩ := (hZ z).mp hz
    exact ⟨h₁,h₂,h₃⟩
  apply sum_bands Z grid _ _ (fun z hz => by rw [grid_start]; exact zero_height_four z (crit hz))
    (fun z hz => by rw [grid_end]; exact ((hZ z).mp hz).2.2.1)
    (fun n hn => grid_mono (by omega))
  intro n hn
  rw [grid_next]
  let F := band Z (grid n) (upper n)
  have mem {z : ℂ} (hz : z∈F) : z∈Z ∧ grid n < |z.im| ∧ |z.im| ≤ upper n :=
    Finset.mem_filter.mp hz
  have hg : 3 ≤ grid n := by linarith only [grid_ge_four hn]
  have hc := ordinate_mass_le hg (grid_le_upper n) F (fun z hz => by
    obtain ⟨ha,hb,hζ⟩ := crit (mem hz).1
    exact ⟨ha,hb,(mem hz).2.1,(mem hz).2.2,hζ⟩)
  have hc' : ∑ z∈F, ordinateMass z ≤ countCap n := by
    rw [countCap_eq]
    exact hc.trans (rational_count_cap (by linarith) (grid_le_upper n) (log_upper_le n))
  have hp := paired_band_bound Z hZ (grid n) (upper n) x (off 1944 n) onWeight
    (fun z hz => off_bound hx hL n z (crit (mem hz).1).1 (crit (mem hz).1).2.1
      (crit (mem hz).1).2.2 (mem hz).2.2)
    (fun _ _ hβ => on_bound hx hL hβ)
  have hcoef : 0 ≤ (off 1944 n+onWeight)/2 := by
    dsimp [off,decayQ,onWeight,onWeightQ]
    positivity
  have hmass : ∑ z∈F, ordinateMass z*x^(z.re-1) ≤ weight 1944 n := by
    rw [weight_eq]
    apply hp.trans
    have hm := mul_le_mul_of_nonneg_left hc' hcoef
    linarith only [hm]
  calc
    _ ≤ ∑ z∈F, (ordinateMass z*x^(z.re-1))*B n := by
      apply Finset.sum_le_sum
      intro z hz
      exact mul_le_mul_of_nonneg_left (hle n hn z hz) (by unfold ordinateMass; positivity)
    _ ≤ _ := by rw [←Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hmass (hB n hn)

theorem counted_spectrum {x : ℝ} (hx : 0<x) (hL : 1944 ≤ log x)
    (Z : Finset ℂ) (hZ : ZeroSet Z) :
    (∑ z∈Z, ordinateMass z*x^(z.re-1)) ≤ 2.4e-12 ∧
    (∑ z∈Z, ordinateMass z*x^(z.re-1)*min |z.im| (2/2.7e-6)) ≤ 1.549e-6 := by
  constructor
  · have h := sum_majorant hx hL Z hZ (fun _ => 1) (fun _ => 1)
      (fun _ _ => by norm_num) (fun _ _ _ _ => le_rfl)
    simp only [mul_one] at h
    exact h.trans mass_sum
  · exact (sum_majorant hx hL Z hZ (fun z => min |z.im| (2/2.7e-6))
      (fun n => min (upper n) (2/2.7e-6))
      (fun n hn => le_min (by linarith only [grid_ge_four hn,grid_le_upper n]) (by norm_num))
      (fun _ _ _ hz => min_le_min_right _ (Finset.mem_filter.mp hz).2.2)).trans slope_sum

end MertensOffsetBand

end

section

namespace MertensOffsetRange
open Real

theorem strict_mertens {x : ℝ} (hx : 0 < x) (hL : 1944 ≤ log x) :
    log (log x) + (eulerMascheroniConstant +
       ∑' p : Nat.Primes, (log (1 - 1 / ((p : ℕ) : ℝ)) + 1 / ((p : ℕ) : ℝ))) -
       2964e-9 / log x ≤ ∑ p ∈ Finset.range ⌈x⌉₊ with Nat.Prime p, (1 : ℝ) / p := by
  apply MertensRefinedBand.strict_of_spectrum (K := 1944) (by norm_num) _ hx hL
  intro t ht hLt _ Z hZ
  have h := MertensOffsetBand.counted_spectrum ht hLt Z hZ
  exact ⟨h.1,h.2.trans (by norm_num)⟩

end MertensOffsetRange
end

theorem Conjectures.Cuts.Taskef49875a7ee0c65bd7013275 : (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1); ∀ (x2 : ℝ), Real.exp (100 : ℝ) < x2 → Real.log x2 ≤ (3000 : ℝ) → (1500 : ℝ) ≤ Real.log x2 → (2250 : ℝ) < Real.log x2 → Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤ ∑ x7 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x7, (1 : ℝ) / ↑x7) := by
  dsimp only
  intro x hx _ _ h2250
  exact MertensOffsetRange.strict_mertens ((Real.exp_pos 100).trans hx) (by linarith)
