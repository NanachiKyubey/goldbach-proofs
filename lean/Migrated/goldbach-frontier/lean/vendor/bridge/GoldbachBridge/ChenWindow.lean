import GoldbachBridge.EndpointHinge
import GoldbachBridge.ChenMesh
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Data.Nat.Choose.Sum

namespace GoldbachBridge.RoughReflection

open Finset
open scoped Classical

/-- A restricted semiprime uses exact natural powers for both rational exponent tests. -/
def restrictedSemiprime (Y m aNum aDen bNum bDen : ℕ) : Prop :=
  ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ m = r*q ∧ Y^aNum ≤ r^aDen ∧ r^bDen ≤ q^bNum

/-- Converting an excess over the permitted semiprime count to a Goldbach witness
retains the prescribed location of the prime summand. -/
theorem prime_pair_of_restricted_excess (Y : ℕ) (J : Finset ℕ) (aNum aDen bNum bDen : ℕ)
    (h : (J.filter (fun p => p.Prime ∧ p ≤ Y ∧
              restrictedSemiprime Y (Y-p) aNum aDen bNum bDen)).card <
         (J.filter (fun p => p.Prime ∧ p ≤ Y ∧
              ((Y-p).Prime ∨ restrictedSemiprime Y (Y-p) aNum aDen bNum bDen))).card) :
    ∃ p ∈ J, ∃ q : ℕ, p.Prime ∧ q.Prime ∧ p+q=Y := by
  by_contra hn
  apply (Nat.not_lt.mpr (card_le_card ?_)) h
  intro p hp
  obtain ⟨hJ, hprime, hle, hq | hs⟩ := mem_filter.mp hp
  · exact False.elim (hn ⟨p, hJ, Y-p, hprime, hq, by omega⟩)
  · exact mem_filter.mpr ⟨hJ, hprime, hle, hs⟩

/-- At a positive number of eligible prime factors the even Bonferroni coefficient
is a nonnegative binomial coefficient. -/
theorem bonferroni_gate_succ (k J : ℕ) (hj : Even J) :
    (∑ j ∈ range (J+1), ((-1)^j * (k+1).choose j : ℤ)) = (k.choose J : ℤ) := by
  rw [Int.alternating_sum_range_choose_eq_choose, hj.neg_one_pow, one_mul]

/-- Each ordered negative product is one of the two disjoint orientations
of a positive row against a negative row. -/
theorem reflected_negative_mass (Y : ℕ) (r : ℕ → ℝ) :
    (∑ n ∈ central Y, max 0 (-(r n * r (Y-n)))) =
      2 * reflectedSum Y (fun n => max 0 (r n)) (fun n => max 0 (-r n)) := by
  have h (x y : ℝ) : max 0 (-(x*y)) =
      max 0 x * max 0 (-y) + max 0 (-x) * max 0 y := by
    by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
    · simp [hx, hy, mul_nonneg hx hy]
    · have hy' := le_of_not_ge hy
      simp [hx, hy', mul_nonpos_of_nonneg_of_nonpos hx hy']
    · have hx' := le_of_not_ge hx
      simp [hx', hy, mul_nonpos_of_nonpos_of_nonneg hx' hy]
    · have hx' := le_of_not_ge hx
      have hy' := le_of_not_ge hy
      simp [hx', hy', mul_nonneg_of_nonpos_of_nonpos hx' hy']
  simp_rw [h, sum_add_distrib]
  change reflectedSum Y (fun n => max 0 (r n)) (fun n => max 0 (-r n)) +
    reflectedSum Y (fun n => max 0 (-r n)) (fun n => max 0 (r n)) = _
  rw [reflectedSum_comm Y (fun n => max 0 (-r n))]
  ring

/-- Packing any fixed-size pattern for which a finite extremal bound is known. -/
theorem pack_disjoint_patterns {α : Type*} (P : Finset α → Prop) (k R : ℕ)
    (hk : 0 < k) (hsize : ∀ S, P S → S.card = k) (A : Finset α)
    (hfind : ∀ T ⊆ A, R < T.card → ∃ S ⊆ T, P S) :
    ∃ pieces : List (Finset α), pieces.Pairwise Disjoint ∧
      (∀ S ∈ pieces, P S ∧ S ⊆ A) ∧ A.card ≤ pieces.length*k+R := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases hsmall : A.card ≤ R
    · exact ⟨[], by simp, by simp, by simpa using hsmall⟩
    obtain ⟨S, hSA, hS⟩ := hfind A (by rfl) (by omega)
    have hcard := hsize S hS
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hrem : A \ S ⊆ A := Finset.sdiff_subset
    obtain ⟨pieces, hd, hm, hc⟩ := ih (A \ S) (Finset.sdiff_ssubset hSA hne)
      (fun T hT => hfind T (Subset.trans hT hrem))
    refine ⟨S :: pieces, List.pairwise_cons.mpr ⟨?_, hd⟩, ?_, ?_⟩
    · intro T hT
      exact Finset.disjoint_of_subset_right (hm T hT).2 Finset.disjoint_sdiff
    · intro T hT
      rcases List.mem_cons.mp hT with rfl | hT
      · exact ⟨hS, hSA⟩
      · exact ⟨(hm T hT).1, Subset.trans (hm T hT).2 hrem⟩
    · have hsum := Finset.card_sdiff_add_card_eq_card hSA
      simp only [List.length_cons, Nat.succ_mul]
      omega

/-- A common divisor of two distinct reflected summands cannot exceed their gap. -/
theorem shared_reflected_factor_le_gap {Y p p' s : ℕ} (hp : p < p') (hY : p' ≤ Y)
    (h₁ : s ∣ Y-p) (h₂ : s ∣ Y-p') : s ≤ p'-p := by
  have h := Nat.dvd_sub h₁ h₂
  have heq : (Y-p)-(Y-p') = p'-p := by omega
  rw [heq] at h
  exact Nat.le_of_dvd (by omega) h

namespace ChenCertificate

set_option maxRecDepth 6000 in
/-- The Euler-factor constant used in the outward numerical bound. -/
theorem euler_exponential_bound : Real.exp (-Real.eulerMascheroniConstant) < 9/16 := by
  have hhq : (852/125 : ℚ) < harmonic 512 := by decide +kernel
  have hh : (852/125 : ℝ) < (harmonic 512 : ℝ) := by
    have hr := (Rat.cast_lt (K := ℝ)).2 hhq
    norm_num at hr ⊢
  have hg := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 512
  change (harmonic 512 : ℝ) - Real.log ((512 : ℝ) + 1) < _ at hg
  have h₁ := Real.log_le_sub_one_of_pos (show (0:ℝ) < 513/512 by norm_num)
  have hl : Real.log ((512:ℝ)+1) = Real.log (513/512) + 9*Real.log 2 := by
    have hp := Real.log_pow (2:ℝ) 9
    norm_num at hp
    rw [← hp, ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have h₂ := Real.log_div_le_sum_range_add (x := 7/25) (by norm_num) (by norm_num) 6
  norm_num [Finset.sum_range_succ] at h₂
  have hγ : Real.log (16/9) < Real.eulerMascheroniConstant := by
    rw [hl] at hg
    linarith [Real.log_two_lt_d9]
  calc
    _ < Real.exp (-Real.log (16/9)) := Real.exp_lt_exp.mpr (by linarith)
    _ = _ := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num

private theorem first_log : (72270/100000 : ℝ) < Real.log (103/50) := by
  have h := Real.sum_range_le_log_div (x := 53/153) (by norm_num) (by norm_num) 6
  norm_num [Finset.sum_range_succ] at h
  linarith

private theorem upper_logs :
    Real.log (5768/4875) < 16821/100000 ∧ Real.log (25/21) < 17436/100000 ∧
    Real.log (6592/4825) < 31205/100000 ∧ Real.log (20/17) < 16253/100000 := by
  have h₁ := Real.log_div_le_sum_range_add (x := 893/10643) (by norm_num) (by norm_num) 5
  have h₂ := Real.log_div_le_sum_range_add (x := 2/23) (by norm_num) (by norm_num) 5
  have h₃ := Real.log_div_le_sum_range_add (x := 1767/11417) (by norm_num) (by norm_num) 5
  have h₄ := Real.log_div_le_sum_range_add (x := 3/37) (by norm_num) (by norm_num) 5
  norm_num [Finset.sum_range_succ] at h₁ h₂ h₃ h₄
  exact ⟨by linarith only [h₁], by linarith only [h₂], by linarith only [h₃],
         by linarith only [h₄]⟩

/-- The normalized bound in (220), using the upward-rounded integral mesh. -/
noncomputable def coefficient (a b : ℝ) (t : ℕ) : ℝ :=
  4*Real.log (103/50)-Real.exp (-Real.eulerMascheroniConstant) -
    (128/57)*Real.log (a*(57/64-(5/2)*(25/128))/((25/128)*(57/64-(5/2)*a))) -
    (t:ℝ)/10^14 - (1-4*a)^3/(36*a^3*(1-3*a)) - 2*(1-b+Real.log (1/b))

theorem both_margins :
    1/64 < coefficient (21/100) (21/25) (tripleTicks 21 100 200) ∧
    1/64 < coefficient (2/9) (17/20) (tripleTicks 2 9 200) := by
  rw [triple_ticks_first, triple_ticks_second]
  obtain ⟨h₁,h₂,h₃,h₄⟩ := upper_logs
  constructor <;> norm_num [coefficient] <;>
    linarith only [h₁,h₂,h₃,h₄,first_log,euler_exponential_bound]

/-- A prime mark in the second slot permits the first slot to stop at the
entire cofactor level when the short convolution variable is longer. -/
theorem clipped_mark_split (v t s : ℝ) (hv : v ≤ 1/3)
    (ht : 25/128 ≤ t) (ht' : t ≤ 91/384)
    (hs₁ : s ≤ (1-t)/2) (hs₂ : s ≤ 57/64-5*t/2) (hs₃ : s ≤ 139/96-5*t) :
    min v s ≤ v ∧ 2*v+t+2*(s-min v s) ≤ 1 ∧
      7/32+v+min v s+5*t+2*(s-min v s) ≤ 2 ∧
      (1+2*(7/32))*v+min v s+(5-2*(7/32))*t+(2+2*(7/32))*(s-min v s) < 2 := by
  constructor
  · exact min_le_left _ _
  by_cases h : v ≤ s
  · rw [min_eq_left h]
    exact ⟨by linarith only [hs₁], by linarith only [hs₂], by linarith only [ht, hs₂]⟩
  · rw [min_eq_right (le_of_not_ge h)]
    exact ⟨by linarith only [hv, ht'], by linarith only [hv, hs₃],
      by linarith only [hv, ht', hs₁]⟩

theorem triple_ticks_above_quarter : tripleTicks 13 50 64 = 40108676140561 := by
  decide +kernel

/-- The third factor window after integrating the two marked levels and the
ordinary square-root level. Every remaining composite has at most three factors. -/
theorem above_quarter_margin :
    1/64 < 4*Real.log (103/50) - Real.exp (-Real.eulerMascheroniConstant) -
      (128/57)*Real.log (11021/8000) - (192/139)*Real.log (14560/10807) -
      4*Real.log (101/84) - (tripleTicks 13 50 64 : ℝ)/10^14 -
      2*(1/100+Real.log (100/99)) := by
  have h₁ := Real.log_div_le_sum_range_add (x := 3021/19021) (by norm_num) (by norm_num) 5
  have h₂ := Real.log_div_le_sum_range_add (x := 3753/25367) (by norm_num) (by norm_num) 5
  have h₃ := Real.log_div_le_sum_range_add (x := 17/185) (by norm_num) (by norm_num) 5
  have h₄ := Real.log_div_le_sum_range_add (x := 1/199) (by norm_num) (by norm_num) 5
  norm_num [Finset.sum_range_succ] at h₁ h₂ h₃ h₄
  rw [triple_ticks_above_quarter]
  norm_num
  linarith only [h₁,h₂,h₃,h₄,first_log,euler_exponential_bound]

end ChenCertificate
end GoldbachBridge.RoughReflection
