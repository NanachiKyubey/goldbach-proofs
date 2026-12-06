import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import GoldbachBridge.PrimeShell

namespace GoldbachBridge.RoughReflection
open Finset ArithmeticFunction

private theorem core_dvd (z m : ℕ) : smallCore z m ∣ m :=
  (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)).trans m.prod_primeFactors_dvd

private theorem core_pos (z m : ℕ) : 0 < smallCore z m := by
  apply Finset.prod_pos
  intro p hp
  exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos

theorem clipMu_core_below {K z m : ℕ} (hk : K ≤ z) (hm : m ≠ 0) :
    clipMu K (smallCore z m) = clipMu K m := by
  unfold clipMu
  apply Finset.sum_subset
  · intro d hd
    exact Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hd).trans (core_dvd z m), hm⟩
  · intro d hd hnot
    by_cases hdz : d < K
    · rw [if_pos hdz]
      by_contra hmu
      have hsf := moebius_ne_zero_iff_squarefree.mp hmu
      have hsub : d.primeFactors ⊆ m.primeFactors.filter (· < z) := by
        intro p hp
        exact Finset.mem_filter.mpr ⟨Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) hm hp,
          (Nat.le_of_dvd (Nat.pos_of_mem_divisors hd) (Nat.dvd_of_mem_primeFactors hp)).trans_lt (hdz.trans_le hk)⟩
      have hdiv := Finset.prod_dvd_prod_of_subset _ _ id hsub
      rw [show (∏ p ∈ d.primeFactors, id p) = d from Nat.prod_primeFactors_of_squarefree hsf] at hdiv
      exact hnot (Nat.mem_divisors.mpr ⟨hdiv, (core_pos z m).ne'⟩)
    · simp [hdz]

private theorem core_mul {p n : ℕ} (h : p.Coprime n) (z : ℕ) :
    smallCore z (p*n) = smallCore z p * smallCore z n := by
  unfold smallCore
  rw [h.primeFactors_mul, Finset.filter_union, Finset.prod_union]
  exact h.disjoint_primeFactors.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

private theorem full {T n : ℕ} (h : n ≤ T) (hn : 0 < n) :
    clipMu (T+1) n = if n=1 then 1 else 0 := by
  rw [clipMu_sum_short]
  have hh : shortDivisors T n = n.divisors := Finset.filter_eq_self.mpr
    (fun d hd => (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hd)).trans h)
  rw [hh, ← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply]

/-- Includes every cofactor multiplicity and the prime correction. -/
theorem all_cofactor_identity {p q x z T : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hc : p.Coprime (q*x)) (hd : q.Coprime x) (hpz : p<z) (hqz : z≤q)
    (hzx : z≤x) (hxz : x<z^2) (hxt : x≤T) (hpair : T<p*q) (hcut : T/p<z) :
    halfTail z T (p*(q*x)) = clipMu (T/p+1) x + 2*clipMu (T/q+1) x +
      (if x.Prime then 1 else 0) := by
  have hx : 1 < x := (hp.one_lt.trans hpz).trans_le hzx
  have hxp : 0 < x := by omega
  have hcg : p.Coprime (smallCore z x) :=
    (hc.coprime_dvd_right (dvd_mul_left x q)).coprime_dvd_right (core_dvd z x)
  have hg : smallCore z (p*(q*x)) = p*smallCore z x := by
    rw [core_mul hc, core_mul hd]
    simp [smallCore, hp.primeFactors, hq.primeFactors, Finset.filter_singleton, hpz, not_lt_of_ge hqz]
  have hiff : smallCore z x = 1 ↔ x.Prime := by
    rw [smallCore_eq_one_iff hx]
    constructor
    · intro h
      by_contra hn
      have hh := Nat.minFac_sq_le_self hxp hn
      have := Nat.pow_le_pow_left h 2
      omega
    · intro h
      simpa [h.minFac_eq] using hzx
  have hmin : (p*(q*x)).minFac < z := (Nat.minFac_le_of_dvd hp.two_le
    (dvd_mul_right p (q*x))).trans_lt hpz
  have he : clipMu 1 x = 0 := by
    apply Finset.sum_eq_zero
    intro u hu
    have := Nat.pos_of_mem_divisors hu
    simp [show ¬u < 1 by omega]
  rw [halfTail, halfApprox, hg, clipMu_prime_step hp hc,
    clipMu_prime_step hq hd, clipMu_prime_step hq hd, clipMu_prime_step hp hcg,
    Nat.div_div_eq_div_mul, Nat.div_eq_of_lt hpair, full hxt hxp,
    full ((Nat.le_of_dvd hxp (core_dvd z x)).trans hxt) (core_pos z x),
    clipMu_core_below (by omega : T/p+1 ≤ z) hxp.ne', if_congr hiff rfl rfl]
  simp only [signAt, primeHit, compHit, not_le_of_gt hmin, false_and, if_false,
    if_neg (by omega : x ≠ 1), zero_add, he]
  ring

theorem moebius_complement {x d : ℕ} (hs : Squarefree x) (hd : d ∣ x) :
    moebius (x/d) = moebius x * moebius d := by
  have hm := Nat.mul_div_cancel' hd
  have h := Nat.squarefree_mul_iff.mp (hm.symm ▸ hs : Squarefree (d*(x/d)))
  have he := isMultiplicative_moebius.map_mul_of_coprime h.1
  rw [hm] at he
  rw [he]
  linear_combination -(moebius (x/d)) * moebius_sq_eq_one_of_squarefree h.2.1

/-- The exact complementary half uses a strict cutoff on the paired factor. -/
theorem clipMu_dual {x : ℕ} (hx : 1 < x) (hs : Squarefree x) (A : ℕ) :
    clipMu (A+1) x + moebius x *
      (∑ d ∈ x.divisors, if A < x/d then moebius d else 0) = 0 := by
  rw [Finset.mul_sum]
  have hswap : (∑ d ∈ x.divisors, moebius x * (if A < x/d then moebius d else 0)) =
      ∑ d ∈ x.divisors, if A < d then moebius d else 0 := by
    calc
      _ = ∑ d ∈ x.divisors, (fun v => if A < v then moebius v else 0) (x/d) := by
        apply Finset.sum_congr rfl
        intro d hd
        simp only [moebius_complement hs (Nat.dvd_of_mem_divisors hd), mul_ite, mul_zero]
      _ = _ := Nat.sum_div_divisors x (fun v => if A < v then moebius v else 0)
  rw [hswap, clipMu, ← Finset.sum_add_distrib]
  have h : (∑ d ∈ x.divisors, moebius d) = 0 := by
    rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply_ne (by omega)]
  convert h using 1
  apply Finset.sum_congr rfl
  intro d _
  split_ifs <;> omega

theorem away_from_complement_strip {x A B : ℕ} (hx : 1 < x) (hs : Squarefree x)
    (hc : ∀ d ∈ x.divisors, A < x/d ↔ d ≤ B) :
    clipMu (A+1) x + 2*clipMu (B+1) x = (2-moebius x)*clipMu (B+1) x := by
  have h := clipMu_dual hx hs A
  have hh : (∑ d ∈ x.divisors, if A < x/d then moebius d else 0) = clipMu (B+1) x := by
    apply Finset.sum_congr rfl
    intro d hd
    simp [hc d hd]
  rw [hh] at h
  linear_combination h

theorem seven_cost :
    (5/3295 : ℝ)*(5/3335)*(3*2*(174/1000)/((27/1000)^2*(54/1000)) +
    3*(28/10)*(346/1000)*2/((97/1000)*(32/1000))) < 646/10000 := by norm_num

/-- Lower bounds on the largest prime exponent on each side of a shell.
All other factors have exponent at least that of the marked least prime. -/
theorem shell_pivot_bound {K a y G z i j : ℝ} (hi : 0 ≤ i) (hj : 0 ≤ j)
    (hay : a ≤ y) (haz : a ≤ z) (hK : K ≤ a+i*y) (hG : G ≤ a+j*z) :
    K/(i+1) ≤ y ∧ G/(j+1) ≤ z := by
  constructor
  · apply (div_le_iff₀ (by linarith)).mpr
    nlinarith
  · apply (div_le_iff₀ (by linarith)).mpr
    nlinarith

theorem cube_budget :
    (8851 + 10389 + 8373 + 48217 + 46619 + 49551 : ℕ) = 172000 := by decide

theorem double_switch_slack :
    (1/2 : ℝ) + 333/1000 + 8/100 + 172/2000 < 1 ∧
    (1/2 : ℝ) + 1/4 + 16/100 + 172/2000 < 1 := by norm_num

/-- The shell width supplies the initial Lebesgue factor. Each additional
ordered prime contributes a reciprocal differential. -/
noncomputable def orderedShellVolume : ℕ → ℝ → ℝ
  | 0, h => h
  | j+1, h => ∫ s in (0:ℝ)..h, orderedShellVolume j s / s

theorem ordered_shell_volume_eq (j : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    orderedShellVolume j h = h := by
  induction j generalizing h with
  | zero => rfl
  | succ j ih =>
    unfold orderedShellVolume
    calc
      _ = ∫ _s in (0:ℝ)..h, (1:ℝ) := by
        apply intervalIntegral.integral_congr_Ioo_of_le hh
        intro s hs
        change orderedShellVolume j s / s = 1
        rw [ih hs.1.le, div_self hs.1.ne']
      _ = h := by simp

end GoldbachBridge.RoughReflection
