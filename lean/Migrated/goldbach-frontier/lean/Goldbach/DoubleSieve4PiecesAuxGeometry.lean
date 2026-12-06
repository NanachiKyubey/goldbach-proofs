import Goldbach.DoubleSieve4PiecesAuxBasic
import Batteries.Tactic.OpenPrivate

/-! Transfer the stopped-divisor identity to the physical cutoff `x^{83/641}` and size the
rectangles of either weight. -/

namespace Goldbach
open Finset
open scoped Classical
noncomputable section

open SieveRangePieces (one_lt_x D_gt_one mem_sides_bounds)
open private stopped_phi from Goldbach.SieveRangePiecesAuxPrefix

namespace DoubleSieve4Pieces

private theorem physical_cutoff_le {X : ℕ} (hX : 3 ≤ X) (p : DS4Params) :
    sr2Z X ds4Theta ≤ sr2Z X p.layoutProxy.t :=
  Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le (one_lt_x hX).le
    (by norm_num [DS4Params.layoutProxy, ds4Theta]))

private theorem smooth_proxy {X d : ℕ} (hX : 3 ≤ X) (p : DS4Params)
    (hd : sr2Smooth X ds4Theta d) : sr2Smooth X p.layoutProxy.t d :=
  ⟨hd.1, hd.2.1, fun q hq => (hd.2.2 q hq).trans_le (physical_cutoff_le hX p)⟩

private theorem stop_proxy {X s : ℕ} (hX : 3 ≤ X) (p : DS4Params) (hs : ds4Stop X p s) :
    sr2Stop X p.layoutProxy s :=
  ⟨smooth_proxy hX p hs.1, hs.2⟩

private theorem stop_ne_one {X s : ℕ} {p : DS4Params} (hX : 3 ≤ X) (hs : ds4Stop X p s) :
    s ≠ 1 := by
  rintro rfl
  exact (not_le_of_gt (D_gt_one hX p.primeSide)) (by simpa using hs.2.1)

private theorem minFac_lt_cutoff {X s : ℕ} (hs : sr2Smooth X ds4Theta s) (hs1 : s ≠ 1) :
    s.minFac < sr2Z X ds4Theta :=
  hs.2.2 _ (Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hs1, Nat.minFac_dvd _, hs.1.ne'⟩)

/-- `x^{83/641 + r}` stays below `x` for every prime-side record. -/
theorem theta_add_r_lt_one (p : SRParams) : ds4Theta + srR p < 1 := by
  unfold srR ds4Theta
  linarith only [p.a_le_third, p.quarter_lt]

end DoubleSieve4Pieces

open DoubleSieve4Pieces

theorem ds4_prefix_identity_of : ds4_prefix_identity := by
  intro X p hX n hn
  let Z := sr2Z X ds4Theta
  let A := n.primeFactors.filter (· < Z)
  let w := ∏ q ∈ A, q
  have hn0 : 0 < n := (mem_Icc.mp hn).1
  have hprime {q : ℕ} (hq : q ∈ A) : q.Prime :=
    (Nat.mem_primeFactors.mp (mem_filter.mp hq).1).1
  have hw0 : 0 < w := Finset.prod_pos fun _ hq => (hprime hq).pos
  have hwA : w.primeFactors = A := Nat.primeFactors_prod fun _ hq => hprime hq
  have hwn : w ∣ n := (Finset.prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)).trans
    (Nat.prod_primeFactors_dvd n)
  have hdvd {d : ℕ} (hd : d ∣ n) (h : sr2Smooth X ds4Theta d) : d ∣ w := by
    rw [← Nat.prod_primeFactors_of_squarefree h.2.1]
    exact Finset.prod_dvd_prod_of_subset _ _ _ fun q hq =>
      mem_filter.mpr ⟨Nat.primeFactors_mono hd hn0.ne' hq, h.2.2 q hq⟩
  have hsmooth {d : ℕ} (hd : d ∣ w) (h : sr2Smooth X p.layoutProxy.t d) :
      sr2Smooth X ds4Theta d := by
    refine ⟨h.1, h.2.1, fun q hq => ?_⟩
    have hp := Nat.primeFactors_mono hd hw0.ne' hq
    rw [hwA] at hp
    exact (mem_filter.mp hp).2
  have hphi : srPhi Z n = srPhi (sr2Z X p.layoutProxy.t) w := by
    rw [srPhi, srPhi]
    simp only [hn0, hw0, true_and, hwA]
    congr 1
    apply propext
    constructor
    · intro h q hq
      exact ((h q (mem_filter.mp hq).1).not_gt (mem_filter.mp hq).2).elim
    · intro h q hq
      by_contra! hlt
      exact (not_lt_of_ge ((physical_cutoff_le hX p).trans (h q (mem_filter.mpr ⟨hq, hlt⟩)))) hlt
  have hsmall : (∑ d ∈ w.divisors, sr2Small X p.layoutProxy d) =
      ∑ d ∈ n.divisors, ds4Small X p d := by
    simp only [sr2Small, ds4Small, ← sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext d
    simp only [mem_filter, Nat.mem_divisors]
    exact ⟨fun ⟨⟨hd, _⟩, hs, hlt⟩ => ⟨⟨hd.trans hwn, hn0.ne'⟩, hsmooth hd hs, hlt⟩,
      fun ⟨⟨hd, _⟩, hs, hlt⟩ => ⟨⟨hdvd hd hs, hw0.ne'⟩, smooth_proxy hX p hs, hlt⟩⟩
  have hstop : w.divisors.filter (sr2Stop X p.layoutProxy) =
      n.divisors.filter (ds4Stop X p) := by
    ext s
    simp only [mem_filter, Nat.mem_divisors]
    exact ⟨fun ⟨⟨hd, _⟩, hs⟩ => ⟨⟨hd.trans hwn, hn0.ne'⟩, hsmooth hd hs.1, hs.2⟩,
      fun ⟨⟨hd, _⟩, hs⟩ => ⟨⟨hdvd hd hs.1, hw0.ne'⟩, stop_proxy hX p hs⟩⟩
  have hstopped : (∑ s ∈ w.divisors.filter (sr2Stop X p.layoutProxy),
      srMu s * srPhi (srLeast X s) (w / s)) =
      ∑ s ∈ n.divisors.filter (ds4Stop X p), srMu s * srPhi (srLeast X s) (n / s) := by
    refine sum_congr hstop fun s hs => ?_
    obtain ⟨hsn, hs⟩ := mem_filter.mp hs
    have hd := Nat.dvd_of_mem_divisors hsn
    have hsw := hdvd hd hs.1
    have hs1 := stop_ne_one hX hs
    have hn1 : n ≠ 1 := by
      have := Nat.le_of_dvd hn0 hd
      have := hs.1.1
      omega
    have hw1 : w ≠ 1 := by
      have := Nat.le_of_dvd hw0 hsw
      have := hs.1.1
      omega
    have hnmin := Nat.minFac_prime hn1
    have hwmin := Nat.minFac_prime hw1
    have hmin : n.minFac < Z :=
      (Nat.minFac_le_of_dvd (Nat.minFac_prime hs1).two_le
        ((Nat.minFac_dvd s).trans hd)).trans_lt (minFac_lt_cutoff hs.1 hs1)
    have hminmem : n.minFac ∈ w.primeFactors := by
      rw [hwA]
      exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hnmin, Nat.minFac_dvd n, hn0.ne'⟩, hmin⟩
    have heq : w.minFac = n.minFac :=
      le_antisymm (Nat.minFac_le_of_dvd hnmin.two_le (Nat.mem_primeFactors.mp hminmem).2.1)
        (Nat.minFac_le_of_dvd hwmin.two_le ((Nat.minFac_dvd w).trans hwn))
    rw [stopped_phi hw0 hsw hs1, stopped_phi hn0 hd hs1, heq]
  have hwY := (Nat.le_of_dvd hn0 hwn).trans (mem_Icc.mp hn).2
  rw [hphi, sr2_prefix_identity_of X p.layoutProxy hX w (mem_Icc.mpr ⟨hw0, hwY⟩),
    hsmall, hstopped]

/-- Sizes of the rectangles of either weight. The sieve cutoff `x^{83/641}` and the stop
`s / least prime < x^r` give `s < x^{83/641 + r}`; a product in `(X/4, X]` then forces `2 ≤ b.1`. -/
theorem ds4_rect_sizes_of : ds4_rect_sizes := by
  intro plus p
  have ht : ds4Theta + srR p.primeSide < 1 := theta_add_r_lt_one _
  obtain ⟨X₁, hX₁, hbudget⟩ :=
    ps_log_budget_of 4 (1 - (ds4Theta + srR p.primeSide)) 0 (by linarith)
  refine ⟨X₁, hX₁, fun X hX => ⟨?_, ?_⟩⟩
  · calc
      (ds4Rects plus X p).card ≤ (srSides X ×ˢ srSides X).card := card_filter_le _ _
      _ = (srSides X).card ^ 2 := by rw [card_product, pow_two]
      _ ≤ dyadicLevels (Y X) ^ 2 := by
        apply Nat.pow_le_pow_left
        simpa [srSides] using
          (card_image_le : ((range (dyadicLevels (Y X))).image fun i => (2 : ℕ) ^ i).card ≤
            (range (dyadicLevels (Y X))).card)
  · intro b hb
    obtain ⟨hside, k, hk, s, hs, hstop, hi⟩ := mem_filter.mp hb
    obtain ⟨hM, hN⟩ := mem_product.mp hside
    have hM0 := (mem_sides_bounds hM).1
    have hN0 := (mem_sides_bounds hN).1
    obtain ⟨hMk, hk2⟩ := mem_Ico.mp hk
    obtain ⟨hNs, hs2⟩ := mem_Ico.mp hs
    have hX3 : 3 ≤ X := hX₁.trans hX
    have hx := one_lt_x hX3
    have hx0 : 0 < x X := zero_lt_one.trans hx
    have hs1 := stop_ne_one hX3 hstop
    have hmin : (s.minFac : ℝ) < x X ^ ds4Theta :=
      Nat.lt_ceil.mp (minFac_lt_cutoff hstop.1 hs1)
    have hsprod : (s : ℝ) = (↑(s / s.minFac) : ℝ) * s.minFac := by
      exact_mod_cast (Nat.div_mul_cancel (Nat.minFac_dvd s)).symm
    have hslt : (s : ℝ) < x X ^ (ds4Theta + srR p.primeSide) := by
      have hprev := hstop.2.2
      rw [srLeast, if_neg hs1] at hprev
      rw [hsprod, Real.rpow_add hx0, mul_comm (x X ^ ds4Theta)]
      exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hprev hmin.le
        (Nat.cast_nonneg _) (Real.rpow_pos_of_pos hx0 _)
    have hscale : x X ^ (ds4Theta + srR p.primeSide) ≤ x X / 4 := by
      have h4 : (4 : ℝ) ≤ x X ^ (1 - (ds4Theta + srR p.primeSide)) := by
        simpa using hbudget X hX
      apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).2
      calc
        _ ≤ x X ^ (ds4Theta + srR p.primeSide) * x X ^ (1 - (ds4Theta + srR p.primeSide)) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = x X := by rw [← Real.rpow_add hx0, add_sub_cancel, Real.rpow_one]
    have hM2 : 2 ≤ b.1 := by
      by_contra! hlt
      have hk1 : k = 1 := by change k < 2 * b.1 at hk2; omega
      have hs4 : s ≤ X / 4 := by
        apply (Nat.le_div_iff_mul_le (by decide : 0 < (4 : ℕ))).2
        have h := (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mp (hslt.le.trans hscale)
        change (s : ℝ) * 4 ≤ (X : ℝ) at h
        exact_mod_cast h
      have hlo := (mem_Ioc.mp hi).1
      have hge := lo_ge plus X
      rw [hk1, one_mul] at hlo
      omega
    refine ⟨hM2, hN0, (Nat.mul_le_mul hMk hNs).trans (iv_bounds hi).2, ?_,
      (Nat.cast_le.mpr hNs).trans_lt hslt⟩
    have hs2' : (s : ℝ) < 2 * (b.2 : ℝ) := by
      change s < 2 * b.2 at hs2
      exact_mod_cast hs2
    linarith only [hstop.2.1, hs2']

end
end Goldbach
