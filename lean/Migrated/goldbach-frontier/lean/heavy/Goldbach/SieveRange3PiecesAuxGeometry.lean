import Goldbach.SieveRange3Defs
import Batteries.Tactic.OpenPrivate

/-! Transfer the stopped-divisor identity and the rectangle geometry to the physical cutoff. -/

namespace Goldbach
open Finset
open scoped Classical
noncomputable section

open SieveRangePieces (one_lt_x D_gt_one)
open private stopped_phi from Goldbach.SieveRangePiecesAuxPrefix

namespace SieveRange3Pieces

private theorem physical_cutoff_le {X : ℕ} (hX : 3 ≤ X) (p : SRParams3) :
    sr2Z X sr3Theta ≤ sr2Z X p.layoutProxy.t :=
  Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le (one_lt_x hX).le
    (by norm_num [SRParams3.layoutProxy, sr3Theta]))

private theorem smooth_proxy {X d : ℕ} (hX : 3 ≤ X) (p : SRParams3)
    (hd : sr2Smooth X sr3Theta d) : sr2Smooth X p.layoutProxy.t d :=
  ⟨hd.1, hd.2.1, fun q hq => (hd.2.2 q hq).trans_le (physical_cutoff_le hX p)⟩

private theorem stop_proxy {X s : ℕ} (hX : 3 ≤ X) (p : SRParams3) (hs : sr3Stop X p s) :
    sr2Stop X p.layoutProxy s :=
  ⟨smooth_proxy hX p hs.1, hs.2⟩

private theorem stop_ne_one {X s : ℕ} {p : SRParams3} (hX : 3 ≤ X) (hs : sr3Stop X p s) :
    s ≠ 1 := by
  rintro rfl
  exact (not_le_of_gt (D_gt_one hX p.primeSide)) (by simpa using hs.2.1)

private theorem minFac_lt_cutoff {X s : ℕ} (hs : sr2Smooth X sr3Theta s) (hs1 : s ≠ 1) :
    s.minFac < sr2Z X sr3Theta :=
  hs.2.2 _ (Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hs1, Nat.minFac_dvd _, hs.1.ne'⟩)

private theorem rects_subset {X : ℕ} (hX : 3 ≤ X) (p : SRParams3) :
    sr3Rects X p ⊆ sr2Rects X p.layoutProxy := by
  intro b hb
  obtain ⟨hside, v, hv, s, hs, hstop, hi⟩ := mem_filter.mp hb
  exact mem_filter.mpr ⟨hside, v, hv, s, hs, stop_proxy hX p hstop, hi⟩

theorem rect_coordinates {X : ℕ} {p : SRParams3} (hX : 3 ≤ X)
    {b : ℕ × ℕ} (hb : b ∈ sr3Rects X p) :
    (∀ v ∈ J_N b.1, 1 ≤ v ∧ v ≤ Y X) ∧ (∀ s ∈ J_N b.2, 1 ≤ s ∧ s ≤ Y X) :=
  SieveRange2Pieces.rect_coordinates (rects_subset hX p hb)

end SieveRange3Pieces

open SieveRange3Pieces

theorem sr3_prefix_identity_of : sr3_prefix_identity := by
  intro X p hX n hn
  let Z := sr2Z X sr3Theta
  let A := n.primeFactors.filter (· < Z)
  let w := ∏ q ∈ A, q
  have hn0 : 0 < n := (mem_Icc.mp hn).1
  have hprime {q : ℕ} (hq : q ∈ A) : q.Prime :=
    (Nat.mem_primeFactors.mp (mem_filter.mp hq).1).1
  have hw0 : 0 < w := Finset.prod_pos fun _ hq => (hprime hq).pos
  have hwA : w.primeFactors = A := Nat.primeFactors_prod fun _ hq => hprime hq
  have hwn : w ∣ n := (Finset.prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)).trans
    (Nat.prod_primeFactors_dvd n)
  have hdvd {d : ℕ} (hd : d ∣ n) (h : sr2Smooth X sr3Theta d) : d ∣ w := by
    rw [← Nat.prod_primeFactors_of_squarefree h.2.1]
    exact Finset.prod_dvd_prod_of_subset _ _ _ fun q hq =>
      mem_filter.mpr ⟨Nat.primeFactors_mono hd hn0.ne' hq, h.2.2 q hq⟩
  have hsmooth {d : ℕ} (hd : d ∣ w) (h : sr2Smooth X p.layoutProxy.t d) :
      sr2Smooth X sr3Theta d := by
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
      ∑ d ∈ n.divisors, sr3Small X p d := by
    simp only [sr2Small, sr3Small, ← sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext d
    simp only [mem_filter, Nat.mem_divisors]
    exact ⟨fun ⟨⟨hd, _⟩, hs, hlt⟩ => ⟨⟨hd.trans hwn, hn0.ne'⟩, hsmooth hd hs, hlt⟩,
      fun ⟨⟨hd, _⟩, hs, hlt⟩ => ⟨⟨hdvd hd hs, hw0.ne'⟩, smooth_proxy hX p hs, hlt⟩⟩
  have hstop : w.divisors.filter (sr2Stop X p.layoutProxy) =
      n.divisors.filter (sr3Stop X p) := by
    ext s
    simp only [mem_filter, Nat.mem_divisors]
    exact ⟨fun ⟨⟨hd, _⟩, hs⟩ => ⟨⟨hd.trans hwn, hn0.ne'⟩, hsmooth hd hs.1, hs.2⟩,
      fun ⟨⟨hd, _⟩, hs⟩ => ⟨⟨hdvd hd hs.1, hw0.ne'⟩, stop_proxy hX p hs⟩⟩
  have hstopped : (∑ s ∈ w.divisors.filter (sr2Stop X p.layoutProxy),
      srMu s * srPhi (srLeast X s) (w / s)) =
      ∑ s ∈ n.divisors.filter (sr3Stop X p), srMu s * srPhi (srLeast X s) (n / s) := by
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

theorem sr3_rect_sizes_of : sr3_rect_sizes := by
  intro p
  obtain ⟨X₁, hX₁, hsize⟩ := sr2_rect_sizes_of p.layoutProxy
  refine ⟨X₁, hX₁, fun X hX => ?_⟩
  have hX3 := hX₁.trans hX
  obtain ⟨hc, hb⟩ := hsize X hX
  have hsub := rects_subset hX3 p
  refine ⟨(card_le_card hsub).trans hc, fun b h => ?_⟩
  obtain ⟨hM, hN, hMN, hlo, _⟩ := hb b (hsub h)
  obtain ⟨_, _, _, s, hs, hstop, _⟩ := mem_filter.mp h
  have hs1 := stop_ne_one hX3 hstop
  have hmin : (s.minFac : ℝ) < x X ^ sr3Theta :=
    Nat.lt_ceil.mp (minFac_lt_cutoff hstop.1 hs1)
  have hquot := hstop.2.2
  rw [srLeast, if_neg hs1] at hquot
  have hprod : (s : ℝ) = (↑(s / s.minFac) : ℝ) * s.minFac := by
    exact_mod_cast (Nat.div_mul_cancel (Nat.minFac_dvd s)).symm
  refine ⟨hM, hN, hMN, hlo, (Nat.cast_le.mpr (mem_Ico.mp hs).1).trans_lt ?_⟩
  have hx : 0 < x X := zero_lt_one.trans (one_lt_x hX3)
  rw [hprod, Real.rpow_add hx, mul_comm (x X ^ sr3Theta)]
  exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hquot hmin.le (Nat.cast_nonneg _)
    (Real.rpow_pos_of_pos hx _)

end
end Goldbach
