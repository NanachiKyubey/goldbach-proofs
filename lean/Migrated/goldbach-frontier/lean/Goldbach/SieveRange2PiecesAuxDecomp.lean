import Goldbach.SieveRange2PiecesAuxPrefix
import Batteries.Tactic.OpenPrivate

/-! Regroup the small-divisor terms and split the stopped terms into dyadic rectangles. -/

namespace Goldbach
open Finset
open scoped Classical
noncomputable section

open SieveRangePieces (mem_I_bounds mem_prod_I sum_dyadic)

namespace SieveRange2Pieces

open private div_ne_zero factor_bounds sum_pairs from Goldbach.SieveRangePiecesAuxDecomp

private def rectCoeff (X : ℕ) (p : SRParams2) (k s : ℕ) : ℝ :=
  if sr2Stop X p s ∧ k * s ∈ srI X then Real.log (x X) * srMu s *
    (srPhi (srLeast X s) k - ∑ q ∈ sr2Marks X p.t k, srPhi (srLeast X s) (k / q)) else 0

private theorem rect_eq (X : ℕ) (p : SRParams2) (b : ℕ × ℕ) (α : ℝ) :
    sr2Rect X p b α =
      ∑ k ∈ J_N b.1, ∑ s ∈ J_N b.2, (rectCoeff X p k s : ℂ) * e ((k : ℝ) * s * α) := by
  unfold sr2Rect
  refine sum_congr rfl fun k _ => sum_congr rfl fun s _ => ?_
  by_cases h : sr2Stop X p s ∧ k * s ∈ srI X <;> simp [rectCoeff, h]

/-- Group the marked divisor terms at the product of the mark and the divisor. -/
private theorem marked_small_reindex {X n : ℕ} (p : SRParams2) (hn : 0 < n) (F : ℕ → ℕ → ℝ) :
    (∑ q ∈ sr2Marks X p.t n, ∑ d ∈ (n / q).divisors, F q d) =
      ∑ k ∈ n.divisors, ∑ q ∈ sr2Marks X p.t k, F q (k / q) := by
  rw [sum_sigma' (sr2Marks X p.t n), sum_sigma' n.divisors]
  apply sum_nbij' (fun v : Σ _ : ℕ, ℕ => ⟨v.1 * v.2, v.1⟩)
    (fun v : Σ _ : ℕ, ℕ => ⟨v.2, v.1 / v.2⟩)
  · rintro ⟨q, d⟩ h
    obtain ⟨hq, hd⟩ := mem_sigma.mp h
    obtain ⟨hprime, hqn, hlo, hhi⟩ := (mem_marks hn.ne').mp hq
    have hqd := Nat.mul_dvd_of_dvd_div hqn (Nat.dvd_of_mem_divisors hd)
    have hqd0 : q * d ≠ 0 := (Nat.pos_of_dvd_of_pos hqd hn).ne'
    exact mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨hqd, hn.ne'⟩,
      (mem_marks hqd0).mpr ⟨hprime, dvd_mul_right _ _, hlo, hhi⟩⟩
  · rintro ⟨k, q⟩ h
    obtain ⟨hk, hq⟩ := mem_sigma.mp h
    have hkn := Nat.dvd_of_mem_divisors hk
    obtain ⟨hprime, hqk, hlo, hhi⟩ := (mem_marks (Nat.pos_of_dvd_of_pos hkn hn).ne').mp hq
    have hqn := hqk.trans hkn
    exact mem_sigma.mpr ⟨(mem_marks hn.ne').mpr ⟨hprime, hqn, hlo, hhi⟩,
      Nat.mem_divisors.mpr ⟨(Nat.dvd_div_iff_mul_dvd hqn).mpr
        (by rwa [Nat.mul_div_cancel' hqk]), div_ne_zero hn hqn⟩⟩
  · rintro ⟨q, d⟩ h
    have hp := ((mem_marks hn.ne').mp (mem_sigma.mp h).1).1
    rw [Nat.mul_div_cancel_left _ hp.pos]
  · rintro ⟨k, q⟩ h
    obtain ⟨hk, hq⟩ := mem_sigma.mp h
    have hk0 := (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hk) hn).ne'
    rw [Nat.mul_div_cancel' ((mem_marks hk0).mp hq).2.1]
  · rintro ⟨q, d⟩ h
    have hp := ((mem_marks hn.ne').mp (mem_sigma.mp h).1).1
    change F q d = F q ((q * d) / q)
    rw [Nat.mul_div_cancel_left _ hp.pos]

/-- Exchange the mark with the divisor by tracking divisibility of their product. -/
private theorem marked_stop_reindex {X n : ℕ} (p : SRParams2) (hn : 0 < n) (F : ℕ → ℕ → ℝ) :
    (∑ q ∈ sr2Marks X p.t n, ∑ s ∈ (n / q).divisors, F q s) =
      ∑ s ∈ n.divisors, ∑ q ∈ sr2Marks X p.t (n / s), F q s := by
  rw [sum_sigma' (sr2Marks X p.t n), sum_sigma' n.divisors]
  apply sum_nbij' (fun v : Σ _ : ℕ, ℕ => ⟨v.2, v.1⟩)
    (fun v : Σ _ : ℕ, ℕ => ⟨v.2, v.1⟩)
  · rintro ⟨q, s⟩ h
    obtain ⟨hq, hs⟩ := mem_sigma.mp h
    obtain ⟨hp, hqn, hlo, hhi⟩ := (mem_marks hn.ne').mp hq
    have hqsn := Nat.mul_dvd_of_dvd_div hqn (Nat.dvd_of_mem_divisors hs)
    have hsn : s ∣ n := (dvd_mul_left s q).trans hqsn
    have hd : q ∣ n / s := (Nat.dvd_div_iff_mul_dvd hsn).mpr (by simpa [Nat.mul_comm] using hqsn)
    exact mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨hsn, hn.ne'⟩,
      (mem_marks (div_ne_zero hn hsn)).mpr ⟨hp, hd, hlo, hhi⟩⟩
  · rintro ⟨s, q⟩ h
    obtain ⟨hs, hq⟩ := mem_sigma.mp h
    have hsn := Nat.dvd_of_mem_divisors hs
    obtain ⟨hp, hd, hlo, hhi⟩ := (mem_marks (div_ne_zero hn hsn)).mp hq
    have hsqn := Nat.mul_dvd_of_dvd_div hsn hd
    have hqn : q ∣ n := (dvd_mul_left q s).trans hsqn
    have hs' : s ∣ n / q := (Nat.dvd_div_iff_mul_dvd hqn).mpr (by simpa [Nat.mul_comm] using hsqn)
    exact mem_sigma.mpr ⟨(mem_marks hn.ne').mpr ⟨hp, hqn, hlo, hhi⟩,
      Nat.mem_divisors.mpr ⟨hs', div_ne_zero hn hqn⟩⟩
  · intros; rfl
  · intros; rfl
  · intros; rfl

private theorem weight_at {X n : ℕ} (p : SRParams2) (hX : 3 ≤ X) (hn : n ∈ srI X) :
    sr2W X p.t n = (∑ k ∈ n.divisors, sr2TypeICoeff X p k) +
      ∑ s ∈ n.divisors, rectCoeff X p (n / s) s := by
  obtain ⟨hn1, hnY⟩ := mem_I_bounds hn
  have hprefix (j : ℕ) (hj : j ∈ Icc 1 (Y X)) :
      srPhi (sr2Z X p.t) j = smallSum X p j + stoppedSum X p j :=
    sr2_prefix_identity_of X p hX j hj
  have hmarked : (∑ q ∈ sr2Marks X p.t n, srPhi (sr2Z X p.t) (n / q)) =
      (∑ q ∈ sr2Marks X p.t n, smallSum X p (n / q)) +
      ∑ q ∈ sr2Marks X p.t n, stoppedSum X p (n / q) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun q hq => ?_
    have hqd := ((mem_marks (by omega)).mp hq).2.1
    exact hprefix _ (mem_Icc.mpr ⟨Nat.pos_of_ne_zero (div_ne_zero hn1 hqd),
      (Nat.div_le_self _ _).trans hnY⟩)
  have hs :
      smallSum X p n - (∑ q ∈ sr2Marks X p.t n, smallSum X p (n / q)) =
        ∑ k ∈ n.divisors, (sr2Small X p k - ∑ q ∈ sr2Marks X p.t k, sr2Small X p (k / q)) := by
    unfold smallSum
    rw [marked_small_reindex p hn1, sum_sub_distrib]
  let F := fun q s : ℕ => if sr2Stop X p s then srMu s * srPhi (srLeast X s) (n / s / q) else 0
  have hstop :
      stoppedSum X p n - (∑ q ∈ sr2Marks X p.t n, stoppedSum X p (n / q)) =
        ∑ s ∈ n.divisors, if sr2Stop X p s then srMu s *
          (srPhi (srLeast X s) (n / s) - ∑ q ∈ sr2Marks X p.t (n / s),
            srPhi (srLeast X s) (n / s / q)) else 0 := by
    have hqsum : (∑ q ∈ sr2Marks X p.t n, stoppedSum X p (n / q)) =
        ∑ q ∈ sr2Marks X p.t n, ∑ s ∈ (n / q).divisors, F q s := by
      refine sum_congr rfl fun q _ => ?_
      rw [stoppedSum, sum_filter]
      refine sum_congr rfl fun s _ => ?_
      dsimp only [F]
      rw [Nat.div_right_comm n q s]
    rw [hqsum, marked_stop_reindex p hn1, stoppedSum, sum_filter, ← sum_sub_distrib]
    refine sum_congr rfl fun s _ => ?_
    by_cases ht : sr2Stop X p s <;> simp [F, ht, mul_sub, mul_sum]
  rw [sr2W, if_pos hn, hprefix n (mem_Icc.mpr ⟨hn1, hnY⟩), hmarked]
  calc
    _ = Real.log (x X) * (smallSum X p n - ∑ q ∈ sr2Marks X p.t n, smallSum X p (n / q)) +
        Real.log (x X) * (stoppedSum X p n - ∑ q ∈ sr2Marks X p.t n, stoppedSum X p (n / q)) := by ring
    _ = _ := by
      rw [hs, hstop, mul_sum, mul_sum]
      congr 1
      refine sum_congr rfl fun s hs => ?_
      have he := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hs)
      by_cases ht : sr2Stop X p s <;> simp [rectCoeff, he, hn, ht, mul_assoc]

private theorem typeI_sum (X : ℕ) (p : SRParams2) (α : ℝ) :
    (∑ n ∈ srI X, ∑ k ∈ n.divisors,
      (sr2TypeICoeff X p k : ℂ) * e ((n : ℝ) * α)) = sr2TypeI X p α := by
  calc
    _ = ∑ n ∈ srI X, ∑ k ∈ n.divisors,
      (sr2TypeICoeff X p k : ℂ) * e ((k : ℝ) * (n / k : ℕ) * α) := by
      refine sum_congr rfl fun n _ => sum_congr rfl fun k hk => ?_
      have he : (k : ℝ) * (n / k : ℕ) = n := by
        exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hk)
      rw [he]
    _ = _ := by
      rw [sum_pairs (F := fun k s => (sr2TypeICoeff X p k : ℂ) * e ((k : ℝ) * s * α)), sr2TypeI]
      refine sum_congr rfl fun k hk => ?_
      rw [mul_sum, ← sum_filter]
      apply sum_congr _ (fun _ _ => rfl)
      ext s
      refine ⟨fun h => (mem_prod_I (mem_Icc.mp hk).1).mp (mem_filter.mp h).2, fun h => ?_⟩
      have hi := (mem_prod_I (mem_Icc.mp hk).1).mpr h
      exact mem_filter.mpr ⟨(factor_bounds hi).2, hi⟩

private theorem stopped_sum (X : ℕ) (p : SRParams2) (α : ℝ) :
    (∑ n ∈ srI X, ∑ s ∈ n.divisors,
      (rectCoeff X p (n / s) s : ℂ) * e ((n : ℝ) * α)) =
      ∑ b ∈ sr2Rects X p, sr2Rect X p b α := by
  let F := fun k s : ℕ => (rectCoeff X p k s : ℂ) * e ((k : ℝ) * s * α)
  have hzero {k s : ℕ} (h : ¬(sr2Stop X p s ∧ k * s ∈ srI X)) : F k s = 0 := by
    simp [F, rectCoeff, h]
  have hpair {k s : ℕ} (h : k * s ∉ srI X) : F k s = 0 := hzero (fun h' => h h'.2)
  have hsupportK (s : ℕ) (k : ℕ) (h : k ∉ Icc 1 (Y X)) : F k s = 0 :=
    hpair fun hi => h (factor_bounds hi).1
  have hsupportS (k : ℕ) (s : ℕ) (h : s ∉ Icc 1 (Y X)) : F k s = 0 :=
    hpair fun hi => h (factor_bounds hi).2
  calc
    _ = ∑ n ∈ srI X, ∑ s ∈ n.divisors, F (n / s) s := by
      refine sum_congr rfl fun n _ => sum_congr rfl fun s hs => ?_
      have he : ((n / s : ℕ) : ℝ) * s = n := by
        exact_mod_cast Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hs)
      simp only [F, he]
    _ = ∑ n ∈ srI X, ∑ k ∈ n.divisors, F k (n / k) := by
      refine sum_congr rfl fun _ _ => ?_
      rw [← Nat.sum_divisorsAntidiagonal' F, Nat.sum_divisorsAntidiagonal F]
    _ = ∑ k ∈ Icc 1 (Y X), ∑ s ∈ Icc 1 (Y X), F k s := by
      rw [sum_pairs]
      refine sum_congr rfl fun k _ => sum_congr rfl fun s _ => ?_
      by_cases h : k * s ∈ srI X
      · rw [if_pos h]
      · rw [if_neg h, hpair h]
    _ = ∑ b ∈ srSides X ×ˢ srSides X, sr2Rect X p b α := by
      rw [sum_dyadic X (fun k => ∑ s ∈ Icc 1 (Y X), F k s)
        (fun k hk => sum_eq_zero fun s _ => hsupportK s k hk), sum_product]
      simp_rw [rect_eq]
      refine sum_congr rfl fun M _ => ?_
      simp_rw [sum_dyadic X (F _) (hsupportS _)]
      exact sum_comm
    _ = _ := by
      symm
      apply sum_subset (filter_subset _ _)
      intro b hb hb'
      rw [rect_eq]
      refine sum_eq_zero fun k hk => sum_eq_zero fun s hs => ?_
      exact hzero fun h => hb' (mem_filter.mpr ⟨hb, k, hk, s, hs, h.1, h.2⟩)

end SieveRange2Pieces

open SieveRange2Pieces

theorem sr2_decomposition_of : sr2_decomposition := by
  intro X p hX α
  have hrestrict : sr2What X p.t α = ∑ n ∈ srI X, (sr2W X p.t n : ℂ) * e ((n : ℝ) * α) := by
    symm
    exact sum_subset (fun n hn => mem_Icc.mpr (mem_I_bounds hn)) fun n _ hn => by
      simp [sr2W, hn]
  rw [hrestrict, ← typeI_sum, ← stopped_sum, ← sum_add_distrib]
  refine sum_congr rfl fun n hn => ?_
  rw [weight_at p hX hn, Complex.ofReal_add, add_mul, Complex.ofReal_sum, Complex.ofReal_sum,
    sum_mul, sum_mul]

end
end Goldbach
