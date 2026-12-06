import Goldbach.SieveRangePiecesAuxPrefix

/-! Regroup the two small-divisor terms and split the stopped terms into dyadic rectangles. -/

namespace Goldbach
open Finset
open scoped Classical
noncomputable section

namespace SieveRangePieces

private theorem div_ne_zero {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) : n / d ≠ 0 :=
  (Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.pos_of_dvd_of_pos hd hn)).ne'

/-- Group the marked divisor terms at the product of the mark and the divisor. -/
private theorem marked_small_reindex {X n : ℕ} (p : SRParams) (hn : 0 < n) (F : ℕ → ℕ → ℝ) :
    (∑ q ∈ srMarks X p n, ∑ d ∈ (n / q).divisors, F q d) =
      ∑ k ∈ n.divisors, ∑ q ∈ srMarks X p k, F q (k / q) := by
  rw [sum_sigma' (srMarks X p n), sum_sigma' n.divisors]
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

/-- Swap the mark and the stopped divisor. They need not be coprime. -/
private theorem marked_stop_reindex {X n : ℕ} (p : SRParams) (hn : 0 < n) (F : ℕ → ℕ → ℝ) :
    (∑ q ∈ srMarks X p n, ∑ s ∈ (n / q).divisors, F q s) =
      ∑ s ∈ n.divisors, ∑ q ∈ srMarks X p (n / s), F q s := by
  rw [sum_sigma' (srMarks X p n), sum_sigma' n.divisors]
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

private theorem weight_at {X n : ℕ} (p : SRParams) (hX : 3 ≤ X) (hn : n ∈ srI X) :
    srW X p n = (∑ k ∈ n.divisors, srTypeICoeff X p k) +
      ∑ s ∈ n.divisors, srRectCoeff X p (n / s) s := by
  obtain ⟨hn1, hnY⟩ := mem_I_bounds hn
  have hprefix := sr_prefix_identity_of X p hX
  have hmarked : (∑ q ∈ srMarks X p n, srPhi (srZ X p) (n / q)) =
      (∑ q ∈ srMarks X p n, srSmallSum X p (n / q)) +
      ∑ q ∈ srMarks X p n, srStoppedSum X p (n / q) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun q hq => ?_
    have hqd := ((mem_marks (by omega)).mp hq).2.1
    exact hprefix _ (mem_Icc.mpr ⟨Nat.pos_of_ne_zero (div_ne_zero hn1 hqd),
      (Nat.div_le_self _ _).trans hnY⟩)
  have hs :
      srSmallSum X p n - (∑ q ∈ srMarks X p n, srSmallSum X p (n / q)) =
        ∑ k ∈ n.divisors, (srSmall X p k - ∑ q ∈ srMarks X p k, srSmall X p (k / q)) := by
    unfold srSmallSum
    rw [marked_small_reindex p hn1, sum_sub_distrib]
  let F := fun q s : ℕ => if srStop X p s then srMu s * srPhi (srLeast X s) (n / s / q) else 0
  have hstop :
      srStoppedSum X p n - (∑ q ∈ srMarks X p n, srStoppedSum X p (n / q)) =
        ∑ s ∈ n.divisors, if srStop X p s then srMu s *
          (srPhi (srLeast X s) (n / s) - ∑ q ∈ srMarks X p (n / s),
            srPhi (srLeast X s) (n / s / q)) else 0 := by
    have hqsum : (∑ q ∈ srMarks X p n, srStoppedSum X p (n / q)) =
        ∑ q ∈ srMarks X p n, ∑ s ∈ (n / q).divisors, F q s := by
      refine sum_congr rfl fun q _ => ?_
      rw [srStoppedSum, sum_filter]
      refine sum_congr rfl fun s _ => ?_
      dsimp only [F]
      rw [Nat.div_right_comm n q s]
    rw [hqsum, marked_stop_reindex p hn1, srStoppedSum, sum_filter, ← sum_sub_distrib]
    refine sum_congr rfl fun s _ => ?_
    by_cases ht : srStop X p s <;> simp [F, ht, mul_sub, mul_sum]
  rw [srW, if_pos hn, hprefix n (mem_Icc.mpr ⟨hn1, hnY⟩), hmarked]
  calc
    _ = Real.log (x X) * (srSmallSum X p n - ∑ q ∈ srMarks X p n, srSmallSum X p (n / q)) +
        Real.log (x X) * (srStoppedSum X p n - ∑ q ∈ srMarks X p n, srStoppedSum X p (n / q)) := by ring
    _ = _ := by
      rw [hs, hstop, mul_sum, mul_sum]
      congr 1
      refine sum_congr rfl fun s hs => ?_
      have he := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hs)
      by_cases ht : srStop X p s <;> simp [srRectCoeff, he, hn, ht, mul_assoc]

private theorem factor_bounds {X k s : ℕ} (h : k * s ∈ srI X) :
    k ∈ Icc 1 (Y X) ∧ s ∈ Icc 1 (Y X) := by
  obtain ⟨hpos, hbound⟩ := mem_I_bounds h
  have hk : 0 < k := Nat.pos_of_ne_zero fun hk => by simp [hk] at hpos
  have hs : 0 < s := Nat.pos_of_ne_zero fun hs => by simp [hs] at hpos
  exact ⟨mem_Icc.mpr ⟨hk, (Nat.le_mul_of_pos_right _ hs).trans hbound⟩,
    mem_Icc.mpr ⟨hs, (Nat.le_mul_of_pos_left _ hk).trans hbound⟩⟩

private theorem sum_pairs (X : ℕ) (F : ℕ → ℕ → ℂ) :
    (∑ n ∈ srI X, ∑ d ∈ n.divisors, F d (n / d)) =
      ∑ k ∈ Icc 1 (Y X), ∑ s ∈ Icc 1 (Y X), if k * s ∈ srI X then F k s else 0 := by
  let T := Icc 1 (Y X)
  have hIoc : Ioc 0 (Y X) = T := by ext i; simp [T, Nat.succ_le_iff]
  calc
    _ = ∑ n ∈ srI X, ∑ t ∈ T ×ˢ T, if t.1 * t.2 = n then F t.1 t.2 else 0 := by
      refine sum_congr rfl fun n hn => ?_
      obtain ⟨hn1, hnY⟩ := mem_I_bounds hn
      rw [← Nat.sum_divisorsAntidiagonal F,
        Nat.divisorsAntidiagonal_eq_prod_filter_of_le (by omega) hnY, hIoc, sum_filter]
    _ = ∑ t ∈ T ×ˢ T, if t.1 * t.2 ∈ srI X then F t.1 t.2 else 0 := by
      rw [sum_comm]
      refine sum_congr rfl fun t _ => ?_
      exact sum_ite_eq _ _ _
    _ = _ := sum_product _ _ _

private theorem typeI_sum (X : ℕ) (p : SRParams) (α : ℝ) :
    (∑ n ∈ srI X, ∑ k ∈ n.divisors,
      (srTypeICoeff X p k : ℂ) * e ((n : ℝ) * α)) = srTypeI X p α := by
  calc
    _ = ∑ n ∈ srI X, ∑ k ∈ n.divisors,
      (srTypeICoeff X p k : ℂ) * e ((k : ℝ) * (n / k : ℕ) * α) := by
      refine sum_congr rfl fun n _ => sum_congr rfl fun k hk => ?_
      have he : (k : ℝ) * (n / k : ℕ) = n := by
        exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hk)
      rw [he]
    _ = _ := by
      rw [sum_pairs (F := fun k s => (srTypeICoeff X p k : ℂ) * e ((k : ℝ) * s * α)), srTypeI]
      refine sum_congr rfl fun k hk => ?_
      rw [mul_sum, ← sum_filter]
      apply sum_congr _ (fun _ _ => rfl)
      ext s
      refine ⟨fun h => (mem_prod_I (mem_Icc.mp hk).1).mp (mem_filter.mp h).2, fun h => ?_⟩
      have hi := (mem_prod_I (mem_Icc.mp hk).1).mpr h
      exact mem_filter.mpr ⟨(factor_bounds hi).2, hi⟩

private theorem stopped_sum (X : ℕ) (p : SRParams) (α : ℝ) :
    (∑ n ∈ srI X, ∑ s ∈ n.divisors,
      (srRectCoeff X p (n / s) s : ℂ) * e ((n : ℝ) * α)) =
      ∑ b ∈ srRects X p, srRect X p b α := by
  let F := fun k s : ℕ => (srRectCoeff X p k s : ℂ) * e ((k : ℝ) * s * α)
  have hzero {k s : ℕ} (h : ¬(srStop X p s ∧ k * s ∈ srI X)) : F k s = 0 := by
    simp [F, srRectCoeff, h]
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
    _ = ∑ b ∈ srSides X ×ˢ srSides X, srRect X p b α := by
      rw [sum_dyadic X (fun k => ∑ s ∈ Icc 1 (Y X), F k s)
        (fun k hk => sum_eq_zero fun s _ => hsupportK s k hk), sum_product]
      refine sum_congr rfl fun M _ => ?_
      simp_rw [sum_dyadic X (F _) (hsupportS _)]
      exact sum_comm
    _ = _ := by
      symm
      apply sum_subset (filter_subset _ _)
      intro b hb hb'
      refine sum_eq_zero fun k hk => sum_eq_zero fun s hs => ?_
      exact hzero fun h => hb' (mem_filter.mpr ⟨hb, k, hk, s, hs, h.1, h.2⟩)

end SieveRangePieces

open SieveRangePieces

theorem sr_decomposition_of : sr_decomposition := by
  intro X p hX α
  have hrestrict : srWhat X p α = ∑ n ∈ srI X, (srW X p n : ℂ) * e ((n : ℝ) * α) := by
    symm
    exact sum_subset (fun n hn => mem_Icc.mpr (mem_I_bounds hn)) fun n _ hn => by simp [srW, hn]
  rw [hrestrict, ← typeI_sum, ← stopped_sum, ← sum_add_distrib]
  refine sum_congr rfl fun n hn => ?_
  rw [weight_at p hX hn, Complex.ofReal_add, add_mul, Complex.ofReal_sum, Complex.ofReal_sum,
    sum_mul, sum_mul]

end
end Goldbach
