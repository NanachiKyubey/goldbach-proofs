import Goldbach.SieveRange4PiecesAuxGeometry
import Batteries.Tactic.OpenPrivate

/-! Regroup the marked divisors and apply the dyadic partition to the stopped terms. -/

namespace Goldbach
open Finset
open scoped Classical
noncomputable section

open SieveRangePieces (mem_I_bounds mem_prod_I sum_dyadic)
open private div_ne_zero factor_bounds sum_pairs from Goldbach.SieveRangePiecesAuxDecomp

namespace SieveRange4Pieces

private theorem marked_small_reindex {n : ℕ} (hn : 0 < n) (F : ℕ → ℕ → ℝ) :
    (∑ d ∈ n.divisors, ∑ a ∈ (n / d).divisors, F d a) =
      ∑ k ∈ n.divisors, ∑ d ∈ k.divisors, F d (k / d) := by
  rw [sum_sigma' n.divisors, sum_sigma' n.divisors]
  apply sum_nbij' (fun v : Σ _ : ℕ, ℕ => ⟨v.1 * v.2, v.1⟩)
    (fun v : Σ _ : ℕ, ℕ => ⟨v.2, v.1 / v.2⟩)
  · rintro ⟨d, a⟩ h
    obtain ⟨hd, ha⟩ := mem_sigma.mp h
    have hda := Nat.mul_dvd_of_dvd_div (Nat.dvd_of_mem_divisors hd) (Nat.dvd_of_mem_divisors ha)
    exact mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨hda, hn.ne'⟩,
      Nat.mem_divisors.mpr ⟨dvd_mul_right _ _, (Nat.pos_of_dvd_of_pos hda hn).ne'⟩⟩
  · rintro ⟨k, d⟩ h
    obtain ⟨hk, hd⟩ := mem_sigma.mp h
    have hdk := Nat.dvd_of_mem_divisors hd
    have hkn := Nat.dvd_of_mem_divisors hk
    have hdn := hdk.trans hkn
    exact mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨hdn, hn.ne'⟩,
      Nat.mem_divisors.mpr ⟨(Nat.dvd_div_iff_mul_dvd hdn).mpr
        (by rwa [Nat.mul_div_cancel' hdk]), div_ne_zero hn hdn⟩⟩
  · rintro ⟨d, a⟩ h
    have hd := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors (mem_sigma.mp h).1) hn
    rw [Nat.mul_div_cancel_left _ hd]
  · rintro ⟨k, d⟩ h
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (mem_sigma.mp h).2)]
  · rintro ⟨d, a⟩ h
    have hd := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors (mem_sigma.mp h).1) hn
    change F d a = F d ((d * a) / d)
    rw [Nat.mul_div_cancel_left _ hd]

private theorem marked_stop_reindex {n : ℕ} (hn : 0 < n) (F : ℕ → ℕ → ℝ) :
    (∑ d ∈ n.divisors, ∑ s ∈ (n / d).divisors, F d s) =
      ∑ s ∈ n.divisors, ∑ d ∈ (n / s).divisors, F d s := by
  rw [sum_sigma' n.divisors, sum_sigma' n.divisors]
  have swap {v : Σ _ : ℕ, ℕ} (hv : v ∈ n.divisors.sigma fun d => (n / d).divisors) :
      (⟨v.2, v.1⟩ : Σ _ : ℕ, ℕ) ∈ n.divisors.sigma fun d => (n / d).divisors := by
    obtain ⟨hd, hs⟩ := mem_sigma.mp hv
    have hds := Nat.mul_dvd_of_dvd_div (Nat.dvd_of_mem_divisors hd) (Nat.dvd_of_mem_divisors hs)
    have hsn := (dvd_mul_left v.2 v.1).trans hds
    exact mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨hsn, hn.ne'⟩,
      Nat.mem_divisors.mpr ⟨(Nat.dvd_div_iff_mul_dvd hsn).mpr
        (by simpa [Nat.mul_comm] using hds), div_ne_zero hn hsn⟩⟩
  exact sum_nbij' (fun v => ⟨v.2, v.1⟩) (fun v => ⟨v.2, v.1⟩)
    (fun _ => swap) (fun _ => swap) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

private theorem move_rough_indicator {X n d : ℕ} (hn : 0 < n) (hd : d ∣ n) :
    srPhi (sr2Z X sr4Theta) n * sr4Coeff X n d =
      srPhi (sr2Z X sr4Theta) (n / d) * sr4Coeff X n d := by
  by_cases hc : sr4Coeff X n d = 0
  · simp [hc]
  have hrough : ∀ q ∈ d.primeFactors, sr2Z X sr4Theta ≤ q := by
    intro q hq
    by_contra! hq'
    exact hc (by rw [sr4Coeff, if_pos (Or.inr (Or.inr ⟨q, hq, hq'⟩))])
  have hquot := Nat.pos_of_ne_zero (div_ne_zero hn hd)
  have hprod : n.primeFactors = d.primeFactors ∪ (n / d).primeFactors :=
    (congrArg Nat.primeFactors (Nat.mul_div_cancel' hd).symm).trans
      (Nat.primeFactors_mul (Nat.pos_of_dvd_of_pos hd hn).ne' hquot.ne')
  congr 1
  simp only [srPhi, hn, hquot, true_and, hprod]
  congr 1
  apply propext
  exact ⟨fun h q hq => h q (mem_union_right _ hq), fun h q hq =>
    (mem_union.mp hq).elim (hrough q) (h q)⟩

private def rectCoeff (X : ℕ) (p : SRParams4) (v s : ℕ) : ℝ :=
  if sr4Stop X p s ∧ v * s ∈ srI X then
    Real.log (x X) * srMu s * ∑ d ∈ v.divisors,
      sr4Coeff X (s * v) d * srPhi (srLeast X s) (v / d) else 0

private theorem weight_at {X n : ℕ} (p : SRParams4) (hX : 3 ≤ X) (hn : n ∈ srI X) :
    sr4W X n = (∑ k ∈ n.divisors, sr4TypeICoeff X p k (n / k)) +
      ∑ s ∈ n.divisors, rectCoeff X p (n / s) s := by
  obtain ⟨hn1, hnY⟩ := mem_I_bounds hn
  let c := sr4Coeff X n
  let F := fun d s : ℕ => if sr4Stop X p s then
    srMu s * (c d * srPhi (srLeast X s) (n / s / d)) else 0
  have hexpand :
      (∑ d ∈ n.divisors, srPhi (sr2Z X sr4Theta) n * c d) =
        (∑ d ∈ n.divisors, ∑ a ∈ (n / d).divisors, c d * sr4Small X p a) +
        ∑ d ∈ n.divisors, ∑ s ∈ (n / d).divisors, F d s := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun d hd => ?_
    have hdn := Nat.dvd_of_mem_divisors hd
    have hquot : n / d ∈ Icc 1 (Y X) := mem_Icc.mpr
      ⟨Nat.pos_of_ne_zero (div_ne_zero hn1 hdn), (Nat.div_le_self _ _).trans hnY⟩
    dsimp only [c]
    rw [move_rough_indicator hn1 hdn, sr4_prefix_identity_of X p hX _ hquot, add_mul, sum_mul, sum_mul,
      sum_filter]
    congr 1
    · exact sum_congr rfl fun _ _ => mul_comm _ _
    · refine sum_congr rfl fun s _ => ?_
      simp only [F, c, Nat.div_right_comm n d s]
      split_ifs <;> ring
  have hsmall :
      Real.log (x X) * (∑ d ∈ n.divisors, ∑ a ∈ (n / d).divisors, c d * sr4Small X p a) =
        ∑ k ∈ n.divisors, sr4TypeICoeff X p k (n / k) := by
    rw [marked_small_reindex hn1, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [sr4TypeICoeff, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hk)]
  have hstop :
      Real.log (x X) * (∑ d ∈ n.divisors, ∑ s ∈ (n / d).divisors, F d s) =
        ∑ s ∈ n.divisors, rectCoeff X p (n / s) s := by
    rw [marked_stop_reindex hn1, mul_sum]
    refine sum_congr rfl fun s hs => ?_
    have he := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hs)
    have he' : s * (n / s) = n := by rwa [Nat.mul_comm]
    by_cases h : sr4Stop X p s
    · simp only [F, rectCoeff, he, he', hn, h, and_self, if_true, ← mul_sum, mul_assoc, c]
    · simp [F, rectCoeff, h]
  rw [sr4W, if_pos hn, mul_assoc, mul_sum, hexpand, mul_add, hsmall, hstop]

private theorem typeI_sum (X : ℕ) (p : SRParams4) (α : ℝ) :
    (∑ n ∈ srI X, ∑ k ∈ n.divisors,
      (sr4TypeICoeff X p k (n / k) : ℂ) * e ((n : ℝ) * α)) = sr4TypeI X p α := by
  calc
    _ = ∑ n ∈ srI X, ∑ k ∈ n.divisors,
      (sr4TypeICoeff X p k (n / k) : ℂ) * e ((k : ℝ) * (n / k : ℕ) * α) := by
      refine sum_congr rfl fun n _ => sum_congr rfl fun k hk => ?_
      have he : (k : ℝ) * (n / k : ℕ) = n := by
        exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hk)
      rw [he]
    _ = _ := by
      rw [sum_pairs (F := fun k u => (sr4TypeICoeff X p k u : ℂ) * e ((k : ℝ) * u * α)), sr4TypeI]
      refine sum_congr rfl fun k hk => ?_
      rw [← sum_filter]
      apply sum_congr _ (fun _ _ => rfl)
      ext u
      refine ⟨fun h => (mem_prod_I (mem_Icc.mp hk).1).mp (mem_filter.mp h).2, fun h => ?_⟩
      have hi := (mem_prod_I (mem_Icc.mp hk).1).mpr h
      exact mem_filter.mpr ⟨(factor_bounds hi).2, hi⟩

private theorem rect_eq (X : ℕ) (p : SRParams4) (b : ℕ × ℕ) (α : ℝ) :
    sr4Rect X p b α =
      ∑ v ∈ J_N b.1, ∑ s ∈ J_N b.2, (rectCoeff X p v s : ℂ) * e ((v : ℝ) * s * α) := by
  unfold sr4Rect
  refine sum_congr rfl fun v _ => sum_congr rfl fun s _ => ?_
  by_cases h : sr4Stop X p s ∧ v * s ∈ srI X <;> simp [rectCoeff, h]

private theorem stopped_sum (X : ℕ) (p : SRParams4) (α : ℝ) :
    (∑ n ∈ srI X, ∑ s ∈ n.divisors,
      (rectCoeff X p (n / s) s : ℂ) * e ((n : ℝ) * α)) =
      ∑ b ∈ sr4Rects X p, sr4Rect X p b α := by
  let F := fun v s : ℕ => (rectCoeff X p v s : ℂ) * e ((v : ℝ) * s * α)
  have hz {v s : ℕ} (h : ¬(sr4Stop X p s ∧ v * s ∈ srI X)) : F v s = 0 := by
    simp [F, rectCoeff, h]
  have hpair {v s : ℕ} (h : v * s ∉ srI X) : F v s = 0 := hz (fun h' => h h'.2)
  have hv (s v : ℕ) (h : v ∉ Icc 1 (Y X)) : F v s = 0 :=
    hpair fun hi => h (factor_bounds hi).1
  have hs (v s : ℕ) (h : s ∉ Icc 1 (Y X)) : F v s = 0 :=
    hpair fun hi => h (factor_bounds hi).2
  calc
    _ = ∑ n ∈ srI X, ∑ s ∈ n.divisors, F (n / s) s := by
      refine sum_congr rfl fun n _ => sum_congr rfl fun s hs => ?_
      have he : ((n / s : ℕ) : ℝ) * s = n := by
        exact_mod_cast Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hs)
      simp only [F, he]
    _ = ∑ n ∈ srI X, ∑ v ∈ n.divisors, F v (n / v) := by
      refine sum_congr rfl fun _ _ => ?_
      rw [← Nat.sum_divisorsAntidiagonal' F, Nat.sum_divisorsAntidiagonal F]
    _ = ∑ v ∈ Icc 1 (Y X), ∑ s ∈ Icc 1 (Y X), F v s := by
      rw [sum_pairs]
      refine sum_congr rfl fun v _ => sum_congr rfl fun s _ => ?_
      by_cases h : v * s ∈ srI X
      · rw [if_pos h]
      · rw [if_neg h, hpair h]
    _ = ∑ b ∈ srSides X ×ˢ srSides X, sr4Rect X p b α := by
      rw [sum_dyadic X (fun v => ∑ s ∈ Icc 1 (Y X), F v s)
        (fun v hv' => sum_eq_zero fun s _ => hv s v hv'), sum_product]
      simp_rw [rect_eq]
      refine sum_congr rfl fun M _ => ?_
      simp_rw [sum_dyadic X (F _) (hs _)]
      exact sum_comm
    _ = _ := by
      symm
      apply sum_subset (filter_subset _ _)
      intro b hb hb'
      rw [rect_eq]
      refine sum_eq_zero fun v hv => sum_eq_zero fun s hs => ?_
      exact hz fun h => hb' (mem_filter.mpr ⟨hb, v, hv, s, hs, h.1, h.2⟩)

end SieveRange4Pieces

open SieveRange4Pieces

theorem sr4_decomposition_of : sr4_decomposition := by
  intro p
  refine ⟨3, le_rfl, fun X hX α => ?_⟩
  have hrestrict : sr4What sr4W X α = ∑ n ∈ srI X, (sr4W X n : ℂ) * e ((n : ℝ) * α) := by
    symm
    exact sum_subset (fun n hn => mem_Icc.mpr (mem_I_bounds hn)) fun n _ hn => by
      simp [sr4W, hn]
  rw [hrestrict, ← typeI_sum, ← stopped_sum, ← sum_add_distrib]
  refine sum_congr rfl fun n hn => ?_
  rw [weight_at p hX hn, Complex.ofReal_add, add_mul, Complex.ofReal_sum, Complex.ofReal_sum,
    sum_mul, sum_mul]

end
end Goldbach
