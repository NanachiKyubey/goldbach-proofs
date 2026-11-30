import Mathlib
import Conjectures.Cuts.Taskf7c18a375028fb1ff2783f5b

open Finset GoldbachPolynomialDifference

private theorem rearrange (S : Finset ℤ) :
    (((S ×ˢ S) ×ˢ (S ×ˢ S)).filter (fun z => z.1.1^2+z.1.2^2=z.2.1^2+z.2.2^2)).card ≤
      (((S ×ˢ S) ×ˢ (S ×ˢ S)).filter
        (fun z => z.1.2^2-z.1.1^2=z.2.2^2-z.2.1^2)).card := by
  apply card_le_card_of_injOn (fun z : (ℤ × ℤ) × (ℤ × ℤ) => ((z.1.1,z.2.1),(z.2.2,z.1.2)))
  · rintro ⟨⟨a,b⟩,c,d⟩ hz
    obtain ⟨hm,he⟩ := mem_filter.mp hz
    obtain ⟨hab,hcd⟩ := mem_product.mp hm
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    obtain ⟨hc,hd⟩ := mem_product.mp hcd
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨mem_product.mpr ⟨ha,hc⟩,mem_product.mpr ⟨hd,hb⟩⟩,?_⟩
    change a^2+b^2 = c^2+d^2 at he
    change c^2-a^2 = b^2-d^2
    linarith only [he]
  · rintro ⟨⟨a,b⟩,c,d⟩ _ ⟨⟨e,f⟩,g,h⟩ _ he
    simp only [Prod.mk.injEq] at he ⊢
    tauto

theorem Conjectures.Cuts.Task95022e5f8da1945c35fd6cc2 : (have x1 : Finset ℤ → ℕ := fun (x1 : Finset ℤ) => {x2 ∈ (x1 ×ˢ x1) ×ˢ x1 ×ˢ x1 | x2.1.1 ^ (2 : ℕ) + x2.1.2 ^ (2 : ℕ) = x2.2.1 ^ (2 : ℕ) + x2.2.2 ^ (2 : ℕ)}.card; ∀ (x2 : ℝ), (0 : ℝ) < x2 → ∃ (x4 : ℝ), (0 : ℝ) < x4 ∧ ∀ (x5 : ℕ), (2 : ℕ) ≤ x5 → ∀ x7 ⊆ Finset.Icc (-↑x5) ↑x5, ↑(x1 x7) ≤ x4 ^ (2 : ℕ) * ↑x5 ^ x2 * ↑x7.card ^ (2 : ℕ)) := by
  classical
  intro energy ε hε
  obtain ⟨C,hC,hdiv⟩ := GoldbachPolynomialDivisors.divisor_bound (show 0 < ε/2 by linarith)
  refine ⟨4*C+5,by positivity,?_⟩
  intro M hM S hS
  let P : Polynomial ℤ := Polynomial.X^2
  let diff := fun x : ℤ × ℤ => P.eval x.2-P.eval x.1
  have hd : P.natDegree=2 := by simp [P]
  have pe (t : ℤ) : P.eval t=t^2 := by simp [P]
  have bound (t : ℤ) (ht : t ∈ S) : t^2 ≤ (M:ℤ)^2 := by
    apply sq_le_sq.mpr
    rw [abs_of_nonneg (Nat.cast_nonneg M : (0:ℤ) ≤ M)]
    exact abs_le.mpr (mem_Icc.mp (hS ht))
  have hm0 : 0 ≤ (M:ℝ) := Nat.cast_nonneg _
  have hm1 : 1 ≤ (M:ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
  have hmε : 1 ≤ (M:ℝ)^ε := Real.one_le_rpow hm1 hε.le
  let B := 4*C*(M:ℝ)^ε
  have hpos : 0 ≤ B := by dsimp only [B]; positivity
  have fiber (x : ℤ × ℤ) (hx : x ∈ S ×ˢ S) (hn : diff x ≠ 0) :
      ((differencePairs P S (diff x)).card:ℝ) ≤ B := by
    obtain ⟨ha,hb⟩ := mem_product.mp hx
    have hab : |diff x| ≤ (M:ℤ)^2 := by
      simp only [diff,pe]
      exact abs_le.mpr ⟨by linarith only [bound x.1 ha,sq_nonneg x.2],
        by linarith only [bound x.2 hb,sq_nonneg x.1]⟩
    have hi : ((diff x).natAbs:ℤ) ≤ (M:ℤ)^2 := by simpa only [Int.natCast_natAbs] using hab
    have hr : ((diff x).natAbs:ℝ) ≤ (M:ℝ)^2 := by exact_mod_cast hi
    have hpow : ((diff x).natAbs:ℝ)^(ε/2) ≤ (M:ℝ)^ε := by
      calc
        _ ≤ ((M:ℝ)^2)^(ε/2) := Real.rpow_le_rpow (Nat.cast_nonneg _) hr (by linarith)
        _ = _ := by rw [← Real.rpow_natCast_mul hm0]; congr 1; push_cast; ring
    have hτ := (hdiv _ (Int.natAbs_pos.mpr hn)).trans (mul_le_mul_of_nonneg_left hpow hC.le)
    have hraw := differencePairs_card_le P S (diff x) hd.ge hn
    rw [hd] at hraw
    have hreal : ((differencePairs P S (diff x)).card:ℝ) ≤ 4*((diff x).natAbs.divisors.card:ℝ) := by
      exact_mod_cast hraw
    dsimp only [B]
    linarith only [hreal,hτ]
  have agg := GoldbachPolyCollisionAggregation.aggregate P S (by omega) B hpos fiber
  have hcount : energy S ≤ ∑ x ∈ S ×ˢ S,(differencePairs P S (diff x)).card := by
    have h := GoldbachPolyCollision.card_equal_fibers_sum (S ×ˢ S) diff
    change (((S ×ˢ S) ×ˢ (S ×ˢ S)).filter (fun z => diff z.1 = diff z.2)).card = _ at h
    have hi := rearrange S
    calc
      _ ≤ (((S ×ˢ S) ×ˢ (S ×ˢ S)).filter (fun z => diff z.1 = diff z.2)).card := by
        simpa only [diff,pe] using hi
      _ = _ := h
  have hcast : (energy S:ℝ) ≤ ∑ x ∈ S ×ˢ S,((differencePairs P S (diff x)).card:ℝ) := by
    exact_mod_cast hcount
  have hk : (P.natDegree:ℝ)^2 + B ≤ (4*C+5)^2*(M:ℝ)^ε := by
    rw [hd]
    dsimp only [B]
    calc
      _ ≤ (4+4*C)*(M:ℝ)^ε := by push_cast; linarith only [hmε]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg C]) (Real.rpow_nonneg hm0 _)
  exact hcast.trans (agg.trans (mul_le_mul_of_nonneg_right hk (sq_nonneg _)))
