import Goldbach.BSGAuxEnergy
import Goldbach.BSGAuxGraph

/-! # Balog–Szemerédi–Gowers in additive energy form -/

namespace Goldbach

open Finset
open scoped Pointwise

/-- A finite, nonempty set of integers with large additive energy has a large subset
with small difference set. The exponent `36` works in both bounds. -/
theorem bsgStatement : BSGStatement := by
  refine ⟨36, by norm_num, ?_⟩
  intro A K hA hK hEnergy
  let n : ℝ := A.card
  let L : ℝ := 2 * K
  have hn : 0 < n := Nat.cast_pos.mpr hA.card_pos
  have hKpos : 0 < K := by linarith only [hK]
  have hL : 0 < L := by unfold L; positivity
  obtain ⟨S, hS, hdense⟩ := BSG.existsPopularDifferences A K hA hKpos hEnergy
  change (S.card : ℝ) ≤ L * n at hS
  let R (x y : ℤ) : Prop := x - y ∈ S
  obtain ⟨U, hUA, B, hBU, hUsize, hBfromU, hPartners⟩ :=
    BSG.denseRelation A R (L := L) hA hL hdense
  have hBsize : n ≤ 4 * L ^ 2 * (B.card : ℝ) := by
    calc
      _ ≤ 2 * L ^ 2 * (U.card : ℝ) := hUsize
      _ ≤ 2 * L ^ 2 * (2 * (B.card : ℝ)) := mul_le_mul_of_nonneg_left hBfromU (by positivity)
      _ = _ := by ring
  have hBne : B.Nonempty := by
    by_contra! hempty
    exact (not_le_of_gt hn) (by simpa [hempty] using hBsize)

  -- A good pair has a difference with many representations by two labels in `S`.
  let Good (x y : ℤ) : Prop := n ≤ 16 * L ^ 2 * ((BSG.commonNeighbors A R x y).card : ℝ)
  let P := (A - A).filter (fun d => n ≤ 16 * L ^ 2 * ((BSG.differenceFiber S d).card : ℝ))
  have hPsize : (P.card : ℝ) ≤ 16 * L ^ 4 * n := by
    apply le_of_mul_le_mul_left ?_ hn
    calc
      n * (P.card : ℝ) ≤ 16 * L ^ 2 * (S.card : ℝ) ^ 2 :=
        BSG.card_mul_le_of_differenceFiber S P (by positivity) (fun _ hd => (mem_filter.mp hd).2)
      _ ≤ 16 * L ^ 2 * (L * n) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hS _) (by positivity)
      _ = n * (16 * L ^ 4 * n) := by ring
  have hGood {x y : ℤ} (hx : x ∈ A) (hy : y ∈ A) (hxy : Good x y) : x - y ∈ P := by
    refine mem_filter.mpr ⟨sub_mem_sub hx hy, ?_⟩
    have hinj := BSG.card_le_differenceFiber (BSG.commonNeighbors A R x y) S x y
      (fun z hz => (mem_filter.mp hz).2)
    exact hxy.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hinj) (by positivity))

  -- Each shared partner provides a second injection, now into a fiber over `P`.
  have hFibers (d : ℤ) (hd : d ∈ B - B) :
      (U.card : ℝ) ≤ 2 * ((BSG.differenceFiber P d).card : ℝ) := by
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_sub.mp hd
    let T := U.filter (fun z => Good x z ∧ Good y z)
    have hT : (U.card : ℝ) ≤ 2 * (T.card : ℝ) := hPartners x hx y hy
    have hinj : T.card ≤ (BSG.differenceFiber P (x - y)).card := by
      refine BSG.card_le_differenceFiber T P x y ?_
      intro z hz
      obtain ⟨hzU, hxz, hyz⟩ := mem_filter.mp hz
      exact ⟨hGood (hUA (hBU hx)) (hUA hzU) hxz, hGood (hUA (hBU hy)) (hUA hzU) hyz⟩
    exact hT.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hinj) (by norm_num))
  have hCount : (U.card : ℝ) * ((B - B).card : ℝ) ≤ 2 * (P.card : ℝ) ^ 2 :=
    BSG.card_mul_le_of_differenceFiber P (B - B) (by norm_num) hFibers
  have hDiffN : ((B - B).card : ℝ) ≤ 1024 * L ^ 10 * n := by
    apply le_of_mul_le_mul_left ?_ hn
    calc
      n * ((B - B).card : ℝ) ≤ (2 * L ^ 2 * (U.card : ℝ)) * ((B - B).card : ℝ) :=
        mul_le_mul_of_nonneg_right hUsize (by positivity)
      _ = (2 * L ^ 2) * ((U.card : ℝ) * ((B - B).card : ℝ)) := by rw [mul_assoc]
      _ ≤ 2 * L ^ 2 * (2 * (P.card : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hCount (by positivity)
      _ ≤ 2 * L ^ 2 * (2 * (16 * L ^ 4 * n) ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact pow_le_pow_left₀ (by positivity) hPsize _
      _ = n * (1024 * L ^ 10 * n) := by ring
  have hDiffB : ((B - B).card : ℝ) ≤ 4096 * L ^ 12 * (B.card : ℝ) := by
    calc
      _ ≤ 1024 * L ^ 10 * n := hDiffN
      _ ≤ 1024 * L ^ 10 * (4 * L ^ 2 * (B.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hBsize (by positivity)
      _ = _ := by ring
  have hPow : 4096 * L ^ 12 ≤ K ^ (36 : ℝ) := by
    rw [show (36 : ℝ) = ((36 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    calc
      4096 * L ^ 12 = (2 : ℝ) ^ 24 * K ^ 12 := by unfold L; ring
      _ ≤ K ^ 24 * K ^ 12 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hK _) (by positivity)
      _ = K ^ 36 := (pow_add K 24 12).symm
  have hLone : 1 ≤ L := by unfold L; linarith only [hK]
  have hSizePow : 4 * L ^ 2 ≤ K ^ (36 : ℝ) := by
    calc
      _ ≤ 4096 * L ^ 12 := mul_le_mul (by norm_num)
        (pow_le_pow_right₀ hLone (by norm_num)) (by positivity) (by norm_num)
      _ ≤ _ := hPow
  exact ⟨B, hBU.trans hUA, hBne,
    hBsize.trans (mul_le_mul_of_nonneg_right hSizePow (by positivity)),
    hDiffB.trans (mul_le_mul_of_nonneg_right hPow (by positivity))⟩

end Goldbach
