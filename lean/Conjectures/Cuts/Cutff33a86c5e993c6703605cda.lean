import Mathlib

open Finset

set_option maxHeartbeats 800000 in
theorem Conjectures.Cuts.Cutff33a86c5e993c6703605cda
    -- child 1 en: Bound the number of equal ordered sums of two squares on any signed support in the symmetric interval by its squared size times an arbitrary power loss.
    -- child 1 zh: 对对称整数区间内任意支撑，控制两组有序平方和相等的配对数，界为支撑大小的平方乘任意小的幂损失。
    (hEnergy : let energy := fun S : Finset ℤ =>
        (((S ×ˢ S) ×ˢ (S ×ˢ S)).filter (fun z => z.1.1^2+z.1.2^2=z.2.1^2+z.2.2^2)).card
      ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ M : ℕ, 2 ≤ M →
      ∀ S ⊆ Icc (-(M:ℤ)) (M:ℤ), (energy S:ℝ) ≤ K^2*(M:ℝ)^ε*(S.card:ℝ)^2)
    -- child 2 en: Bound the fourth power of the normalized Mangoldt mass shortfall on a sparse shifted-square test set by its square-sum energy times the radius to exponent six sevenths plus a loss.
    -- child 2 zh: 以平方和能量乘半径的六分之七次幂及任意小损失，控制稀疏移位平方测试集上的归一化卷积亏量四次方。
    (hTest : let W := fun m : ℕ => ∑ j ∈ range (m+1), ArithmeticFunction.vonMangoldt j * ArithmeticFunction.vonMangoldt (m-j)
      let energy := fun S : Finset ℤ =>
        (((S ×ˢ S) ×ˢ (S ×ˢ S)).filter (fun z => z.1.1^2+z.1.2^2=z.2.1^2+z.2.2^2)).card
      ∀ d u : ℤ, 0 < d → ∃ κ : ℝ, 0 < κ ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ M : ℕ, 2 ≤ M → ∀ S ⊆ Icc (-(M:ℤ)) (M:ℤ),
      let z : ℤ → ℤ := fun t => 2*((t^2+u)/d)
      (∀ t ∈ S, d ∣ t^2+u ∧ 2 < z t) →
      (max 0 ((S.card:ℝ) - ∑ t ∈ S, W (z t).toNat / (κ*(z t:ℝ))))^4 ≤
        C^2*(M:ℝ)^(6/7+ε)*(energy S:ℝ)) :
    (have x1 : ℕ → ℝ := fun (x1 : ℕ) => ∑ x2 ∈ Finset.range (x1 + (1 : ℕ)), ArithmeticFunction.vonMangoldt x2 * ArithmeticFunction.vonMangoldt (x1 - x2); ∀ (x2 x3 : ℤ), (0 : ℤ) < x2 → ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧ ∀ (x6 : ℕ) (x7 : ℝ), (0 : ℝ) < x7 → ∃ (x9 : ℝ), (0 : ℝ) < x9 ∧ ∀ (x10 : ℕ), (2 : ℕ) ≤ x10 → ∀ x12 ⊆ Finset.Icc (-↑x10) ↑x10, (∀ x14 ∈ x12, ∃ (x16 : ℤ), x2 * x16 = x14 ^ (2 : ℕ) + x3 ∧ ((2 : ℤ) * x16 ≤ ↑x6 ∨ x1 ((2 : ℤ) * x16).toNat < x5 * ↑((2 : ℤ) * x16))) → ↑x12.card ≤ x9 * ↑x10 ^ ((3 / 7 : ℝ) + x7)) := by
  classical
  intro W d u hd
  obtain ⟨κ,hκ,hTest'⟩ := hTest d u hd
  refine ⟨κ/2,by linarith,?_⟩
  intro H ε hε
  obtain ⟨C,hC,hTest''⟩ := hTest' ε hε
  obtain ⟨K,hK,hE⟩ := hEnergy ε hε
  let D := 4*C*K
  let L : ℤ := d*((H:ℤ)+2)+|u|+1
  let smallSet := Icc (-L) L
  refine ⟨D+smallSet.card+1,by dsimp only [D]; positivity,?_⟩
  intro M hM S hS hbad
  let energy := fun S : Finset ℤ =>
        (((S ×ˢ S) ×ˢ (S ×ˢ S)).filter (fun z => z.1.1^2+z.1.2^2=z.2.1^2+z.2.2^2)).card
  let z : ℤ → ℤ := fun t => 2*((t^2+u)/d)
  let B := S.filter (fun t => (H:ℤ)+2 < z t)
  have hform (t : ℤ) (ht : t ∈ S) : d ∣ t^2+u ∧
      (z t ≤ (H:ℤ) ∨ W (z t).toNat < (κ/2)*(z t:ℝ)) := by
    obtain ⟨m,hm,hh⟩ := hbad t ht
    have hz : z t = 2*m := by dsimp [z]; rw [← hm,Int.mul_ediv_cancel_left _ hd.ne']
    exact ⟨⟨m,hm.symm⟩,hz ▸ hh⟩
  have hsml : S \ B ⊆ smallSet := by
    intro t ht
    obtain ⟨htS,htn⟩ := mem_sdiff.mp ht
    have hz : z t ≤ (H:ℤ)+2 := le_of_not_gt (fun h => htn (mem_filter.mpr ⟨htS,h⟩))
    obtain ⟨m,hm,_⟩ := hbad t htS
    have he : z t = 2*m := by dsimp [z]; rw [← hm,Int.mul_ediv_cancel_left _ hd.ne']
    have hmB : m ≤ (H:ℤ)+2 := by rw [he] at hz; omega
    have hme := mul_le_mul_of_nonneg_left hmB hd.le
    have h1 : t ≤ t^2+1 := by nlinarith only [sq_nonneg (t-1)]
    have h2 : -t ≤ t^2+1 := by nlinarith only [sq_nonneg (t+1)]
    apply mem_Icc.mpr
    dsimp only [L]
    constructor <;> linarith only [h1,h2,neg_abs_le u,hme,hm]
  have hBsub : B ⊆ Icc (-(M:ℤ)) (M:ℤ) := fun t ht => hS (mem_filter.mp ht).1
  have cond (t : ℤ) (ht : t ∈ B) : d ∣ t^2+u ∧ 2 < z t := by
    obtain ⟨hs,hz⟩ := mem_filter.mp ht
    exact ⟨(hform t hs).1,by omega⟩
  let mass := ∑ t ∈ B, W (z t).toNat/(κ*(z t:ℝ))
  have hmass : mass ≤ (B.card:ℝ)/2 := by
    calc
      _ ≤ ∑ _t ∈ B,(1/2:ℝ) := by
        apply sum_le_sum
        intro t ht
        obtain ⟨htS,hz⟩ := mem_filter.mp ht
        have hz' : 0 < (z t:ℝ) := by exact_mod_cast (by omega : 0 < z t)
        have hlow := (hform t htS).2.resolve_left (by omega)
        apply (div_le_iff₀ (mul_pos hκ hz')).mpr
        linarith only [hlow]
      _ = _ := by simp; ring
  have hFourth : (max 0 ((B.card:ℝ)-mass))^4 ≤ C^2*(M:ℝ)^(6/7+ε)*(energy B:ℝ) :=
    hTest'' M hM B hBsub cond
  have hEn : (energy B:ℝ) ≤ K^2*(M:ℝ)^ε*(B.card:ℝ)^2 := hE M hM B hBsub
  have hm0 : 0 < (M:ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hm1 : 1 ≤ (M:ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
  let scale := (M:ℝ)^(3/7+ε)
  have hscale : 1 ≤ scale := Real.one_le_rpow hm1 (by linarith)
  have hexp : (M:ℝ)^(6/7+ε)*(M:ℝ)^ε = scale^2 := by
    dsimp only [scale]
    rw [sq, ← Real.rpow_add hm0, ← Real.rpow_add hm0]
    congr 1
    ring
  have hquad : ((B.card:ℝ)/2)^4 ≤ (C*K*scale*(B.card:ℝ))^2 := by
    calc
      _ ≤ (max 0 ((B.card:ℝ)-mass))^4 :=
        pow_le_pow_left₀ (by positivity) ((by linarith only [hmass] : (B.card:ℝ)/2 ≤ B.card-mass).trans (le_max_right _ _)) _
      _ ≤ _ := hFourth
      _ ≤ C^2*(M:ℝ)^(6/7+ε)*(K^2*(M:ℝ)^ε*(B.card:ℝ)^2) :=
        mul_le_mul_of_nonneg_left hEn (by positivity)
      _ = _ := by
        calc
          _ = C^2*K^2*((M:ℝ)^(6/7+ε)*(M:ℝ)^ε)*(B.card:ℝ)^2 := by ring
          _ = _ := by rw [hexp]; ring
  have hbnd : (B.card:ℝ) ≤ D*scale := by
    by_cases hB : B.card=0
    · rw [hB,Nat.cast_zero]
      exact mul_nonneg (by dsimp only [D]; positivity) (by linarith)
    have hbp : 0 < (B.card:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hB
    have hq : ((B.card:ℝ)/2)^2 ≤ C*K*scale*B.card := by
      apply (sq_le_sq₀ (sq_nonneg _) (by dsimp only [scale]; positivity)).mp
      convert hquad using 1
      ring
    apply le_of_mul_le_mul_right (a:= (B.card:ℝ))
    · dsimp only [D]
      linarith only [hq]
    · exact hbp
  have hrem : (S \ B).card ≤ smallSet.card := card_le_card hsml
  have hun := card_union_le B (S \ B)
  rw [union_sdiff_of_subset (show B ⊆ S from filter_subset _ _)] at hun
  have hsn : (S.card:ℝ) ≤ (B.card:ℝ)+smallSet.card := by exact_mod_cast (by omega : S.card ≤ B.card+smallSet.card)
  have hpad := mul_le_mul_of_nonneg_left hscale (Nat.cast_nonneg smallSet.card)
  change (S.card:ℝ) ≤ (D+smallSet.card+1)*scale
  linarith only [hsn,hbnd,hpad,hscale]
