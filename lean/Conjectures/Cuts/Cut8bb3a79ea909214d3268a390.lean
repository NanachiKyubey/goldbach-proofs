import Mathlib

open Finset

-- child 1 zh: 将偶数 n 的移位 n−2 写成四的幂乘原始偶数。在每层，原素数对等价于在平方和 u、v 上同时取素数值的两个线性式，模九条件固定。
-- child 1 en: Strip powers of four from n minus two. At every even core the pair criterion is exactly simultaneous primality of two dilated sums of squares, with fixed admissibility modulo nine.
-- child 2 zh: 对每个原始偶数层，证明两线性式的例外数有统一幂节省。误差常数允许按膨胀因子的任一固定幂增长。
-- child 2 en: Prove a power saving on primitive even cores for the two linear forms. The constant may grow as a fixed polynomial in the dilation.
theorem Conjectures.Cuts.Cut8bb3a79ea909214d3268a390
    (hDescent :
      let lp := fun p : ℕ => p.Prime ∧ ∃ a b : ℕ, p = a^2+b^2+1
      let core := fun k m : ℕ => ∃ u v : ℕ, u+v=m ∧
        (∃ a b : ℕ, u=a^2+b^2) ∧ (∃ a b : ℕ, v=a^2+b^2) ∧
        (4^k*u+1).Prime ∧ (4^k*v+1).Prime
      (∀ n : ℕ, 2 < n → Even n → ∃ k m : ℕ, 0 < m ∧ Even m ∧ ¬ 8 ∣ m ∧ n=4^k*m+2) ∧
      ∀ k m : ℕ, Even m →
        ((∃ p q : ℕ, lp p ∧ lp q ∧ p+q=4^k*m+2) ↔ core k m) ∧
        (((4^k*m+2) % 9 ≠ 5 ∧ (4^k*m+2) % 9 ≠ 8) ↔ (m % 9 ≠ 3 ∧ m % 9 ≠ 6)))
    (hPrimitive :
      let core := fun k m : ℕ => ∃ u v : ℕ, u+v=m ∧
        (∃ a b : ℕ, u=a^2+b^2) ∧ (∃ a b : ℕ, v=a^2+b^2) ∧
        (4^k*u+1).Prime ∧ (4^k*v+1).Prime
      let bad := fun k m : ℕ => Even m ∧ ¬ 8 ∣ m ∧ m % 9 ≠ 3 ∧ m % 9 ≠ 6 ∧ ¬ core k m
      ∃ (A : ℕ) (σ C : ℝ), 0 < σ ∧ σ < 1 ∧ 1 ≤ C ∧ ∀ k M : ℕ, 1 ≤ M →
        ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 M → (∀ m ∈ S, bad k m) →
          (S.card : ℝ) ≤ C * ((4:ℝ)^k)^A * (M:ℝ)^(1-σ)) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ x1 < (1 : ℝ) ∧ ∃ (x2 : ℕ), ∀ (x3 : ℕ), x2 ≤ x3 → ↑{x5 ∈ Finset.Icc (x3 / (2 : ℕ) + (1 : ℕ)) x3 | Even x5 ∧ x5 % (9 : ℕ) ≠ (5 : ℕ) ∧ x5 % (9 : ℕ) ≠ (8 : ℕ) ∧ ¬∃ x6 ∈ Finset.range (x5 + (1 : ℕ)), (Nat.Prime x6 ∧ ∃ x7 ∈ Finset.range (x6.sqrt + (1 : ℕ)), ∃ x8 ∈ Finset.range (x6.sqrt + (1 : ℕ)), x6 ≤ x7 ^ (2 : ℕ) + x8 ^ (2 : ℕ) + (1 : ℕ) ∧ x7 ^ (2 : ℕ) + x8 ^ (2 : ℕ) + (1 : ℕ) ≤ x6) ∧ Nat.Prime (x5 - x6) ∧ ∃ x7 ∈ Finset.range ((x5 - x6).sqrt + (1 : ℕ)), ∃ x8 ∈ Finset.range ((x5 - x6).sqrt + (1 : ℕ)), x5 - x6 ≤ x7 ^ (2 : ℕ) + x8 ^ (2 : ℕ) + (1 : ℕ) ∧ x7 ^ (2 : ℕ) + x8 ^ (2 : ℕ) + (1 : ℕ) ≤ x5 - x6}.card ≤ (1 / 2 : ℝ) * ↑x3 ^ ((1 : ℝ) - x1)) := by
  classical
  have shell (A : ℕ) (σ C : ℝ) (hσ : 0 < σ) (hσ1 : σ < 1) (hC : 1 ≤ C) :
      ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        ∀ U : ℕ → ℝ, (∀ k : ℕ, 0 ≤ U k ∧
          U k ≤ C * ((4:ℝ)^k)^A * (X:ℝ)^(1-σ) ∧ U k * (4:ℝ)^k ≤ X) →
        ∑ k ∈ range (X+1), U k ≤ (1/2:ℝ)*(X:ℝ)^(1-δ) := by
    let γ := σ / (2*(A:ℝ)+2)
    have hden : 0 < 2*(A:ℝ)+2 := by positivity
    have hγ : 0 < γ := div_pos hσ hden
    have hγ1 : γ < 1 := by
      apply (div_lt_iff₀ hden).mpr
      have : 0 ≤ (A:ℝ) := by positivity
      linarith
    have htend : Filter.Tendsto (fun X : ℕ => (X:ℝ)^(γ/2)) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (by linarith : 0 < γ/2)).comp tendsto_natCast_atTop_atTop
    obtain ⟨T,hT⟩ := Filter.eventually_atTop.mp (htend.eventually_ge_atTop (4*C))
    refine ⟨γ/2, by linarith, by linarith, max 1 T, ?_⟩
    intro X hX U hU
    let R : ℝ := X
    have hR : 0 < R := by dsimp [R]; exact_mod_cast (show 0 < X by omega)
    have hC0 : 0 ≤ C := by linarith
    have hpow : (R^γ)^(2*A+1) * R^(1-σ) = R^(1-γ) := by
      rw [← Real.rpow_natCast (R^γ) (2*A+1), ← Real.rpow_mul hR.le, ← Real.rpow_add hR]
      congr 1
      push_cast
      dsimp [γ]
      field_simp
      ring
    have each (k : ℕ) : U k ≤ (C*R^(1-γ))*(1/2:ℝ)^k := by
      let D := (2:ℝ)^k
      have hD : 0 < D := by dsimp [D]; positivity
      have h4 : (4:ℝ)^k = D^2 := by
        dsimp [D]
        rw [←pow_mul, Nat.mul_comm k 2, pow_mul]
        norm_num
      obtain ⟨h0,h1,h2⟩ := hU k
      change U k ≤ C * ((4:ℝ)^k)^A * R^(1-σ) at h1
      change U k * (4:ℝ)^k ≤ R at h2
      rw [h4] at h1 h2
      have hfit : U k*D ≤ C*R^(1-γ) := by
        by_cases hcut : D ≤ R^γ
        · calc
            U k*D ≤ (C*(D^2)^A*R^(1-σ))*D := mul_le_mul_of_nonneg_right h1 hD.le
            _ = C*D^(2*A+1)*R^(1-σ) := by rw [pow_succ D (2*A), pow_mul D 2 A]; ring
            _ ≤ C*(R^γ)^(2*A+1)*R^(1-σ) := by gcongr
            _ = C*R^(1-γ) := by rw [mul_assoc, hpow]
        · have hshift : U k*D ≤ R/R^γ := by
            apply (le_div_iff₀ (Real.rpow_pos_of_pos hR _)).mpr
            calc
              U k*D*R^γ ≤ U k*D*D := mul_le_mul_of_nonneg_left (le_of_not_ge hcut) (mul_nonneg h0 hD.le)
              _ ≤ R := by nlinarith only [h2]
          rw [show R/R^γ = R^(1-γ) by rw [Real.rpow_sub hR, Real.rpow_one]] at hshift
          exact hshift.trans (le_mul_of_one_le_left (Real.rpow_nonneg hR.le _) hC)
      have final := (le_div_iff₀ hD).mpr hfit
      simpa [D, div_eq_mul_inv] using final
    have geom (t : ℕ) : (∑ k ∈ range t, (1/2:ℝ)^k) + 2*(1/2:ℝ)^t = 2 := by
      induction t with
      | zero => norm_num
      | succ t ih => rw [sum_range_succ, pow_succ]; linarith
    have hg : (∑ k ∈ range (X+1), (1/2:ℝ)^k) ≤ 2 := by
      have hz : 0 ≤ (1/2:ℝ)^(X+1) := by positivity
      linarith [geom (X+1)]
    have hcombine : R^(1-γ) * R^(γ/2) = R^(1-γ/2) := by
      rw [← Real.rpow_add hR]
      congr 1
      ring
    have hlarge : 4*C ≤ R^(γ/2) := hT X (by omega)
    calc
      ∑ k ∈ range (X+1), U k ≤ ∑ k ∈ range (X+1), (C*R^(1-γ))*(1/2:ℝ)^k := sum_le_sum (fun k _ => each k)
      _ = (C*R^(1-γ)) * ∑ k ∈ range (X+1), (1/2:ℝ)^k := (mul_sum ..).symm
      _ ≤ (C*R^(1-γ))*2 := mul_le_mul_of_nonneg_left hg (mul_nonneg hC0 (Real.rpow_nonneg hR.le _))
      _ ≤ (1/2:ℝ)*R^(1-γ/2) := by
        rw [←hcombine]
        nlinarith only [mul_le_mul_of_nonneg_left hlarge (Real.rpow_nonneg hR.le (1-γ))]
  let lp := fun p : ℕ => p.Prime ∧ ∃ a b : ℕ, p=a^2+b^2+1
  let core := fun k m : ℕ => ∃ u v : ℕ, u+v=m ∧
    (∃ a b : ℕ, u=a^2+b^2) ∧ (∃ a b : ℕ, v=a^2+b^2) ∧
    (4^k*u+1).Prime ∧ (4^k*v+1).Prime
  let bad := fun k m : ℕ => Even m ∧ ¬ 8 ∣ m ∧ m % 9 ≠ 3 ∧ m % 9 ≠ 6 ∧ ¬ core k m
  obtain ⟨shape,desc⟩ := hDescent
  obtain ⟨A,σ,C,hσ,hσ1,hC,hbound⟩ := hPrimitive
  have hinput (k M : ℕ) (hm : 1 ≤ M) : (((Icc 1 M).filter (bad k)).card : ℝ) ≤
      C*((4:ℝ)^k)^A*(M:ℝ)^(1-σ) := by
    exact hbound k M hm _ (filter_subset ..) (fun _ h => (mem_filter.mp h).2)
  obtain ⟨δ,hδ,hδ1,T,hT⟩ := shell A σ C hσ hσ1 hC
  refine ⟨δ,hδ,hδ1,max 8 T,?_⟩
  intro X hX
  let bounded (p : ℕ) := p.Prime ∧ ∃ a ∈ range (p.sqrt+1), ∃ b ∈ range (p.sqrt+1),
    p ≤ a^2+b^2+1 ∧ a^2+b^2+1 ≤ p
  have bounded_of_lp {p : ℕ} (hp : lp p) : bounded p := by
    obtain ⟨hp,a,b,ee⟩ := hp
    refine ⟨hp,a,mem_range.mpr ?_,b,mem_range.mpr ?_,ee.le,ee.ge⟩
    · have h := Nat.le_sqrt'.mpr (show a^2 ≤ p by omega)
      omega
    · have h := Nat.le_sqrt'.mpr (show b^2 ≤ p by omega)
      omega
  let P := (Icc (X/2+1) X).filter (fun n => Even n ∧ n % 9 ≠ 5 ∧ n % 9 ≠ 8 ∧
    ¬ ∃ p ∈ range (n+1), bounded p ∧ bounded (n-p))
  let E := fun k : ℕ => (Icc 1 (X/4^k)).filter (bad k)
  let I := fun k : ℕ => (E k).image (fun m => 4^k*m+2)
  have k_le (k : ℕ) : k ≤ 4^k := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ]
      have hp : 0 < 4^k := by positivity
      omega
  have cover : P ⊆ (range (X+1)).biUnion I := by
    intro n hn
    obtain ⟨hr,he,h5,h8,hnone⟩ := mem_filter.mp hn
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp hr
    obtain ⟨k,m,hm,hmEven,hm8,hnEq⟩ := shape n (by omega) he
    have hpow : 0 < 4^k := by positivity
    have hsize : 4^k*m ≤ X := by omega
    have hbase : 4^k ≤ 4^k*m := by simpa using Nat.mul_le_mul_left (4^k) hm
    refine mem_biUnion.mpr ⟨k,mem_range.mpr (by have := k_le k; omega),?_⟩
    apply mem_image.mpr
    refine ⟨m,mem_filter.mpr ⟨mem_Icc.mpr ⟨hm,(Nat.le_div_iff_mul_le hpow).mpr (by simpa [Nat.mul_comm] using hsize)⟩,?_⟩,hnEq.symm⟩
    obtain ⟨hrep,hres⟩ := desc k m hmEven
    obtain ⟨hr3,hr6⟩ := hres.mp (hnEq ▸ And.intro h5 h8)
    refine ⟨hmEven,hm8,hr3,hr6,?_⟩
    intro hf
    obtain ⟨p,q,hp,hq,hs⟩ := hrep.mpr hf
    apply hnone
    refine ⟨p,mem_range.mpr (by omega),bounded_of_lp hp,?_⟩
    have sub : n-p=q := by omega
    rw [sub]
    exact bounded_of_lp hq
  have count : P.card ≤ ∑ k ∈ range (X+1), (E k).card := by
    calc
      P.card ≤ ((range (X+1)).biUnion I).card := card_le_card cover
      _ ≤ ∑ k ∈ range (X+1), (I k).card := card_biUnion_le
      _ ≤ _ := sum_le_sum (fun k _ => card_image_le)
  let U := fun k : ℕ => ((E k).card : ℝ)
  have est (k : ℕ) : 0 ≤ U k ∧ U k ≤ C*((4:ℝ)^k)^A*(X:ℝ)^(1-σ) ∧ U k*(4:ℝ)^k ≤ X := by
    have hsub : E k ⊆ (Icc 1 X).filter (bad k) := by
      intro m hm
      obtain ⟨hr,hb⟩ := mem_filter.mp hm
      obtain ⟨lo,hi⟩ := mem_Icc.mp hr
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨lo,hi.trans (Nat.div_le_self ..)⟩,hb⟩
    refine ⟨Nat.cast_nonneg _, (Nat.cast_le.mpr (card_le_card hsub)).trans (hinput k X (by omega)),?_⟩
    have hc : (E k).card ≤ X/4^k := by
      simpa [Nat.card_Icc] using (card_le_card (show E k ⊆ Icc 1 (X/4^k) from filter_subset ..))
    have hn := (Nat.mul_le_mul_right (4^k) hc).trans (Nat.div_mul_le_self X (4^k))
    change ((E k).card:ℝ) * (4:ℝ)^k ≤ X
    exact_mod_cast hn
  change (P.card : ℝ) ≤ _
  calc
    (P.card : ℝ) ≤ ∑ k ∈ range (X+1), U k := by dsimp [U]; exact_mod_cast count
    _ ≤ _ := hT X (by omega) U est

