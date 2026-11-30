import Mathlib

open scoped Pointwise

-- child 1 zh: 用对角项和带重的正差素数对计数，给出有限自然数和集大小的二阶矩下界。
-- child 1 en: Bound the size of a finite sumset through its diagonal contribution and twice the pair counts at positive shift differences.
-- child 2 zh: 对奇素数和截断的两个二幂之和，证明显式素数对差分和留下足够的二阶矩余量，使支撑密度超过二分之一。
-- child 2 en: Bound the explicit prime-pair difference sum for truncated two-power shifts with a fixed second-moment margin above half-density.

theorem Conjectures.Cuts.Cutb114fc3c13074a88e9a5f524
    (hGap : ∀ P D : Finset ℕ, P.card^2*D.card^2 ≤ ((P.product D).image (fun (z : ℕ × ℕ) => z.1+z.2)).card * ((fun (P D : Finset ℕ) => P.card*D.card + 2*(∑ t ∈ D,
        ∑ s ∈ D.filter (fun (s : ℕ) => s < t),
          (P.filter (fun (p : ℕ) => p+(t-s) ∈ P)).card)) P D))
    (hMargin : let P := fun (N : ℕ) => (Finset.Icc 3 (3*N/4)).filter Nat.Prime
      let D := fun (N : ℕ) =>
        (((Finset.range (Nat.log (2 : ℕ) N)).product (Finset.range (Nat.log (2 : ℕ) N))).image
          (fun (z : ℕ × ℕ) => 2^(z.1+1)+2^(z.2+1))).filter (fun (s : ℕ) => 8*s ≤ N)
      let G := fun (P D : Finset ℕ) => P.card*D.card + 2*(∑ t ∈ D,
        ∑ s ∈ D.filter (fun (s : ℕ) => s < t),
          (P.filter (fun (p : ℕ) => p+(t-s) ∈ P)).card)
      ∃ c : ℝ, 0 < c ∧ ∃ T : ℕ, ∀ N ≥ T, Even N →
        ((1+c)*(((Finset.Ioo 0 N).filter Odd).card:ℝ)+1)*(G (P N) (D N):ℝ) <
        2*(((P N).card:ℝ)*((D N).card:ℝ))^2) : (have x1 : ℕ → ℕ → Prop := fun (x1 x2 : ℕ) => ∃ (x3 : ℕ) (x4 : Fin x1 → ℕ), Nat.Prime x3 ∧ x2 = x3 + ∑ x5 : Fin x1, (2 : ℕ) ^ (x4 x5 + (1 : ℕ)); ∃ (x2 : ℝ),   (0 : ℝ) < x2 ∧     ∃ (x3 : ℕ),       ∀ x4 ≥ x3,         Even x4 →           have x7 : Finset ℕ := Finset.filter Odd (Finset.Ioo (0 : ℕ) x4);           ((1 : ℝ) + x2) * ↑x7.card + (1 : ℝ) ≤ (2 : ℝ) * ↑{x8 : ℕ | x8 ∈ x7 ∧ x1 (2 : ℕ) x8}.ncard) := by
  classical
  intro W
  obtain ⟨c,hc,T,hT⟩ := hMargin
  refine ⟨c,hc,max 8 T,?_⟩
  intro N hN he U
  have h₈ : 8 ≤ N := (le_max_left _ _).trans hN
  let P := (fun (N : ℕ) => (Finset.Icc 3 (3*N/4)).filter Nat.Prime) N
  let D := (fun (N : ℕ) =>
        (((Finset.range (Nat.log (2 : ℕ) N)).product (Finset.range (Nat.log (2 : ℕ) N))).image
          (fun (z : ℕ × ℕ) => 2^(z.1+1)+2^(z.2+1))).filter (fun (s : ℕ) => 8*s ≤ N)) N
  let G := (fun (P D : Finset ℕ) => P.card*D.card + 2*(∑ t ∈ D,
        ∑ s ∈ D.filter (fun (s : ℕ) => s < t),
          (P.filter (fun (p : ℕ) => p+(t-s) ∈ P)).card)) P D
  let V := {n : ℕ | n ∈ U ∧ W 2 n}
  have hit : ((P+D : Finset ℕ) : Set ℕ) ⊆ V := by
    intro n hn
    obtain ⟨p,hp,s,hs,rfl⟩ := Finset.mem_add.mp hn
    obtain ⟨hpI,hpr⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp₃,hpN⟩ := Finset.mem_Icc.mp hpI
    obtain ⟨hsI,hsN⟩ := Finset.mem_filter.mp hs
    obtain ⟨⟨i,j⟩,_,hz⟩ := Finset.mem_image.mp hsI
    change 2^(i+1)+2^(j+1) = s at hz
    have hodd := hpr.odd_of_ne_two (by omega)
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega,by omega⟩,?_⟩,?_⟩
    · obtain ⟨v,hv⟩ := hodd
      refine ⟨v+2^i+2^j,?_⟩
      rw [pow_succ,pow_succ] at hz
      omega
    · exact ⟨p,![i,j],hpr,by simpa only [Fin.sum_univ_two,Matrix.cons_val_zero,
        Matrix.cons_val_one,Matrix.cons_val_fin_one] using (congrArg (p+·) hz.symm)⟩
  have finV : V.Finite := U.finite_toSet.subset (fun _ h => h.1)
  have hcard : (P+D).card ≤ V.ncard := by simpa only [Set.ncard_coe_finset] using Set.ncard_le_ncard hit finV
  have sumset : (P.product D).image (fun (z : ℕ × ℕ) => z.1+z.2) = P+D := by
    ext n
    constructor
    · intro h
      obtain ⟨⟨p,s⟩,hps,e⟩ := Finset.mem_image.mp h
      exact Finset.mem_add.mpr ⟨p,(Finset.mem_product.mp hps).1,s,(Finset.mem_product.mp hps).2,e⟩
    · intro h
      obtain ⟨p,hp,s,hs,e⟩ := Finset.mem_add.mp h
      exact Finset.mem_image.mpr ⟨(p,s),Finset.mem_product.mpr ⟨hp,hs⟩,e⟩
  have count := hGap P D
  rw [sumset] at count
  change P.card^2*D.card^2 ≤ (P+D).card*G at count
  rw [← mul_pow] at count
  have bound : ((P.card:ℝ)*(D.card:ℝ))^2 ≤ ((P+D).card:ℝ)*(G:ℝ) := by exact_mod_cast count
  have physical : ((1+c)*(U.card:ℝ)+1)*(G:ℝ) < 2*((P.card:ℝ)*(D.card:ℝ))^2 :=
    hT N ((le_max_right _ _).trans hN) he
  change (1+c)*(U.card:ℝ)+1 ≤ 2*(V.ncard:ℝ)
  by_contra! hsmall
  have hcard' : ((P+D).card:ℝ) ≤ (V.ncard:ℝ) := by exact_mod_cast hcard
  have rev : 2*((P+D).card:ℝ) ≤ (1+c)*(U.card:ℝ)+1 := by linarith
  have hrev := mul_le_mul_of_nonneg_right rev (Nat.cast_nonneg G : (0:ℝ) ≤ G)
  nlinarith
