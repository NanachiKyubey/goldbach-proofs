import Mathlib
open scoped BigOperators

theorem Conjectures.Cuts.Cut3b281d7fd086e8f32d1fc754
    (hPrincipal :
      let cMu : ℕ → ℕ → ℝ := fun U d => if d ≤ U then (ArithmeticFunction.moebius : ArithmeticFunction ℝ) d else 0
      let cLambda : ℕ → ℕ → ℝ := fun U d => if d ≤ U then ArithmeticFunction.vonMangoldt d else 0
      let N : ℕ → ℕ := fun k => 2^k
      let H : ℕ → ℕ := fun k => 2^(k-k/4)
      let B : ℕ → ℕ := fun k => 2^(k/4-3)
      let U : ℕ → ℕ := fun k => 2^(k/5)
      let P : ℕ → ℕ → ℕ → ℕ := fun k j t => N k/2+j*H k+t
      let main : ℕ → ℝ := fun k =>
        ∑ j ∈ Finset.range (B k), ∑ t ∈ Finset.range (H k),
          ArithmeticFunction.vonMangoldt (P k j t) *
            (cLambda (U k) (N k-P k j t) +
              ∑ x ∈ Nat.divisorsAntidiagonal (N k-P k j t),
                cMu (U k) x.1 * ArithmeticFunction.log x.2)
      ∃ K : ℕ, ∀ k ≥ K, (4 : ℝ) * (N k : ℝ) / 25 ≤ main k)
    (hTypeI :
      let cMu : ℕ → ℕ → ℝ := fun U d => if d ≤ U then (ArithmeticFunction.moebius : ArithmeticFunction ℝ) d else 0
      let cLambda : ℕ → ℕ → ℝ := fun U d => if d ≤ U then ArithmeticFunction.vonMangoldt d else 0
      let N : ℕ → ℕ := fun k => 2^k
      let H : ℕ → ℕ := fun k => 2^(k-k/4)
      let B : ℕ → ℕ := fun k => 2^(k/4-3)
      let U : ℕ → ℕ := fun k => 2^(k/5)
      let P : ℕ → ℕ → ℕ → ℕ := fun k j t => N k/2+j*H k+t
      let sub : ℕ → ℝ := fun k =>
        ∑ j ∈ Finset.range (B k), ∑ t ∈ Finset.range (H k),
          ArithmeticFunction.vonMangoldt (P k j t) *
            ∑ x ∈ Nat.divisorsAntidiagonal (N k-P k j t),
              (∑ y ∈ Nat.divisorsAntidiagonal x.1,
                cMu (U k) y.1 * cLambda (U k) y.2) * ArithmeticFunction.zeta x.2
      ∃ K : ℕ, ∀ k ≥ K, |sub k| ≤ (N k : ℝ) / 200)
    (hHighHigh :
      let cMu : ℕ → ℕ → ℝ := fun U d => if d ≤ U then (ArithmeticFunction.moebius : ArithmeticFunction ℝ) d else 0
      let cLambda : ℕ → ℕ → ℝ := fun U d => if d ≤ U then ArithmeticFunction.vonMangoldt d else 0
      let N : ℕ → ℕ := fun k => 2^k
      let H : ℕ → ℕ := fun k => 2^(k-k/4)
      let B : ℕ → ℕ := fun k => 2^(k/4-3)
      let U : ℕ → ℕ := fun k => 2^(k/5)
      let P : ℕ → ℕ → ℕ → ℕ := fun k j t => N k/2+j*H k+t
      let rem : ℕ → ℝ := fun k =>
        ∑ j ∈ Finset.range (B k), ∑ t ∈ Finset.range (H k),
          ArithmeticFunction.vonMangoldt (P k j t) *
            ∑ x ∈ Nat.divisorsAntidiagonal (N k-P k j t),
              (∑ y ∈ Nat.divisorsAntidiagonal x.1,
                ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) y.1-cMu (U k) y.1) *
                  (ArithmeticFunction.vonMangoldt y.2-cLambda (U k) y.2)) * ArithmeticFunction.zeta x.2
      ∃ K : ℕ, ∀ k ≥ K, -(N k : ℝ) / 25 ≤ rem k) :
    ∃ (x1 : ℕ), ∀ x2 ≥ x1,
      have x4 : ℕ := (2 : ℕ)^x2
      have x5 : ℕ := (2 : ℕ)^(x2-x2/4)
      have x6 : ℕ := (2 : ℕ)^(x2/4-(3 : ℕ))
      have x7 : ℕ → ℕ → ℕ := fun x7 x8 => x4/(2:ℕ)+x7*x5+x8
      (8951:ℝ)*↑x4/80000+↑x4/1000 ≤
        ∑ x8 ∈ Finset.range x6, ∑ x9 ∈ Finset.range x5,
          ArithmeticFunction.vonMangoldt (x7 x8 x9) *
            ArithmeticFunction.vonMangoldt (x4-x7 x8 x9) := by
  let vcut (T : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
    ⟨fun n => if n ≤ T then f n else 0, (ite_eq_left (Nat.zero_le T)).trans f.map_zero⟩
  let vN (k : ℕ) : ℕ := 2^k
  let vH (k : ℕ) : ℕ := 2^(k-k/4)
  let vB (k : ℕ) : ℕ := 2^(k/4-3)
  let vU (k : ℕ) : ℕ := 2^(k/5)
  let vP (k j t : ℕ) : ℕ := vN k/2+j*vH k+t
  let cMu (U d : ℕ) : ℝ := if d ≤ U then (ArithmeticFunction.moebius : ArithmeticFunction ℝ) d else 0
  let cLambda (U d : ℕ) : ℝ := if d ≤ U then ArithmeticFunction.vonMangoldt d else 0
  let mainPiece (U q : ℕ) : ℝ :=
    cLambda U q + ∑ x ∈ Nat.divisorsAntidiagonal q, cMu U x.1 * ArithmeticFunction.log x.2
  let subPiece (U q : ℕ) : ℝ :=
    ∑ x ∈ Nat.divisorsAntidiagonal q,
      (∑ y ∈ Nat.divisorsAntidiagonal x.1, cMu U y.1 * cLambda U y.2) * ArithmeticFunction.zeta x.2
  let remPiece (U q : ℕ) : ℝ :=
    ∑ x ∈ Nat.divisorsAntidiagonal q,
      (∑ y ∈ Nat.divisorsAntidiagonal x.1,
        ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) y.1-cMu U y.1) *
          (ArithmeticFunction.vonMangoldt y.2-cLambda U y.2)) * ArithmeticFunction.zeta x.2
  let vMain (k : ℕ) : ℝ :=
    ∑ j ∈ Finset.range (vB k), ∑ t ∈ Finset.range (vH k),
      ArithmeticFunction.vonMangoldt (vP k j t) * mainPiece (vU k) (vN k-vP k j t)
  let vSub (k : ℕ) : ℝ :=
    ∑ j ∈ Finset.range (vB k), ∑ t ∈ Finset.range (vH k),
      ArithmeticFunction.vonMangoldt (vP k j t) * subPiece (vU k) (vN k-vP k j t)
  let vRem (k : ℕ) : ℝ :=
    ∑ j ∈ Finset.range (vB k), ∑ t ∈ Finset.range (vH k),
      ArithmeticFunction.vonMangoldt (vP k j t) * remPiece (vU k) (vN k-vP k j t)
  let vPairMass (k : ℕ) : ℝ :=
    ∑ j ∈ Finset.range (vB k), ∑ t ∈ Finset.range (vH k),
      ArithmeticFunction.vonMangoldt (vP k j t) * ArithmeticFunction.vonMangoldt (vN k-vP k j t)
  have hvaughan (U V : ℕ) :
      ArithmeticFunction.vonMangoldt =
        vcut U ArithmeticFunction.vonMangoldt
          + vcut V (ArithmeticFunction.moebius : ArithmeticFunction ℝ) * ArithmeticFunction.log
          - vcut V (ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
              vcut U ArithmeticFunction.vonMangoldt * ArithmeticFunction.zeta
          + ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) -
              vcut V (ArithmeticFunction.moebius : ArithmeticFunction ℝ)) *
              (ArithmeticFunction.vonMangoldt - vcut U ArithmeticFunction.vonMangoldt) *
              ArithmeticFunction.zeta := by
    rw [← ArithmeticFunction.vonMangoldt_mul_zeta]
    have hmu : (ArithmeticFunction.moebius : ArithmeticFunction ℝ) * ArithmeticFunction.zeta =
        (1 : ArithmeticFunction ℝ) := ArithmeticFunction.coe_moebius_mul_coe_zeta
    linear_combination (vcut U ArithmeticFunction.vonMangoldt - ArithmeticFunction.vonMangoldt) * hmu
  have hpoint (U q : ℕ) : ArithmeticFunction.vonMangoldt q =
      mainPiece U q - subPiece U q + remPiece U q := by
    have h := congrArg (fun f : ArithmeticFunction ℝ => f q) (hvaughan U U)
    have hcutapp (f : ArithmeticFunction ℝ) (n : ℕ) :
        vcut U f n = if n ≤ U then f n else 0 := rfl
    change ArithmeticFunction.vonMangoldt q =
      (vcut U ArithmeticFunction.vonMangoldt) q +
        (vcut U (ArithmeticFunction.moebius : ArithmeticFunction ℝ) * ArithmeticFunction.log) q -
        (vcut U (ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
          vcut U ArithmeticFunction.vonMangoldt * ArithmeticFunction.zeta) q +
        (((ArithmeticFunction.moebius : ArithmeticFunction ℝ) -
          vcut U (ArithmeticFunction.moebius : ArithmeticFunction ℝ)) *
          (ArithmeticFunction.vonMangoldt - vcut U ArithmeticFunction.vonMangoldt) *
          ArithmeticFunction.zeta) q at h
    rw [hcutapp] at h
    simp only [ArithmeticFunction.mul_apply, hcutapp, add_apply, sub_apply] at h
    change ArithmeticFunction.vonMangoldt q =
      mainPiece U q - subPiece U q + remPiece U q at h
    exact h
  have hblock (k : ℕ) : vPairMass k = vMain k-vSub k+vRem k := by
    unfold vPairMass vMain vSub vRem
    calc
      _ = ∑ j ∈ Finset.range (vB k), ∑ t ∈ Finset.range (vH k),
          ArithmeticFunction.vonMangoldt (vP k j t) *
            (mainPiece (vU k) (vN k-vP k j t) -
              subPiece (vU k) (vN k-vP k j t) +
              remPiece (vU k) (vN k-vP k j t)) := by
        apply Finset.sum_congr rfl
        intro j hj
        apply Finset.sum_congr rfl
        intro t ht
        rw [hpoint (vU k) (vN k-vP k j t)]
      _ = _ := by
        simp_rw [mul_add, mul_sub]
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  change ∃ K : ℕ, ∀ k ≥ K, (4 : ℝ) * (vN k : ℝ) / 25 ≤ vMain k at hPrincipal
  change ∃ K : ℕ, ∀ k ≥ K, |vSub k| ≤ (vN k : ℝ) / 200 at hTypeI
  change ∃ K : ℕ, ∀ k ≥ K, -(vN k : ℝ) / 25 ≤ vRem k at hHighHigh
  rcases hPrincipal with ⟨K₁, h₁⟩
  rcases hTypeI with ⟨K₂, h₂⟩
  rcases hHighHigh with ⟨K₃, h₃⟩
  refine ⟨max 12 (max K₁ (max K₂ K₃)), ?_⟩
  intro k hk
  have hk12 : 12 ≤ k := le_trans (le_max_left _ _) hk
  have hk₁ : K₁ ≤ k := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hk)
  have hk₂ : K₂ ≤ k := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hk))
  have hk₃ : K₃ ≤ k := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hk))
  have hM := h₁ k hk₁
  have hS := h₂ k hk₂
  have hSupper : vSub k ≤ (vN k : ℝ) / 200 := (abs_le.mp hS).2
  have hR := h₃ k hk₃
  have hid := hblock k
  have htarget : (9031 : ℝ) * (vN k : ℝ) / 80000 ≤ vPairMass k := by
    rw [hid]
    have hn : 0 ≤ (vN k : ℝ) := Nat.cast_nonneg _
    nlinarith
  dsimp only [vPairMass, vN, vH, vB, vP] at htarget ⊢
  dsimp only [vN, vH, vB, vP] at hM hS hR
  convert htarget using 1; norm_num; ring
