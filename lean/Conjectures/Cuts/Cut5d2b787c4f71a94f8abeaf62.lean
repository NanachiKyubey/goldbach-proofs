import Mathlib

-- child 1 zh: 固定原偶数的素数权和次弧。在对数宽的位移区间中，超过半数位移的四个邻频组合不低于 −n/96。
-- child 1 en: Freeze the prime weights and minor arcs at n. On more than half of the logarithmic shift band, the four off-centre coefficients have stencil score at least −n/96.
-- child 2 zh: 在同一位移区间中，使原频率的中心四阶差分低于 −n/96 的位移至多占一半。
-- child 2 en: At most half the shifts in the same band have a centred fourth difference below −n/96 at the original frequency.

theorem Conjectures.Cuts.Cut5d2b787c4f71a94f8abeaf62
    (hAnchor : by
      classical
      let w (k : ℕ) : ℝ := if k.Prime then Real.log k else 0
      let phase (x : ℝ) := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
      let S (n : ℕ) (a : ℕ → ℝ) (t : ℝ) :=
        ∑ k ∈ Finset.range (n + 1), (a k : ℂ) * phase ((k : ℝ) * t)
      let Q (n : ℕ) := (Nat.log 2 (n + 2)) ^ 2
      let arcs (n : ℕ) := {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q n ∧ a ≤ q ∧
        a.Coprime q ∧ |t - (a : ℝ) / q| ≤ (Q n : ℝ) / ((q : ℝ) * n)}
      let low (n k : ℕ) := if k ^ 3 ≤ n then w k else 0
      let high (n k : ℕ) := w k - low n k
      let coeff (n : ℕ) (s : ℝ) : ℝ :=
        (∫ t in (0 : ℝ)..1, (arcs n)ᶜ.indicator (fun u =>
          S n (high n) u * S n (high n) u * phase ((-(n : ℝ) - 2 * s) * u)) t).re
      let pair (n h : ℕ) := coeff n (h : ℝ) + coeff n (-(h : ℝ))
      let width (n : ℕ) := Nat.log 2 (n + 2) + 1
      let score (n h : ℕ) := 4 * pair n h - pair n (2 * h)
      exact ∃ N : ℕ, ∀ n ≥ N, (10 : ℕ) ^ 12 < n → Even n →
        width n < 2 * ((Finset.Ico (width n) (2 * width n)).filter
          (fun h => -(n : ℝ) / 96 ≤ score n h)).card)
    (hDifference : by
      classical
      let w (k : ℕ) : ℝ := if k.Prime then Real.log k else 0
      let phase (x : ℝ) := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
      let S (n : ℕ) (a : ℕ → ℝ) (t : ℝ) :=
        ∑ k ∈ Finset.range (n + 1), (a k : ℂ) * phase ((k : ℝ) * t)
      let Q (n : ℕ) := (Nat.log 2 (n + 2)) ^ 2
      let arcs (n : ℕ) := {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q n ∧ a ≤ q ∧
        a.Coprime q ∧ |t - (a : ℝ) / q| ≤ (Q n : ℝ) / ((q : ℝ) * n)}
      let low (n k : ℕ) := if k ^ 3 ≤ n then w k else 0
      let high (n k : ℕ) := w k - low n k
      let coeff (n : ℕ) (s : ℝ) : ℝ :=
        (∫ t in (0 : ℝ)..1, (arcs n)ᶜ.indicator (fun u =>
          S n (high n) u * S n (high n) u * phase ((-(n : ℝ) - 2 * s) * u)) t).re
      let pair (n h : ℕ) := coeff n (h : ℝ) + coeff n (-(h : ℝ))
      let width (n : ℕ) := Nat.log 2 (n + 2) + 1
      let fourth (n h : ℕ) := pair n (2 * h) - 4 * pair n h + 6 * coeff n 0
      exact ∃ N : ℕ, ∀ n ≥ N, (10 : ℕ) ^ 12 < n → Even n →
        2 * ((Finset.Ico (width n) (2 * width n)).filter
          (fun h => fourth n h < -(n : ℝ) / 96)).card ≤ width n)
    : (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x2) * Complex.I); have x3 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℕ → ℝ) (x5 : ℝ) => ∑ x6 ∈ Finset.range (x3 + (1 : ℕ)), ↑(x4 x6) * x2 (↑x6 * x5); have x4 : ℕ → ℕ := fun (x4 : ℕ) => Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ); have x5 : ℕ → Set ℝ := fun (x5 : ℕ) => {x6 : ℝ | ∃ (x7 : ℕ) (x8 : ℕ), (1 : ℕ) ≤ x7 ∧ x7 ≤ x4 x5 ∧ x8 ≤ x7 ∧ x8.Coprime x7 ∧ |x6 - ↑x8 / ↑x7| ≤ ↑(x4 x5) / (↑x7 * ↑x5)}; have x6 : ℕ → ℕ → ℝ := fun (x6 x7 : ℕ) => if x7 ^ (3 : ℕ) ≤ x6 then x1 x7 else (0 : ℝ); have x7 : ℕ → ℕ → ℝ := fun (x7 x8 : ℕ) => x1 x8 - x6 x7 x8; have x8 : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℂ := fun (x8 : ℕ) (x9 x10 : ℕ → ℝ) => ∫ (x11 : ℝ) in (0 : ℝ)..(1 : ℝ), (x5 x8)ᶜ.indicator (fun (x12 : ℝ) => x3 x8 x9 x12 * x3 x8 x10 x12 * x2 (-↑x8 * x12)) x11; ∃ (x9 : ℕ), ∀ x10 ≥ x9, (10 : ℕ) ^ (12 : ℕ) < x10 → Even x10 → -↑x10 / (288 : ℝ) ≤ (x8 x10 (x7 x10) (x7 x10)).re) := by
  classical
  intro w phase S Q arcs low high original
  let coeff (n : ℕ) (s : ℝ) : ℝ :=
    (∫ t in (0 : ℝ)..1, (arcs n)ᶜ.indicator (fun u =>
      S n (high n) u * S n (high n) u * phase ((-(n : ℝ) - 2 * s) * u)) t).re
  let pair (n h : ℕ) := coeff n (h : ℝ) + coeff n (-(h : ℝ))
  let width (n : ℕ) := Nat.log 2 (n + 2) + 1
  let score (n h : ℕ) := 4 * pair n h - pair n (2 * h)
  let fourth (n h : ℕ) := pair n (2 * h) - 4 * pair n h + 6 * coeff n 0
  obtain ⟨N₁, anchors⟩ := hAnchor
  obtain ⟨N₂, differences⟩ := hDifference
  refine ⟨max N₁ N₂, ?_⟩
  intro n hn htail heven
  let band := Finset.Ico (width n) (2 * width n)
  let good := band.filter (fun h => -(n : ℝ) / 96 ≤ score n h)
  let bad := band.filter (fun h => fourth n h < -(n : ℝ) / 96)
  have hg : width n < 2 * good.card :=
    anchors n (le_trans (le_max_left _ _) hn) htail heven
  have hb : 2 * bad.card ≤ width n :=
    differences n (le_trans (le_max_right _ _) hn) htail heven
  have hsub : ¬ good ⊆ bad := by
    intro hs
    have hc := Finset.card_le_card hs
    omega
  obtain ⟨h, hh, hout⟩ := Finset.not_subset.mp hsub
  have hm : h ∈ band ∧ -(n : ℝ) / 96 ≤ score n h := Finset.mem_filter.mp hh
  have hd : -(n : ℝ) / 96 ≤ fourth n h := by
    apply le_of_not_gt
    intro hlow
    exact hout (Finset.mem_filter.mpr ⟨hm.1, hlow⟩)
  have ha := hm.2
  dsimp only [score] at ha
  dsimp only [fourth] at hd
  have hzero : -(n : ℝ) / 288 ≤ coeff n 0 := by linarith only [ha, hd]
  simpa only [coeff, original, mul_zero, sub_zero] using hzero
