import Mathlib

/-!
Premise 1/2 of a cut of `L-square-packing-cut-849ee6b370be45021ee3b3cb`.

The last hypothesis `∀ i, x9 i = 0` pins every frame to be axis aligned: together with
`x8 i ^ 2 + x9 i ^ 2 = 1` and `0 ≤ x8 i` it gives `x8 i = 1`, and then the box clause
`x8 i + |x9 i| ≤ 2 * x6 i`, `≤ 2 * (4661/1000 - x6 i)` (and the same for `x7`) puts every
centre in `[1/2, 4661/1000 - 1/2]²`, a square of side `3661/4000 < 4`.  The pairwise clause
`x5` then collapses to `1 ≤ |Δx| ∨ 1 ≤ |Δy|`, i.e. the centres are pairwise at Chebyshev
distance `≥ 1`.  Splitting each coordinate range into the four intervals of length
`3661/4000 < 1` shows that at most `4 * 4 = 16` such centres exist, and `17 > 16`.

No input from the third hypothesis (the digit-pinned cells of `x4`) is needed.
-/

namespace Conjectures.Cuts.Task31a9fa3adc97fb78230396b7_aux

/-- Bucket of a coordinate of `[1/2, 4661/1000 - 1/2]` into four intervals of length
`3661/4000 < 1`. -/
noncomputable def cellX (t : ℝ) : Fin 4 :=
  if t < 5661 / 4000 then (0 : Fin 4) else if t < 9322 / 4000 then 1 else
    if t < 12983 / 4000 then 2 else 3

lemma cellX_close {s t : ℝ} (hs1 : (1 / 2 : ℝ) ≤ s) (hs2 : s ≤ 4661 / 1000 - 1 / 2)
    (ht1 : (1 / 2 : ℝ) ≤ t) (ht2 : t ≤ 4661 / 1000 - 1 / 2) (h : cellX s = cellX t) :
    |s - t| < 1 := by
  unfold cellX at h
  split_ifs at h
  all_goals first | exact absurd h (by decide) | (rw [abs_lt]; constructor <;> linarith)

end Conjectures.Cuts.Task31a9fa3adc97fb78230396b7_aux

open Conjectures.Cuts.Task31a9fa3adc97fb78230396b7_aux

theorem Conjectures.Cuts.Task31a9fa3adc97fb78230396b7 :
    have x1 : ℝ → ℝ → Prop := fun (x1 x2 : ℝ) => x1 ≤ x2 ∧ (74475237 : ℝ) ≤ (-1448175 : ℝ) * x1 + (38311375 : ℝ) * x2; have x2 : ℝ → ℝ → Prop := fun (x2 x3 : ℝ) => (143 : ℝ) ≤ (100 : ℝ) * x2 ∧ x1 x2 x3 ∧ x1 x2 ((1169 / 250 : ℝ) - x3); have x3 : ℕ → ℕ := fun (x3 : ℕ) => x3 - (13000 : ℕ) * (x3 / (13000 : ℕ)); have x4 : Fin (17 : ℕ) → ℝ → ℝ → Prop := fun (x4 : Fin (17 : ℕ)) (x5 x6 : ℝ) =>   if (↑x4 : ℕ) < (13 : ℕ) then     have x7 : ℕ := (6575755043797626883362973777517375032460904340008643419381187058843853652786329275442325589044895010914296743935326962473934051064937564529919721456197446529617433626863667570094374554435505655348835140643550311500 : ℕ) / (28561000000000000 : ℕ) ^ (↑x4 : ℕ);     (↑(x3 x7) : ℝ) ≤ (3000 : ℝ) * x5 ∧ (3000 : ℝ) * x5 ≤ (↑(x3 (x7 / (13000 : ℕ))) : ℝ) ∧ (↑(x3 (x7 / (169000000 : ℕ))) : ℝ) ≤ (3000 : ℝ) * x6 ∧ (3000 : ℝ) * x6 ≤ (↑(x3 (x7 / (2197000000000 : ℕ))) : ℝ)   else if (↑x4 : ℕ) = (13 : ℕ) then x2 x5 x6 else if (↑x4 : ℕ) = (14 : ℕ) then x2 x6 x5 else if (↑x4 : ℕ) = (15 : ℕ) then x2 ((1169 / 250 : ℝ) - x6) x5 else x2 ((1169 / 250 : ℝ) - x5) x6; have x5 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (x5 x6 x7 x8 x9 x10 : ℝ) =>   have x11 : ℝ := ((1 : ℝ) + |x7 * x9 + x8 * x10| + |x7 * x10 - x8 * x9|) / (2 : ℝ);   x11 ≤ |x7 * x5 + x8 * x6| ∨ x11 ≤ |-x8 * x5 + x7 * x6| ∨ x11 ≤ |x9 * x5 + x10 * x6| ∨ x11 ≤ |-x10 * x5 + x9 * x6|; ∀ (x6 x7 x8 x9 : Fin (17 : ℕ) → ℝ),   (∀ (x10 : Fin (17 : ℕ)),       have x11 : ℝ := x8 x10 + |x9 x10|;       x8 x10 ^ (2 : ℕ) + x9 x10 ^ (2 : ℕ) = (1 : ℝ) ∧ (0 : ℝ) ≤ x8 x10 ∧ |x9 x10| ≤ x8 x10 ∧ x11 ≤ (2 : ℝ) * x6 x10 ∧ x11 ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x6 x10) ∧ x11 ≤ (2 : ℝ) * x7 x10 ∧ x11 ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x7 x10)) →     (∀ (x11 x12 : Fin (17 : ℕ)), x11 ≠ x12 → x5 (x6 x12 - x6 x11) (x7 x12 - x7 x11) (x8 x11) (x9 x11) (x8 x12) (x9 x12)) → (∀ (x12 : Fin (17 : ℕ)), x4 x12 (x6 x12 + (3 / 400 : ℝ)) (x7 x12 + (3 / 400 : ℝ))) → (∀ (x13 : Fin (17 : ℕ)), x9 x13 = (0 : ℝ)) → False := by
  intro x1 x2 x3 x4 x5 x6 x7 x8 x9 hbox hpair _ hzero
  dsimp only at hbox hpair hzero
  have h8 : ∀ i, x8 i = 1 := by
    intro i
    obtain ⟨hA, hB, -⟩ := hbox i
    rw [hzero i] at hA
    nlinarith
  have hbounds : ∀ i, (1 / 2 : ℝ) ≤ x6 i ∧ x6 i ≤ 4661 / 1000 - 1 / 2 ∧
      (1 / 2 : ℝ) ≤ x7 i ∧ x7 i ≤ 4661 / 1000 - 1 / 2 := by
    intro i
    obtain ⟨-, -, -, hD, hE, hF, hG⟩ := hbox i
    rw [h8 i, hzero i] at hD hE hF hG
    norm_num at hD hE hF hG
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hsep : ∀ i j : Fin 17, i ≠ j → 1 ≤ |x6 j - x6 i| ∨ 1 ≤ |x7 j - x7 i| := by
    intro i j hij
    have h : (1 + |x8 i * x8 j + x9 i * x9 j| + |x8 i * x9 j - x9 i * x8 j|) / 2 ≤
        |x8 i * (x6 j - x6 i) + x9 i * (x7 j - x7 i)| ∨
      (1 + |x8 i * x8 j + x9 i * x9 j| + |x8 i * x9 j - x9 i * x8 j|) / 2 ≤
        |-x9 i * (x6 j - x6 i) + x8 i * (x7 j - x7 i)| ∨
      (1 + |x8 i * x8 j + x9 i * x9 j| + |x8 i * x9 j - x9 i * x8 j|) / 2 ≤
        |x8 j * (x6 j - x6 i) + x9 j * (x7 j - x7 i)| ∨
      (1 + |x8 i * x8 j + x9 i * x9 j| + |x8 i * x9 j - x9 i * x8 j|) / 2 ≤
        |-x9 j * (x6 j - x6 i) + x8 j * (x7 j - x7 i)| := hpair i j hij
    rw [h8 i, h8 j, hzero i, hzero j] at h
    norm_num at h
    rcases h with h | h | h | h
    all_goals first | exact Or.inl h | exact Or.inr h
  have hinj : Function.Injective
      (fun i : Fin 17 => (cellX (x6 i), cellX (x7 i))) := by
    intro i j hij
    by_contra hne
    have hx : cellX (x6 i) = cellX (x6 j) := congrArg Prod.fst hij
    have hy : cellX (x7 i) = cellX (x7 j) := congrArg Prod.snd hij
    have bx := cellX_close (hbounds i).1 (hbounds i).2.1 (hbounds j).1 (hbounds j).2.1 hx
    have by' := cellX_close (hbounds i).2.2.1 (hbounds i).2.2.2 (hbounds j).2.2.1
      (hbounds j).2.2.2 hy
    rcases hsep i j hne with h | h
    · rw [abs_sub_comm] at h
      linarith
    · rw [abs_sub_comm] at h
      linarith
  have hcard : Fintype.card (Fin 17) ≤ Fintype.card (Fin 4 × Fin 4) :=
    Fintype.card_le_of_injective _ hinj
  have hbad : (17 : ℕ) ≤ 16 := by
    simpa only [Fintype.card_fin, Fintype.card_prod] using hcard
  omega
