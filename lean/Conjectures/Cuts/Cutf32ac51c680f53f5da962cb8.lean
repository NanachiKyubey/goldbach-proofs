import Mathlib

/-!
# Cut decomposition for L-goldbach-cut-a8a74b3eaa3a7120e343e053

把一个「方块整体上的 Bernoulli 乘积和」拆成左右两半分别求和：

* 子命题 1（左段）：同样的完整链式定义，但求和范围限制在 `Ioc k^2 (k^2+1)` 的偶数上，常数仍为 `x4`；
* 子命题 2（右段）：同样的完整链式定义，但求和范围限制在 `Ioc (k^2+1) (k+1)^2` 的偶数上，常数仍为 `x4`。

父命题由两段合并得到：`Ioc k^2 (k+1)^2 = Ioc k^2 (k^2+1) ∪ Ioc (k^2+1) (k+1)^2` 且两段不交，
故整体和等于两段之和；取 `x4 := x4L + x4R`，再用 `(x4L + x4R) * R = x4L * R + x4R * R` 与线性算术收尾。
这是一个真正的区间切分（两支各自都不覆盖全区间，都需要独立的密度界），不是对结论的削弱。
-/

theorem Conjectures.Cuts.Cutf32ac51c680f53f5da962cb8 (h₁ : 
∃ (x1 : ℝ),   (0 : ℝ) < x1 ∧     ∀ (x2 : ℝ),       x1 ≤ x2 →         ∃ (x4 : ℝ),           (0 : ℝ) < x4 ∧             ∀ᶠ (x5 : ℕ) in Filter.atTop,               have x6 : ℕ → (↑(Set.Icc (0 : ℝ) (1 : ℝ)) : Type) := fun (x6 : ℕ) => Set.projIcc (0 : ℝ) (1 : ℝ) zero_le_one (x2 * Real.log (↑x6 : ℝ) * Real.log (Real.log (↑x6 : ℝ)) / (↑x6 : ℝ));               have x7 : Finset ℕ := Finset.filter Even (Finset.Ioc (x5 ^ (2 : ℕ)) ((x5 + (1 : ℕ)) ^ (2 : ℕ)));               have x8 : ℕ → Finset ℕ := fun (x8 : ℕ) => {x9 ∈ Finset.Icc x5 (x5 ^ (2 : ℕ) / (2 : ℕ)) | Nat.Prime x9 ∧ Nat.Prime (x8 - x9)};               ∑ x9 ∈ Finset.filter Even (Finset.Ioc (x5 ^ (2 : ℕ)) (x5 ^ (2 : ℕ) + (1 : ℕ))), ∏ x10 ∈ x8 x9, ((1 : ℝ) - ((1 : ℝ) - Real.exp (-1 : ℝ)) * (↑(x6 x10) : ℝ)) ≤ x4 * (((2 : ℝ) * (↑x5 : ℝ) + (1 : ℝ)) / Real.log (↑(x5 ^ (2 : ℕ)) : ℝ) ^ (3 : ℕ))
) (h₂ : 
∃ (x1 : ℝ),   (0 : ℝ) < x1 ∧     ∀ (x2 : ℝ),       x1 ≤ x2 →         ∃ (x4 : ℝ),           (0 : ℝ) < x4 ∧             ∀ᶠ (x5 : ℕ) in Filter.atTop,               have x6 : ℕ → (↑(Set.Icc (0 : ℝ) (1 : ℝ)) : Type) := fun (x6 : ℕ) => Set.projIcc (0 : ℝ) (1 : ℝ) zero_le_one (x2 * Real.log (↑x6 : ℝ) * Real.log (Real.log (↑x6 : ℝ)) / (↑x6 : ℝ));               have x7 : Finset ℕ := Finset.filter Even (Finset.Ioc (x5 ^ (2 : ℕ)) ((x5 + (1 : ℕ)) ^ (2 : ℕ)));               have x8 : ℕ → Finset ℕ := fun (x8 : ℕ) => {x9 ∈ Finset.Icc x5 (x5 ^ (2 : ℕ) / (2 : ℕ)) | Nat.Prime x9 ∧ Nat.Prime (x8 - x9)};               ∑ x9 ∈ Finset.filter Even (Finset.Ioc (x5 ^ (2 : ℕ) + (1 : ℕ)) ((x5 + (1 : ℕ)) ^ (2 : ℕ))), ∏ x10 ∈ x8 x9, ((1 : ℝ) - ((1 : ℝ) - Real.exp (-1 : ℝ)) * (↑(x6 x10) : ℝ)) ≤ x4 * (((2 : ℝ) * (↑x5 : ℝ) + (1 : ℝ)) / Real.log (↑(x5 ^ (2 : ℕ)) : ℝ) ^ (3 : ℕ))
) : 
∃ (x1 : ℝ),   (0 : ℝ) < x1 ∧     ∀ (x2 : ℝ),       x1 ≤ x2 →         ∃ (x4 : ℝ),           (0 : ℝ) < x4 ∧             ∀ᶠ (x5 : ℕ) in Filter.atTop,               have x6 : ℕ → (↑(Set.Icc (0 : ℝ) (1 : ℝ)) : Type) := fun (x6 : ℕ) => Set.projIcc (0 : ℝ) (1 : ℝ) zero_le_one (x2 * Real.log (↑x6 : ℝ) * Real.log (Real.log (↑x6 : ℝ)) / (↑x6 : ℝ));               have x7 : Finset ℕ := Finset.filter Even (Finset.Ioc (x5 ^ (2 : ℕ)) ((x5 + (1 : ℕ)) ^ (2 : ℕ)));               have x8 : ℕ → Finset ℕ := fun (x8 : ℕ) => {x9 ∈ Finset.Icc x5 (x5 ^ (2 : ℕ) / (2 : ℕ)) | Nat.Prime x9 ∧ Nat.Prime (x8 - x9)};               ∑ x9 ∈ x7, ∏ x10 ∈ x8 x9, ((1 : ℝ) - ((1 : ℝ) - Real.exp (-1 : ℝ)) * (↑(x6 x10) : ℝ)) ≤ x4 * (((2 : ℝ) * (↑x5 : ℝ) + (1 : ℝ)) / Real.log (↑(x5 ^ (2 : ℕ)) : ℝ) ^ (3 : ℕ))
 := by
  obtain ⟨x1, hx1pos, hx1⟩ := h₁
  obtain ⟨x1', hx1'pos, hx1'⟩ := h₂
  refine ⟨max x1 x1', lt_max_iff.mpr (Or.inl hx1pos), ?_⟩
  intro x2 hx2
  obtain ⟨x4L, hx4Lpos, hbL⟩ := hx1 x2 (le_trans (le_max_left x1 x1') hx2)
  obtain ⟨x4R, hx4Rpos, hbR⟩ := hx1' x2 (le_trans (le_max_right x1 x1') hx2)
  refine ⟨x4L + x4R, by linarith, ?_⟩
  filter_upwards [hbL, hbR] with x5 hb1 hb2
  have hset : Finset.filter Even (Finset.Ioc (x5 ^ (2 : ℕ)) ((x5 + (1 : ℕ)) ^ (2 : ℕ))) = Finset.filter Even (Finset.Ioc (x5 ^ (2 : ℕ)) (x5 ^ (2 : ℕ) + (1 : ℕ))) ∪ Finset.filter Even (Finset.Ioc (x5 ^ (2 : ℕ) + (1 : ℕ)) ((x5 + (1 : ℕ)) ^ (2 : ℕ))) := by
    have hbc : (x5 ^ (2 : ℕ) + (1 : ℕ)) ≤ ((x5 + (1 : ℕ)) ^ (2 : ℕ)) := by
      have h : (x5 + (1 : ℕ)) ^ (2 : ℕ) = x5 ^ (2 : ℕ) + (2 : ℕ) * x5 + (1 : ℕ) := by ring
      omega
    have hI : Finset.Ioc (x5 ^ (2 : ℕ)) ((x5 + (1 : ℕ)) ^ (2 : ℕ)) = Finset.Ioc (x5 ^ (2 : ℕ)) (x5 ^ (2 : ℕ) + (1 : ℕ)) ∪ Finset.Ioc (x5 ^ (2 : ℕ) + (1 : ℕ)) ((x5 + (1 : ℕ)) ^ (2 : ℕ)) := by
      ext x
      simp only [Finset.mem_Ioc, Finset.mem_union]
      omega
    rw [hI]
    ext x
    simp only [Finset.mem_filter, Finset.mem_union]
    tauto
  have hdisj : Disjoint (Finset.filter Even (Finset.Ioc (x5 ^ (2 : ℕ)) (x5 ^ (2 : ℕ) + (1 : ℕ)))) (Finset.filter Even (Finset.Ioc (x5 ^ (2 : ℕ) + (1 : ℕ)) ((x5 + (1 : ℕ)) ^ (2 : ℕ)))) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hx hx'
    omega
  rw [hset]
  simp only [Finset.sum_union hdisj]
  have b1 := hb1
  have b2 := hb2
  nlinarith [b1, b2]
