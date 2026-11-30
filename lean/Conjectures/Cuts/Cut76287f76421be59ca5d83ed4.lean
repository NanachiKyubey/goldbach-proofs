import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Prime.Defs

-- child 1 zh: 实权重在严格短窗外为零。模二倍尺度加五的差二余弦谱和等于模数乘以普通差二自相关；两端都留在窗内，不计回绕项。
-- child 1 en: For real weights supported in the strict window, the gap-two cosine spectrum is the modulus times the ordinary lag-two correlation, with both endpoints inside the window.
-- child 2 zh: 每个奇数界之上都有一个尺度，其严格短窗同时包含一对相差二的素数。此条是独立的存在性输入。
-- child 2 en: Above every odd bound there is a scale whose strict window contains both primes of a gap-two pair.

theorem Conjectures.Cuts.Cut76287f76421be59ca5d83ed4
    (fourier :
      let window (X : ℕ) : Finset ℕ := (Finset.range (2 * X + 1)).filter (fun n : ℕ => X < n ∧ 50 * n < 51 * X)
      ∀ (X : ℕ) (g : ℕ → ℝ), (∀ n : ℕ, n ∉ window X → g n = 0) →
        (∑ k : ZMod (2 * X + 5), ((ZMod.stdAddChar : ZMod (2 * X + 5) → ℂ) (2 * k)).re *
          ‖ZMod.dft (fun j : ZMod (2 * X + 5) => (g j.val : ℂ)) k‖ ^ 2) =
        ((2 * X + 5 : ℕ) : ℝ) *
          (∑ n ∈ (window X).filter (fun n : ℕ => n + 2 ∈ window X), g n * g (n + 2)))
    (pairs : ∀ B : ℕ, Odd B → ∃ X p : ℕ,
      B < X ∧ X < p ∧ 50 * (p + 2) < 51 * X ∧ Nat.Prime p ∧ Nat.Prime (p + 2)) :
    (have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.range ((2 : ℕ) * x1 + (1 : ℕ)) | x1 < x2 ∧ (50 : ℕ) * x2 < (51 : ℕ) * x1}; let x2 : ℕ → ℕ := fun (x2 : ℕ) => (2 : ℕ) * x2 + (5 : ℕ); have x3 : ℕ → ℕ → ℝ := fun (x3 x4 : ℕ) => if x4 ∈ x1 x3 ∧ Nat.Prime x4 then Real.log (↑x4 : ℝ) else (0 : ℝ); have x4 : ℕ → ℝ := fun (x4 : ℕ) => ∑ x5 : ZMod (x2 x4), ((ZMod.stdAddChar : ZMod (x2 x4) → ℂ) ((2 : ZMod (x2 x4)) * x5)).re * ‖(ZMod.dft : (ZMod (x2 x4) → ℂ) → ZMod (x2 x4) → ℂ) (fun (x6 : ZMod (x2 x4)) => (↑(x3 x4 x6.val) : ℂ)) x5‖ ^ (2 : ℕ); ∀ (x5 : ℕ), Odd x5 → ∃ (x7 : ℕ), x5 < x7 ∧ (0 : ℝ) < x4 x7) := by
  dsimp only
  intro B hB
  obtain ⟨X, p, hBX, hlo, hhi, hp, hp₂⟩ := pairs B hB
  refine ⟨X, hBX, ?_⟩
  let W : Finset ℕ := (Finset.range (2 * X + 1)).filter (fun n : ℕ => X < n ∧ 50 * n < 51 * X)
  let f (n : ℕ) : ℝ := if n ∈ W ∧ Nat.Prime n then Real.log (n : ℝ) else 0
  have outside (n : ℕ) (hn : n ∉ W) : f n = 0 := by simp [f, hn]
  have nonneg (n : ℕ) : 0 ≤ f n := by
    dsimp only [f]
    split
    · exact Real.log_natCast_nonneg n
    · exact le_rfl
  have positive (n : ℕ) (hn : n ∈ W) (hprime : Nat.Prime n) : 0 < f n := by
    have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hprime.one_lt)
    simpa only [f, ite_eq_left (And.intro hn hprime)] using hlog
  have hmem : p ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hlo, by omega⟩
  have hmem₂ : p + 2 ∈ W :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, hhi⟩
  have hcorr : 0 < ∑ n ∈ W.filter (fun n : ℕ => n + 2 ∈ W), f n * f (n + 2) :=
    (Finset.sum_pos_iff_of_nonneg (fun n _ => mul_nonneg (nonneg n) (nonneg (n + 2)))).2
      ⟨p, Finset.mem_filter.mpr ⟨hmem, hmem₂⟩,
        mul_pos (positive p hmem hp) (positive (p + 2) hmem₂ hp₂)⟩
  have hmod : (0 : ℝ) < ((2 * X + 5 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < 2 * X + 5 by omega)
  calc
    (0 : ℝ) < ((2 * X + 5 : ℕ) : ℝ) *
        (∑ n ∈ W.filter (fun n : ℕ => n + 2 ∈ W), f n * f (n + 2)) := mul_pos hmod hcorr
    _ = _ := (fourier X f outside).symm
