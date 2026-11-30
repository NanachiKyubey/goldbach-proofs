import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- child 1 en: Bound the mixed Fourier term below by minus 1000 times any uniform initial-segment discrepancy bound for the von Mangoldt weights.
-- child 1 zh: 若所有前缀上的冯·曼戈尔特和与整数长度之差的绝对值至多为 B，则混合傅里叶项至少为 −1000B。
-- child 2 en: Under Dirichlet GRH every von Mangoldt initial-segment discrepancy up to a high even N is at most N/100000 in absolute value.
-- child 2 zh: 在狄利克雷 GRH 下，高区偶数 N 以内每个前缀的冯·曼戈尔特偏差绝对值至多为 N/100000。
-- child 3 en: Under GRH choose a permitted degree whose centered quadratic correlation exceeds -19N/100.
-- child 3 zh: 在 GRH 下选取允许的次数，使中心化二次相关项严格大于 −19N/100。

set_option maxHeartbeats 1000000 in
theorem Conjectures.Cuts.Cut44a74217475296db1f9b7946
    (hMix : ∀ N : ℕ, (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N → Even N →
    let L := Nat.log 2 (101 * N / 800)
    let wf := fun m : ℕ => if m = 1 ∨ m = L then (1 / 3 : ℝ)
      else if m = 2 ∨ m + 1 = L then 2 / 3 else 1
    let w := fun n : ℕ => Real.sin (Real.pi * n / N) ^ 2
    let E := fun t : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))
    let S := fun (u : ℕ → ℝ) (t : ℝ) => ∑ n ∈ Finset.Icc 1 N, ((u n * w n : ℝ) : ℂ) * E (n * t)
    let G := fun t : ℝ => ∑ m : Fin L, ((wf (m.val + 1) / ↑(L - 2) : ℝ) : ℂ) * E (((2 : ℕ) ^ (m.val + 1) : ℕ) * t)
    let K := fun (d : ℕ) (t : ℝ) => E (-(N * t)) * (G t ^ (12 - d) * ((G t - 1/5) / (4/5)) ^ d)
    let A := S (fun n => ArithmeticFunction.vonMangoldt n)
    let B := S (fun _ => 1)
    ∀ B₀ : ℝ, 0 ≤ B₀ →
      (∀ m : ℕ, m ≤ N → |(∑ n ∈ Finset.Icc 1 m, ArithmeticFunction.vonMangoldt n) - (m : ℝ)| ≤ B₀) →
      ∀ d : ℕ, 7 ≤ d → d ≤ 10 → -1000 * B₀ ≤ ∫ t : ℝ in 0..1, (2 * (A t - B t) * B t * K d t).re)
    (hPrefix : (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) →
    ∀ N : ℕ, (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N → Even N →
    ∀ m : ℕ, m ≤ N → |(∑ n ∈ Finset.Icc 1 m, ArithmeticFunction.vonMangoldt n) - (m : ℝ)| ≤ (N : ℝ) / 100000)
    (hCorr : (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) →
    ∀ N : ℕ, (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N → Even N →
    let L := Nat.log 2 (101 * N / 800)
    let wf := fun m : ℕ => if m = 1 ∨ m = L then (1 / 3 : ℝ)
      else if m = 2 ∨ m + 1 = L then 2 / 3 else 1
    let w := fun n : ℕ => Real.sin (Real.pi * n / N) ^ 2
    let E := fun t : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))
    let S := fun (u : ℕ → ℝ) (t : ℝ) => ∑ n ∈ Finset.Icc 1 N, ((u n * w n : ℝ) : ℂ) * E (n * t)
    let G := fun t : ℝ => ∑ m : Fin L, ((wf (m.val + 1) / ↑(L - 2) : ℝ) : ℂ) * E (((2 : ℕ) ^ (m.val + 1) : ℕ) * t)
    let K := fun (d : ℕ) (t : ℝ) => E (-(N * t)) * (G t ^ (12 - d) * ((G t - 1/5) / (4/5)) ^ d)
    let A := S (fun n => ArithmeticFunction.vonMangoldt n)
    let B := S (fun _ => 1)
    ∃ d : ℕ, 7 ≤ d ∧ d ≤ 10 ∧ -(19 * (N : ℝ)) / 100 < ∫ t : ℝ in 0..1, ((A t - B t) ^ 2 * K d t).re) :
    ((∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) →   ∀ (x2 : ℕ),     ((2 : ℕ) ^ (13 : ℕ) - (2 : ℕ)) * (2 : ℕ) ^ (61 : ℕ) + (4 : ℕ) * (10 : ℕ) ^ (18 : ℕ) < x2 →       Even x2 →         have x5 : ℕ := Nat.log (2 : ℕ) ((101 : ℕ) * x2 / (800 : ℕ));         have x6 : ℕ → ℝ := fun (x6 : ℕ) => if x6 = (1 : ℕ) ∨ x6 = x5 then (1 / 3 : ℝ) else if x6 = (2 : ℕ) ∨ x6 + (1 : ℕ) = x5 then (2 / 3 : ℝ) else (1 : ℝ);         have x7 : Fin x5 → ℝ := fun (x7 : Fin x5) => x6 (↑x7 + (1 : ℕ)) / ↑(x5 - (2 : ℕ));         have x8 : ℕ → ℝ := fun (x8 : ℕ) => Real.sin (Real.pi * ↑x8 / ↑x2) ^ (2 : ℕ);         have x9 : ℝ → ℂ := fun (x9 : ℝ) => Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑x9);         have x10 : (ℕ → ℝ) → ℝ → ℂ := fun (x10 : ℕ → ℝ) (x11 : ℝ) => ∑ x12 ∈ Finset.Icc (1 : ℕ) x2, ↑(x10 x12 * x8 x12) * x9 (↑x12 * x11);         have x11 : ℝ → ℂ := fun (x11 : ℝ) => ∑ x12 : Fin x5, ↑(x7 x12) * x9 (↑((2 : ℕ) ^ (↑x12 + (1 : ℕ))) * x11);         have x12 : (ℕ → ℝ) → ℕ → ℝ := fun (x12 : ℕ → ℝ) (x13 : ℕ) => ∫ (x14 : ℝ) in (0 : ℝ)..(1 : ℝ), (x10 x12 x14 ^ (2 : ℕ) * x9 (-(↑x2 * x14)) * (x11 x14 ^ ((12 : ℕ) - x13) * ((x11 x14 - (1 / 5 : ℂ)) / (4 / 5 : ℂ)) ^ x13)).re;         ∃ (x13 : ℕ), (7 : ℕ) ≤ x13 ∧ x13 ≤ (10 : ℕ) ∧ -↑x2 / (5 : ℝ) < x12 (fun (x14 : ℕ) => ArithmeticFunction.vonMangoldt x14) x13 - x12 (fun (x14 : ℕ) => (1 : ℝ)) x13) := by
  have split_energy (A B K : ℝ → ℂ) (ha : Continuous A) (hb : Continuous B)
      (hk : Continuous K) :
      (∫ t : ℝ in 0..1, (A t ^ 2 * K t).re) - (∫ t : ℝ in 0..1, (B t ^ 2 * K t).re) =
        (∫ t : ℝ in 0..1, (2 * (A t - B t) * B t * K t).re) +
        (∫ t : ℝ in 0..1, ((A t - B t) ^ 2 * K t).re) := by
    clear hMix hPrefix hCorr
    have expand (t : ℝ) : A t ^ 2 * K t = B t ^ 2 * K t + 2 * (A t - B t) * B t * K t +
        (A t - B t) ^ 2 * K t := by ring
    simp_rw [expand, Complex.add_re]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_add] <;>
      first | (apply Continuous.intervalIntegrable; fun_prop) | ring
  intro hGRH N hN he L wf a w E S G J
  let A := S (fun n => ArithmeticFunction.vonMangoldt n)
  let B := S (fun _ => 1)
  let K := fun (d : ℕ) (t : ℝ) => E (-(N * t)) * (G t ^ (12 - d) * ((G t - 1/5) / (4/5)) ^ d)
  obtain ⟨d, hd, hd', hc⟩ := hCorr hGRH N hN he
  have hm := hMix N hN he ((N : ℝ) / 100000) (by positivity) (hPrefix hGRH N hN he) d hd hd'
  refine ⟨d, hd, hd', ?_⟩
  change -1000 * ((N : ℝ) / 100000) ≤ ∫ t : ℝ in 0..1, (2 * (A t - B t) * B t * K d t).re at hm
  change -(19 * (N : ℝ)) / 100 < ∫ t : ℝ in 0..1, ((A t - B t) ^ 2 * K d t).re at hc
  have hS (u : ℕ → ℝ) : Continuous (S u) := by dsimp only [S, E]; fun_prop
  have hG : Continuous G := by dsimp only [G, E]; fun_prop
  have hk : Continuous (K d) := by dsimp only [K, E]; fun_prop
  have hsplit := split_energy A B (K d) (hS _) (hS _) hk
  change -(N : ℝ) / 5 < (∫ t : ℝ in 0..1, (A t ^ 2 * E (-(N * t)) *
    (G t ^ (12 - d) * ((G t - 1/5) / (4/5)) ^ d)).re) - (∫ t : ℝ in 0..1, (B t ^ 2 * E (-(N * t)) *
    (G t ^ (12 - d) * ((G t - 1/5) / (4/5)) ^ d)).re)
  simp only [mul_assoc]
  change -(N : ℝ) / 5 < (∫ t : ℝ in 0..1, (A t ^ 2 * K d t).re) - (∫ t : ℝ in 0..1, (B t ^ 2 * K d t).re)
  rw [hsplit]
  linarith only [hm, hc]
