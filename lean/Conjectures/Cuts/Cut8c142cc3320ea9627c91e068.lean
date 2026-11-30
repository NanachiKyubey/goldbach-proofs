import Mathlib
import Conjectures.Cuts.Taskded946405bdec83cbfcbb288
import Conjectures.Cuts.Taskb2a022dd5198560ba6cb4be9
import Conjectures.Cuts.Task6b830de51527ff5f7d222ea5

/-!
Cut of L-goldbach-cut-b3855002b54b316a46ace1f3 (GRH high-range full-circle von Mangoldt
weighted lower bound with the shifted Linnik degree-12 polynomial).

Credits: uses Conjectures.Cuts.Taskded946405bdec83cbfcbb288 (integer model lower bound
5N/24 <= J(1,d)), Conjectures.Cuts.Taskb2a022dd5198560ba6cb4be9 (linearised mixed-term bound
-1000 B0 <= integral 2(A-B)B K_d), Conjectures.Cuts.Task6b830de51527ff5f7d222ea5 (GRH initial-segment
bound |psi(m) - m| <= N / 100000), and follows the energy-splitting and slab-reduction
framework of Conjectures.Cuts.Cut44a74217475296db1f9b7946 and Discussion #6389.

Unlike Cutdb6fa8420db887450f80ce84 and Cut71328e2afc9fe37674eb1f2c, this cut closes the
integer model, the linearised mixed Fourier term, and the GRH initial-segment discrepancy directly
using verified modules, leaving only the centered quadratic von Mangoldt correlation leaf (I)
split at L = Nat.log 2 (101 * N / 800) <= 139 (finite certificate slabs) vs 140 <= L (tail).
-/

-- child 1 zh: 在 Dirichlet GRH 与 L = ⌊log₂(101N/800)⌋ ≤ 139（69 个有限谱分块）条件下，存在次数 d ∈ [7, 10] 使中心化冯·曼戈尔特二次相关项的实积分严格大于 −19N/100。
-- child 1 en: Under Dirichlet GRH on the finite certificate slabs L = Nat.log 2 (101*N/800) <= 139, choose d in [7, 10] such that the centered quadratic von Mangoldt correlation integral exceeds -19N/100.
-- child 2 zh: 在 Dirichlet GRH 与 L = ⌊log₂(101N/800)⌋ ≥ 140（渐近尾部）条件下，存在次数 d ∈ [7, 10] 使中心化冯·曼戈尔特二次相关项的实积分严格大于 −19N/100。
-- child 2 en: Under Dirichlet GRH on the asymptotic tail 140 <= L = Nat.log 2 (101*N/800), choose d in [7, 10] such that the centered quadratic von Mangoldt correlation integral exceeds -19N/100.

set_option maxHeartbeats 4000000 in
theorem Conjectures.Cuts.Cut8c142cc3320ea9627c91e068
    (hSlab :
      (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
        1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) →
      ∀ N : ℕ, ((2 : ℕ) ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N → Even N →
      Nat.log 2 (101 * N / 800) ≤ 139 →
      let L := Nat.log 2 (101 * N / 800)
      let wf := fun m : ℕ => if m = 1 ∨ m = L then (1 / 3 : ℝ)
        else if m = 2 ∨ m + 1 = L then 2 / 3 else 1
      let w := fun n : ℕ => Real.sin (Real.pi * n / N) ^ 2
      let E := fun t : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))
      let S := fun (u : ℕ → ℝ) (t : ℝ) => ∑ n ∈ Finset.Icc 1 N, ((u n * w n : ℝ) : ℂ) * E (n * t)
      let G := fun t : ℝ => ∑ m : Fin L, ((wf (m.val + 1) / ↑(L - 2) : ℝ) : ℂ) * E (((2 : ℕ) ^ (m.val + 1) : ℕ) * t)
      let K := fun (d : ℕ) (t : ℝ) => E (-(N * t)) * (G t ^ (12 - d) * ((G t - 1 / 5) / (4 / 5)) ^ d)
      let A := S (fun n => ArithmeticFunction.vonMangoldt n)
      let B := S (fun _ => 1)
      ∃ d : ℕ, 7 ≤ d ∧ d ≤ 10 ∧ -(19 * (N : ℝ)) / 100 < ∫ t : ℝ in 0..1, ((A t - B t) ^ 2 * K d t).re)
    (hTail :
      (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
        1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) →
      ∀ N : ℕ, ((2 : ℕ) ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N → Even N →
      140 ≤ Nat.log 2 (101 * N / 800) →
      let L := Nat.log 2 (101 * N / 800)
      let wf := fun m : ℕ => if m = 1 ∨ m = L then (1 / 3 : ℝ)
        else if m = 2 ∨ m + 1 = L then 2 / 3 else 1
      let w := fun n : ℕ => Real.sin (Real.pi * n / N) ^ 2
      let E := fun t : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))
      let S := fun (u : ℕ → ℝ) (t : ℝ) => ∑ n ∈ Finset.Icc 1 N, ((u n * w n : ℝ) : ℂ) * E (n * t)
      let G := fun t : ℝ => ∑ m : Fin L, ((wf (m.val + 1) / ↑(L - 2) : ℝ) : ℂ) * E (((2 : ℕ) ^ (m.val + 1) : ℕ) * t)
      let K := fun (d : ℕ) (t : ℝ) => E (-(N * t)) * (G t ^ (12 - d) * ((G t - 1 / 5) / (4 / 5)) ^ d)
      let A := S (fun n => ArithmeticFunction.vonMangoldt n)
      let B := S (fun _ => 1)
      ∃ d : ℕ, 7 ≤ d ∧ d ≤ 10 ∧ -(19 * (N : ℝ)) / 100 < ∫ t : ℝ in 0..1, ((A t - B t) ^ 2 * K d t).re) :
    ((∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) →   ∀ (x2 : ℕ),     ((2 : ℕ) ^ (13 : ℕ) - (2 : ℕ)) * (2 : ℕ) ^ (61 : ℕ) + (4 : ℕ) * (10 : ℕ) ^ (18 : ℕ) < x2 →       Even x2 →         ∃ (x5 : ℕ),           (7 : ℕ) ≤ x5 ∧             x5 ≤ (10 : ℕ) ∧               have x6 : ℕ := Nat.log (2 : ℕ) ((101 : ℕ) * x2 / (800 : ℕ));               have x7 : ℝ := ↑(x6 - (2 : ℕ));               have x8 : ℕ → ℝ := fun (x8 : ℕ) => if x8 = (1 : ℕ) ∨ x8 = x6 then (1 / 3 : ℝ) else if x8 = (2 : ℕ) ∨ x8 + (1 : ℕ) = x6 then (2 / 3 : ℝ) else (1 : ℝ);               have x9 : Fin x6 → ℝ := fun (x9 : Fin x6) => x8 (↑x9 + (1 : ℕ)) / x7;               have x10 : ℕ → ℝ := fun (x10 : ℕ) => ArithmeticFunction.vonMangoldt x10;               have x11 : ℕ → ℝ := fun (x11 : ℕ) => Real.sin (Real.pi * ↑x11 / ↑x2) ^ (2 : ℕ);               have x12 : ℝ → ℂ := fun (x12 : ℝ) => Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑x12);               have x13 : ℝ → ℂ := fun (x13 : ℝ) => ∑ x14 ∈ Finset.Icc (1 : ℕ) x2, ↑(x10 x14 * x11 x14) * x12 (↑x14 * x13);               have x14 : ℝ → ℂ := fun (x14 : ℝ) => ∑ x15 : Fin x6, ↑(x9 x15) * x12 (↑((2 : ℕ) ^ (↑x15 + (1 : ℕ))) * x14);               have x15 : ℝ → ℂ := fun (x15 : ℝ) => x13 x15 ^ (2 : ℕ) * x12 (-(↑x2 * x15));               ↑x2 / (500 : ℝ) < ∫ (x16 : ℝ) in (0 : ℝ)..(1 : ℝ), (x15 x16 * (x14 x16 ^ ((12 : ℕ) - x5) * ((x14 x16 - (1 / 5 : ℂ)) / (4 / 5 : ℂ)) ^ x5)).re) := by
  intro hGRH N hN heven
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hPrefix := Conjectures.Cuts.Task6b830de51527ff5f7d222ea5 hGRH N hN heven
  let L := Nat.log 2 (101 * N / 800)
  let wf := fun m : ℕ => if m = 1 ∨ m = L then (1 / 3 : ℝ)
    else if m = 2 ∨ m + 1 = L then 2 / 3 else 1
  let w := fun n : ℕ => Real.sin (Real.pi * n / N) ^ 2
  let E := fun t : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))
  let S := fun (u : ℕ → ℝ) (t : ℝ) => ∑ n ∈ Finset.Icc 1 N, ((u n * w n : ℝ) : ℂ) * E (n * t)
  let G := fun t : ℝ => ∑ m : Fin L, ((wf (m.val + 1) / ↑(L - 2) : ℝ) : ℂ) * E (((2 : ℕ) ^ (m.val + 1) : ℕ) * t)
  let K := fun (d : ℕ) (t : ℝ) => E (-(N * t)) * (G t ^ (12 - d) * ((G t - 1 / 5) / (4 / 5)) ^ d)
  let A := S (fun n => ArithmeticFunction.vonMangoldt n)
  let B := S (fun _ => 1)
  have hCorr : ∃ d : ℕ, 7 ≤ d ∧ d ≤ 10 ∧
      -(19 * (N : ℝ)) / 100 < ∫ t : ℝ in 0..1, ((A t - B t) ^ 2 * K d t).re := by
    by_cases hL : Nat.log 2 (101 * N / 800) ≤ 139
    · exact hSlab hGRH N hN heven hL
    · exact hTail hGRH N hN heven (by omega)
  obtain ⟨d, hd7, hd10, hquad⟩ := hCorr
  have hmodel := Conjectures.Cuts.Taskded946405bdec83cbfcbb288 N hN heven d hd7 hd10
  have hmix := Conjectures.Cuts.Taskb2a022dd5198560ba6cb4be9 N hN heven
    ((N : ℝ) / 100000) (by positivity) hPrefix d hd7 hd10
  dsimp only at hmodel hmix
  have hmodel_eq :
      (∫ t : ℝ in 0..1, (B t ^ 2 * E (-((N : ℝ) * t)) * (G t ^ (12 - d) * ((G t - 1 / 5) / (4 / 5)) ^ d)).re) =
      (∫ t : ℝ in 0..1, (B t ^ 2 * K d t).re) :=
    intervalIntegral.integral_congr (fun t _ => by dsimp only [K]; rw [mul_assoc])
  change (5 : ℝ) * ↑N / 24 ≤
    ∫ t : ℝ in 0..1, (B t ^ 2 * E (-((N : ℝ) * t)) * (G t ^ (12 - d) * ((G t - 1 / 5) / (4 / 5)) ^ d)).re at hmodel
  rw [hmodel_eq] at hmodel
  change -1000 * ((N : ℝ) / 100000) ≤ ∫ t : ℝ in 0..1, (2 * (A t - B t) * B t * K d t).re at hmix
  change -(19 * (N : ℝ)) / 100 < ∫ t : ℝ in 0..1, ((A t - B t) ^ 2 * K d t).re at hquad
  have hS : ∀ u : ℕ → ℝ, Continuous (S u) := fun u => by dsimp only [S, E]; fun_prop
  have hG : Continuous G := by dsimp only [G, E]; fun_prop
  have hK : Continuous (K d) := by dsimp only [K, E]; fun_prop
  have hA : Continuous A := hS _
  have hB : Continuous B := hS _
  have hI1 : IntervalIntegrable (fun t => (B t ^ 2 * K d t).re) MeasureTheory.volume 0 1 :=
    (Complex.continuous_re.comp ((hB.pow 2).mul hK)).intervalIntegrable 0 1
  have hI2 : IntervalIntegrable (fun t => (2 * (A t - B t) * B t * K d t).re) MeasureTheory.volume 0 1 :=
    (Complex.continuous_re.comp ((((continuous_const.mul (hA.sub hB)).mul hB).mul hK))).intervalIntegrable 0 1
  have hI3 : IntervalIntegrable (fun t => ((A t - B t) ^ 2 * K d t).re) MeasureTheory.volume 0 1 :=
    (Complex.continuous_re.comp (((hA.sub hB).pow 2).mul hK)).intervalIntegrable 0 1
  have hsplit :
      (∫ t : ℝ in 0..1, (A t ^ 2 * K d t).re) - (∫ t : ℝ in 0..1, (B t ^ 2 * K d t).re) =
        (∫ t : ℝ in 0..1, (2 * (A t - B t) * B t * K d t).re) +
        (∫ t : ℝ in 0..1, ((A t - B t) ^ 2 * K d t).re) := by
    have expand (t : ℝ) : A t ^ 2 * K d t = B t ^ 2 * K d t + 2 * (A t - B t) * B t * K d t +
        (A t - B t) ^ 2 * K d t := by ring
    have heq : (∫ t : ℝ in 0..1, (A t ^ 2 * K d t).re) =
        (∫ t : ℝ in 0..1, (B t ^ 2 * K d t).re) +
        (∫ t : ℝ in 0..1, (2 * (A t - B t) * B t * K d t).re) +
        (∫ t : ℝ in 0..1, ((A t - B t) ^ 2 * K d t).re) := by
      calc
        ∫ t : ℝ in 0..1, (A t ^ 2 * K d t).re
            = ∫ t : ℝ in 0..1,
                ((B t ^ 2 * K d t).re + (2 * (A t - B t) * B t * K d t).re +
                  ((A t - B t) ^ 2 * K d t).re) := by
              refine intervalIntegral.integral_congr (fun t _ => ?_)
              simp only [expand, Complex.add_re]
        _ = (∫ t : ℝ in 0..1, (B t ^ 2 * K d t).re + (2 * (A t - B t) * B t * K d t).re) +
              (∫ t : ℝ in 0..1, ((A t - B t) ^ 2 * K d t).re) :=
            intervalIntegral.integral_add (hI1.add hI2) hI3
        _ = (∫ t : ℝ in 0..1, (B t ^ 2 * K d t).re) +
              (∫ t : ℝ in 0..1, (2 * (A t - B t) * B t * K d t).re) +
              (∫ t : ℝ in 0..1, ((A t - B t) ^ 2 * K d t).re) := by
            rw [intervalIntegral.integral_add hI1 hI2]
    linarith
  have hgoal_eq :
      (∫ t : ℝ in 0..1, (A t ^ 2 * E (-((N : ℝ) * t)) * (G t ^ (12 - d) * ((G t - 1 / 5) / (4 / 5)) ^ d)).re) =
      (∫ t : ℝ in 0..1, (A t ^ 2 * K d t).re) :=
    intervalIntegral.integral_congr (fun t _ => by dsimp only [K]; rw [mul_assoc])
  refine ⟨d, hd7, hd10, ?_⟩
  change (N : ℝ) / 500 <
    ∫ t : ℝ in 0..1, (A t ^ 2 * E (-((N : ℝ) * t)) * (G t ^ (12 - d) * ((G t - 1 / 5) / (4 / 5)) ^ d)).re
  rw [hgoal_eq]
  linarith only [hmodel, hmix, hquad, hsplit, hN_pos]
