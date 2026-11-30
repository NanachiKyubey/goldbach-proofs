import Mathlib

-- child 1 zh: 对任意连续核与指数和，将平移多项式的全圆实矩展开为各个未混合矩的带符号二项式组合。
-- child 1 en: Expand the full-circle real integral of the shifted polynomial into a signed binomial combination of unmixed moments for any continuous kernel and amplitude.
-- child 2 zh: 用整数频率正交性，把任意实权的单阶全圆矩精确写成有限二幂平移的二元卷积。
-- child 2 en: Identify each unmixed Fourier moment for arbitrary finite real weights with the sum of binary convolutions over its dyadic shifts.
-- child 3 zh: 在 Dirichlet GRH 下，以平移多项式的圆法积分建立高区偶数的冯·曼戈尔特加权下界。
-- child 3 en: Under Dirichlet GRH establish the high-range lower bound for the full-circle von Mangoldt integral with the shifted polynomial.

theorem Conjectures.Cuts.Cuta039a9d54df9c2b52696b8ff :
    (∀ d : ℕ, d ≤ 12 → ∀ H G : ℝ → ℂ, Continuous H → Continuous G →
      (∫ t in (0:ℝ)..1, (H t * (G t^(12-d) * ((G t-1/5)/(4/5))^d)).re) =
      ∑ r ∈ Finset.range (d+1), ((Nat.choose d r:ℝ)*(-1/5:ℝ)^r/(4/5:ℝ)^d) * (∫ t in (0:ℝ)..1, (H t * G t^(12-r)).re)) →
    (∀ (N L j : ℕ) (a v : ℕ → ℝ) (b : Fin L → ℝ),
      let e := fun u : ℝ => Complex.exp (2*(Real.pi:ℂ)*Complex.I*(u:ℂ))
      let S := fun t : ℝ => ∑ n ∈ Finset.Icc 1 N, ((a n * v n : ℝ):ℂ) * e ((n:ℝ)*t)
      let G := fun t : ℝ => ∑ i : Fin L, (b i:ℂ) * e (((2^((i:ℕ)+1):ℕ):ℝ)*t)
      let H := fun t : ℝ => S t^2 * e (-((N:ℝ)*t))
      let conv := fun M : ℕ => ∑ n ∈ Finset.Ico 1 M, a n * a (M-n) * v n * v (M-n)
      (∫ t in (0:ℝ)..1, (H t * G t^j).re) = (∑ m : (Fin j → Fin L), (∏ i, b (m i)) * (let z : ℕ := ∑ i, 2^((m i:ℕ)+1); if z<N then conv (N-z) else 0))) →
    ((∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) → ∀ N : ℕ, (2^13-2)*2^61 + 4*10^18 < N → Even N →
      ∃ d : ℕ, 7 ≤ d ∧ d ≤ 10 ∧
      (let L := Nat.log 2 (101*N/800)
       let Le : ℝ := ((L-2:ℕ):ℝ)
       let wf : ℕ → ℝ := fun m : ℕ => if m=1 ∨ m=L then 1/3 else if m=2 ∨ m+1=L then 2/3 else 1
       let b := fun i : Fin L => wf ((i:ℕ)+1)/Le
       let a := fun n : ℕ => ArithmeticFunction.vonMangoldt n
       let v := fun n : ℕ => Real.sin (Real.pi*(n:ℝ)/(N:ℝ))^2
       let e := fun u : ℝ => Complex.exp (2*(Real.pi:ℂ)*Complex.I*(u:ℂ))
       let S := fun t : ℝ => ∑ n ∈ Finset.Icc 1 N, ((a n * v n : ℝ):ℂ) * e ((n:ℝ)*t)
       let G := fun t : ℝ => ∑ i : Fin L, (b i:ℂ) * e (((2^((i:ℕ)+1):ℕ):ℝ)*t)
       let H := fun t : ℝ => S t^2 * e (-((N:ℝ)*t))
       (N:ℝ)/500 < (∫ t in (0:ℝ)..1, (H t * (G t^(12-d) * ((G t-1/5)/(4/5))^d)).re))) →
    ((∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) →   ∀ (x2 : ℕ),     ((2 : ℕ) ^ (13 : ℕ) - (2 : ℕ)) * (2 : ℕ) ^ (61 : ℕ) + (4 : ℕ) * (10 : ℕ) ^ (18 : ℕ) < x2 →       Even x2 →         ∃ (x5 : ℕ),           (7 : ℕ) ≤ x5 ∧             x5 ≤ (10 : ℕ) ∧               have x6 : ℕ := Nat.log (2 : ℕ) ((101 : ℕ) * x2 / (800 : ℕ));               have x7 : ℝ := ↑(x6 - (2 : ℕ));               have x8 : ℕ → ℝ := fun (x8 : ℕ) => if x8 = (1 : ℕ) ∨ x8 = x6 then (1 / 3 : ℝ) else if x8 = (2 : ℕ) ∨ x8 + (1 : ℕ) = x6 then (2 / 3 : ℝ) else (1 : ℝ);               have x9 : ℕ → ℝ := fun (x9 : ℕ) => ArithmeticFunction.vonMangoldt x9;               have x10 : ℕ → ℝ := fun (x10 : ℕ) => Real.sin (Real.pi * ↑x10 / ↑x2) ^ (2 : ℕ);               have x11 : ℕ → ℝ := fun (x11 : ℕ) => ∑ x12 ∈ Finset.Ico (1 : ℕ) x11, x9 x12 * x9 (x11 - x12) * x10 x12 * x10 (x11 - x12);               have x12 : ℕ → ℝ := fun (x12 : ℕ) => ↑(x5.choose x12) * (-1 / 5 : ℝ) ^ x12 / (4 / 5 : ℝ) ^ x5;               have x13 : ℝ := ∑ x13 ∈ Finset.range (x5 + (1 : ℕ)), x12 x13 * ∑ x14 : Fin ((12 : ℕ) - x13) → Fin x6, (∏ x15 : Fin ((12 : ℕ) - x13), x8 (↑(x14 x15) + (1 : ℕ)) / x7) * if ∑ x15 : Fin ((12 : ℕ) - x13), (2 : ℕ) ^ (↑(x14 x15) + (1 : ℕ)) < x2 then x11 (x2 - ∑ x15 : Fin ((12 : ℕ) - x13), (2 : ℕ) ^ (↑(x14 x15) + (1 : ℕ))) else (0 : ℝ);               ↑x2 / (500 : ℝ) < x13) := by
  intro hpoly hmoment hcircle hgrh N hN heven
  obtain ⟨d, hd7, hd10, hmain⟩ := hcircle hgrh N hN heven
  refine ⟨d, hd7, hd10, ?_⟩
  let L := Nat.log 2 (101*N/800)
  let Le : ℝ := ((L-2:ℕ):ℝ)
  let wf : ℕ → ℝ := fun m : ℕ => if m=1 ∨ m=L then 1/3 else if m=2 ∨ m+1=L then 2/3 else 1
  let b := fun i : Fin L => wf ((i:ℕ)+1)/Le
  let a := fun n : ℕ => ArithmeticFunction.vonMangoldt n
  let v := fun n : ℕ => Real.sin (Real.pi*(n:ℝ)/(N:ℝ))^2
  let e := fun u : ℝ => Complex.exp (2*(Real.pi:ℂ)*Complex.I*(u:ℂ))
  let S := fun t : ℝ => ∑ n ∈ Finset.Icc 1 N, ((a n * v n : ℝ):ℂ) * e ((n:ℝ)*t)
  let G := fun t : ℝ => ∑ i : Fin L, (b i:ℂ) * e (((2^((i:ℕ)+1):ℕ):ℝ)*t)
  let H := fun t : ℝ => S t^2 * e (-((N:ℝ)*t))
  let conv := fun M : ℕ => ∑ n ∈ Finset.Ico 1 M, a n * a (M-n) * v n * v (M-n)
  have he : Continuous e := by dsimp [e]; fun_prop
  have hS : Continuous S := by dsimp [S]; fun_prop
  have hG : Continuous G := by dsimp [G]; fun_prop
  have hH : Continuous H := by dsimp [H]; fun_prop
  have hco (j : ℕ) : (∫ t in (0:ℝ)..1, (H t * G t^j).re) = (∑ m : (Fin j → Fin L), (∏ i, b (m i)) * (let z : ℕ := ∑ i, 2^((m i:ℕ)+1); if z<N then conv (N-z) else 0)) :=
    hmoment N L j a v b
  change (N:ℝ)/500 < (∫ t in (0:ℝ)..1, (H t * (G t^(12-d) * ((G t-1/5)/(4/5))^d)).re) at hmain
  rw [hpoly d (by omega) H G hH hG] at hmain
  simp_rw [hco] at hmain
  exact hmain
