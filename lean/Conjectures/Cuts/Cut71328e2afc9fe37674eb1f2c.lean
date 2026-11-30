import Mathlib

-- child 1 en: In the explicit high range the sine-squared von Mangoldt mass through the target N is at least N/8, unconditionally.
-- child 1 zh: 在显式高区内，无条件证明截至目标 N 的正弦平方平滑冯·曼戈尔特质量至少为 N/8。
-- child 2 en: For any nonnegative input of total mass A on [1,N] and any permitted degree, its Fejér-weighted centered arc integral over |t| ≤ 1/(8N) is at least 3A²/(20N).
-- child 2 zh: 对区间 [1,N] 上总质量为 A 的任意非负输入及所有允许次数，证明 Fejér 权中心弧 |t| ≤ 1/(8N) 的实积分至少为 3A²/(20N)。
-- child 3 en: Under Dirichlet GRH some permitted degree has full von Mangoldt integral minus its centered arc contribution strictly greater than -N/3000.
-- child 3 zh: 在狄利克雷广义黎曼假设下，证明某个允许次数的冯·曼戈尔特全圆积分减去中心弧贡献严格大于 −N/3000。

theorem Conjectures.Cuts.Cut71328e2afc9fe37674eb1f2c :
    (∀ N : ℕ, (2^13-2)*2^61 + 4*10^18 < N →
      let v := fun k : ℕ => ArithmeticFunction.vonMangoldt k * Real.sin (Real.pi*(k:ℝ)/(N:ℝ))^2
      (N:ℝ)/8 ≤ ∑ k ∈ Finset.Icc 1 N, v k) →
    (∀ N : ℕ, (2^13-2)*2^61 + 4*10^18 < N → ∀ v : ℕ → ℝ, (∀ k ∈ Finset.Icc 1 N, 0 ≤ v k) →
      let L := Nat.log 2 (101*N/800)
      let w : ℕ → ℝ := fun m => if m=1 ∨ m=L then 1/3 else if m=2 ∨ m+1=L then 2/3 else 1
      let e := fun u : ℝ => Complex.exp (2*(Real.pi:ℂ)*Complex.I*(u:ℂ))
      let S := fun t : ℝ => ∑ k ∈ Finset.Icc 1 N, (v k : ℂ) * e ((k:ℝ)*t)
      let G := fun t : ℝ => ∑ i : Fin L, ((w ((i:ℕ)+1) / ((L-2:ℕ):ℝ) : ℝ):ℂ) * e (((2^((i:ℕ)+1):ℕ):ℝ)*t)
      let F := fun (d : ℕ) (t : ℝ) => (S t^2 * e (-((N:ℝ)*t)) * (G t^(12-d) * ((G t-1/5)/(4/5))^d)).re
      let a := 1/(8*(N:ℝ))
      ∀ d : ℕ, 7 ≤ d → d ≤ 10 →
        3*(∑ k ∈ Finset.Icc 1 N, v k)^2/(20*(N:ℝ)) ≤ ∫ t in (-a)..a, F d t) →
    ((∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) → ∀ N : ℕ, (2^13-2)*2^61 + 4*10^18 < N → Even N →
      let v := fun k : ℕ => ArithmeticFunction.vonMangoldt k * Real.sin (Real.pi*(k:ℝ)/(N:ℝ))^2
      let L := Nat.log 2 (101*N/800)
      let w : ℕ → ℝ := fun m => if m=1 ∨ m=L then 1/3 else if m=2 ∨ m+1=L then 2/3 else 1
      let e := fun u : ℝ => Complex.exp (2*(Real.pi:ℂ)*Complex.I*(u:ℂ))
      let S := fun t : ℝ => ∑ k ∈ Finset.Icc 1 N, (v k : ℂ) * e ((k:ℝ)*t)
      let G := fun t : ℝ => ∑ i : Fin L, ((w ((i:ℕ)+1) / ((L-2:ℕ):ℝ) : ℝ):ℂ) * e (((2^((i:ℕ)+1):ℕ):ℝ)*t)
      let F := fun (d : ℕ) (t : ℝ) => (S t^2 * e (-((N:ℝ)*t)) * (G t^(12-d) * ((G t-1/5)/(4/5))^d)).re
      let a := 1/(8*(N:ℝ))
      ∃ d : ℕ, 7 ≤ d ∧ d ≤ 10 ∧ -(N:ℝ)/3000 < (∫ t in (0:ℝ)..1, F d t) - ∫ t in (-a)..a, F d t) →
    ((∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) →   ∀ (x2 : ℕ),     ((2 : ℕ) ^ (13 : ℕ) - (2 : ℕ)) * (2 : ℕ) ^ (61 : ℕ) + (4 : ℕ) * (10 : ℕ) ^ (18 : ℕ) < x2 →       Even x2 →         ∃ (x5 : ℕ),           (7 : ℕ) ≤ x5 ∧             x5 ≤ (10 : ℕ) ∧               have x6 : ℕ := Nat.log (2 : ℕ) ((101 : ℕ) * x2 / (800 : ℕ));               have x7 : ℝ := ↑(x6 - (2 : ℕ));               have x8 : ℕ → ℝ := fun (x8 : ℕ) => if x8 = (1 : ℕ) ∨ x8 = x6 then (1 / 3 : ℝ) else if x8 = (2 : ℕ) ∨ x8 + (1 : ℕ) = x6 then (2 / 3 : ℝ) else (1 : ℝ);               have x9 : Fin x6 → ℝ := fun (x9 : Fin x6) => x8 (↑x9 + (1 : ℕ)) / x7;               have x10 : ℕ → ℝ := fun (x10 : ℕ) => ArithmeticFunction.vonMangoldt x10;               have x11 : ℕ → ℝ := fun (x11 : ℕ) => Real.sin (Real.pi * ↑x11 / ↑x2) ^ (2 : ℕ);               have x12 : ℝ → ℂ := fun (x12 : ℝ) => Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑x12);               have x13 : ℝ → ℂ := fun (x13 : ℝ) => ∑ x14 ∈ Finset.Icc (1 : ℕ) x2, ↑(x10 x14 * x11 x14) * x12 (↑x14 * x13);               have x14 : ℝ → ℂ := fun (x14 : ℝ) => ∑ x15 : Fin x6, ↑(x9 x15) * x12 (↑((2 : ℕ) ^ (↑x15 + (1 : ℕ))) * x14);               have x15 : ℝ → ℂ := fun (x15 : ℝ) => x13 x15 ^ (2 : ℕ) * x12 (-(↑x2 * x15));               ↑x2 / (500 : ℝ) < ∫ (x16 : ℝ) in (0 : ℝ)..(1 : ℝ), (x15 x16 * (x14 x16 ^ ((12 : ℕ) - x5) * ((x14 x16 - (1 / 5 : ℂ)) / (4 / 5 : ℂ)) ^ x5)).re) := by
  intro hmass hcore hexterior hgrh N hN heven
  let v := fun k : ℕ => ArithmeticFunction.vonMangoldt k * Real.sin (Real.pi*(k:ℝ)/(N:ℝ))^2
  let L := Nat.log 2 (101*N/800)
  let w : ℕ → ℝ := fun m => if m=1 ∨ m=L then 1/3 else if m=2 ∨ m+1=L then 2/3 else 1
  let e := fun u : ℝ => Complex.exp (2*(Real.pi:ℂ)*Complex.I*(u:ℂ))
  let S := fun t : ℝ => ∑ k ∈ Finset.Icc 1 N, (v k : ℂ) * e ((k:ℝ)*t)
  let G := fun t : ℝ => ∑ i : Fin L, ((w ((i:ℕ)+1) / ((L-2:ℕ):ℝ) : ℝ):ℂ) * e (((2^((i:ℕ)+1):ℕ):ℝ)*t)
  let F := fun (d : ℕ) (t : ℝ) => (S t^2 * e (-((N:ℝ)*t)) * (G t^(12-d) * ((G t-1/5)/(4/5))^d)).re
  let a := 1/(8*(N:ℝ))
  let A := ∑ k ∈ Finset.Icc 1 N, v k
  have hv (k : ℕ) (_ : k ∈ Finset.Icc 1 N) : 0 ≤ v k := mul_nonneg (ArithmeticFunction.vonMangoldt_nonneg) (sq_nonneg _)
  have hA : (N:ℝ)/8 ≤ A := hmass N hN
  obtain ⟨d,h7,h10,hext⟩ := hexterior hgrh N hN heven
  have hc : 3*A^2/(20*(N:ℝ)) ≤ ∫ t in (-a)..a, F d t := hcore N hN v hv d h7 h10
  change -(N:ℝ)/3000 < (∫ t in (0:ℝ)..1, F d t) - ∫ t in (-a)..a, F d t at hext
  refine ⟨d,h7,h10,?_⟩
  change (N:ℝ)/500 < ∫ t in (0:ℝ)..1, F d t
  have hn : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hs := mul_self_le_mul_self (by positivity : 0 ≤ (N:ℝ)/8) hA
  have hmain : 3*(N:ℝ)/1280 ≤ 3*A^2/(20*(N:ℝ)) := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [hs]
  linarith only [hext,hc,hmain,hn]
