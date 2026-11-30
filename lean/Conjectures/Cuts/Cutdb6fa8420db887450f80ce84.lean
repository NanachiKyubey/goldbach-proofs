import Mathlib

-- child 1 en: For every permitted degree from seven to ten, bound the full-circle sine-squared integer model with constant arithmetic weight below by five twenty-fourths of the even target.
-- child 1 zh: 对七至十的每个允许次数，以常数算术权代替冯·曼戈尔特权，证明正弦平方平滑整数模型的全圆实积分至少为偶数目标的 5/24。
-- child 2 en: Under Dirichlet GRH choose a permitted degree for which the von Mangoldt integral exceeds its constant-weight integer model minus one fifth of the even target.
-- child 2 zh: 在狄利克雷广义黎曼假设下，选取一个允许次数，使冯·曼戈尔特全圆积分与同次数整数模型之差严格大于偶数目标的负五分之一。

theorem Conjectures.Cuts.Cutdb6fa8420db887450f80ce84 :
    (∀ N : ℕ, (2^13-2)*2^61 + 4*10^18 < N → Even N →
      let L := Nat.log 2 (101*N/800)
      let w : ℕ → ℝ := fun m => if m=1 ∨ m=L then 1/3 else if m=2 ∨ m+1=L then 2/3 else 1
      let b := fun i : Fin L => w ((i:ℕ)+1) / ((L-2:ℕ):ℝ)
      let v := fun n : ℕ => Real.sin (Real.pi*(n:ℝ)/(N:ℝ))^2
      let e := fun u : ℝ => Complex.exp (2*(Real.pi:ℂ)*Complex.I*(u:ℂ))
      let S := fun (a : ℕ → ℝ) (t : ℝ) => ∑ n ∈ Finset.Icc 1 N, ((a n * v n : ℝ):ℂ) * e ((n:ℝ)*t)
      let G := fun t : ℝ => ∑ i : Fin L, (b i:ℂ) * e (((2^((i:ℕ)+1):ℕ):ℝ)*t)
      let J := fun (a : ℕ → ℝ) (d : ℕ) => ∫ t in (0:ℝ)..1,
        (S a t^2 * e (-((N:ℝ)*t)) * (G t^(12-d) * ((G t-1/5)/(4/5))^d)).re
      ∀ d : ℕ, 7 ≤ d → d ≤ 10 → 5*(N:ℝ)/24 ≤ J (fun _ => 1) d) →
    ((∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) → ∀ N : ℕ, (2^13-2)*2^61 + 4*10^18 < N → Even N →
      let L := Nat.log 2 (101*N/800)
      let w : ℕ → ℝ := fun m => if m=1 ∨ m=L then 1/3 else if m=2 ∨ m+1=L then 2/3 else 1
      let b := fun i : Fin L => w ((i:ℕ)+1) / ((L-2:ℕ):ℝ)
      let v := fun n : ℕ => Real.sin (Real.pi*(n:ℝ)/(N:ℝ))^2
      let e := fun u : ℝ => Complex.exp (2*(Real.pi:ℂ)*Complex.I*(u:ℂ))
      let S := fun (a : ℕ → ℝ) (t : ℝ) => ∑ n ∈ Finset.Icc 1 N, ((a n * v n : ℝ):ℂ) * e ((n:ℝ)*t)
      let G := fun t : ℝ => ∑ i : Fin L, (b i:ℂ) * e (((2^((i:ℕ)+1):ℕ):ℝ)*t)
      let J := fun (a : ℕ → ℝ) (d : ℕ) => ∫ t in (0:ℝ)..1,
        (S a t^2 * e (-((N:ℝ)*t)) * (G t^(12-d) * ((G t-1/5)/(4/5))^d)).re
      ∃ d : ℕ, 7 ≤ d ∧ d ≤ 10 ∧ -(N:ℝ)/5 < J (fun n => ArithmeticFunction.vonMangoldt n) d - J (fun _ => 1) d) →
    ((∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) →   ∀ (x2 : ℕ),     ((2 : ℕ) ^ (13 : ℕ) - (2 : ℕ)) * (2 : ℕ) ^ (61 : ℕ) + (4 : ℕ) * (10 : ℕ) ^ (18 : ℕ) < x2 →       Even x2 →         ∃ (x5 : ℕ),           (7 : ℕ) ≤ x5 ∧             x5 ≤ (10 : ℕ) ∧               have x6 : ℕ := Nat.log (2 : ℕ) ((101 : ℕ) * x2 / (800 : ℕ));               have x7 : ℝ := ↑(x6 - (2 : ℕ));               have x8 : ℕ → ℝ := fun (x8 : ℕ) => if x8 = (1 : ℕ) ∨ x8 = x6 then (1 / 3 : ℝ) else if x8 = (2 : ℕ) ∨ x8 + (1 : ℕ) = x6 then (2 / 3 : ℝ) else (1 : ℝ);               have x9 : Fin x6 → ℝ := fun (x9 : Fin x6) => x8 (↑x9 + (1 : ℕ)) / x7;               have x10 : ℕ → ℝ := fun (x10 : ℕ) => ArithmeticFunction.vonMangoldt x10;               have x11 : ℕ → ℝ := fun (x11 : ℕ) => Real.sin (Real.pi * ↑x11 / ↑x2) ^ (2 : ℕ);               have x12 : ℝ → ℂ := fun (x12 : ℝ) => Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑x12);               have x13 : ℝ → ℂ := fun (x13 : ℝ) => ∑ x14 ∈ Finset.Icc (1 : ℕ) x2, ↑(x10 x14 * x11 x14) * x12 (↑x14 * x13);               have x14 : ℝ → ℂ := fun (x14 : ℝ) => ∑ x15 : Fin x6, ↑(x9 x15) * x12 (↑((2 : ℕ) ^ (↑x15 + (1 : ℕ))) * x14);               have x15 : ℝ → ℂ := fun (x15 : ℝ) => x13 x15 ^ (2 : ℕ) * x12 (-(↑x2 * x15));               ↑x2 / (500 : ℝ) < ∫ (x16 : ℝ) in (0 : ℝ)..(1 : ℝ), (x15 x16 * (x14 x16 ^ ((12 : ℕ) - x5) * ((x14 x16 - (1 / 5 : ℂ)) / (4 / 5 : ℂ)) ^ x5)).re) := by
  intro hmodel herror hgrh N hN heven
  let L := Nat.log 2 (101*N/800)
  let w : ℕ → ℝ := fun m => if m=1 ∨ m=L then 1/3 else if m=2 ∨ m+1=L then 2/3 else 1
  let b := fun i : Fin L => w ((i:ℕ)+1) / ((L-2:ℕ):ℝ)
  let v := fun n : ℕ => Real.sin (Real.pi*(n:ℝ)/(N:ℝ))^2
  let e := fun u : ℝ => Complex.exp (2*(Real.pi:ℂ)*Complex.I*(u:ℂ))
  let S := fun (a : ℕ → ℝ) (t : ℝ) => ∑ n ∈ Finset.Icc 1 N, ((a n * v n : ℝ):ℂ) * e ((n:ℝ)*t)
  let G := fun t : ℝ => ∑ i : Fin L, (b i:ℂ) * e (((2^((i:ℕ)+1):ℕ):ℝ)*t)
  let J := fun (a : ℕ → ℝ) (d : ℕ) => ∫ t in (0:ℝ)..1,
    (S a t^2 * e (-((N:ℝ)*t)) * (G t^(12-d) * ((G t-1/5)/(4/5))^d)).re
  obtain ⟨d, hd7, hd10, hdiff⟩ := herror hgrh N hN heven
  have hbase := hmodel N hN heven d hd7 hd10
  refine ⟨d, hd7, hd10, ?_⟩
  change 5*(N:ℝ)/24 ≤ J (fun _ => 1) d at hbase
  change -(N:ℝ)/5 < J (fun n => ArithmeticFunction.vonMangoldt n) d - J (fun _ => 1) d at hdiff
  change (N:ℝ)/500 < J (fun n => ArithmeticFunction.vonMangoldt n) d
  linarith only [hbase, hdiff, Nat.cast_nonneg (α := ℝ) N]
