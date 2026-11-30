import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

-- child 1 zh: 对边长至多 5 的容器，将单块单位方形的中心和旋转参数舍入到分母 N 的网格，给出范数和边框误差，并证明收缩 16/N 后的内部探针一定在真实方形内。
-- child 1 en: Round one unit square in a container of side at most five to a denominator N grid. Control its norm and wall inequalities and certify each interior probe with margin 16/N.
-- child 2 zh: 找到一个分母 N，使边长 4.661 的所有十七元整数候选布局都含有一对方形，在同一个网格探针处通过带 16/N 余量的严格内部测试。
-- child 2 en: Find a finite grid denominator at side 4.661 such that every seventeen-tuple of integer candidates has two squares sharing a grid probe with strict interior margin 16/N.

set_option maxHeartbeats 850000 in
theorem Conjectures.Cuts.Cut6fa36c6d1dfa1858f9e7fe42
    (hround : let val := fun (N : ℕ) (z : Fin 4 → ℤ) (j : Fin 4) => (z j : ℝ)/(N:ℝ)
    let fits := fun (L : ℝ) (N : ℕ) (z : Fin 4 → ℤ) =>
      let x := val N z 0
      let y := val N z 1
      let a := val N z 2
      let b := val N z 3
      |a^2+b^2-1| ≤ 6/(N:ℝ) ∧
      |a|+|b| ≤ 2*x+4/(N:ℝ) ∧ |a|+|b| ≤ 2*(L-x)+4/(N:ℝ) ∧
      |a|+|b| ≤ 2*y+4/(N:ℝ) ∧ |a|+|b| ≤ 2*(L-y)+4/(N:ℝ)
    let hits := fun (N : ℕ) (z : Fin 4 → ℤ) (u v : ℝ) =>
      let x := val N z 0
      let y := val N z 1
      let a := val N z 2
      let b := val N z 3
      |a*(u-x)+b*(v-y)| < 1/2-16/(N:ℝ) ∧
      |(-b)*(u-x)+a*(v-y)| < 1/2-16/(N:ℝ)
    ∀ (L : ℝ), 0 ≤ L → L ≤ 5 → ∀ (N : ℕ), 64 ≤ N →
      ∀ x y a b : ℝ, a^2+b^2=1 →
      |a|+|b| ≤ 2*x → |a|+|b| ≤ 2*(L-x) → |a|+|b| ≤ 2*y → |a|+|b| ≤ 2*(L-y) →
      ∃ z : Fin 4 → ℤ, fits L N z ∧
        |val N z 0-x| ≤ 1/(N:ℝ) ∧ |val N z 1-y| ≤ 1/(N:ℝ) ∧
        |val N z 2-a| ≤ 1/(N:ℝ) ∧ |val N z 3-b| ≤ 1/(N:ℝ) ∧
        ∀ u v : ℝ, 0 ≤ u → u ≤ 5 → 0 ≤ v → v ≤ 5 → hits N z u v →
        |a*(u-x)+b*(v-y)| < 1/2 ∧ |(-b)*(u-x)+a*(v-y)| < 1/2)
    (hcover : let val := fun (N : ℕ) (z : Fin 4 → ℤ) (j : Fin 4) => (z j : ℝ)/(N:ℝ)
    let fits := fun (L : ℝ) (N : ℕ) (z : Fin 4 → ℤ) =>
      let x := val N z 0
      let y := val N z 1
      let a := val N z 2
      let b := val N z 3
      |a^2+b^2-1| ≤ 6/(N:ℝ) ∧
      |a|+|b| ≤ 2*x+4/(N:ℝ) ∧ |a|+|b| ≤ 2*(L-x)+4/(N:ℝ) ∧
      |a|+|b| ≤ 2*y+4/(N:ℝ) ∧ |a|+|b| ≤ 2*(L-y)+4/(N:ℝ)
    let hits := fun (N : ℕ) (z : Fin 4 → ℤ) (u v : ℝ) =>
      let x := val N z 0
      let y := val N z 1
      let a := val N z 2
      let b := val N z 3
      |a*(u-x)+b*(v-y)| < 1/2-16/(N:ℝ) ∧
      |(-b)*(u-x)+a*(v-y)| < 1/2-16/(N:ℝ)
    ∃ N : ℕ, 64 ≤ N ∧ ∀ Z : Fin 17 → Fin 4 → ℤ,
      (∀ i, fits (4661/1000) N (Z i)) → ∃ i j : Fin 17, i ≠ j ∧ ∃ U V : ℤ,
      let u : ℝ := (U:ℝ)/(N:ℝ)
      let v : ℝ := (V:ℝ)/(N:ℝ)
      0 ≤ u ∧ u ≤ 5 ∧ 0 ≤ v ∧ v ≤ 5 ∧ hits N (Z i) u v ∧ hits N (Z j) u v) :
    (∀ x1 ≤ (4661 / 1000 : ℝ), (17 : ℝ) ≤ x1 ^ (2 : ℕ) → ¬∃ (x4 : Fin (17 : ℕ) → ℝ) (x5 : Fin (17 : ℕ) → ℝ) (x6 : Fin (17 : ℕ) → ℝ) (x7 : Fin (17 : ℕ) → ℝ), (∀ (x8 : Fin (17 : ℕ)), x6 x8 ^ (2 : ℕ) + x7 x8 ^ (2 : ℕ) = (1 : ℝ) ∧ |x6 x8| + |x7 x8| ≤ (2 : ℝ) * x4 x8 ∧ |x6 x8| + |x7 x8| ≤ (2 : ℝ) * (x1 - x4 x8) ∧ |x6 x8| + |x7 x8| ≤ (2 : ℝ) * x5 x8 ∧ |x6 x8| + |x7 x8| ≤ (2 : ℝ) * (x1 - x5 x8)) ∧ ∀ (x8 x9 : Fin (17 : ℕ)), x8 ≠ x9 → ∀ (x11 x12 : ℝ), |x6 x8 * (x11 - x4 x8) + x7 x8 * (x12 - x5 x8)| < (1 / 2 : ℝ) ∧ |-x7 x8 * (x11 - x4 x8) + x6 x8 * (x12 - x5 x8)| < (1 / 2 : ℝ) → ¬(|x6 x9 * (x11 - x4 x9) + x7 x9 * (x12 - x5 x9)| < (1 / 2 : ℝ) ∧ |-x7 x9 * (x11 - x4 x9) + x6 x9 * (x12 - x5 x9)| < (1 / 2 : ℝ))) := by
  classical
  dsimp only at hround hcover
  intro s hs _ hpack
  obtain ⟨x,y,a,b,hbox,hdisjoint⟩ := hpack
  obtain ⟨N,hN,cover⟩ := hcover
  let L : ℝ := 4661/1000
  have hL : s ≤ L := hs
  have hround' (i : Fin 17) := by
    obtain ⟨hn,hx,hx',hy,hy'⟩ := hbox i
    exact hround L (by norm_num [L]) (by norm_num [L]) N hN (x i) (y i) (a i) (b i)
      hn hx (by linarith only [hx',hL]) hy (by linarith only [hy',hL])
  choose Z hZ using hround'
  obtain ⟨i,j,hij,U,V,hu,hu',hv,hv',hi,hj⟩ := cover Z (fun i => (hZ i).1)
  have hit i := (hZ i).2.2.2.2.2 ((U:ℝ)/(N:ℝ)) ((V:ℝ)/(N:ℝ)) hu hu' hv hv'
  exact hdisjoint i j hij _ _ (hit i hi) (hit j hj)
