import Mathlib

-- child 1 zh: 在平方根长度的偶数窗口中固定起点的两条因子带和次弧集合，证明这个固定函数的局部傅里叶系数满足所需均方界。
-- child 1 en: On a square-root length even window, freeze both factor bands and the minor arcs at its start and bound the local Fourier coefficient energy of this single function.
-- child 2 zh: 在同一尺度上估计逐点移动的系数与窗口起点冻结系数之差的均方，隔离因子截断、求和端点和弧区变化的代价。
-- child 2 en: Bound the mean square difference between the moving coefficient and its frozen counterpart, isolating the effect of changes to the factor cutoffs, summation endpoint and arc set.

theorem Conjectures.Cuts.Cut83d479e9aaad6dc8dca977f9
    (fixedMean :
    let cut := fun (x : ℕ) (e : ℝ) => ⌊(x : ℝ)^e⌋₊
    let v := fun x : ℕ => cut x (1/16)
    let phase := fun y : ℝ => Complex.exp (((2*Real.pi*y : ℝ) : ℂ)*Complex.I)
    let weight := fun (s lo hi k : ℕ) =>
      ∑ d ∈ k.divisors with lo < d ∧ d ≤ hi ∧ v s < k/d,
        (∑ r ∈ d.divisors with v s < r,
          ((ArithmeticFunction.moebius : ℕ → ℤ) r : ℝ)) * ArithmeticFunction.vonMangoldt (k/d)
    let band := fun (s lo hi : ℕ) (y : ℝ) =>
      ∑ k ∈ Finset.range (s+1), ((weight s lo hi k : ℝ) : ℂ) * phase (k*y)
    let major := fun s : ℕ => {y : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ cut s (1/3) ∧
      a ≤ q ∧ a.Coprime q ∧ |y-(a:ℝ)/q| ≤
        ((256 * cut s (1/3) * (Nat.log 2 (s+2))^2 : ℕ) : ℝ) / ((q:ℝ)*s)}
    let K := fun (s m : ℕ) => ∫ y in (0:ℝ)..1,
      (major s)ᶜ.indicator (fun x =>
        band s (v s) (cut s (1/4)) x * band s (cut s (1/3)) (cut s (2/3)) x *
          phase (-(m:ℝ)*x)) y
    ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ,
      ∀ N s : ℕ, T ≤ N → N ≤ s → s ≤ 3*N → Even s →
        (∑ j ∈ Finset.range (N.sqrt+1),
          let m := s + 2*j
          (‖K s m‖ / (m : ℝ))^2) ≤
          C * (N : ℝ)^(-(13/512 : ℝ)) * ((N.sqrt+1 : ℕ) : ℝ))
    (driftMean :
    let cut := fun (x : ℕ) (e : ℝ) => ⌊(x : ℝ)^e⌋₊
    let v := fun x : ℕ => cut x (1/16)
    let phase := fun y : ℝ => Complex.exp (((2*Real.pi*y : ℝ) : ℂ)*Complex.I)
    let weight := fun (s lo hi k : ℕ) =>
      ∑ d ∈ k.divisors with lo < d ∧ d ≤ hi ∧ v s < k/d,
        (∑ r ∈ d.divisors with v s < r,
          ((ArithmeticFunction.moebius : ℕ → ℤ) r : ℝ)) * ArithmeticFunction.vonMangoldt (k/d)
    let band := fun (s lo hi : ℕ) (y : ℝ) =>
      ∑ k ∈ Finset.range (s+1), ((weight s lo hi k : ℝ) : ℂ) * phase (k*y)
    let major := fun s : ℕ => {y : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ cut s (1/3) ∧
      a ≤ q ∧ a.Coprime q ∧ |y-(a:ℝ)/q| ≤
        ((256 * cut s (1/3) * (Nat.log 2 (s+2))^2 : ℕ) : ℝ) / ((q:ℝ)*s)}
    let K := fun (s m : ℕ) => ∫ y in (0:ℝ)..1,
      (major s)ᶜ.indicator (fun x =>
        band s (v s) (cut s (1/4)) x * band s (cut s (1/3)) (cut s (2/3)) x *
          phase (-(m:ℝ)*x)) y
    ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ,
      ∀ N s : ℕ, T ≤ N → N ≤ s → s ≤ 3*N → Even s →
        (∑ j ∈ Finset.range (N.sqrt+1),
          let m := s + 2*j
          (‖K m m - K s m‖ / (m : ℝ))^2) ≤
          C * (N : ℝ)^(-(13/512 : ℝ)) * ((N.sqrt+1 : ℕ) : ℝ)) :
    (have x1 : ℕ → ℝ → ℕ := fun (x1 : ℕ) (x2 : ℝ) => ⌊(↑x1 : ℝ) ^ x2⌋₊; have x2 : ℕ → ℕ := fun (x2 : ℕ) => x1 x2 (1 / 16 : ℝ); have x3 : ℝ → ℂ := fun (x3 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x3) : ℂ) * Complex.I); have x4 : ℕ → ℕ → ℕ → ℕ → ℝ := fun (x4 x5 x6 x7 : ℕ) => ∑ x8 ∈ x7.divisors with x5 < x8 ∧ x8 ≤ x6 ∧ x2 x4 < x7 / x8, (∑ x9 ∈ x8.divisors with x2 x4 < x9, (↑((ArithmeticFunction.moebius : ℕ → ℤ) x9) : ℝ)) * (ArithmeticFunction.vonMangoldt : ℕ → ℝ) (x7 / x8); have x5 : ℕ → ℕ → ℕ → ℝ → ℂ := fun (x5 x6 x7 : ℕ) (x8 : ℝ) => ∑ x9 ∈ Finset.range (x5 + (1 : ℕ)), (↑(x4 x5 x6 x7 x9) : ℂ) * x3 ((↑x9 : ℝ) * x8); have x6 : ℕ → Set ℝ := fun (x6 : ℕ) => {x7 : ℝ | ∃ (x8 : ℕ) (x9 : ℕ), (1 : ℕ) ≤ x8 ∧ x8 ≤ x1 x6 (1 / 3 : ℝ) ∧ x9 ≤ x8 ∧ x9.Coprime x8 ∧ |x7 - (↑x9 : ℝ) / (↑x8 : ℝ)| ≤ (↑((256 : ℕ) * x1 x6 (1 / 3 : ℝ) * Nat.log (2 : ℕ) (x6 + (2 : ℕ)) ^ (2 : ℕ)) : ℝ) / ((↑x8 : ℝ) * (↑x6 : ℝ))}; have x7 : ℕ → ℂ := fun (x7 : ℕ) => ∫ (x8 : ℝ) in (0 : ℝ)..(1 : ℝ), (x6 x7)ᶜ.indicator (fun (x9 : ℝ) => x5 x7 (x2 x7) (x1 x7 (1 / 4 : ℝ)) x9 * x5 x7 (x1 x7 (1 / 3 : ℝ)) (x1 x7 (2 / 3 : ℝ)) x9 * x3 (-(↑x7 : ℝ) * x9)) x8; have x8 : ℕ → ℝ := fun (x8 : ℕ) => (‖x7 x8‖ / (↑x8 : ℝ)) ^ (2 : ℕ); have x9 : ℕ → ℕ → ℝ := fun (x9 x10 : ℕ) => (∑ x11 ∈ Finset.range (x10 + (1 : ℕ)), x8 (x9 + (2 : ℕ) * x11)) / (↑(x10 + (1 : ℕ)) : ℝ); ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, ∀ n H : ℕ, T ≤ n → Even n → n ≤ H^2 → H ≤ n → x9 n H ≤ C*(n : ℝ)^(-(13/512 : ℝ))) := by
  classical
  let K : ℕ → ℕ → ℂ :=
    let cut := fun (x : ℕ) (e : ℝ) => ⌊(x : ℝ)^e⌋₊
    let v := fun x : ℕ => cut x (1/16)
    let phase := fun y : ℝ => Complex.exp (((2*Real.pi*y : ℝ) : ℂ)*Complex.I)
    let weight := fun (s lo hi k : ℕ) =>
      ∑ d ∈ k.divisors with lo < d ∧ d ≤ hi ∧ v s < k/d,
        (∑ r ∈ d.divisors with v s < r,
          ((ArithmeticFunction.moebius : ℕ → ℤ) r : ℝ)) * ArithmeticFunction.vonMangoldt (k/d)
    let band := fun (s lo hi : ℕ) (y : ℝ) =>
      ∑ k ∈ Finset.range (s+1), ((weight s lo hi k : ℝ) : ℂ) * phase (k*y)
    let major := fun s : ℕ => {y : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ cut s (1/3) ∧
      a ≤ q ∧ a.Coprime q ∧ |y-(a:ℝ)/q| ≤
        ((256 * cut s (1/3) * (Nat.log 2 (s+2))^2 : ℕ) : ℝ) / ((q:ℝ)*s)}
    fun (s m : ℕ) => ∫ y in (0:ℝ)..1,
      (major s)ᶜ.indicator (fun x =>
        band s (v s) (cut s (1/4)) x * band s (cut s (1/3)) (cut s (2/3)) x *
          phase (-(m:ℝ)*x)) y
  change (∃ C : ℝ, 0 < C ∧ ∃ T : ℕ,
      ∀ N s : ℕ, T ≤ N → N ≤ s → s ≤ 3*N → Even s →
        (∑ j ∈ Finset.range (N.sqrt+1),
          let m := s + 2*j
          (‖K s m‖ / (m : ℝ))^2) ≤
          C * (N : ℝ)^(-(13/512 : ℝ)) * ((N.sqrt+1 : ℕ) : ℝ)) at fixedMean
  change (∃ C : ℝ, 0 < C ∧ ∃ T : ℕ,
      ∀ N s : ℕ, T ≤ N → N ≤ s → s ≤ 3*N → Even s →
        (∑ j ∈ Finset.range (N.sqrt+1),
          let m := s + 2*j
          (‖K m m - K s m‖ / (m : ℝ))^2) ≤
          C * (N : ℝ)^(-(13/512 : ℝ)) * ((N.sqrt+1 : ℕ) : ℝ)) at driftMean
  change (∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, ∀ n H : ℕ, T ≤ n → Even n → n ≤ H^2 → H ≤ n →
      (∑ j ∈ Finset.range (H+1),
          let m := n + 2*j
          (‖K m m‖ / (m : ℝ))^2) / ((H+1 : ℕ) : ℝ) ≤
          C * (n : ℝ)^(-(13/512 : ℝ)))
  obtain ⟨A,hA,TA,hF⟩ := fixedMean
  obtain ⟨B,hB,TB,hD⟩ := driftMean
  refine ⟨4*(A+B), by positivity, max TA TB, ?_⟩
  intro n H hT hnEven hsize hH
  let w := n.sqrt+1
  let b := H/w+1
  let R := (n : ℝ)^(-(13/512 : ℝ))
  let E := fun j : ℕ => let m := n+2*j; (‖K m m‖/(m:ℝ))^2
  have hw : 0 < w := Nat.succ_pos _
  have hwH : w ≤ H+1 := by
    dsimp [w]
    have hh := Nat.sqrt_le_sqrt hsize
    simpa using hh
  have hdiv := Nat.div_add_mod H w
  have hmod := Nat.mod_lt H hw
  have hbCover : H+1 ≤ b*w := by
    dsimp [b]; rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (H/w) w]; omega
  have hbCap : b*w ≤ 2*(H+1) := by
    dsimp [b]; rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (H/w) w]; omega
  have hPoint (z z₀ : ℂ) (m : ℕ) :
      (‖z‖/(m:ℝ))^2 ≤ 2*((‖z₀‖/(m:ℝ))^2 + (‖z-z₀‖/(m:ℝ))^2) := by
    have htriangle : ‖z‖ ≤ ‖z₀‖+‖z-z₀‖ := by
      calc
        ‖z‖ = ‖z₀+(z-z₀)‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    have h := div_le_div_of_nonneg_right htriangle (Nat.cast_nonneg m)
    rw [add_div] at h
    nlinarith [sq_nonneg (‖z₀‖/(m:ℝ)-‖z-z₀‖/(m:ℝ)),
      mul_le_mul_of_nonneg_left h (show 0 ≤ ‖z‖/(m:ℝ) by positivity),
      mul_le_mul_of_nonneg_right h (show 0 ≤ ‖z₀‖/(m:ℝ)+‖z-z₀‖/(m:ℝ) by positivity)]
  have block (t : ℕ) (ht : t < b) :
      (∑ j ∈ Finset.range w, E (t*w+j)) ≤ 2*(A+B)*R*w := by
    have htn : t*w ≤ H := (Nat.le_div_iff_mul_le hw).mp (by dsimp [b] at ht; omega)
    let s := n+2*(t*w)
    have hs : Even s := hnEven.add (even_two_mul _)
    have hF' := hF n s (le_trans (le_max_left _ _) hT) (by dsimp [s]; omega) (by dsimp [s]; omega) hs
    have hD' := hD n s (le_trans (le_max_right _ _) hT) (by dsimp [s]; omega) (by dsimp [s]; omega) hs
    let F := fun j : ℕ => let m := s+2*j; (‖K s m‖/(m:ℝ))^2
    let D := fun j : ℕ => let m := s+2*j; (‖K m m - K s m‖/(m:ℝ))^2
    change (∑ j ∈ Finset.range w, F j) ≤ A*R*w at hF'
    change (∑ j ∈ Finset.range w, D j) ≤ B*R*w at hD'
    calc
      _ ≤ ∑ j ∈ Finset.range w, 2*(F j + D j) := by
        apply Finset.sum_le_sum
        intro j _
        have heq : n+2*(t*w+j) = s+2*j := by dsimp [s]; omega
        simpa only [E,F,D,heq] using hPoint (K (s+2*j) (s+2*j)) (K s (s+2*j)) (s+2*j)
      _ = 2*((∑ j ∈ Finset.range w, F j)+(∑ j ∈ Finset.range w, D j)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ _ := by linarith only [hF',hD']
  have blocks (k : ℕ) : (∑ i ∈ Finset.range (k*w), E i) =
      ∑ t ∈ Finset.range k, ∑ j ∈ Finset.range w, E (t*w+j) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ (fun t => ∑ j ∈ Finset.range w, E (t*w+j)),
        Nat.succ_mul,Finset.sum_range_add,ih]
  have hR : 0 ≤ R := Real.rpow_nonneg (by positivity) _
  change (∑ j ∈ Finset.range (H+1), E j) / ((H+1 : ℕ):ℝ) ≤ 4*(A+B)*R
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    _ ≤ ∑ j ∈ Finset.range (b*w), E j := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono hbCover) (by intros; exact sq_nonneg _)
    _ = _ := blocks b
    _ ≤ ∑ _t ∈ Finset.range b, 2*(A+B)*R*w := Finset.sum_le_sum
      (fun t ht => block t (Finset.mem_range.mp ht))
    _ = (2*(A+B)*R)*((b*w:ℕ):ℝ) := by simp; ring
    _ ≤ (2*(A+B)*R)*((2*(H+1):ℕ):ℝ) := by exact mul_le_mul_of_nonneg_left (by exact_mod_cast hbCap) (by positivity)
    _ = _ := by push_cast; ring
