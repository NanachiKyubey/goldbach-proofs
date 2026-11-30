import Mathlib

open Finset

-- child 1 en: For any positive modulus at most X, bound by 2X the total number of reduced quadratic root classes as the target runs through the upper half of the interval up to X.
-- child 1 zh: 对每个不超过 X 的正模数，当目标遍历从 X 的一半到 X 的区间时，既约二次根类的总个数至多为 2X。
-- child 2 en: Prove a log-saving upper bound for the total squared Goldbach-prime progression discrepancy over all admissible residue classes, weighted by the modulus, on a dyadic block.
-- child 2 zh: 在二进分块中，对所有容许剩余类上的哥德巴赫素数计数偏差平方求和，以模数加权，证明具有任意对数幂节省的总上界。

theorem Conjectures.Cuts.Cut5d02180d0c932e7be1fc6b07
    (incidence : ∀ (X d : ℕ), 0 < d → d ≤ X →
    let U := fun (n d : ℕ) => (Finset.range d).filter (fun a =>
      a.Coprime d ∧ (n+d-a).Coprime d)
    let V := fun (n d : ℕ) => (U n d).filter (fun a => d ∣ 2*a*(n+d-a)+1)
    ∑ n ∈ Finset.Ioc (X/2) X, (V n d).card ≤ 2*X)
    (variance : ∀ A : ℕ, ∃ N : ℕ, ∀ X ≥ N,
      let P := fun (n : ℕ) => (Finset.range (n+1)).filter (fun p => p.Prime ∧ (n-p).Prime)
      let U := fun (n d : ℕ) => (Finset.range d).filter (fun a =>
          a.Coprime d ∧ (n+d-a).Coprime d)
      let D := (Finset.range (X+1)).filter (fun d => 0 < d ∧ d^7 ≤ X)
      let μ := fun (n d : ℕ) => ((P n).card : ℝ) / ((U n d).card : ℝ)
      let c := fun (n d a : ℕ) => (((P n).filter (fun (p : ℕ) => Nat.mod p d = a)).card : ℝ)
      let I := Finset.Ioc (X/2) X
      let H := (X:ℝ) / Real.log (X:ℝ)^6
      2*(X:ℝ)*(1+Real.log (X:ℝ)) *
          (∑ n ∈ I, ∑ d ∈ D, ∑ a ∈ U n d, (d:ℝ) * (c n d a - μ n d)^2) ≤
        (((X:ℝ)/6)*H / Real.log (X:ℝ)^A)^2) : (∀ (x1 : ℕ),   ∃ (x2 : ℕ),     ∀ x3 ≥ x2,       have x5 : ℕ → Finset ℕ := fun (x5 : ℕ) => {x6 ∈ Finset.range (x5 + (1 : ℕ)) | Nat.Prime x6 ∧ Nat.Prime (x5 - x6)};       have x6 : ℕ → ℕ → Finset ℕ := fun (x6 x7 : ℕ) => {x8 ∈ Finset.range x7 | x8.Coprime x7 ∧ (x6 + x7 - x8).Coprime x7};       have x7 : ℕ → ℕ → Finset ℕ := fun (x7 x8 : ℕ) => {x9 ∈ x6 x7 x8 | x8 ∣ (2 : ℕ) * x9 * (x7 + x8 - x9) + (1 : ℕ)};       have x8 : Finset ℕ := {x8 ∈ Finset.range (x3 + (1 : ℕ)) | (0 : ℕ) < x8 ∧ x8 ^ (7 : ℕ) ≤ x3};       have x9 : ℕ → ℕ → ℝ := fun (x9 x10 : ℕ) => ↑(x5 x9).card / ↑(x6 x9 x10).card;       have x10 : ℕ → ℕ → ℕ → ℝ := fun (x10 x11 x12 : ℕ) => ↑{x13 ∈ x5 x10 | x13.mod x11 = x12}.card;       ∃ (x11 : Finset ℕ), ↑x11.card * Real.log ↑x3 ^ x1 ≤ ↑x3 / (6 : ℝ) ∧ ∀ x12 ∈ Finset.Ioc (x3 / (2 : ℕ)) x3, (6 : ℕ) ∣ x12 → x12 ∉ x11 → ∑ x16 ∈ x8, ∑ x17 ∈ x7 x12 x16, |x10 x12 x16 x17 - x9 x12 x16| ≤ ↑x3 / Real.log ↑x3 ^ (6 : ℕ)) := by
  classical
  have weighted_cauchy {α : Type} (s : Finset α) (q : α → ℕ) (e : α → ℝ)
      (hq : ∀ i ∈ s, 0 < q i) :
      (∑ i ∈ s, |e i|)^2 ≤ (∑ i ∈ s, ((q i : ℝ))⁻¹) *
        (∑ i ∈ s, (q i : ℝ) * (e i)^2) := by
    let f := fun i => (Real.sqrt (q i : ℝ))⁻¹
    let g := fun i => Real.sqrt (q i : ℝ) * |e i|
    have heq : (∑ i ∈ s, f i * g i) = ∑ i ∈ s, |e i| := by
      apply sum_congr rfl
      intro i hi
      have hpos : 0 < (q i : ℝ) := by exact_mod_cast hq i hi
      dsimp [f,g]
      rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr hpos).ne', one_mul]
    have h := sum_mul_sq_le_sq_mul_sq s f g
    rw [heq] at h
    simpa only [f,g,inv_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), sq_abs] using h
  intro A
  obtain ⟨N,hN⟩ := variance A
  refine ⟨max 2 N, fun X hX => ?_⟩
  have h2 : 2 ≤ X := (le_max_left ..).trans hX
  have hx : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hlog : 0 < Real.log (X:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hpow : 0 < Real.log (X:ℝ)^A := pow_pos hlog _
  let P := fun (n : ℕ) => (range (n+1)).filter (fun p => p.Prime ∧ (n-p).Prime)
  let U := fun (n d : ℕ) => (range d).filter (fun a => a.Coprime d ∧ (n+d-a).Coprime d)
  let V := fun (n d : ℕ) => (U n d).filter (fun a => d ∣ 2*a*(n+d-a)+1)
  let D := (range (X+1)).filter (fun d => 0 < d ∧ d^7 ≤ X)
  let μ := fun (n d : ℕ) => ((P n).card : ℝ) / ((U n d).card : ℝ)
  let c := fun (n d a : ℕ) => (((P n).filter (fun (p:ℕ) => Nat.mod p d = a)).card : ℝ)
  let I := Ioc (X/2) X
  let H := (X:ℝ)/Real.log (X:ℝ)^6
  let err := fun (n d a : ℕ) => c n d a - μ n d
  let total := fun n => ∑ d ∈ D, ∑ a ∈ V n d, |err n d a|
  let energy := ∑ n ∈ I, ∑ d ∈ D, ∑ a ∈ U n d, (d:ℝ)*(err n d a)^2
  have hH : 0 < H := div_pos hx (pow_pos hlog _)
  have nonneg (n) : 0 ≤ total n :=
    sum_nonneg fun d _ => sum_nonneg fun a _ => abs_nonneg _
  have henergy : 0 ≤ energy := sum_nonneg fun n _ => sum_nonneg fun d _ =>
    sum_nonneg fun a _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have he := hN X ((le_max_right ..).trans hX)
  change 2*(X:ℝ)*(1+Real.log (X:ℝ))*energy ≤ (((X:ℝ)/6)*H / Real.log (X:ℝ)^A)^2 at he
  have positive_d (d : ℕ) (hd : d ∈ D) : 0 < d := (mem_filter.mp hd).2.1
  have d_le (d : ℕ) (hd : d ∈ D) : d ≤ X := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hd).1)
  have harmonic_bound : ∑ d ∈ D, ((d:ℝ))⁻¹ ≤ 1+Real.log (X:ℝ) := by
    have hi : D ⊆ Icc 1 X := fun d hd => mem_Icc.mpr ⟨positive_d d hd, d_le d hd⟩
    have hh : (harmonic X : ℝ) = ∑ d ∈ Icc 1 X, ((d:ℝ))⁻¹ := by
      rw [harmonic_eq_sum_Icc, Rat.cast_sum]
      exact sum_congr rfl (fun d _ => by simp)
    calc
      _ ≤ ∑ d ∈ Icc 1 X, ((d:ℝ))⁻¹ :=
        sum_le_sum_of_subset_of_nonneg hi (fun d _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = _ := hh.symm
      _ ≤ _ := harmonic_le_one_add_log X
  let J : Finset ((n : ℕ) × ((d : ℕ) × ℕ)) := I.sigma (fun n => D.sigma (V n))
  let modOf := fun z : (n : ℕ) × ((d : ℕ) × ℕ) => z.2.1
  let errOf := fun z : (n : ℕ) × ((d : ℕ) × ℕ) => err z.1 z.2.1 z.2.2
  have hC := weighted_cauchy J modOf errOf (fun z hz =>
    positive_d _ (mem_sigma.mp (mem_sigma.mp hz).2).1)
  have heq : (∑ z ∈ J, |errOf z|) = ∑ n ∈ I, total n := by
    simp [J,total,errOf,sum_sigma]
  have hroot : (∑ z ∈ J, ((modOf z : ℝ))⁻¹) ≤ 2*(X:ℝ)*(1+Real.log (X:ℝ)) := by
    calc
      _ = ∑ d ∈ D, (∑ n ∈ I, ((V n d).card:ℝ))*((d:ℝ))⁻¹ := by
        simp only [J,modOf,sum_sigma,sum_const,nsmul_eq_mul,sum_mul]
        rw [sum_comm]
      _ ≤ ∑ d ∈ D, (2*(X:ℝ))*((d:ℝ))⁻¹ := by
        apply sum_le_sum
        intro d hd
        have bound := incidence X d (positive_d d hd) (d_le d hd)
        change (∑ n ∈ I, (V n d).card) ≤ 2*X at bound
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast bound) (inv_nonneg.mpr (Nat.cast_nonneg d))
      _ = 2*(X:ℝ)*(∑ d ∈ D, ((d:ℝ))⁻¹) := (mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left harmonic_bound (by positivity)
  have hsubenergy : (∑ z ∈ J, (modOf z:ℝ)*(errOf z)^2) ≤ energy := by
    simp only [J,modOf,errOf,sum_sigma,energy]
    exact sum_le_sum fun n _ => sum_le_sum fun d _ =>
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun a _ _ => by positivity)
  rw [heq] at hC
  have htotal : (∑ n ∈ I, total n) ≤ ((X:ℝ)/6)*H / Real.log (X:ℝ)^A := by
    apply (sq_le_sq₀ (sum_nonneg (fun n _ => nonneg n)) (by positivity)).mp
    exact (hC.trans (mul_le_mul hroot hsubenergy (sum_nonneg fun z _ => by positivity)
      (by positivity))).trans he
  let E := I.filter (fun n => H < total n)
  refine ⟨E, ?_, ?_⟩
  · have m : (E.card:ℝ) * H ≤ ∑ n ∈ I, total n := by
      calc
        _ = ∑ _n ∈ E, H := by simp
        _ ≤ ∑ n ∈ E, total n := sum_le_sum (fun n hn => (mem_filter.mp hn).2.le)
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun n _ _ => nonneg n)
    have count := (le_div_iff₀ hpow).mp (m.trans htotal)
    apply (mul_le_mul_iff_left₀ hH).mp
    calc
      _ = ((E.card:ℝ)*H)*Real.log (X:ℝ)^A := by ring
      _ ≤ _ := count
  · intro n hn h6 hne
    change total n ≤ H
    exact le_of_not_gt (fun h => hne (mem_filter.mpr ⟨hn,h⟩))
