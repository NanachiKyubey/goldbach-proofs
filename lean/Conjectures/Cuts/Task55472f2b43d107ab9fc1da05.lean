import Mathlib
import Conjectures.Goldbach.CubicFixedLinearDefect

section
open Finset
namespace SparseModulusEnergy

/-- Mass in one independently selected residue class per modulus. -/
noncomputable def row (T : Finset ℕ) (u : ℕ → ℝ) (a : ℕ → ℕ) (q : ℕ) : ℝ :=
  ∑ k ∈ T, if Nat.mod k q = Nat.mod (a q) q then u k else 0

private theorem collision (S : Finset ℕ) (a : ℕ → ℕ) (x y : ℕ) (hxy : x ≠ y)
    (H : ℝ) (hx : ((max x y - min x y).divisors.card : ℝ) ≤ H) :
    ((S.filter (fun q => Nat.mod x q = Nat.mod (a q) q ∧ Nat.mod y q = Nat.mod (a q) q)).card : ℝ) ≤ H := by
  apply le_trans _ hx
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro q hq
  obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hq
  have h : Nat.ModEq q x y := h₁.trans h₂.symm
  rcases le_total x y with e | e
  · rw [max_eq_right e,min_eq_left e]
    exact Nat.mem_divisors.mpr ⟨h.dvd',by omega⟩
  · rw [max_eq_left e,min_eq_right e]
    exact Nat.mem_divisors.mpr ⟨h.symm.dvd',by omega⟩

/-- A pair of distinct indices can contribute only at divisors of their difference. -/
theorem rows_square_sum (S T : Finset ℕ) (u : ℕ → ℝ) (a : ℕ → ℕ) (H : ℝ)
    (hu : ∀ k ∈ T, 0 ≤ u k) (hH : 0 ≤ H)
    (hd : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ((max x y-min x y).divisors.card : ℝ) ≤ H) :
    (∑ q ∈ S, row T u a q)^2 ≤ (S.card : ℝ) *
      ((S.card : ℝ)*(∑ k ∈ T, (u k)^2) + H*(∑ k ∈ T, u k)^2) := by
  classical
  apply sq_sum_le_card_mul_sum_sq.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  let I := fun (q k : ℕ) => Nat.mod k q = Nat.mod (a q) q
  let term := fun q x y => if I q x ∧ I q y then u x * u y else 0
  have split (q : ℕ) : (row T u a q)^2 = ∑ x ∈ T, ∑ y ∈ T, term q x y := by
    rw [row,pow_two,Finset.sum_mul_sum]
    apply sum_congr rfl; intro x hx; apply sum_congr rfl; intro y hy
    by_cases h₁ : I q x <;> by_cases h₂ : I q y <;> simp_all [term,I]
  have pair (x : ℕ) (hx : x ∈ T) (y : ℕ) (hy : y ∈ T) :
      (∑ q ∈ S, term q x y) ≤ (if x=y then (S.card:ℝ)*(u x)^2 else 0) + H*(u x*u y) := by
    have eq : (∑ q ∈ S, term q x y) = ((S.filter (fun q => I q x ∧ I q y)).card:ℝ)*(u x*u y) := by
      simp only [term,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    rw [eq]
    have hnon := mul_nonneg (hu x hx) (hu y hy)
    by_cases h:x=y
    · subst y; simp only [ite_true,eq_self,pow_two]
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) hnon).trans (le_add_of_nonneg_right (mul_nonneg hH hnon))
    · simp only [h,ite_false,zero_add]
      exact mul_le_mul_of_nonneg_right (collision S a x y h H (hd x hx y hy h)) hnon
  simp_rw [split]
  rw [Finset.sum_comm]
  conv_lhs => enter [2,x]; rw [Finset.sum_comm]
  calc
    _ ≤ ∑ x ∈ T, ∑ y ∈ T, ((if x=y then (S.card:ℝ)*(u x)^2 else 0) + H*(u x*u y)) :=
      sum_le_sum fun x hx => sum_le_sum fun y hy => pair x hx y hy
    _ = _ := by
      have diag (x : ℕ) (hx : x ∈ T) : (∑ y ∈ T, if x=y then (S.card:ℝ)*(u x)^2 else 0) = (S.card:ℝ)*(u x)^2 := by simp [hx]
      simp_rw [Finset.sum_add_distrib]
      rw [Finset.sum_congr rfl diag, ←Finset.mul_sum, pow_two, Finset.sum_mul_sum]
      simp_rw [Finset.mul_sum]

end SparseModulusEnergy
end

section
open Finset ArithmeticFunction
namespace BVPrimePowerRemoval

noncomputable def residual (k : ℕ) : ℝ := if k.Prime then 0 else vonMangoldt k

private theorem residual_total (n : ℕ) : (∑ k ∈ range (n+1), residual k) = Chebyshev.psi n - Chebyshev.theta n := by
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast,Finset.sum_filter]
  simp_rw [ite_not]; symm
  apply Finset.sum_subset
  · intro k hk; exact mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp hk).2)
  · intro k hk hki
    have : k = 0 := by simp only [mem_Ioc, mem_range] at *; omega
    subst k; simp

/-- Uniform power saving, even when a different residue class is chosen at every modulus. -/
theorem bound : ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 1 ≤ n → ∀ a : ℕ → ℕ,
    ∑ q ∈ Icc 1 ⌊(n:ℝ)^(3/5:ℝ)⌋₊, SparseModulusEnergy.row (range (n+1)) residual a q ≤ B*(n:ℝ)^(9/10:ℝ) := by
  obtain ⟨K,hK⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  obtain ⟨C,hC,hdiv⟩ := CubicDivisor.divisor_envelope 10 (by decide)
  let A := max K 1
  have hA : 0 < A := zero_lt_one.trans_le (le_max_right _ _)
  have hC0 : 0 < C := by linarith
  refine ⟨Real.sqrt (10*A+C*A^2), Real.sqrt_pos.mpr (by positivity), ?_⟩
  intro n hn a
  let L := (n:ℝ)^(1/10:ℝ)
  have hn₁ : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn₀ : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hL : 1 ≤ L := Real.one_le_rpow hn₁ (by norm_num)
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  let T := range (n+1)
  let S := Icc 1 ⌊(n:ℝ)^(3/5:ℝ)⌋₊
  have pwr (j : ℕ) : L^j = (n:ℝ)^((1/10:ℝ)*j) := by
    dsimp [L]; rw [←Real.rpow_mul_natCast hn₀]
  have hS : (S.card:ℝ) ≤ L^6 := by
    simp only [S,Nat.card_Icc, Nat.add_sub_cancel]; rw [pwr]; norm_num
    exact Nat.floor_le (by positivity)
  have hroot : Real.sqrt n = L^5 := by rw [pwr,Real.sqrt_eq_rpow]; norm_num
  have hlog : Real.log n ≤ 10*L := by
    have hh := Real.log_le_rpow_div hn₀ (by norm_num : (0:ℝ)<1/10)
    dsimp [L]; linarith
  have hu (k : ℕ) : 0 ≤ residual k := by unfold residual; split <;> positivity
  have hsum0 : 0 ≤ ∑ k∈T,residual k := sum_nonneg (fun k _ => hu k)
  have hsum : (∑ k∈T,residual k) ≤ A*L^5 := by
    rw [show (∑ k ∈ T,residual k) = _ from residual_total n]
    exact (hK n).trans (hroot ▸ mul_le_mul_of_nonneg_right (le_max_left K 1) (Real.sqrt_nonneg _))
  have hsq : (∑ k∈T,(residual k)^2) ≤ 10*L*(A*L^5) := by
    calc
      _ ≤ ∑ k∈T, (10*L)*residual k := by
        apply sum_le_sum; intro k hk; rw [pow_two]; apply mul_le_mul_of_nonneg_right _ (hu _)
        by_cases hp:k.Prime
        · simp [residual,hp]; positivity
        · simp only [residual,hp,ite_false]; apply vonMangoldt_le_log.trans; apply le_trans _ hlog
          rcases Nat.eq_zero_or_pos k with rfl|hkpos
          · simpa using (Real.log_nonneg hn₁)
          · exact Real.log_le_log (by exact_mod_cast hkpos) (by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hk))
      _ ≤ _ := by rw [←Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hsum (by positivity)
  have hd (x : ℕ) (hx : x∈T) (y : ℕ) (hy : y∈T) (_ : x≠y) : ((max x y-min x y).divisors.card:ℝ) ≤ C*L := by
    apply hdiv; apply (Nat.sub_le _ _).trans; exact max_le (Nat.le_of_lt_succ (mem_range.mp hx)) (Nat.le_of_lt_succ (mem_range.mp hy))
  have henergy := SparseModulusEnergy.rows_square_sum S T residual a (C*L) (fun i _ => hu i) (by positivity) hd
  have hbound : (∑ q ∈ S, SparseModulusEnergy.row T residual a q)^2 ≤ (10*A+C*A^2)*L^18 := by
    apply henergy.trans
    calc
      _ ≤ L^6*(L^6*(10*L*(A*L^5))+(C*L)*(A*L^5)^2) := by
        gcongr
      _ = (10*A)*L^18+(C*A^2)*L^17 := by ring
      _ ≤ (10*A)*L^18+(C*A^2)*L^18 := by gcongr <;> norm_num
      _ = _ := by ring
  have hcoef : 0 ≤ 10*A+C*A^2 := by positivity
  have hfinal : (Real.sqrt (10*A+C*A^2)*L^9)^2 = (10*A+C*A^2)*L^18 := by
    rw [mul_pow,Real.sq_sqrt hcoef]; ring
  have hg : (∑ q ∈ S, SparseModulusEnergy.row T residual a q) ≤ Real.sqrt (10*A+C*A^2)*L^9 := by
    rw [←hfinal] at hbound
    exact le_of_pow_le_pow_left₀ (by decide : 2≠0) (by positivity) hbound
  convert hg using 1 <;> rw [pwr] <;> norm_num

end BVPrimePowerRemoval
end

section
open Finset ArithmeticFunction
namespace BVPowerEnvelope

/-- One envelope dominates every residue simultaneously and its entire medium-modulus sum has a power saving. -/
theorem medium : ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 1 ≤ n → ∃ D : ℕ → ℝ,
    (∀ q ∈ Icc (⌊(n:ℝ)^(1/2:ℝ)⌋₊+1) ⌊(n:ℝ)^(3/5:ℝ)⌋₊, ∀ a : ℕ,
       (∑ k ∈ (Icc 1 n).filter (fun k => Nat.mod k q = Nat.mod a q), if k.Prime then 0 else vonMangoldt k) ≤ D q) ∧
    (∑ q ∈ Icc (⌊(n:ℝ)^(1/2:ℝ)⌋₊+1) ⌊(n:ℝ)^(3/5:ℝ)⌋₊, D q) ≤ B*(n:ℝ)^(9/10:ℝ) := by
  classical
  obtain ⟨B,hB,h⟩ := BVPrimePowerRemoval.bound
  refine ⟨B,hB,?_⟩
  intro n hn
  let M (q r : ℕ) := SparseModulusEnergy.row (range (n+1)) BVPrimePowerRemoval.residual (fun _ => r) q
  have hm (q : ℕ) : ∃ r : ℕ, 0 < q → ∀ a : ℕ, M q a ≤ M q r := by
    by_cases hq:0<q
    · obtain ⟨r,_,hr⟩ := (range q).exists_max_image (M q) (nonempty_range_iff.mpr hq.ne')
      refine ⟨r,fun _ a => ?_⟩
      have hmod : Nat.mod (Nat.mod a q) q = Nat.mod a q := Nat.mod_mod a q
      simpa only [M,SparseModulusEnergy.row,hmod] using hr (Nat.mod a q) (mem_range.mpr (Nat.mod_lt a hq))
    · exact ⟨0,fun h => (hq h).elim⟩
  choose a ha using hm
  let D (q : ℕ) := M q (a q)
  refine ⟨D,?_,?_⟩
  · intro q hq r
    apply le_trans _ (ha q (by have := (mem_Icc.mp hq).1; omega) r)
    simp only [M,SparseModulusEnergy.row,Finset.sum_filter,BVPrimePowerRemoval.residual]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro k hk; exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hk).2)
    · intro k _ _; split <;> first | positivity | split <;> positivity
  · apply le_trans _ (h n hn a)
    change (∑ q ∈ _, D q) ≤ ∑ q ∈ Icc 1 _, D q
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro q hq; obtain ⟨h₁,h₂⟩ := mem_Icc.mp hq; exact mem_Icc.mpr ⟨by omega,h₂⟩
    · intro q _ _; apply sum_nonneg; intro k _; dsimp only; split <;> simp [BVPrimePowerRemoval.residual] <;> split <;> positivity
end BVPowerEnvelope
end

theorem Conjectures.Cuts.Task55472f2b43d107ab9fc1da05 : (∃ (x1 : ℝ),   (0 : ℝ) < x1 ∧     ∀ (x2 : ℕ),       (1 : ℕ) ≤ x2 →         have x4 : Finset ℕ := Finset.Icc (⌊(↑x2 : ℝ) ^ (1 / 2 : ℝ)⌋₊ + (1 : ℕ)) ⌊(↑x2 : ℝ) ^ (3 / 5 : ℝ)⌋₊;         ∃ (x5 : ℕ → ℝ), (∀ x6 ∈ x4, ∀ (x8 : ℕ), (∑ x9 ∈ Finset.Icc (1 : ℕ) x2 with x9 % x6 = x8 % x6, if Nat.Prime x9 then (0 : ℝ) else (ArithmeticFunction.vonMangoldt : ℕ → ℝ) x9) ≤ x5 x6) ∧ ∑ x6 ∈ x4, x5 x6 ≤ x1 * (↑x2 : ℝ) ^ (9 / 10 : ℝ)) := by
  exact BVPowerEnvelope.medium
