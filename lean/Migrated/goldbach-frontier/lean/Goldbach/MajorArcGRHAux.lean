import Goldbach.Defs

/-!
# Goldbach.MajorArcGRHAux

The Mathlib-only part of the major-arc estimate for `Λ` (interface statement
`Goldbach.MajorArcBound`).  Everything here is unconditional; the Riemann hypothesis for
Dirichlet L-functions enters only through the abstract hypothesis `Goldbach.CharSumBound K`,
which `Goldbach.MajorArcGRH` discharges from `DirichletLZerosOnLine`.

Contents:

* `e_add`, `norm_e`, `norm_e_sub_e_le`: elementary facts about `e x = exp(2π i x)`;
* `abel_bound`: Abel summation against `e(mβ)`;
* `ramSum_eq_moebius`, `sum_units_stdAddChar_mul`: the sum of the primitive `q`-th roots of
  unity is `μ(q)`;
* `gcoef`, `sum_char_mul_gcoef`, `sum_norm_sq_gcoef`, `norm_sum_gcoef_mul_le`: expansion of a
  function on the reduced residues in Dirichlet characters, Parseval and Cauchy–Schwarz;
* `vonMangoldt_noncoprime_le`: the `Λ`-mass of the integers `≤ M` not coprime to `q`;
* `coprime_part_bound`, `partial_sum_bound`, `majorArcBound_of_charSumBound`: the assembly.
-/

namespace Goldbach

open Finset

/-! ## The exponential `e` -/

lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  unfold e
  have h : (2 * (Real.pi : ℂ) * (x : ℂ) * Complex.I) =
      ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma norm_e_sub_e_le (x y : ℝ) : ‖e x - e y‖ ≤ 2 * Real.pi * |x - y| := by
  have hx : e x = e y * Complex.exp (Complex.I * ((2 * Real.pi * (x - y) : ℝ) : ℂ)) := by
    unfold e
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h1 : e x - e y =
      e y * (Complex.exp (Complex.I * ((2 * Real.pi * (x - y) : ℝ) : ℂ)) - 1) := by
    rw [hx]
    ring
  rw [h1, norm_mul, norm_e, one_mul]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]

/-! ## Abel summation -/

theorem abel_identity (c : ℕ → ℂ) (β : ℝ) (N : ℕ) :
    ∑ m ∈ Icc 1 N, c m * e ((m : ℝ) * β) =
      (∑ m ∈ Icc 1 N, c m) * e ((N : ℝ) * β) -
        ∑ k ∈ range N, (∑ m ∈ Icc 1 k, c m) *
          (e (((k + 1 : ℕ) : ℝ) * β) - e ((k : ℝ) * β)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 N),
      Finset.sum_Icc_succ_top (Nat.le_add_left 1 N), Finset.sum_range_succ, ih]
    ring

/-- Abel summation: if all partial sums of `c` up to `N` are bounded by `B`, then the sum
twisted by `e(mβ)` is bounded by `(1 + 2πN|β|)·B`. -/
theorem abel_bound (c : ℕ → ℂ) (N : ℕ) (β B : ℝ)
    (hB : ∀ M ≤ N, ‖∑ m ∈ Icc 1 M, c m‖ ≤ B) :
    ‖∑ m ∈ Icc 1 N, c m * e ((m : ℝ) * β)‖ ≤ (1 + 2 * Real.pi * N * |β|) * B := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le _))
  rw [abel_identity]
  have h1 : ‖(∑ m ∈ Icc 1 N, c m) * e ((N : ℝ) * β)‖ ≤ B := by
    rw [norm_mul, norm_e, mul_one]
    exact hB N le_rfl
  have h2 : ‖∑ k ∈ range N, (∑ m ∈ Icc 1 k, c m) *
      (e (((k + 1 : ℕ) : ℝ) * β) - e ((k : ℝ) * β))‖ ≤ N * (B * (2 * Real.pi * |β|)) := by
    have hterm : ∀ k ∈ range N, ‖(∑ m ∈ Icc 1 k, c m) *
        (e (((k + 1 : ℕ) : ℝ) * β) - e ((k : ℝ) * β))‖ ≤ B * (2 * Real.pi * |β|) := by
      intro k hk
      rw [norm_mul]
      have hk' : k ≤ N := (Finset.mem_range.mp hk).le
      have hd : ‖e (((k + 1 : ℕ) : ℝ) * β) - e ((k : ℝ) * β)‖ ≤ 2 * Real.pi * |β| := by
        have hsub : ((k + 1 : ℕ) : ℝ) * β - (k : ℝ) * β = β := by
          push_cast
          ring
        have := norm_e_sub_e_le (((k + 1 : ℕ) : ℝ) * β) ((k : ℝ) * β)
        rwa [hsub] at this
      exact mul_le_mul (hB k hk') hd (norm_nonneg _) hB0
    calc ‖∑ k ∈ range N, (∑ m ∈ Icc 1 k, c m) *
          (e (((k + 1 : ℕ) : ℝ) * β) - e ((k : ℝ) * β))‖
        ≤ ∑ k ∈ range N, ‖(∑ m ∈ Icc 1 k, c m) *
          (e (((k + 1 : ℕ) : ℝ) * β) - e ((k : ℝ) * β))‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ range N, B * (2 * Real.pi * |β|) := Finset.sum_le_sum hterm
      _ = N * (B * (2 * Real.pi * |β|)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc ‖(∑ m ∈ Icc 1 N, c m) * e ((N : ℝ) * β) -
        ∑ k ∈ range N, (∑ m ∈ Icc 1 k, c m) *
          (e (((k + 1 : ℕ) : ℝ) * β) - e ((k : ℝ) * β))‖
      ≤ ‖(∑ m ∈ Icc 1 N, c m) * e ((N : ℝ) * β)‖ +
        ‖∑ k ∈ range N, (∑ m ∈ Icc 1 k, c m) *
          (e (((k + 1 : ℕ) : ℝ) * β) - e ((k : ℝ) * β))‖ := norm_sub_le _ _
    _ ≤ B + N * (B * (2 * Real.pi * |β|)) := add_le_add h1 h2
    _ = (1 + 2 * Real.pi * N * |β|) * B := by ring

/-! ## The sum of the primitive roots of unity -/

/-- `∑_{b < n, gcd(b,n) = 1} exp(2π i b/n)`, the sum of the primitive `n`-th roots of unity. -/
noncomputable def ramSum (n : ℕ) : ℂ :=
  ∑ b ∈ (range n).filter (fun b => b.Coprime n),
    Complex.exp (2 * Real.pi * Complex.I * b / n)

lemma sum_range_exp (n : ℕ) (hn : 0 < n) :
    ∑ c ∈ range n, Complex.exp (2 * Real.pi * Complex.I * c / n) =
      if n = 1 then 1 else 0 := by
  have hζ := Complex.isPrimitiveRoot_exp n hn.ne'
  have hpow : ∀ c : ℕ, Complex.exp (2 * Real.pi * Complex.I * c / n) =
      Complex.exp (2 * Real.pi * Complex.I / n) ^ c := by
    intro c
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [hpow]
  split_ifs with h1
  · subst h1
    simp
  · exact hζ.geom_sum_eq_zero (by omega)

lemma sum_fiber_gcd (d m : ℕ) (hd : 0 < d) (hm : 0 < m) :
    ∑ c ∈ (range (d * m)).filter (fun c => (d * m).gcd c = d),
        Complex.exp (2 * Real.pi * Complex.I * c / ((d * m : ℕ) : ℂ)) = ramSum m := by
  unfold ramSum
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  refine Finset.sum_nbij' (fun c => c / d) (fun b => d * b) ?_ ?_ ?_ ?_ ?_
  · intro c hc
    obtain ⟨hlt, hg⟩ := Finset.mem_filter.mp hc
    have hlt' := Finset.mem_range.mp hlt
    have hdc : d ∣ c := by
      have := Nat.gcd_dvd_right (d * m) c
      rwa [hg] at this
    obtain ⟨c', rfl⟩ := hdc
    rw [Nat.gcd_mul_left] at hg
    have hg' : m.gcd c' = 1 := Nat.eq_of_mul_eq_mul_left hd (by rw [hg, mul_one])
    have hc' : c' < m := lt_of_mul_lt_mul_left hlt' (Nat.zero_le d)
    show d * c' / d ∈ (range m).filter (fun b => b.Coprime m)
    rw [Nat.mul_div_cancel_left c' hd]
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc', Nat.Coprime.symm hg'⟩
  · intro b hb
    obtain ⟨hlt, hcop⟩ := Finset.mem_filter.mp hb
    have hlt' := Finset.mem_range.mp hlt
    have hg : m.gcd b = 1 := Nat.Coprime.symm hcop
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (mul_lt_mul_of_pos_left hlt' hd), ?_⟩
    rw [Nat.gcd_mul_left, hg, mul_one]
  · intro c hc
    obtain ⟨_, hg⟩ := Finset.mem_filter.mp hc
    have hdc : d ∣ c := by
      have := Nat.gcd_dvd_right (d * m) c
      rwa [hg] at this
    exact Nat.mul_div_cancel' hdc
  · intro b _
    exact Nat.mul_div_cancel_left b hd
  · intro c hc
    obtain ⟨_, hg⟩ := Finset.mem_filter.mp hc
    have hdc : d ∣ c := by
      have := Nat.gcd_dvd_right (d * m) c
      rwa [hg] at this
    obtain ⟨c', rfl⟩ := hdc
    rw [Nat.mul_div_cancel_left c' hd]
    congr 1
    push_cast
    field_simp

lemma sum_divisors_ramSum (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors, ramSum d = if n = 1 then 1 else 0 := by
  have h1 : ∑ c ∈ range n, Complex.exp (2 * Real.pi * Complex.I * c / n) =
      ∑ d ∈ n.divisors, ∑ c ∈ (range n).filter (fun c => n.gcd c = d),
        Complex.exp (2 * Real.pi * Complex.I * c / n) :=
    (Finset.sum_fiberwise_of_maps_to (g := fun c => n.gcd c) (t := n.divisors)
      (fun c _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left n c, hn.ne'⟩) _).symm
  have h2 : ∀ d ∈ n.divisors, ∑ c ∈ (range n).filter (fun c => n.gcd c = d),
      Complex.exp (2 * Real.pi * Complex.I * c / n) = ramSum (n / d) := by
    intro d hd
    obtain ⟨m, rfl⟩ := (Nat.mem_divisors.mp hd).1
    have hd0 : 0 < d := Nat.pos_of_ne_zero (fun h => by simp [h] at hn)
    have hm0 : 0 < m := Nat.pos_of_ne_zero (fun h => by simp [h] at hn)
    rw [Nat.mul_div_cancel_left m hd0]
    exact sum_fiber_gcd d m hd0 hm0
  rw [← sum_range_exp n hn, h1, Finset.sum_congr rfl h2, Nat.sum_div_divisors]

/-- The sum of the primitive `n`-th roots of unity is `μ(n)`. -/
theorem ramSum_eq_moebius (n : ℕ) (hn : 0 < n) :
    ramSum n = ((ArithmeticFunction.moebius n : ℤ) : ℂ) := by
  have h := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (f := ramSum)
    (g := fun n => if n = 1 then (1 : ℂ) else 0)).mp
    (fun n hn => sum_divisors_ramSum n hn) n hn
  rw [← h]
  refine (Finset.sum_eq_single (n, 1) ?_ ?_).trans ?_
  · rintro ⟨x, y⟩ hx hne
    have hxy : x * y = n := (Nat.mem_divisorsAntidiagonal.mp hx).1
    have hy : y ≠ 1 := by
      rintro rfl
      apply hne
      rw [← hxy, mul_one]
    simp [hy]
  · intro hnot
    exact absurd (Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one n, hn.ne'⟩) hnot
  · simp

theorem sum_units_stdAddChar (q : ℕ) [NeZero q] :
    ∑ y : (ZMod q)ˣ, ZMod.stdAddChar (y : ZMod q) = ramSum q := by
  unfold ramSum
  refine Finset.sum_bij (fun y _ => (y : ZMod q).val) ?_ ?_ ?_ ?_
  · intro y _
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (ZMod.val_lt _), ZMod.val_coe_unit_coprime y⟩
  · intro y₁ _ y₂ _ h
    exact Units.ext (ZMod.val_injective q h)
  · intro b hb
    obtain ⟨hlt, hcop⟩ := Finset.mem_filter.mp hb
    refine ⟨ZMod.unitOfCoprime b hcop, Finset.mem_univ _, ?_⟩
    rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt (Finset.mem_range.mp hlt)]
  · intro y _
    have h := ZMod.stdAddChar_coe (N := q) (((y : ZMod q).val : ℕ) : ℤ)
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at h
    exact h

/-- Ramanujan's sum `c_q(a) = μ(q)` for `a` a unit mod `q`. -/
theorem sum_units_stdAddChar_mul (q : ℕ) [NeZero q] (u : (ZMod q)ˣ) :
    ∑ y : (ZMod q)ˣ, ZMod.stdAddChar ((u : ZMod q) * (y : ZMod q)) =
      ((ArithmeticFunction.moebius q : ℤ) : ℂ) := by
  rw [← ramSum_eq_moebius q (NeZero.pos q), ← sum_units_stdAddChar q]
  exact Fintype.sum_equiv (Equiv.mulLeft u) _ _ (fun y => by simp)

lemma stdAddChar_mul_natCast (q : ℕ) [NeZero q] (a m : ℕ) :
    ZMod.stdAddChar ((a : ZMod q) * (m : ZMod q)) = e ((m : ℝ) * ((a : ℝ) / q)) := by
  have h := ZMod.stdAddChar_coe (N := q) ((a * m : ℕ) : ℤ)
  simp only [Nat.cast_mul, Int.cast_mul, Int.cast_natCast] at h
  rw [h]
  unfold e
  congr 1
  push_cast
  ring

lemma norm_stdAddChar (q : ℕ) [NeZero q] (x : ZMod q) : ‖ZMod.stdAddChar x‖ = 1 := by
  rw [ZMod.stdAddChar_apply, Circle.norm_coe]

/-! ## Characters: expansion, Parseval, Cauchy–Schwarz -/

section Characters

variable {q : ℕ} [NeZero q]

/-- The coefficient of `χ` in the expansion of a function on the reduced residues:
`∑_{y unit} χ(y⁻¹) F(y)`. -/
noncomputable def gcoef (F : ZMod q → ℂ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ y : (ZMod q)ˣ, χ ((y⁻¹ : (ZMod q)ˣ) : ZMod q) * F (y : ZMod q)

lemma sum_char_mul_gcoef (F : ZMod q → ℂ) (u : (ZMod q)ˣ) :
    ∑ χ : DirichletCharacter ℂ q, χ (u : ZMod q) * gcoef F χ =
      (q.totient : ℂ) * F (u : ZMod q) := by
  have key : ∀ y : (ZMod q)ˣ,
      ∑ χ : DirichletCharacter ℂ q,
        χ (u : ZMod q) * (χ ((y⁻¹ : (ZMod q)ˣ) : ZMod q) * F (y : ZMod q)) =
      if y = u then (q.totient : ℂ) * F (u : ZMod q) else 0 := by
    intro y
    have h := DirichletCharacter.sum_char_inv_mul_char_eq ℂ y.isUnit (u : ZMod q)
    rw [ZMod.inv_coe_unit] at h
    have h' : ∑ χ : DirichletCharacter ℂ q,
        χ (u : ZMod q) * (χ ((y⁻¹ : (ZMod q)ˣ) : ZMod q) * F (y : ZMod q)) =
        (∑ χ : DirichletCharacter ℂ q,
          χ ((y⁻¹ : (ZMod q)ˣ) : ZMod q) * χ (u : ZMod q)) * F (y : ZMod q) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun χ _ => by ring
    rw [h', h]
    by_cases hyu : y = u
    · subst hyu
      rw [if_pos rfl, if_pos rfl]
    · have hne : (y : ZMod q) ≠ (u : ZMod q) := fun h'' => hyu (Units.ext h'')
      rw [if_neg hne, if_neg hyu, zero_mul]
  unfold gcoef
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [key]
  rw [Finset.sum_ite_eq' Finset.univ u, if_pos (Finset.mem_univ u)]

lemma sum_char_natCast_mul_gcoef (F : ZMod q → ℂ) (n : ℕ) :
    ∑ χ : DirichletCharacter ℂ q, χ (n : ZMod q) * gcoef F χ =
      if n.Coprime q then (q.totient : ℂ) * F (n : ZMod q) else 0 := by
  by_cases hn : n.Coprime q
  · rw [if_pos hn]
    obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime n q).mpr hn
    rw [← hu]
    exact sum_char_mul_gcoef F u
  · rw [if_neg hn]
    have hx : ¬ IsUnit (n : ZMod q) := fun h => hn ((ZMod.isUnit_iff_coprime n q).mp h)
    exact Finset.sum_eq_zero fun χ _ => by rw [MulChar.map_nonunit χ hx, zero_mul]

omit [NeZero q] in
lemma conj_char_inv (χ : DirichletCharacter ℂ q) (y : (ZMod q)ˣ) :
    (starRingEnd ℂ) (χ ((y⁻¹ : (ZMod q)ˣ) : ZMod q)) = χ (y : ZMod q) := by
  have h1 : χ ((y⁻¹ : (ZMod q)ˣ) : ZMod q) * χ (y : ZMod q) = 1 := by
    rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
  have h2 : (starRingEnd ℂ) (χ (y : ZMod q)) * χ (y : ZMod q) = 1 := by
    rw [Complex.conj_mul', DirichletCharacter.unit_norm_eq_one]
    simp
  have h3 : χ (y : ZMod q) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h1
    exact zero_ne_one h1
  have h4 : χ ((y⁻¹ : (ZMod q)ˣ) : ZMod q) = (starRingEnd ℂ) (χ (y : ZMod q)) :=
    mul_right_cancel₀ h3 (h1.trans h2.symm)
  rw [h4, Complex.conj_conj]

lemma conj_gcoef (F : ZMod q → ℂ) (χ : DirichletCharacter ℂ q) :
    (starRingEnd ℂ) (gcoef F χ) =
      ∑ z : (ZMod q)ˣ, χ (z : ZMod q) * (starRingEnd ℂ) (F (z : ZMod q)) := by
  unfold gcoef
  rw [map_sum]
  exact Finset.sum_congr rfl fun z _ => by rw [map_mul, conj_char_inv]

/-- Parseval for the coefficients `gcoef`. -/
lemma sum_norm_sq_gcoef (F : ZMod q → ℂ) :
    ∑ χ : DirichletCharacter ℂ q, ‖gcoef F χ‖ ^ 2 =
      (q.totient : ℝ) * ∑ z : (ZMod q)ˣ, ‖F (z : ZMod q)‖ ^ 2 := by
  have h : ∑ χ : DirichletCharacter ℂ q, gcoef F χ * (starRingEnd ℂ) (gcoef F χ) =
      (q.totient : ℂ) *
        ∑ z : (ZMod q)ˣ, F (z : ZMod q) * (starRingEnd ℂ) (F (z : ZMod q)) := by
    have hstep : ∀ z : (ZMod q)ˣ,
        ∑ χ : DirichletCharacter ℂ q,
          gcoef F χ * (χ (z : ZMod q) * (starRingEnd ℂ) (F (z : ZMod q))) =
        (q.totient : ℂ) * (F (z : ZMod q) * (starRingEnd ℂ) (F (z : ZMod q))) := by
      intro z
      have h' : ∑ χ : DirichletCharacter ℂ q,
          gcoef F χ * (χ (z : ZMod q) * (starRingEnd ℂ) (F (z : ZMod q))) =
          (∑ χ : DirichletCharacter ℂ q, χ (z : ZMod q) * gcoef F χ) *
            (starRingEnd ℂ) (F (z : ZMod q)) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun χ _ => by ring
      rw [h', sum_char_mul_gcoef]
      ring
    calc ∑ χ : DirichletCharacter ℂ q, gcoef F χ * (starRingEnd ℂ) (gcoef F χ)
        = ∑ χ : DirichletCharacter ℂ q, ∑ z : (ZMod q)ˣ,
            gcoef F χ * (χ (z : ZMod q) * (starRingEnd ℂ) (F (z : ZMod q))) := by
          refine Finset.sum_congr rfl fun χ _ => ?_
          rw [conj_gcoef, Finset.mul_sum]
      _ = ∑ z : (ZMod q)ˣ, ∑ χ : DirichletCharacter ℂ q,
            gcoef F χ * (χ (z : ZMod q) * (starRingEnd ℂ) (F (z : ZMod q))) :=
          Finset.sum_comm
      _ = ∑ z : (ZMod q)ˣ,
            (q.totient : ℂ) * (F (z : ZMod q) * (starRingEnd ℂ) (F (z : ZMod q))) :=
          Finset.sum_congr rfl fun z _ => hstep z
      _ = _ := (Finset.mul_sum _ _ _).symm
  simp_rw [Complex.mul_conj'] at h
  exact_mod_cast h

/-- Cauchy–Schwarz and Parseval: a sum over all characters of `gcoef F χ · D χ` with `|F| ≤ 1`
on the units and `|D χ| ≤ E` is at most `φ(q)^{3/2} · E`. -/
theorem norm_sum_gcoef_mul_le (F : ZMod q → ℂ) (hF : ∀ z : (ZMod q)ˣ, ‖F (z : ZMod q)‖ ≤ 1)
    (D : DirichletCharacter ℂ q → ℂ) (E : ℝ) (hD : ∀ χ, ‖D χ‖ ≤ E) :
    ‖∑ χ : DirichletCharacter ℂ q, gcoef F χ * D χ‖ ≤
      (q.totient : ℝ) * Real.sqrt q.totient * E := by
  have hE : 0 ≤ E := (norm_nonneg _).trans (hD 1)
  have hcard : (Finset.univ : Finset (DirichletCharacter ℂ q)).card = q.totient := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  have hunits : ∑ z : (ZMod q)ˣ, ‖F (z : ZMod q)‖ ^ 2 ≤ (q.totient : ℝ) := by
    calc ∑ z : (ZMod q)ˣ, ‖F (z : ZMod q)‖ ^ 2 ≤ ∑ _z : (ZMod q)ˣ, (1 : ℝ) :=
          Finset.sum_le_sum fun z _ => by
            have h1 := hF z
            have h0 := norm_nonneg (F (z : ZMod q))
            nlinarith
      _ = (q.totient : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul,
            mul_one]
  have hφ0 : (0 : ℝ) ≤ q.totient := Nat.cast_nonneg _
  have hsq : (∑ χ : DirichletCharacter ℂ q, ‖gcoef F χ‖) ^ 2 ≤
      ((q.totient : ℝ) * Real.sqrt q.totient) ^ 2 := by
    calc (∑ χ : DirichletCharacter ℂ q, ‖gcoef F χ‖) ^ 2
        ≤ ((Finset.univ : Finset (DirichletCharacter ℂ q)).card : ℝ) *
            ∑ χ : DirichletCharacter ℂ q, ‖gcoef F χ‖ ^ 2 := sq_sum_le_card_mul_sum_sq
      _ = (q.totient : ℝ) * ((q.totient : ℝ) * ∑ z : (ZMod q)ˣ, ‖F (z : ZMod q)‖ ^ 2) := by
          rw [hcard, sum_norm_sq_gcoef]
      _ ≤ (q.totient : ℝ) * ((q.totient : ℝ) * (q.totient : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hunits hφ0) hφ0
      _ = ((q.totient : ℝ) * Real.sqrt q.totient) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hφ0]
          ring
  have hsum : ∑ χ : DirichletCharacter ℂ q, ‖gcoef F χ‖ ≤
      (q.totient : ℝ) * Real.sqrt q.totient :=
    le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hφ0 (Real.sqrt_nonneg _)) hsq
  calc ‖∑ χ : DirichletCharacter ℂ q, gcoef F χ * D χ‖
      ≤ ∑ χ : DirichletCharacter ℂ q, ‖gcoef F χ * D χ‖ := norm_sum_le _ _
    _ ≤ ∑ χ : DirichletCharacter ℂ q, ‖gcoef F χ‖ * E :=
        Finset.sum_le_sum fun χ _ => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hD χ) (norm_nonneg _)
    _ = (∑ χ : DirichletCharacter ℂ q, ‖gcoef F χ‖) * E := (Finset.sum_mul _ _ _).symm
    _ ≤ (q.totient : ℝ) * Real.sqrt q.totient * E := mul_le_mul_of_nonneg_right hsum hE

end Characters

/-! ## The integers not coprime to `q` -/

/-- The von Mangoldt mass of the `m ≤ M` not coprime to `q`: these are powers of primes
dividing `q`, all of which divide `q ^ ⌊log₂ M⌋`. -/
theorem vonMangoldt_noncoprime_le (q M : ℕ) (hq : 0 < q) :
    ∑ m ∈ (Icc 1 M).filter (fun m => ¬ m.Coprime q), ArithmeticFunction.vonMangoldt m ≤
      (Nat.log 2 M : ℝ) * Real.log q := by
  classical
  have hsub : ∀ m ∈ (Icc 1 M).filter (fun m => ¬ m.Coprime q),
      ArithmeticFunction.vonMangoldt m ≠ 0 → m ∈ (q ^ Nat.log 2 M).divisors := by
    intro m hm hΛ
    obtain ⟨hmem, hncop⟩ := Finset.mem_filter.mp hm
    obtain ⟨_, hM⟩ := Finset.mem_Icc.mp hmem
    obtain ⟨p, k, hp, _, rfl⟩ :=
      (isPrimePow_nat_iff m).mp (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hΛ)
    have hpq : p ∣ q := by
      by_contra hpq
      exact hncop (Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpq))
    have hkL : k ≤ Nat.log 2 M :=
      Nat.le_log_of_pow_le (by norm_num) ((Nat.pow_le_pow_left hp.two_le k).trans hM)
    exact Nat.mem_divisors.mpr
      ⟨(pow_dvd_pow_of_dvd hpq k).trans (pow_dvd_pow q hkL), (pow_pos hq _).ne'⟩
  calc ∑ m ∈ (Icc 1 M).filter (fun m => ¬ m.Coprime q), ArithmeticFunction.vonMangoldt m
      = ∑ m ∈ ((Icc 1 M).filter (fun m => ¬ m.Coprime q)).filter
          (fun m => ArithmeticFunction.vonMangoldt m ≠ 0),
          ArithmeticFunction.vonMangoldt m := (Finset.sum_filter_ne_zero _).symm
    _ ≤ ∑ m ∈ (q ^ Nat.log 2 M).divisors, ArithmeticFunction.vonMangoldt m :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun m hm => by
            obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hm
            exact hsub m h1 h2)
          (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ = Real.log ((q ^ Nat.log 2 M : ℕ) : ℝ) := ArithmeticFunction.vonMangoldt_sum
    _ = (Nat.log 2 M : ℝ) * Real.log q := by
        rw [Nat.cast_pow, Real.log_pow]

lemma natLog_two_mul_log_two_le (M : ℕ) (hM : 0 < M) :
    (Nat.log 2 M : ℝ) * Real.log 2 ≤ Real.log M := by
  have h : ((2 : ℝ)) ^ (Nat.log 2 M) ≤ (M : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 hM.ne'
  calc (Nat.log 2 M : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (Nat.log 2 M)) :=
        (Real.log_pow _ _).symm
    _ ≤ Real.log M := Real.log_le_log (by positivity) h

lemma norm_noncoprime_part_le (q : ℕ) (hq : 0 < q) (M : ℕ) (θ : ℝ) :
    ‖∑ n ∈ (Icc 1 M).filter (fun n => ¬ n.Coprime q), vM n * e ((n : ℝ) * θ)‖ ≤
      (Nat.log 2 M : ℝ) * Real.log q := by
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (le_of_eq ?_) (vonMangoldt_noncoprime_le q M hq)
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [norm_mul, norm_e, mul_one]
  unfold vM
  rw [Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]

lemma norm_muOverPhi_le_one (q : ℕ) (hq : 0 < q) : ‖muOverPhi q‖ ≤ 1 := by
  unfold muOverPhi
  rw [norm_div, Complex.norm_intCast, Complex.norm_natCast]
  have h1 : |((ArithmeticFunction.moebius q : ℤ) : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := q)
  have h2 : (1 : ℝ) ≤ (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hq
  rw [div_le_one (by linarith)]
  linarith

/-! ## Assembly -/

/-- The uniform bound for von Mangoldt character sums at integer endpoints, as supplied by the
Riemann hypothesis for Dirichlet L-functions
(`GoldbachBridge.GRHTransfer.vonMangoldt_character_bound`). -/
def CharSumBound (K : ℝ) : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (M : ℕ), 2 ≤ M →
    ‖(∑ n ∈ Icc 1 M, vM n * χ (n : ZMod q)) - (if χ = 1 then (((M : ℝ)) : ℂ) else 0)‖ ≤
      K * Real.sqrt M * Real.log (2 * q * M) ^ 2

/-- Expansion of the sum of `Λ(n) F(n)` over `n` coprime to `q` in centred character sums. -/
theorem coprime_sum_identity {q : ℕ} [NeZero q] (F : ZMod q → ℂ) (M : ℕ) :
    ∑ χ : DirichletCharacter ℂ q, gcoef F χ *
        ((∑ n ∈ Icc 1 M, vM n * χ (n : ZMod q)) -
          (if χ = 1 then (((M : ℝ)) : ℂ) else 0)) =
      (q.totient : ℂ) *
          (∑ n ∈ (Icc 1 M).filter (fun n => n.Coprime q), vM n * F (n : ZMod q)) -
        (∑ y : (ZMod q)ˣ, F (y : ZMod q)) * (M : ℂ) := by
  have hA : ∑ χ : DirichletCharacter ℂ q,
      gcoef F χ * (∑ n ∈ Icc 1 M, vM n * χ (n : ZMod q)) =
      (q.totient : ℂ) *
        ∑ n ∈ (Icc 1 M).filter (fun n => n.Coprime q), vM n * F (n : ZMod q) := by
    calc ∑ χ : DirichletCharacter ℂ q, gcoef F χ * (∑ n ∈ Icc 1 M, vM n * χ (n : ZMod q))
        = ∑ χ : DirichletCharacter ℂ q, ∑ n ∈ Icc 1 M,
            vM n * (χ (n : ZMod q) * gcoef F χ) := by
          refine Finset.sum_congr rfl fun χ _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun n _ => by ring
      _ = ∑ n ∈ Icc 1 M, vM n *
            ∑ χ : DirichletCharacter ℂ q, χ (n : ZMod q) * gcoef F χ := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun n _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ n ∈ Icc 1 M,
            if n.Coprime q then (q.totient : ℂ) * (vM n * F (n : ZMod q)) else 0 := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [sum_char_natCast_mul_gcoef]
          split_ifs
          · ring
          · rw [mul_zero]
      _ = (q.totient : ℂ) *
            ∑ n ∈ (Icc 1 M).filter (fun n => n.Coprime q), vM n * F (n : ZMod q) := by
          rw [← Finset.sum_filter, Finset.mul_sum]
  have hB : ∑ χ : DirichletCharacter ℂ q,
      gcoef F χ * (if χ = 1 then (((M : ℝ)) : ℂ) else 0) =
      (∑ y : (ZMod q)ˣ, F (y : ZMod q)) * (M : ℂ) := by
    refine (Finset.sum_eq_single (1 : DirichletCharacter ℂ q) ?_ ?_).trans ?_
    · intro χ _ hχ
      rw [if_neg hχ, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
    · rw [if_pos rfl, Complex.ofReal_natCast]
      congr 1
      unfold gcoef
      exact Finset.sum_congr rfl fun y _ => by rw [MulChar.one_apply_coe, one_mul]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, hA, hB]

/-- Step (1): the part of the exponential sum over `n` coprime to `q`. -/
theorem coprime_part_bound {q : ℕ} [NeZero q] {a : ℕ} (ha : a.Coprime q) (M : ℕ) (E : ℝ)
    (hE : ∀ χ : DirichletCharacter ℂ q,
      ‖(∑ n ∈ Icc 1 M, vM n * χ (n : ZMod q)) -
        (if χ = 1 then (((M : ℝ)) : ℂ) else 0)‖ ≤ E) :
    ‖(∑ n ∈ (Icc 1 M).filter (fun n => n.Coprime q), vM n * e ((n : ℝ) * ((a : ℝ) / q))) -
        muOverPhi q * (M : ℂ)‖ ≤ Real.sqrt q.totient * E := by
  have hφ : 0 < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hφC : (q.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime a q).mpr ha
  have hram : ∑ y : (ZMod q)ˣ, ZMod.stdAddChar ((a : ZMod q) * (y : ZMod q)) =
      ((ArithmeticFunction.moebius q : ℤ) : ℂ) := by
    rw [← hu]
    exact sum_units_stdAddChar_mul q u
  have hid := coprime_sum_identity (fun x : ZMod q => ZMod.stdAddChar ((a : ZMod q) * x)) M
  have hbound := norm_sum_gcoef_mul_le (fun x : ZMod q => ZMod.stdAddChar ((a : ZMod q) * x))
    (fun z => (norm_stdAddChar q _).le) _ E hE
  rw [hid] at hbound
  simp only [hram, stdAddChar_mul_natCast] at hbound
  have hkey : ∀ S : ℂ, S - muOverPhi q * (M : ℂ) =
      ((q.totient : ℂ))⁻¹ * ((q.totient : ℂ) * S -
        ((ArithmeticFunction.moebius q : ℤ) : ℂ) * (M : ℂ)) := by
    intro S
    rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hφC, one_mul]
    unfold muOverPhi
    ring
  rw [hkey, norm_mul, norm_inv, Complex.norm_natCast]
  calc (q.totient : ℝ)⁻¹ * ‖(q.totient : ℂ) *
        (∑ n ∈ (Icc 1 M).filter (fun n => n.Coprime q),
          vM n * e ((n : ℝ) * ((a : ℝ) / q))) -
        ((ArithmeticFunction.moebius q : ℤ) : ℂ) * (M : ℂ)‖
      ≤ (q.totient : ℝ)⁻¹ * ((q.totient : ℝ) * Real.sqrt q.totient * E) :=
        mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hφ.le)
    _ = Real.sqrt q.totient * E := by
        field_simp

/-- Steps (1) and (2): every partial sum of `Λ(m) e(am/q) − μ(q)/φ(q)` up to `N` is
`≤ (K + 2) √(qN) log²(2qN)`. -/
theorem partial_sum_bound {K : ℝ} (hK : 0 < K) (hχ : CharSumBound K) (q a : ℕ) (hq : 0 < q)
    (ha : a.Coprime q) (N : ℕ) (hN : 2 ≤ N) (M : ℕ) (hM : M ≤ N) :
    ‖∑ m ∈ Icc 1 M, (vM m * e ((m : ℝ) * ((a : ℝ) / q)) - muOverPhi q)‖ ≤
      (K + 2) * Real.sqrt ((q : ℝ) * N) * Real.log (2 * q * N) ^ 2 := by
  have : NeZero q := ⟨hq.ne'⟩
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    norm_num at this ⊢
    linarith
  have hqN4 : (4 : ℝ) ≤ 2 * q * N := by nlinarith
  have hL1 : 1 ≤ Real.log (2 * q * N) := by
    have h4 : Real.log 4 ≤ Real.log (2 * q * N) := Real.log_le_log (by norm_num) hqN4
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    linarith
  have hL0 : 0 ≤ Real.log (2 * q * N) := by linarith
  have hsqrt1 : 1 ≤ Real.sqrt ((q : ℝ) * N) := by
    rw [Real.one_le_sqrt]
    nlinarith
  have hLsq1 : 1 ≤ Real.log (2 * q * N) ^ 2 := one_le_pow₀ hL1
  have hB1 : 1 ≤ (K + 2) * Real.sqrt ((q : ℝ) * N) * Real.log (2 * q * N) ^ 2 := by
    have h1 : (1 : ℝ) ≤ (K + 2) * Real.sqrt ((q : ℝ) * N) := by nlinarith
    nlinarith
  rcases lt_or_ge M 2 with hM2 | hM2
  · interval_cases M
    · simp only [Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty, norm_zero]
      linarith
    · rw [Finset.Icc_self, Finset.sum_singleton]
      have hv : vM 1 = 0 := by
        unfold vM
        rw [ArithmeticFunction.vonMangoldt_apply_one, Complex.ofReal_zero]
      rw [hv, zero_mul, zero_sub, norm_neg]
      exact (norm_muOverPhi_le_one q hq).trans hB1
  · have hsplit : ∑ m ∈ Icc 1 M, (vM m * e ((m : ℝ) * ((a : ℝ) / q)) - muOverPhi q) =
        ((∑ n ∈ (Icc 1 M).filter (fun n => n.Coprime q),
            vM n * e ((n : ℝ) * ((a : ℝ) / q))) - muOverPhi q * (M : ℂ)) +
          ∑ n ∈ (Icc 1 M).filter (fun n => ¬ n.Coprime q),
            vM n * e ((n : ℝ) * ((a : ℝ) / q)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
        ← Finset.sum_filter_add_sum_filter_not (Icc 1 M) (fun n => n.Coprime q),
        Nat.add_sub_cancel]
      ring
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    have h1 := coprime_part_bound ha M (K * Real.sqrt M * Real.log (2 * q * M) ^ 2)
      (fun χ => hχ q χ M hM2)
    have h2 := norm_noncoprime_part_le q hq M ((a : ℝ) / q)
    have hMN : (M : ℝ) ≤ N := by exact_mod_cast hM
    have hM2' : (2 : ℝ) ≤ M := by exact_mod_cast hM2
    have hφq : Real.sqrt (q.totient : ℝ) ≤ Real.sqrt q :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.totient_le q)
    have hsM : Real.sqrt (M : ℝ) ≤ Real.sqrt N := Real.sqrt_le_sqrt hMN
    have hqM : (2 : ℝ) * q * M ≤ 2 * q * N := by nlinarith
    have hlogM : Real.log (2 * q * M) ≤ Real.log (2 * q * N) :=
      Real.log_le_log (by positivity) hqM
    have hlogM0 : 0 ≤ Real.log (2 * q * M) := Real.log_nonneg (by nlinarith)
    have hlogsq : Real.log (2 * q * M) ^ 2 ≤ Real.log (2 * q * N) ^ 2 :=
      pow_le_pow_left₀ hlogM0 hlogM 2
    have hA : Real.sqrt q.totient * (K * Real.sqrt M * Real.log (2 * q * M) ^ 2) ≤
        K * Real.sqrt ((q : ℝ) * N) * Real.log (2 * q * N) ^ 2 := by
      rw [Real.sqrt_mul (by positivity) (N : ℝ)]
      calc Real.sqrt q.totient * (K * Real.sqrt M * Real.log (2 * q * M) ^ 2)
          ≤ Real.sqrt q * (K * Real.sqrt N * Real.log (2 * q * N) ^ 2) := by
            gcongr
        _ = K * (Real.sqrt q * Real.sqrt N) * Real.log (2 * q * N) ^ 2 := by ring
    have hBnc : (Nat.log 2 M : ℝ) * Real.log q ≤ 2 * Real.log (2 * q * N) ^ 2 := by
      have h3 := natLog_two_mul_log_two_le M (by omega)
      have hlogMN : Real.log M ≤ Real.log (2 * q * N) :=
        Real.log_le_log (by positivity) (by nlinarith)
      have hlogq : Real.log q ≤ Real.log (2 * q * N) :=
        Real.log_le_log (by positivity) (by nlinarith)
      have hlogq0 : 0 ≤ Real.log q := Real.log_nonneg hq1
      have hn0 : (0 : ℝ) ≤ Nat.log 2 M := Nat.cast_nonneg _
      have hnl : (Nat.log 2 M : ℝ) ≤ 2 * Real.log (2 * q * N) := by nlinarith
      calc (Nat.log 2 M : ℝ) * Real.log q
          ≤ (2 * Real.log (2 * q * N)) * Real.log (2 * q * N) :=
            mul_le_mul hnl hlogq hlogq0 (by linarith)
        _ = 2 * Real.log (2 * q * N) ^ 2 := by ring
    have hfin : 2 * Real.log (2 * q * N) ^ 2 ≤
        2 * Real.sqrt ((q : ℝ) * N) * Real.log (2 * q * N) ^ 2 := by
      have := mul_le_mul_of_nonneg_right hsqrt1
        (by positivity : (0 : ℝ) ≤ 2 * Real.log (2 * q * N) ^ 2)
      linarith
    calc ‖(∑ n ∈ (Icc 1 M).filter (fun n => n.Coprime q),
            vM n * e ((n : ℝ) * ((a : ℝ) / q))) - muOverPhi q * (M : ℂ)‖ +
          ‖∑ n ∈ (Icc 1 M).filter (fun n => ¬ n.Coprime q),
            vM n * e ((n : ℝ) * ((a : ℝ) / q))‖
        ≤ Real.sqrt q.totient * (K * Real.sqrt M * Real.log (2 * q * M) ^ 2) +
          (Nat.log 2 M : ℝ) * Real.log q := add_le_add h1 h2
      _ ≤ K * Real.sqrt ((q : ℝ) * N) * Real.log (2 * q * N) ^ 2 +
          2 * Real.sqrt ((q : ℝ) * N) * Real.log (2 * q * N) ^ 2 :=
          add_le_add hA (hBnc.trans hfin)
      _ = (K + 2) * Real.sqrt ((q : ℝ) * N) * Real.log (2 * q * N) ^ 2 := by ring

/-- The major-arc bound for `Λ` from the uniform character-sum bound. -/
theorem majorArcBound_of_charSumBound {K : ℝ} (hK : 0 < K) (hχ : CharSumBound K) :
    MajorArcBound := by
  refine ⟨2 * Real.pi * (K + 2), by positivity, ?_⟩
  intro q a N β hq ha hN
  have hrew : expSum vM N ((a : ℝ) / q + β) - muOverPhi q * expSum (fun _ => 1) N β =
      ∑ m ∈ Icc 1 N, (vM m * e ((m : ℝ) * ((a : ℝ) / q)) - muOverPhi q) *
        e ((m : ℝ) * β) := by
    unfold expSum
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hadd : (m : ℝ) * ((a : ℝ) / q + β) = (m : ℝ) * ((a : ℝ) / q) + (m : ℝ) * β := by
      ring
    rw [hadd, e_add]
    ring
  rw [hrew]
  have hBnn : 0 ≤ (K + 2) * Real.sqrt ((q : ℝ) * N) * Real.log (2 * q * N) ^ 2 := by
    positivity
  have habel := abel_bound (fun m => vM m * e ((m : ℝ) * ((a : ℝ) / q)) - muOverPhi q) N β
    ((K + 2) * Real.sqrt ((q : ℝ) * N) * Real.log (2 * q * N) ^ 2)
    (fun M hM => partial_sum_bound hK hχ q a hq ha N hN M hM)
  have hpi : (1 : ℝ) + 2 * Real.pi * N * |β| ≤ 2 * Real.pi * (1 + N * |β|) := by
    have := Real.pi_gt_three
    nlinarith [abs_nonneg β, Nat.cast_nonneg (α := ℝ) N]
  calc ‖∑ m ∈ Icc 1 N, (vM m * e ((m : ℝ) * ((a : ℝ) / q)) - muOverPhi q) *
        e ((m : ℝ) * β)‖
      ≤ (1 + 2 * Real.pi * N * |β|) *
          ((K + 2) * Real.sqrt ((q : ℝ) * N) * Real.log (2 * q * N) ^ 2) := habel
    _ ≤ (2 * Real.pi * (1 + N * |β|)) *
          ((K + 2) * Real.sqrt ((q : ℝ) * N) * Real.log (2 * q * N) ^ 2) :=
        mul_le_mul_of_nonneg_right hpi hBnn
    _ = 2 * Real.pi * (K + 2) * (1 + (N : ℝ) * |β|) * Real.sqrt ((q : ℝ) * N) *
          Real.log (2 * q * N) ^ 2 := by ring

end Goldbach
