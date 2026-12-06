import Mathlib

/-!
# Goldbach.ACInput, part 1: the elementary steps of the additive-combinatorial deduction

Everything needed to pass from

* a subset `B ⊆ A` with `|A| ≤ K^{c₁} |B|` and `|B - B| ≤ K^{c₁} |B|`
  (the output of Balog–Szemerédi–Gowers), and
* an arithmetic progression `{a₀ + d j : j < H}` inside `2B - 2B` with
  `log |B| ≤ E (1 + log H)`, `E = C (1 + log K^{c₁})^C`
  (the output of a quasi-polynomial Bogolyubov–Ruzsa theorem),

to a translate `{z + d j : j < H}` containing at least `H / K^c` elements of `A`, with
`log |A| ≤ c (1 + log K)^c (1 + log H)`.  This is `Goldbach.ACInput.core`.

* `card_three_sub_two_le`: Plünnecke–Ruzsa (from Mathlib), `|3B - 2B| ≤ D⁵ |B|`.
* `sum_card_ge`, `exists_dense_translate`: the covering (double counting) argument.
* `exists_long_centered_side`, `exists_long_side`: the longest side of a proper generalized
  arithmetic progression (symmetric, respectively with an arbitrary base point);
  `exists_translate_of_homogeneous`: `{j d : |j| ≤ L}` as `{a₀ + d' j : j < 2 L + 1}`.
* `acConst`, `log_le_of_size`, `log_card_bound`, `rpow_pow_five_le`: the bookkeeping of
  constants.

Mathlib only.
-/

namespace Goldbach.ACInput

open Finset
open scoped Pointwise

/-! ## Plünnecke–Ruzsa -/

/-- Plünnecke–Ruzsa (Mathlib's `Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub` with
`A = B`, `m = 3`, `n = 2`): if `|B - B| ≤ D |B|` then `|3B - 2B| ≤ D⁵ |B|`. -/
theorem card_three_sub_two_le {B : Finset ℤ} (hB : B.Nonempty) {D : ℝ}
    (hD : ((B - B).card : ℝ) ≤ D * (B.card : ℝ)) :
    (((B + B + B) - (B + B)).card : ℝ) ≤ D ^ 5 * (B.card : ℝ) := by
  have h := Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub hB B 3 2
  rw [three'_nsmul, two_nsmul] at h
  have hBpos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast hB.card_pos
  have h2 : (((B + B + B) - (B + B)).card : ℝ) ≤
      (((B - B).card : ℝ) / (B.card : ℝ)) ^ 5 * (B.card : ℝ) := by
    have h1 := NNRat.cast_mono (K := ℝ) h
    push_cast at h1
    exact h1
  have hq : ((B - B).card : ℝ) / (B.card : ℝ) ≤ D := by
    rw [div_le_iff₀ hBpos]; exact hD
  have hq0 : 0 ≤ ((B - B).card : ℝ) / (B.card : ℝ) := by positivity
  exact h2.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq0 hq 5) hBpos.le)

/-! ## Covering -/

/-- Double counting: if every `b - (a₀ + d j)`, `b ∈ B`, `j < H`, lies in `T`, then the
translates `t + a₀ + d·[0, H)`, `t ∈ T`, contain `H · |B|` elements of `B` in total. -/
theorem sum_card_ge {B T : Finset ℤ} {a₀ d : ℤ} {H : ℕ}
    (hT : ∀ j : ℕ, j < H → ∀ b ∈ B, b - (a₀ + d * (j : ℤ)) ∈ T) :
    H * B.card ≤
      ∑ t ∈ T, ((range H).filter (fun j : ℕ => t + a₀ + d * (j : ℤ) ∈ B)).card := by
  calc H * B.card = ∑ _j ∈ range H, B.card := by simp
    _ ≤ ∑ j ∈ range H, (T.filter (fun t : ℤ => t + a₀ + d * (j : ℤ) ∈ B)).card := by
        refine Finset.sum_le_sum fun j hj => ?_
        refine Finset.card_le_card_of_injOn (fun b : ℤ => b - (a₀ + d * (j : ℤ))) ?_ ?_
        · intro b hb
          have hb' : b ∈ B := hb
          have h1 : b - (a₀ + d * (j : ℤ)) ∈ T := hT j (Finset.mem_range.1 hj) b hb'
          have h2 : b - (a₀ + d * (j : ℤ)) + a₀ + d * (j : ℤ) ∈ B := by
            have e : b - (a₀ + d * (j : ℤ)) + a₀ + d * (j : ℤ) = b := by ring
            rw [e]; exact hb'
          exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨h1, h2⟩)
        · intro b₁ _ b₂ _ h
          simpa using h
    _ = ∑ t ∈ T, ((range H).filter (fun j : ℕ => t + a₀ + d * (j : ℤ) ∈ B)).card := by
        simp_rw [Finset.card_filter]
        exact Finset.sum_comm

/-- The covering step.  If the progression `{a₀ + d j : j < H}` lies in `2B - 2B` and
`|B - B| ≤ D |B|`, then some translate `{z + d j : j < H}` contains at least `H / D⁵` elements
of `B`. -/
theorem exists_dense_translate {B : Finset ℤ} (hB : B.Nonempty) {D : ℝ} (hD0 : 0 ≤ D)
    (hD : ((B - B).card : ℝ) ≤ D * (B.card : ℝ)) (a₀ d : ℤ) (H : ℕ)
    (hP : ∀ j : ℕ, j < H → a₀ + d * (j : ℤ) ∈ (B + B) - (B + B)) :
    ∃ z : ℤ, (H : ℝ) ≤
      D ^ 5 * (((range H).filter (fun j : ℕ => z + d * (j : ℤ) ∈ B)).card : ℝ) := by
  have hTne : ((B + B + B) - (B + B)).Nonempty := ((hB.add hB).add hB).sub (hB.add hB)
  have hTcard := card_three_sub_two_le hB hD
  have hmem : ∀ j : ℕ, j < H → ∀ b ∈ B,
      b - (a₀ + d * (j : ℤ)) ∈ (B + B + B) - (B + B) := by
    intro j hj b hb
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.mem_sub.1 (hP j hj)
    have e : b - (a₀ + d * (j : ℤ)) = (y + b) - x := by rw [← hxy]; ring
    rw [e]
    exact Finset.sub_mem_sub (Finset.add_mem_add hy hb) hx
  have hsum := sum_card_ge (B := B) (a₀ := a₀) (d := d) (H := H) hmem
  have hsumR : (H : ℝ) * (B.card : ℝ) ≤ ∑ t ∈ (B + B + B) - (B + B),
      (((range H).filter (fun j : ℕ => t + a₀ + d * (j : ℤ) ∈ B)).card : ℝ) := by
    exact_mod_cast hsum
  have hle : ∑ _t ∈ (B + B + B) - (B + B), (H : ℝ) ≤ ∑ t ∈ (B + B + B) - (B + B),
      D ^ 5 * (((range H).filter (fun j : ℕ => t + a₀ + d * (j : ℤ) ∈ B)).card : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    calc ((((B + B + B) - (B + B)).card : ℝ)) * (H : ℝ)
        ≤ (D ^ 5 * (B.card : ℝ)) * (H : ℝ) :=
          mul_le_mul_of_nonneg_right hTcard (Nat.cast_nonneg H)
      _ = D ^ 5 * ((H : ℝ) * (B.card : ℝ)) := by ring
      _ ≤ D ^ 5 * ∑ t ∈ (B + B + B) - (B + B),
            (((range H).filter (fun j : ℕ => t + a₀ + d * (j : ℤ) ∈ B)).card : ℝ) :=
          mul_le_mul_of_nonneg_left hsumR (pow_nonneg hD0 5)
  obtain ⟨t, -, ht⟩ := Finset.exists_le_of_sum_le hTne hle
  exact ⟨t + a₀, ht⟩

/-! ## The longest side of a proper symmetric generalized arithmetic progression -/

/-- The value of the linear form at a multiple of a coordinate vector. -/
theorem sum_single_mul_int {r : ℕ} (i₀ : Fin r) (j : ℤ) (v : Fin r → ℤ) :
    ∑ i, (Pi.single i₀ j : Fin r → ℤ) i * v i = j * v i₀ := by
  rw [Finset.sum_eq_single i₀]
  · simp
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
  · intro h
    exact absurd (Finset.mem_univ i₀) h

/-- A proper symmetric generalized arithmetic progression `{∑ ℓ_i v_i : |ℓ_i| ≤ L_i}` inside
`S` has a side `{j d : |j| ≤ L₀}` inside `S`, with `d ≠ 0` unless `L₀ = 0`, such that
`∏ (2 L_i + 1) ≤ (2 L₀ + 1) ^ r`. -/
theorem exists_long_centered_side {r : ℕ} {v : Fin r → ℤ} {L : Fin r → ℕ} {S : Finset ℤ}
    (hinj : Set.InjOn (fun ℓ : Fin r → ℤ => ∑ i, ℓ i * v i) {ℓ | ∀ i, |ℓ i| ≤ (L i : ℤ)})
    (hmem : ∀ ℓ : Fin r → ℤ, (∀ i, |ℓ i| ≤ (L i : ℤ)) → (∑ i, ℓ i * v i) ∈ S) :
    ∃ (d : ℤ) (L₀ : ℕ), (L₀ = 0 ∨ d ≠ 0) ∧ (∀ j : ℤ, |j| ≤ (L₀ : ℤ) → j * d ∈ S) ∧
      ∏ i, (2 * L i + 1) ≤ (2 * L₀ + 1) ^ r := by
  have hbox : ∀ (i₀ : Fin r) (j : ℤ), |j| ≤ (L i₀ : ℤ) →
      ∀ i, |(Pi.single i₀ j : Fin r → ℤ) i| ≤ (L i : ℤ) := by
    intro i₀ j hj i
    by_cases hi : i = i₀
    · subst hi
      simpa using hj
    · rw [Pi.single_eq_of_ne hi]
      simp
  by_cases hbig : ∃ i, 1 ≤ L i
  · obtain ⟨i₁, hi₁⟩ := hbig
    have : Nonempty (Fin r) := ⟨i₁⟩
    obtain ⟨i₀, hmax⟩ := Finite.exists_max L
    have hL1 : 1 ≤ L i₀ := hi₁.trans (hmax i₁)
    refine ⟨v i₀, L i₀, Or.inr ?_, ?_, ?_⟩
    · intro hv
      have h0 : (fun _ => 0 : Fin r → ℤ) ∈ {ℓ : Fin r → ℤ | ∀ i, |ℓ i| ≤ (L i : ℤ)} :=
        fun i => by simp
      have h1 : (Pi.single i₀ 1 : Fin r → ℤ) ∈ {ℓ : Fin r → ℤ | ∀ i, |ℓ i| ≤ (L i : ℤ)} :=
        hbox i₀ 1 (by rw [abs_one]; exact_mod_cast hL1)
      have himg : ∑ i, (fun _ => 0 : Fin r → ℤ) i * v i =
          ∑ i, (Pi.single i₀ 1 : Fin r → ℤ) i * v i := by
        rw [sum_single_mul_int]
        simp [hv]
      have heq := hinj h0 h1 himg
      have h01 := congrFun heq i₀
      simp at h01
    · intro j hj
      have h := hmem (Pi.single i₀ j) (hbox i₀ j hj)
      rwa [sum_single_mul_int] at h
    · have h := Finset.prod_le_pow_card Finset.univ (fun i => 2 * L i + 1) (2 * L i₀ + 1)
        (fun i _ => by
          have := hmax i
          show 2 * L i + 1 ≤ 2 * L i₀ + 1
          omega)
      simpa using h
  · have hzero : ∀ i, L i = 0 := fun i => by
      have h2 : ¬ 1 ≤ L i := fun h => hbig ⟨i, h⟩
      omega
    refine ⟨0, 0, Or.inl rfl, ?_, ?_⟩
    · intro j _
      have h := hmem (fun _ => 0) (fun i => by simp)
      simpa using h
    · have hprod1 : ∏ i, (2 * L i + 1) = 1 :=
        Finset.prod_eq_one (fun i _ => by simp [hzero i])
      rw [hprod1]
      simp

/-- A homogeneous progression `{j d : |j| ≤ L}` inside `S`, with `d ≠ 0` unless `L = 0`, is a
progression `{a₀ + d' j : j < 2 L + 1}` inside `S` with `d' ≠ 0`. -/
theorem exists_translate_of_homogeneous {S : Finset ℤ} {d : ℤ} {L : ℕ} (hLd : L = 0 ∨ d ≠ 0)
    (hmem : ∀ j : ℤ, |j| ≤ (L : ℤ) → j * d ∈ S) :
    ∃ a₀ d' : ℤ, d' ≠ 0 ∧ ∀ j : ℕ, j < 2 * L + 1 → a₀ + d' * (j : ℤ) ∈ S := by
  by_cases hd : d = 0
  · have hL : L = 0 := hLd.resolve_right (fun h => h hd)
    subst hL
    refine ⟨0, 1, one_ne_zero, ?_⟩
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    have h := hmem 0 (by simp)
    simpa using h
  · refine ⟨-(L : ℤ) * d, d, hd, ?_⟩
    intro j hj
    have h := hmem ((j : ℤ) - (L : ℤ)) (by rw [abs_le]; constructor <;> omega)
    have e : -(L : ℤ) * d + d * (j : ℤ) = ((j : ℤ) - (L : ℤ)) * d := by ring
    rw [e]
    exact h

/-! ## The longest side of a proper generalized arithmetic progression with a base point -/

/-- The value of the linear form at a multiple of a coordinate vector. -/
theorem sum_single_mul {r : ℕ} (i₀ : Fin r) (j : ℕ) (v : Fin r → ℤ) :
    ∑ i, (((Pi.single i₀ j : Fin r → ℕ) i : ℕ) : ℤ) * v i = (j : ℤ) * v i₀ := by
  rw [Finset.sum_eq_single i₀]
  · simp
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
  · intro h
    exact absurd (Finset.mem_univ i₀) h

/-- If a positive real number is at most `∏ N_i`, then every `N_i` is positive. -/
theorem sides_pos {r : ℕ} {N : Fin r → ℕ} {x : ℝ} (hx : 0 < x)
    (hsize : x ≤ ∏ i, ((N i : ℕ) : ℝ)) : ∀ i, 0 < N i := by
  intro i
  rcases Nat.eq_zero_or_pos (N i) with h0 | h0
  · exfalso
    have hz : ∏ i, ((N i : ℕ) : ℝ) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h0])
    rw [hz] at hsize
    exact absurd hsize (not_le.2 hx)
  · exact h0

/-- A proper generalized arithmetic progression `{a + ∑ ℓ_i v_i : ℓ_i < N_i}` inside `S`, all of
whose sides are nonempty, has a side `{a + d j : j < H}` inside `S` with `d ≠ 0` and
`∏ N_i ≤ H ^ r`. -/
theorem exists_long_side {r : ℕ} {a : ℤ} {v : Fin r → ℤ} {N : Fin r → ℕ} {S : Finset ℤ}
    (hinj : Set.InjOn (fun ℓ : Fin r → ℕ => a + ∑ i, (ℓ i : ℤ) * v i) {ℓ | ∀ i, ℓ i < N i})
    (hmem : ∀ ℓ : Fin r → ℕ, (∀ i, ℓ i < N i) → a + ∑ i, (ℓ i : ℤ) * v i ∈ S)
    (hpos : ∀ i, 0 < N i) :
    ∃ (d : ℤ) (H : ℕ), d ≠ 0 ∧ 1 ≤ H ∧ (∀ j : ℕ, j < H → a + d * (j : ℤ) ∈ S) ∧
      ∏ i, N i ≤ H ^ r := by
  have hbox : ∀ (i₀ : Fin r) (j : ℕ), j < N i₀ →
      ∀ i, (Pi.single i₀ j : Fin r → ℕ) i < N i := by
    intro i₀ j hj i
    by_cases hi : i = i₀
    · subst hi
      simpa using hj
    · rw [Pi.single_eq_of_ne hi]
      exact hpos i
  by_cases hbig : ∃ i, 2 ≤ N i
  · obtain ⟨i₁, hi₁⟩ := hbig
    have : Nonempty (Fin r) := ⟨i₁⟩
    obtain ⟨i₀, hmax⟩ := Finite.exists_max N
    have hH2 : 2 ≤ N i₀ := hi₁.trans (hmax i₁)
    refine ⟨v i₀, N i₀, ?_, hpos i₀, ?_, ?_⟩
    · intro hv
      have h0 : (fun _ => 0 : Fin r → ℕ) ∈ {ℓ : Fin r → ℕ | ∀ i, ℓ i < N i} :=
        fun i => hpos i
      have h1 : (Pi.single i₀ 1 : Fin r → ℕ) ∈ {ℓ : Fin r → ℕ | ∀ i, ℓ i < N i} :=
        hbox i₀ 1 (by omega)
      have himg : a + ∑ i, (((fun _ => 0 : Fin r → ℕ) i : ℕ) : ℤ) * v i =
          a + ∑ i, (((Pi.single i₀ 1 : Fin r → ℕ) i : ℕ) : ℤ) * v i := by
        rw [sum_single_mul]
        simp [hv]
      have heq := hinj h0 h1 himg
      have h01 := congrFun heq i₀
      simp at h01
    · intro j hj
      have h := hmem (Pi.single i₀ j) (hbox i₀ j hj)
      rw [sum_single_mul, mul_comm] at h
      exact h
    · simpa using Finset.prod_le_pow_card Finset.univ N (N i₀) (fun i _ => hmax i)
  · have hone : ∀ i, N i = 1 := fun i => by
      have h1 := hpos i
      have h2 : ¬ 2 ≤ N i := fun h => hbig ⟨i, h⟩
      omega
    refine ⟨1, 1, one_ne_zero, le_refl 1, ?_, ?_⟩
    · intro j hj
      have hj0 : j = 0 := by omega
      subst hj0
      have h := hmem (fun _ => 0) (fun i => hpos i)
      simpa using h
    · rw [one_pow]
      exact le_of_eq (Finset.prod_eq_one (fun i _ => hone i))

/-! ## Constants -/

/-- The constant of `DenseProgressionFromEnergy` obtained from the Balog–Szemerédi–Gowers
constant `c₁` and the Bogolyubov–Ruzsa constant `C`. -/
noncomputable def acConst (c₁ C : ℝ) : ℝ := 5 * c₁ + C + C * c₁ ^ C

theorem acConst_ge {c₁ C : ℝ} (hc₁ : 1 ≤ c₁) (hC : 1 ≤ C) :
    1 ≤ acConst c₁ C ∧ C ≤ acConst c₁ C ∧ c₁ * 5 ≤ acConst c₁ C := by
  have hW0 : 0 ≤ c₁ ^ C := Real.rpow_nonneg (by linarith) C
  have hCW : 0 ≤ C * c₁ ^ C := mul_nonneg (by linarith) hW0
  unfold acConst
  exact ⟨by linarith, by linarith, by linarith⟩

/-- `C (1 + log K^{c₁})^C ≤ C c₁^C (1 + log K)^C`. -/
theorem sanders_exponent_le {c₁ C K : ℝ} (hc₁ : 1 ≤ c₁) (hC : 1 ≤ C) (hK : 1 ≤ K) :
    C * (1 + Real.log (K ^ c₁)) ^ C ≤ C * (c₁ ^ C * (1 + Real.log K) ^ C) := by
  have hK0 : 0 < K := by linarith
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK
  have hc0 : 0 ≤ c₁ := by linarith
  rw [Real.log_rpow hK0]
  have hbase : 1 + c₁ * Real.log K ≤ c₁ * (1 + Real.log K) := by nlinarith
  have hbase0 : 0 ≤ 1 + c₁ * Real.log K := by nlinarith [mul_nonneg hc0 hlogK]
  have h := Real.rpow_le_rpow hbase0 hbase (by linarith : (0 : ℝ) ≤ C)
  rw [Real.mul_rpow hc0 (by linarith : (0 : ℝ) ≤ 1 + Real.log K)] at h
  exact mul_le_mul_of_nonneg_left h (by linarith)

/-- From rank and volume to the logarithmic clause: if `b e^{-E} ≤ H^r` and `r ≤ E`, then
`log b ≤ E (1 + log H)`. -/
theorem log_le_of_size {b H r : ℕ} {E : ℝ} (hb : 0 < b) (hH : 1 ≤ H)
    (hr : (r : ℝ) ≤ E) (hsize : (b : ℝ) * Real.exp (-E) ≤ (H : ℝ) ^ r) :
    Real.log (b : ℝ) ≤ E * (1 + Real.log (H : ℝ)) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hlogH : 0 ≤ Real.log (H : ℝ) := Real.log_nonneg hH'
  have h := Real.log_le_log (mul_pos hb' (Real.exp_pos _)) hsize
  rw [Real.log_mul hb'.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_pow] at h
  have h3 : (r : ℝ) * Real.log (H : ℝ) ≤ E * Real.log (H : ℝ) :=
    mul_le_mul_of_nonneg_right hr hlogH
  linarith

/-- The logarithmic clause.  `a = |A|`, `b = |B|`, `H` the length of the progression. -/
theorem log_card_bound {c₁ C K : ℝ} (hc₁ : 1 ≤ c₁) (hC : 1 ≤ C) (hK : 1 ≤ K)
    {a b H : ℕ} (ha : 0 < a) (hb : 0 < b) (hH : 1 ≤ H)
    (hab : (a : ℝ) ≤ K ^ c₁ * (b : ℝ))
    (hlogb : Real.log (b : ℝ) ≤
      C * (1 + Real.log (K ^ c₁)) ^ C * (1 + Real.log (H : ℝ))) :
    Real.log (a : ℝ) ≤
      acConst c₁ C * (1 + Real.log K) ^ acConst c₁ C * (1 + Real.log (H : ℝ)) := by
  obtain ⟨hc1, hcC, -⟩ := acConst_ge hc₁ hC
  have hK0 : 0 < K := by linarith
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hlogH : 0 ≤ Real.log (H : ℝ) := Real.log_nonneg hH'
  have hc0 : 0 ≤ c₁ := by linarith
  have hC0 : 0 ≤ C := by linarith
  have hW0 : 0 ≤ c₁ ^ C := Real.rpow_nonneg hc0 C
  have hΛ1 : 1 ≤ 1 + Real.log K := by linarith
  have hE_le := sanders_exponent_le hc₁ hC hK
  generalize C * (1 + Real.log (K ^ c₁)) ^ C = E at hlogb hE_le
  -- `log a ≤ c₁ log K + log b`
  have h1 : Real.log (a : ℝ) ≤ c₁ * Real.log K + Real.log (b : ℝ) := by
    have h := Real.log_le_log ha' hab
    rwa [Real.log_mul (Real.rpow_pos_of_pos hK0 c₁).ne' hb'.ne', Real.log_rpow hK0] at h
  -- powers of `1 + log K`
  have hP1 : 1 + Real.log K ≤ (1 + Real.log K) ^ acConst c₁ C := by
    have h := Real.rpow_le_rpow_of_exponent_le hΛ1 hc1
    rwa [Real.rpow_one] at h
  have hQP : (1 + Real.log K) ^ C ≤ (1 + Real.log K) ^ acConst c₁ C :=
    Real.rpow_le_rpow_of_exponent_le hΛ1 hcC
  have hP0 : 0 ≤ (1 + Real.log K) ^ acConst c₁ C := by linarith
  have hEP : E ≤ C * (c₁ ^ C * (1 + Real.log K) ^ acConst c₁ C) :=
    hE_le.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hQP hW0) hC0)
  have hsplit : ∀ P : ℝ,
      acConst c₁ C * P = c₁ * P + C * (c₁ ^ C * P) + (4 * c₁ + C) * P := by
    intro P
    unfold acConst
    ring
  have hmain : c₁ * (1 + Real.log K) + E ≤
      acConst c₁ C * (1 + Real.log K) ^ acConst c₁ C := by
    have h5 : c₁ * (1 + Real.log K) ≤ c₁ * (1 + Real.log K) ^ acConst c₁ C :=
      mul_le_mul_of_nonneg_left hP1 hc0
    have h7 : 0 ≤ (4 * c₁ + C) * (1 + Real.log K) ^ acConst c₁ C :=
      mul_nonneg (by linarith) hP0
    rw [hsplit]
    linarith
  have h4 : 0 ≤ c₁ * (1 + Real.log K) * Real.log (H : ℝ) :=
    mul_nonneg (mul_nonneg hc0 (by linarith)) hlogH
  have hX : Real.log (a : ℝ) ≤
      (c₁ * (1 + Real.log K) + E) * (1 + Real.log (H : ℝ)) := by
    nlinarith [h1, hlogb, h4, hc0]
  exact hX.trans (mul_le_mul_of_nonneg_right hmain (by linarith))

/-- `(K^{c₁})⁵ ≤ K^c`. -/
theorem rpow_pow_five_le {c₁ C K : ℝ} (hc₁ : 1 ≤ c₁) (hC : 1 ≤ C) (hK : 1 ≤ K) :
    (K ^ c₁) ^ 5 ≤ K ^ acConst c₁ C := by
  have hK0 : 0 ≤ K := by linarith
  have h : (K ^ c₁) ^ (5 : ℕ) = K ^ (c₁ * 5) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hK0]
    norm_num
  rw [h]
  exact Real.rpow_le_rpow_of_exponent_le hK (acConst_ge hc₁ hC).2.2

/-! ## The deduction -/

/-- The deduction, once the two published theorems have been applied: `B ⊆ A` is the
Balog–Szemerédi–Gowers subset, and `{a₀ + d j : j < H}` is an arithmetic progression inside
`2B - 2B` with `log |B| ≤ E (1 + log H)`, `E = C (1 + log K^{c₁})^C`.  Then
`log |A| ≤ c (1 + log K)^c (1 + log H)`, and some translate `{z + d j : j < H}` contains at
least `H / K^c` elements of `A`, where `c = acConst c₁ C`. -/
theorem core {c₁ C K : ℝ} (hc₁ : 1 ≤ c₁) (hC : 1 ≤ C) (hK : 1 ≤ K) {A B : Finset ℤ}
    (hA : A.Nonempty) (hBA : B ⊆ A) (hB : B.Nonempty)
    (hAB : (A.card : ℝ) ≤ K ^ c₁ * (B.card : ℝ))
    (hBB : ((B - B).card : ℝ) ≤ K ^ c₁ * (B.card : ℝ))
    {a₀ d : ℤ} {H : ℕ} (hH : 1 ≤ H)
    (hside : ∀ j : ℕ, j < H → a₀ + d * (j : ℤ) ∈ (B + B) - (B + B))
    (hlogB : Real.log (B.card : ℝ) ≤
      C * (1 + Real.log (K ^ c₁)) ^ C * (1 + Real.log (H : ℝ))) :
    Real.log (A.card : ℝ) ≤
        acConst c₁ C * (1 + Real.log K) ^ acConst c₁ C * (1 + Real.log (H : ℝ)) ∧
      ∃ z : ℤ, (H : ℝ) ≤ K ^ acConst c₁ C *
        (((range H).filter (fun j : ℕ => z + d * (j : ℤ) ∈ A)).card : ℝ) := by
  have hK0 : 0 < K := by linarith
  refine ⟨log_card_bound hc₁ hC hK (Finset.card_pos.2 hA) hB.card_pos hH hAB hlogB, ?_⟩
  obtain ⟨z, hz⟩ :=
    exists_dense_translate hB (Real.rpow_nonneg hK0.le c₁) hBB a₀ d H hside
  refine ⟨z, hz.trans (mul_le_mul (rpow_pow_five_le hc₁ hC hK) ?_ (Nat.cast_nonneg _)
    (Real.rpow_nonneg hK0.le _))⟩
  refine Nat.cast_le.2 (Finset.card_le_card ?_)
  intro j hj
  rw [Finset.mem_filter] at hj ⊢
  exact ⟨hj.1, hBA hj.2⟩

end Goldbach.ACInput
