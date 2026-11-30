import Mathlib

/-!
# `Conjectures.Cuts.Taskeb522695e4342f5b182f83f6`

Premise 1/2 of a cut of `L-goldbach-cut-c57899ac2ab86a58ab57cac9` (route `minor-truncation`,
program `correlation`).

The statement asks for a constant `x4 > 0` and a threshold `x5` such that for every even
`x6 ≥ x5` the number of integers `n ≤ x6` that are a sum of six powers of two of the form
`2 ^ (a + 1)` and that satisfy `n ≤ x6 ^ x1` is at least `x4 * (log x6) ^ 6`.

Route (adapted from the earlier attempt of worker w102 on this lemma): the six exponents are
chosen from six *disjoint blocks* of `M` consecutive slots, so distinct exponent tuples give
distinct sums of distinct powers of two (uniqueness of binary expansion, via
`Finset.equivBitIndices`), and there are `M ^ 6` such tuples.  With
`M = ⌊x1 * log x6 / (12 * log 2)⌋` the sum is at most `6 * 2 ^ (6 * M) ≤ x6 ^ x1`, and
`M ^ 6 ≥ (x1 * log x6 / (24 * log 2)) ^ 6`.

Self-contained: Mathlib only.
-/

namespace Conjectures.Cuts.Taskeb522695e4342f5b182f83f6_aux

/-- The `i`-th exponent, taken from the `i`-th block of `M` consecutive slots. -/
def ex (M : ℕ) (t : Fin 6 → Fin M) (i : Fin 6) : ℕ := (t i).val + i.val * M

/-- The represented number: a sum of six powers of two of the form `2 ^ (a + 1)`. -/
def phi (M : ℕ) (t : Fin 6 → Fin M) : ℕ := ∑ i : Fin 6, 2 ^ (ex M t i + 1)

/-- Exponents from different blocks are different, and equal exponents come from equal blocks. -/
lemma ex_eq (M : ℕ) (t t' : Fin 6 → Fin M) (i j : Fin 6) (h : ex M t i = ex M t' j) : i = j := by
  unfold ex at h
  have hi := (t i).isLt
  have hj := (t' j).isLt
  have hij : i.val = j.val := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have h2 : i.val * M + M ≤ j.val * M := by
        have h1 : (i.val + 1) * M ≤ j.val * M := Nat.mul_le_mul_right M (by omega)
        have h3 : (i.val + 1) * M = i.val * M + M := Nat.add_one_mul _ _
        omega
      omega
    · have h2 : j.val * M + M ≤ i.val * M := by
        have h1 : (j.val + 1) * M ≤ i.val * M := Nat.mul_le_mul_right M (by omega)
        have h3 : (j.val + 1) * M = j.val * M + M := Nat.add_one_mul _ _
        omega
      omega
  exact Fin.ext hij

lemma ex_injective (M : ℕ) (t : Fin 6 → Fin M) : Function.Injective (ex M t) :=
  fun i j h => ex_eq M t t i j h

lemma ex_le (M : ℕ) (t : Fin 6 → Fin M) (i : Fin 6) : ex M t i + 1 ≤ 6 * M := by
  have h1 : i.val ≤ 5 := by omega
  have h2 : (t i).val < M := (t i).isLt
  have h3 : i.val * M ≤ 5 * M := Nat.mul_le_mul_right M h1
  unfold ex
  omega

lemma phi_le (M : ℕ) (t : Fin 6 → Fin M) : phi M t ≤ 6 * 2 ^ (6 * M) := by
  unfold phi
  calc ∑ i : Fin 6, 2 ^ (ex M t i + 1) ≤ ∑ _i : Fin 6, 2 ^ (6 * M) := by
        apply Finset.sum_le_sum
        intro i _
        exact Nat.pow_le_pow_right (by norm_num) (ex_le M t i)
    _ = 6 * 2 ^ (6 * M) := by simp

lemma sum_two_pow_image (f : Fin 6 → ℕ) (hf : Function.Injective f) :
    ∑ i : Fin 6, 2 ^ (f i) = ∑ j ∈ Finset.univ.image f, 2 ^ j := by
  rw [Finset.sum_image hf.injOn]

/-- Uniqueness of binary expansion: a sum of distinct powers of two determines the exponent set. -/
lemma bits_image {f g : Fin 6 → ℕ} (hf : Function.Injective f) (hg : Function.Injective g)
    (h : ∑ i : Fin 6, 2 ^ (f i) = ∑ i : Fin 6, 2 ^ (g i)) :
    Finset.univ.image f = Finset.univ.image g := by
  apply Finset.equivBitIndices.symm.injective
  simp only [Finset.equivBitIndices_symm_apply]
  rw [← sum_two_pow_image f hf, ← sum_two_pow_image g hg, h]

lemma phi_injective (M : ℕ) : Function.Injective (phi M) := by
  intro t t' h
  have hf : Function.Injective (fun i : Fin 6 => ex M t i + 1) :=
    fun i j hij => ex_injective M t (Nat.succ.inj hij)
  have hg : Function.Injective (fun i : Fin 6 => ex M t' i + 1) :=
    fun i j hij => ex_injective M t' (Nat.succ.inj hij)
  have himg := bits_image hf hg h
  have hex : ∀ i, ex M t i = ex M t' i := by
    intro i
    have hmem : ex M t i + 1 ∈ Finset.univ.image (fun k : Fin 6 => ex M t' k + 1) := by
      rw [← himg]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    rw [Finset.mem_image] at hmem
    obtain ⟨j, -, hj⟩ := hmem
    have hij : i = j := ex_eq M t t' i j (by omega)
    subst hij
    omega
  funext i
  have hi := hex i
  unfold ex at hi
  exact Fin.ext (by omega)

/-- The counting core: at least `M ^ 6` representable integers below `x6 ^ x1`. -/
lemma ncard_lower (x1 : ℝ) (x6 : ℕ) (M : ℕ) (hx1 : x1 ≤ 1) (_hM : 0 < M) (hx6 : 1 ≤ x6)
    (hY : (6 : ℝ) * (2 : ℝ) ^ (6 * M) ≤ (x6 : ℝ) ^ x1) :
    (M : ℝ) ^ 6 ≤ (↑({x9 : ℕ | x9 ≤ x6 ∧ ∃ (x10 : Fin (6 : ℕ) → ℕ),
        x9 = ∑ x11 : Fin (6 : ℕ), (2 : ℕ) ^ (x10 x11 + (1 : ℕ)) ∧
        (↑x9 : ℝ) ≤ (↑x6 : ℝ) ^ x1} : Set ℕ).ncard : ℝ) := by
  set S : Set ℕ := {x9 : ℕ | x9 ≤ x6 ∧ ∃ (x10 : Fin (6 : ℕ) → ℕ),
        x9 = ∑ x11 : Fin (6 : ℕ), (2 : ℕ) ^ (x10 x11 + (1 : ℕ)) ∧
        (↑x9 : ℝ) ≤ (↑x6 : ℝ) ^ x1}
  have hmem : ∀ t : Fin 6 → Fin M, phi M t ∈ S := by
    intro t
    have hle : phi M t ≤ 6 * 2 ^ (6 * M) := phi_le M t
    have hreal : ((phi M t : ℕ) : ℝ) ≤ (x6 : ℝ) ^ x1 := by
      calc ((phi M t : ℕ) : ℝ) ≤ ((6 * 2 ^ (6 * M) : ℕ) : ℝ) := by exact_mod_cast hle
        _ = (6 : ℝ) * (2 : ℝ) ^ (6 * M) := by push_cast; ring
        _ ≤ (x6 : ℝ) ^ x1 := hY
    have hnat : phi M t ≤ x6 := by
      have h1 : ((phi M t : ℕ) : ℝ) ≤ (x6 : ℝ) := by
        calc ((phi M t : ℕ) : ℝ) ≤ (x6 : ℝ) ^ x1 := hreal
          _ ≤ (x6 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hx6) hx1
          _ = (x6 : ℝ) := Real.rpow_one _
      exact_mod_cast h1
    exact ⟨hnat, ex M t, rfl, hreal⟩
  have hfin : S.Finite := Set.Finite.subset (Set.finite_le_nat x6) (fun a ha => ha.1)
  have hcard : (Finset.univ.image (phi M)).card = M ^ 6 := by
    rw [Finset.card_image_of_injective _ (phi_injective M)]
    simp
  have hle : (M ^ 6 : ℕ) ≤ S.ncard := by
    rw [← hcard]
    exact Finset.card_le_ncard hfin (fun a ha => by
      rw [Finset.mem_image] at ha
      obtain ⟨t, -, rfl⟩ := ha
      exact hmem t)
  have hfin' : ((M ^ 6 : ℕ) : ℝ) ≤ (S.ncard : ℝ) := by exact_mod_cast hle
  simpa using hfin'

end Conjectures.Cuts.Taskeb522695e4342f5b182f83f6_aux

theorem Conjectures.Cuts.Taskeb522695e4342f5b182f83f6 :
    ∀ (x1 : ℝ), (0 : ℝ) < x1 → x1 ≤ (1 : ℝ) → ∃ (x4 : ℝ) (x5 : ℕ), (0 : ℝ) < x4 ∧ ∀ (x6 : ℕ), x5 ≤ x6 → Even x6 → x4 * Real.log (↑x6 : ℝ) ^ (6 : ℕ) ≤ (↑{x9 : ℕ | x9 ≤ x6 ∧ ∃ (x10 : Fin (6 : ℕ) → ℕ), x9 = ∑ x11 : Fin (6 : ℕ), (2 : ℕ) ^ (x10 x11 + (1 : ℕ)) ∧ (↑x9 : ℝ) ≤ (↑x6 : ℝ) ^ x1}.ncard : ℝ) := by
  intro x1 hx1 hx1le
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(x1 / (24 * Real.log 2)) ^ 6, ⌈Real.exp (24 * Real.log 2 / x1)⌉₊ + 2, by positivity, ?_⟩
  intro x6 hx6 _
  have hx6r : (2 : ℝ) ≤ (x6 : ℝ) := by
    have : (2 : ℕ) ≤ x6 := by omega
    exact_mod_cast this
  set L : ℝ := Real.log (x6 : ℝ)
  have hLpos : 0 < L := Real.log_pos (by linarith)
  have hL : 24 * Real.log 2 / x1 ≤ L := by
    have h1 : Real.exp (24 * Real.log 2 / x1) ≤ (x6 : ℝ) := by
      calc Real.exp (24 * Real.log 2 / x1) ≤ (⌈Real.exp (24 * Real.log 2 / x1)⌉₊ : ℝ) :=
            Nat.le_ceil _
        _ ≤ (x6 : ℝ) := by
            exact_mod_cast (by omega : ⌈Real.exp (24 * Real.log 2 / x1)⌉₊ ≤ x6)
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hx1L : 24 * Real.log 2 ≤ x1 * L := by
    have h3 := mul_le_mul_of_nonneg_left hL hx1.le
    rwa [mul_div_cancel₀ _ hx1.ne'] at h3
  set A : ℝ := x1 * L / (12 * Real.log 2)
  have hA2 : 2 ≤ A := by
    have hpos : 0 < 12 * Real.log 2 := by positivity
    have h4 : 24 * Real.log 2 / (12 * Real.log 2) ≤ x1 * L / (12 * Real.log 2) :=
      div_le_div_of_nonneg_right hx1L hpos.le
    have h5 : (24 : ℝ) * Real.log 2 / (12 * Real.log 2) = 2 := by
      field_simp
      ring
    linarith
  set M : ℕ := ⌊A⌋₊
  have hM2 : 2 ≤ M := Nat.le_floor hA2
  have hMpos : 0 < M := by omega
  have hMle : (M : ℝ) ≤ A := Nat.floor_le (by linarith)
  have hMge : x1 * L / (24 * Real.log 2) ≤ (M : ℝ) := by
    have h1 : A - 1 ≤ (M : ℝ) := by
      have h6 := Nat.lt_floor_add_one A
      linarith
    have h2 : x1 * L / (24 * Real.log 2) = A / 2 := by
      simp only [A]
      ring
    linarith
  have hlog6 : Real.log 6 ≤ 12 * Real.log 2 := by
    have h1 : Real.log 6 ≤ Real.log (2 ^ 12) := Real.log_le_log (by norm_num) (by norm_num)
    rwa [Real.log_pow] at h1
  have hexp : Real.log 6 + ((6 * M : ℕ) : ℝ) * Real.log 2 ≤ x1 * L := by
    have h1 : ((6 * M : ℕ) : ℝ) * Real.log 2 ≤ x1 * L / 2 := by
      have h2 : ((6 * M : ℕ) : ℝ) * Real.log 2 ≤ 6 * A * Real.log 2 := by
        have h3 : (6 : ℝ) * (M : ℝ) ≤ 6 * A := mul_le_mul_of_nonneg_left hMle (by norm_num)
        have h4 := mul_le_mul_of_nonneg_right h3 hlog2.le
        push_cast
        linarith
      have h5 : 6 * A * Real.log 2 = x1 * L / 2 := by
        simp only [A]
        field_simp
        ring
      linarith
    linarith
  have hY : (6 : ℝ) * (2 : ℝ) ^ (6 * M) ≤ (x6 : ℝ) ^ x1 := by
    have e1 : (2 : ℝ) ^ (6 * M) = Real.exp (((6 * M : ℕ) : ℝ) * Real.log 2) := by
      rw [Real.exp_nat_mul (Real.log 2) (6 * M), Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    rw [e1, ← Real.exp_log (by norm_num : (0 : ℝ) < 6), ← Real.exp_add,
        Real.rpow_def_of_pos (by linarith)]
    refine Real.exp_le_exp.mpr ?_
    have h6 : x1 * L = L * x1 := mul_comm _ _
    linarith
  have hcard := Conjectures.Cuts.Taskeb522695e4342f5b182f83f6_aux.ncard_lower
    x1 x6 M hx1le hMpos (by omega : 1 ≤ x6) hY
  calc (x1 / (24 * Real.log 2)) ^ 6 * Real.log (↑x6 : ℝ) ^ (6 : ℕ)
      = (x1 * L / (24 * Real.log 2)) ^ 6 := by ring
    _ ≤ (M : ℝ) ^ 6 := pow_le_pow_left₀ (by positivity) hMge 6
    _ ≤ (↑{x9 : ℕ | x9 ≤ x6 ∧ ∃ (x10 : Fin (6 : ℕ) → ℕ),
          x9 = ∑ x11 : Fin (6 : ℕ), (2 : ℕ) ^ (x10 x11 + (1 : ℕ)) ∧
          (↑x9 : ℝ) ≤ (↑x6 : ℝ) ^ x1}.ncard : ℝ) := hcard
