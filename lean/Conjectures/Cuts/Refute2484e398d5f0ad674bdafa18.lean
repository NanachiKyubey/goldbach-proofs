import Mathlib

/-!
Refutation of `L-goldbach-cut-f74b3fa8b39c1d45068d3cff` (premise 3/3 of the cut of
`L-goldbach-window-thin-basis`).

The quantified conclusion is false as written, because the window length `x10` is only
constrained by `x9 ^ (7/120 + x4) ≤ x10 ≤ x9`, so `x10 = x9` is admissible: then the counted
range `Finset.Icc (x9 - x10) x9` is the whole interval `[0, x9]`.  Taking the thin prime set
`x1 = ∅` (which satisfies both hypotheses: vacuously all its elements are prime, and its
counting function is `0 ≤ 1 * √x4`), the counted set is exactly the set of even Goldbach
numbers, and `2p` is a Goldbach number for every prime `p`.  Hence the counted cardinality is
at least `π(x9 / 2)`, which by Mathlib's Chebyshev lower bound
`Chebyshev.pi_ge_of_four_le` is at least `(x9/4)·log 2 / log x9`; this exceeds
`x7 · x9 / (1 + log x9) ^ x6` for `x6 = 2` and large `x9`, for every fixed `x7`.
-/

open Set Finset Filter

private def E : Set ℕ :=
  {x14 : ℕ | Even x14 ∧ (∃ (x15 : ℕ) (x16 : ℕ), Nat.Prime x15 ∧ Nat.Prime x16 ∧ x15 + x16 = x14) ∧
    ¬∃ (x15 : ℕ) (x16 : ℕ), x15 ∈ (∅ : Set ℕ) ∧ Nat.Prime x16 ∧ x15 + x16 = x14}

theorem goldbach_cut_f74b3fa8b39c1d45068d3cff_false :
    ¬ (∀ (x1 : Set ℕ), (∀ x2 ∈ x1, Nat.Prime x2) →
      (∃ (x3 : ℝ), (0 : ℝ) < x3 ∧ ∀ (x4 : ℕ), (2 : ℕ) ≤ x4 →
        (↑(x1 ∩ (↑(Finset.Icc (1 : ℕ) x4) : Set ℕ)).ncard : ℝ) ≤ x3 * √(↑x4 : ℝ)) →
      ∀ (x4 : ℝ), (0 : ℝ) < x4 → ∀ (x6 : ℕ), ∃ (x7 : ℝ), (0 : ℝ) < x7 ∧ ∃ (x8 : ℕ),
        ∀ (x9 x10 : ℕ), x8 ≤ x9 → x10 ≤ x9 →
          (↑x9 : ℝ) ^ ((7 / 120 : ℝ) + x4) ≤ (↑x10 : ℝ) →
          (↑({x14 : ℕ | Even x14 ∧
              (∃ (x15 : ℕ) (x16 : ℕ), Nat.Prime x15 ∧ Nat.Prime x16 ∧ x15 + x16 = x14) ∧
              ¬∃ (x15 : ℕ) (x16 : ℕ), x15 ∈ x1 ∧ Nat.Prime x16 ∧ x15 + x16 = x14} ∩
            (↑(Finset.Icc (x9 - x10) x9) : Set ℕ)).ncard : ℝ) ≤
            x7 * (↑x10 : ℝ) / ((1 : ℝ) + Real.log (↑x9 : ℝ)) ^ x6) := by
  intro h
  have h1 : ∀ x2 ∈ (∅ : Set ℕ), Nat.Prime x2 := by simp
  have h2 : ∃ (x3 : ℝ), (0 : ℝ) < x3 ∧ ∀ (x4 : ℕ), (2 : ℕ) ≤ x4 →
      (↑((∅ : Set ℕ) ∩ (↑(Finset.Icc (1 : ℕ) x4) : Set ℕ)).ncard : ℝ) ≤ x3 * √(↑x4 : ℝ) := by
    refine ⟨1, by norm_num, fun x4 _ => ?_⟩
    simp
  obtain ⟨x7, _hx7, x8, hmain⟩ := h ∅ h1 h2 (1 / 2) (by norm_num) 2
  -- the counted set, with `x1 = ∅`, is `E ∩ Icc (N - N) N`
  have hsub : ∀ N : ℕ,
      (↑((Nat.primesLE (N / 2)).image (fun p => 2 * p)) : Set ℕ) ⊆
        E ∩ (↑(Finset.Icc (N - N) N) : Set ℕ) := by
    intro N n hn
    rw [Finset.mem_coe, Finset.mem_image] at hn
    obtain ⟨p, hp, rfl⟩ := hn
    have hpp : Nat.Prime p := Nat.prime_of_mem_primesLE hp
    have hle : p ≤ N / 2 := Nat.le_of_mem_primesLE hp
    refine ⟨⟨⟨p, by ring⟩, ⟨p, p, hpp, hpp, by ring⟩, by simp⟩, ?_⟩
    rw [Finset.mem_coe, Finset.mem_Icc]
    omega
  have hcard : ∀ N : ℕ, ((Nat.primesLE (N / 2)).image (fun p => 2 * p)).card ≤
      (E ∩ (↑(Finset.Icc (N - N) N) : Set ℕ)).ncard := by
    intro N
    have hfin : (E ∩ (↑(Finset.Icc (N - N) N) : Set ℕ)).Finite :=
      (Finset.finite_toSet (Finset.Icc (N - N) N)).subset (fun _ hx => hx.2)
    have hle := Set.ncard_le_ncard (hsub N) hfin
    rw [Set.ncard_coe_finset] at hle
    exact hle
  have hcard' : ∀ N : ℕ, (Nat.primeCounting (N / 2) : ℝ) ≤
      ((E ∩ (↑(Finset.Icc (N - N) N) : Set ℕ)).ncard : ℝ) := by
    intro N
    have hle := hcard N
    have hinj : Function.Injective (fun p : ℕ => 2 * p) :=
      fun a b hab => Nat.mul_left_cancel (by decide) hab
    have hc : ((Nat.primesLE (N / 2)).image (fun p => 2 * p)).card =
        Nat.primeCounting (N / 2) := by
      rw [Finset.card_image_of_injective _ hinj, Nat.primesLE_card_eq_primeCounting]
    rw [hc] at hle
    exact_mod_cast hle
  -- the bound supplied by the (false) statement at `x9 = x10 = N`
  have hmain' : ∀ N : ℕ, 1 ≤ N → x8 ≤ N →
      ((E ∩ (↑(Finset.Icc (N - N) N) : Set ℕ)).ncard : ℝ) ≤
        x7 * (N : ℝ) / (1 + Real.log (N : ℝ)) ^ 2 := by
    intro N hN1 hN8
    have hpow : (N : ℝ) ^ ((7 / 120 : ℝ) + 1 / 2) ≤ (N : ℝ) := by
      have : (N : ℝ) ^ ((7 / 120 : ℝ) + 1 / 2) ≤ (N : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) (by norm_num)
      simpa using this
    have := hmain N N hN8 (le_refl N) hpow
    simpa [E] using this
  -- eventual contradiction
  have hkey : ∀ᶠ N : ℕ in atTop,
      x7 < (Real.log 2 / 4) * ((1 + Real.log (N : ℝ)) ^ 2 / Real.log (N : ℝ)) := by
    have ht : Tendsto (fun N : ℕ => (Real.log 2 / 4) * Real.log (N : ℝ)) atTop atTop := by
      refine (Filter.tendsto_const_mul_atTop_of_pos (by positivity)).mpr ?_
      exact Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hbig := tendsto_atTop.mp ht (x7 + 1)
    filter_upwards [hbig, eventually_ge_atTop 3] with N hN hN3
    have hLpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hge : Real.log (N : ℝ) ≤ (1 + Real.log (N : ℝ)) ^ 2 / Real.log (N : ℝ) := by
      rw [le_div_iff₀ hLpos]
      nlinarith [hLpos.le]
    have hmul := mul_le_mul_of_nonneg_left hge (by positivity : (0 : ℝ) ≤ Real.log 2 / 4)
    linarith
  have hev := hkey.and (eventually_ge_atTop (max x8 8))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  have hNkey := (hN N le_rfl).1
  have hNbig := (hN N le_rfl).2
  have hN8 : x8 ≤ N := le_trans (le_max_left _ _) hNbig
  have hN8' : 8 ≤ N := le_trans (le_max_right _ _) hNbig
  have hN1 : 1 ≤ N := by omega
  have hpi : ((N / 2 : ℕ) : ℝ) * Real.log 2 / Real.log ((N / 2 : ℕ) : ℝ) ≤
      (Nat.primeCounting (N / 2) : ℝ) := by
    exact_mod_cast Chebyshev.pi_ge_of_four_le (by omega : 4 ≤ N / 2)
  have hhalf : (N : ℝ) / 4 ≤ ((N / 2 : ℕ) : ℝ) := by
    have hd : N ≤ 2 * (N / 2) + 1 := by omega
    have hd' : (N : ℝ) ≤ 2 * ((N / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hd
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
    linarith
  have hloghalf : 0 < Real.log ((N / 2 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < N / 2))
  have hlogle : Real.log ((N / 2 : ℕ) : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < N / 2))
      (by exact_mod_cast Nat.div_le_self N 2)
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hchain1 : (N : ℝ) / 4 * Real.log 2 / Real.log (N : ℝ) ≤
      ((N / 2 : ℕ) : ℝ) * Real.log 2 / Real.log (N : ℝ) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hhalf hlog2.le) hlogN.le
  have hchain2 : ((N / 2 : ℕ) : ℝ) * Real.log 2 / Real.log (N : ℝ) ≤
      ((N / 2 : ℕ) : ℝ) * Real.log 2 / Real.log ((N / 2 : ℕ) : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) hloghalf hlogle
  have hlow : (N : ℝ) / 4 * Real.log 2 / Real.log (N : ℝ) ≤
      ((E ∩ (↑(Finset.Icc (N - N) N) : Set ℕ)).ncard : ℝ) :=
    hchain1.trans (hchain2.trans (hpi.trans (hcard' N)))
  have hupp := hmain' N hN1 hN8
  have hpos1 : 0 < (1 + Real.log (N : ℝ)) ^ 2 := by positivity
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlt : x7 * (N : ℝ) / (1 + Real.log (N : ℝ)) ^ 2 <
      ((Real.log 2 / 4) * ((1 + Real.log (N : ℝ)) ^ 2 / Real.log (N : ℝ))) * (N : ℝ) /
        (1 + Real.log (N : ℝ)) ^ 2 :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hNkey hNpos) hpos1
  have heq : ((Real.log 2 / 4) * ((1 + Real.log (N : ℝ)) ^ 2 / Real.log (N : ℝ))) * (N : ℝ) /
      (1 + Real.log (N : ℝ)) ^ 2 = (N : ℝ) / 4 * Real.log 2 / Real.log (N : ℝ) := by
    field_simp
  rw [heq] at hlt
  linarith

theorem Conjectures.Cuts.Refute2484e398d5f0ad674bdafa18 : ¬ (∀ (x1 : Set ℕ), (∀ x2 ∈ x1, Nat.Prime x2) → (∃ (x3 : ℝ), (0 : ℝ) < x3 ∧ ∀ (x4 : ℕ), (2 : ℕ) ≤ x4 → (↑(x1 ∩ (↑(Finset.Icc (1 : ℕ) x4) : Set ℕ)).ncard : ℝ) ≤ x3 * √(↑x4 : ℝ)) → ∀ (x4 : ℝ), (0 : ℝ) < x4 → ∀ (x6 : ℕ), ∃ (x7 : ℝ), (0 : ℝ) < x7 ∧ ∃ (x8 : ℕ), ∀ (x9 x10 : ℕ), x8 ≤ x9 → x10 ≤ x9 → (↑x9 : ℝ) ^ ((7 / 120 : ℝ) + x4) ≤ (↑x10 : ℝ) → (↑({x14 : ℕ | Even x14 ∧ (∃ (x15 : ℕ) (x16 : ℕ), Nat.Prime x15 ∧ Nat.Prime x16 ∧ x15 + x16 = x14) ∧ ¬∃ (x15 : ℕ) (x16 : ℕ), x15 ∈ x1 ∧ Nat.Prime x16 ∧ x15 + x16 = x14} ∩ (↑(Finset.Icc (x9 - x10) x9) : Set ℕ)).ncard : ℝ) ≤ x7 * (↑x10 : ℝ) / ((1 : ℝ) + Real.log (↑x9 : ℝ)) ^ x6) := by
  first
  | exact goldbach_cut_f74b3fa8b39c1d45068d3cff_false
