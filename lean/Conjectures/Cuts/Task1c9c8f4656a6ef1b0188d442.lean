import Mathlib

/-!
# Cut `L-goldbach-cut-1c9c8f4656a6ef1b0188d442`

The screened set is
`S = {p ∈ [n/3, 2n/3] : p prime, n < minFac (n - p) ^ 6, n - p composite, n - p not squarefree}`
with `n = 2 ^ x4`.  We prove `#S ≤ ε · n / (log n) ^ 2` for every `ε > 0` and all large `x4`.

Method (elementary; Mathlib only, no analytic input, no community module):

* every `p ∈ S` has a prime `q` with `q * q ∣ (n - p)`, and since `q ∣ (n - p)` the least
  prime factor satisfies `minFac (n - p) ≤ q`, so `n < minFac (n - p) ^ 6 ≤ q ^ 6`, i.e.
  `q > n ^ (1/6) = 2 ^ (x4 / 6)`;
* `card_le`: `p ↦ n - p` is injective into the multiples in `[1, n]` of some square `q * q`
  with `q ≥ N`, so `#S ≤ Σ_{N ≤ q ≤ n} ⌊n / q ^ 2⌋ ≤ n · Σ_{k ≥ N} k⁻² ≤ n / (N - 1)`;
* `sum_Ico_inv_sq_le` is the telescoping bound `Σ_{N ≤ k < M} k⁻² ≤ (N - 1)⁻¹`
  (Mathlib's `sum_Ioc_inv_sq_le_sub`);
* taking `N = ⌈2 ^ (x4 / 6)⌉₊ ≥ 2 ^ (x4 / 6)`, `n / (N - 1) ≤ n / (2 ^ (x4 / 6) - 1)`;
* with `L = log n = x4 · log 2`, the elementary bound `exp (L / 6) ≥ (L / 18) ^ 3` gives
  `ε · (2 ^ (x4 / 6) - 1) ≥ L ^ 2` once `x4 ≥ ⌈max (1, ε, 11664 / ε) / log 2⌉₊ + 1`, and
  `(log n) ^ 2 ≤ ε · (2 ^ (x4 / 6) - 1)` is exactly what is needed.

Quantifiers: `∀ ε > 0, ∃ x3, ∀ x4 ≥ x3` with the explicit witness
`x3 = ⌈max (1 / log 2, max (ε / log 2, 11664 / (ε · log 2)))⌉₊ + 1`; nothing is vacuous and
no hypothesis is weakened.  Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Conjectures.Cuts.Task1c9c8f4656a6ef1b0188d442_aux

open Finset

-- Adapted from the accepted sibling cut proofs of this route (the counting step `card_le` is
-- the standard square-divisor count; the telescoping bound uses Mathlib's
-- `sum_Ioc_inv_sq_le_sub`), plus the accepted `Conjectures.Cuts.Task953d192e0d056e2acf2dbbfe`
-- style `have`-chain unfolding of the cut statement.

lemma sum_Ico_inv_sq_le {N M : ℕ} (hN : 2 ≤ N) (hNM : N ≤ M) :
    ∑ k ∈ Finset.Ico N M, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / ((N : ℝ) - 1) := by
  have h1 : (Finset.Ico N M : Finset ℕ) ⊆ Finset.Ioc (N - 1) (M - 1) := by
    intro k hk
    simp only [Finset.mem_Ico] at hk
    simp only [Finset.mem_Ioc]
    omega
  have hN1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N)]
    push_cast
    ring
  calc ∑ k ∈ Finset.Ico N M, (1 : ℝ) / (k : ℝ) ^ 2
      ≤ ∑ k ∈ Finset.Ioc (N - 1) (M - 1), (1 : ℝ) / (k : ℝ) ^ 2 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg h1 ?_
        intro k _ _
        positivity
    _ = ∑ k ∈ Finset.Ioc (N - 1) (M - 1), ((k : ℝ) ^ 2)⁻¹ := by
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
    _ ≤ ((N - 1 : ℕ) : ℝ)⁻¹ - ((M - 1 : ℕ) : ℝ)⁻¹ := by
        apply sum_Ioc_inv_sq_le_sub
        omega
        omega
    _ ≤ 1 / ((N : ℝ) - 1) := by
        have hM : (0 : ℝ) ≤ ((M - 1 : ℕ) : ℝ)⁻¹ := by positivity
        rw [hN1, one_div]
        linarith

lemma card_le {n N : ℕ} (hN : 2 ≤ N) {A : Finset ℕ}
    (hsub : ∀ p ∈ A, 1 ≤ n - p)
    (hq : ∀ p ∈ A, ∃ q, N ≤ q ∧ q * q ∣ (n - p)) :
    (A.card : ℝ) ≤ (n : ℝ) / ((N : ℝ) - 1) := by
  set B : Finset ℕ := (Finset.Icc 1 n).filter (fun m => ∃ q ∈ Finset.Icc N n, q * q ∣ m)
  have hmap : ∀ p ∈ A, n - p ∈ B := by
    intro p hp
    have h1 := hsub p hp
    rcases hq p hp with ⟨q, hqN, hqd⟩
    have hqle : q ≤ n := by
      have hqdvd : q ∣ n - p := dvd_trans (dvd_mul_right q q) hqd
      have : n - p ≤ n := by omega
      exact le_trans (Nat.le_of_dvd (by omega) hqdvd) this
    simp only [B, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨h1, by omega⟩, q, ⟨hqN, hqle⟩, hqd⟩
  have hinj : Set.InjOn (fun p => n - p) (A : Set ℕ) := by
    intro p₁ hp₁ p₂ hp₂ h
    dsimp at h
    have h1 := hsub p₁ hp₁
    have h2 := hsub p₂ hp₂
    omega
  have hAB : A.card ≤ B.card := Finset.card_le_card_of_injOn _ hmap hinj
  have hBsub : B ⊆ (Finset.Icc N n).biUnion
      (fun q => (Finset.Icc 1 n).filter (fun m => q * q ∣ m)) := by
    intro m hm
    simp only [B, Finset.mem_filter, Finset.mem_Icc] at hm
    rcases hm with ⟨hmI, q, hq, hqd⟩
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨q, hq, ⟨hmI, hqd⟩⟩
  have hBcard : B.card ≤ ∑ q ∈ Finset.Icc N n,
      ((Finset.Icc 1 n).filter (fun m => q * q ∣ m)).card :=
    le_trans (Finset.card_le_card hBsub) (Finset.card_biUnion_le)
  have hqcard : ∀ q ∈ Finset.Icc N n,
      ((Finset.Icc 1 n).filter (fun m => q * q ∣ m)).card ≤ n / (q * q) := by
    intro q hq
    have hq2 : 0 < q * q := by
      have : 2 ≤ q := by
        simp only [Finset.mem_Icc] at hq; omega
      positivity
    have hs : (Finset.Icc 1 n).filter (fun m => q * q ∣ m) ⊆
        (Finset.Icc 1 (n / (q * q))).image (fun k => q * q * k) := by
      intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm
      rcases hm with ⟨⟨hm1, hm2⟩, hqd⟩
      rcases hqd with ⟨k, hk⟩
      refine Finset.mem_image.mpr ⟨k, ?_, ?_⟩
      · simp only [Finset.mem_Icc]
        constructor
        · rcases Nat.eq_zero_or_pos k with rfl | hkpos
          · simp at hk
            omega
          · omega
        · rw [Nat.le_div_iff_mul_le hq2]
          calc k * (q * q) = q * q * k := by ring
            _ = m := by rw [hk]
            _ ≤ n := hm2
      · rw [hk]
    calc ((Finset.Icc 1 n).filter (fun m => q * q ∣ m)).card
        ≤ ((Finset.Icc 1 (n / (q * q))).image (fun k => q * q * k)).card :=
          Finset.card_le_card hs
      _ ≤ (Finset.Icc 1 (n / (q * q))).card := Finset.card_image_le
      _ = n / (q * q) := by simp
  have hsum : (∑ q ∈ Finset.Icc N n,
      (((Finset.Icc 1 n).filter (fun m => q * q ∣ m)).card : ℝ)) ≤
      ∑ q ∈ Finset.Icc N n, (n : ℝ) / ((q : ℝ) * (q : ℝ)) := by
    refine Finset.sum_le_sum fun q hq => ?_
    have h := hqcard q hq
    have h2 : ((n / (q * q) : ℕ) : ℝ) ≤ (n : ℝ) / ((q : ℝ) * (q : ℝ)) := by
      have := Nat.cast_div_le (α := ℝ) (m := n) (n := q * q)
      simpa using this
    exact le_trans (by exact_mod_cast h) h2
  have htail : (∑ q ∈ Finset.Icc N n, (1 : ℝ) / ((q : ℝ) * (q : ℝ))) ≤
      1 / ((N : ℝ) - 1) := by
    by_cases hNn : N ≤ n
    · have hsub2 : (Finset.Icc N n : Finset ℕ) ⊆ Finset.Ico N (n + 1) := by
        intro q hq
        simp only [Finset.mem_Icc] at hq
        simp only [Finset.mem_Ico]
        omega
      calc (∑ q ∈ Finset.Icc N n, (1 : ℝ) / ((q : ℝ) * (q : ℝ)))
          ≤ ∑ q ∈ Finset.Ico N (n + 1), (1 : ℝ) / ((q : ℝ) * (q : ℝ)) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg hsub2 ?_
            intro q _ _; positivity
        _ = ∑ q ∈ Finset.Ico N (n + 1), (1 : ℝ) / (q : ℝ) ^ 2 := by
            refine Finset.sum_congr rfl fun q _ => ?_; ring
        _ ≤ 1 / ((N : ℝ) - 1) := sum_Ico_inv_sq_le hN (by omega)
    · have hE : (Finset.Icc N n : Finset ℕ) = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hE, Finset.sum_empty]
      have : (0 : ℝ) < (N : ℝ) - 1 := by
        have h2N : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        linarith
      positivity
  calc (A.card : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hAB
    _ ≤ ∑ q ∈ Finset.Icc N n,
        (((Finset.Icc 1 n).filter (fun m => q * q ∣ m)).card : ℝ) := by exact_mod_cast hBcard
    _ ≤ ∑ q ∈ Finset.Icc N n, (n : ℝ) / ((q : ℝ) * (q : ℝ)) := hsum
    _ = (n : ℝ) * ∑ q ∈ Finset.Icc N n, (1 : ℝ) / ((q : ℝ) * (q : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        ring
    _ ≤ (n : ℝ) * (1 / ((N : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left htail (Nat.cast_nonneg n)
    _ = (n : ℝ) / ((N : ℝ) - 1) := by ring

end Conjectures.Cuts.Task1c9c8f4656a6ef1b0188d442_aux

open Conjectures.Cuts.Task1c9c8f4656a6ef1b0188d442_aux

theorem Conjectures.Cuts.Task1c9c8f4656a6ef1b0188d442 :
    ∀ (x1 : ℝ),   (0 : ℝ) < x1 →     ∃ (x3 : ℕ),       ∀ (x4 : ℕ),         x3 ≤ x4 →           have x6 : ℕ := (2 : ℕ) ^ x4;           have x7 : Finset ℕ := {x7 ∈ Finset.range (x6 + (1 : ℕ)) | x6 ≤ (3 : ℕ) * x7 ∧ (3 : ℕ) * x7 ≤ (2 : ℕ) * x6};           have x8 : Finset ℕ := {x8 ∈ x7 | Nat.Prime x8 ∧ x6 < (x6 - x8).minFac ^ (6 : ℕ)};           have x9 : Finset ℕ := {x9 ∈ x8 | ¬Nat.Prime (x6 - x9)};           ↑{x10 ∈ x9 | ¬Squarefree (x6 - x10)}.card ≤ x1 * ↑x6 / Real.log ↑x6 ^ (2 : ℕ) := by
  intro x1 hx1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c : ℝ := max (1 / Real.log 2) (max (x1 / Real.log 2) (11664 / (x1 * Real.log 2)))
  refine ⟨⌈c⌉₊ + 1, fun x4 hx4 => ?_⟩
  have hx4c : c ≤ (x4 : ℝ) := by
    have : ⌈c⌉₊ ≤ x4 := by omega
    exact le_trans (Nat.le_ceil c) (by exact_mod_cast this)
  dsimp only
  set n : ℕ := (2 : ℕ) ^ x4 with hn
  set S : Finset ℕ :=
    {x10 ∈ {x9 ∈ {x8 ∈ {x7 ∈ Finset.range (n + (1 : ℕ)) | n ≤ (3 : ℕ) * x7 ∧ (3 : ℕ) * x7 ≤ (2 : ℕ) * n} |
        Nat.Prime x8 ∧ n < (n - x8).minFac ^ (6 : ℕ)} | ¬Nat.Prime (n - x9)} |
      ¬Squarefree (n - x10)} with hS
  set L : ℝ := (x4 : ℝ) * Real.log 2 with hLdef
  set y : ℝ := (2 : ℝ) ^ ((x4 : ℝ) / 6) with hydef
  set N : ℕ := ⌈y⌉₊ with hNdef
  -- thresholds
  have hx4a : 1 / Real.log 2 ≤ (x4 : ℝ) := le_trans (le_max_left _ _) hx4c
  have hx4b : x1 / Real.log 2 ≤ (x4 : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx4c
  have hx4c' : 11664 / (x1 * Real.log 2) ≤ (x4 : ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx4c
  have hL1 : 1 ≤ L := by
    have h2 : (1 / Real.log 2) * Real.log 2 ≤ (x4 : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_right hx4a hlog2.le
    rwa [div_mul_cancel₀ 1 hlog2.ne'] at h2
  have hLx : x1 ≤ L := by
    have h2 : (x1 / Real.log 2) * Real.log 2 ≤ (x4 : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_right hx4b hlog2.le
    rwa [div_mul_cancel₀ x1 hlog2.ne'] at h2
  have hLbig : 11664 ≤ x1 * L := by
    have h2 : (11664 / (x1 * Real.log 2)) * Real.log 2 ≤ (x4 : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_right hx4c' hlog2.le
    have h3 : (11664 / (x1 * Real.log 2)) * Real.log 2 = 11664 / x1 := by
      field_simp
    rw [h3] at h2
    have h4 := (div_le_iff₀ hx1).mp h2
    rw [hLdef]
    linarith
  -- y = exp (L/6) and lower bounds
  have hyexp : y = Real.exp (L / 6) := by
    rw [hydef, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), hLdef]
    congr 1
    ring
  have hy1 : L / 6 + 1 ≤ y := by
    rw [hyexp]
    exact Real.add_one_le_exp _
  have hypos : 0 < y - 1 := by linarith
  have hycub : L ^ 3 / 5832 ≤ y := by
    rw [hyexp]
    have h3 : L / 6 = 3 * (L / 18) := by ring
    have hexp3 : Real.exp (3 * (L / 18)) = Real.exp (L / 18) ^ 3 := by
      have := Real.exp_nat_mul (L / 18) 3
      simpa using this
    rw [h3, hexp3]
    have ha : L / 18 + 1 ≤ Real.exp (L / 18) := Real.add_one_le_exp _
    have hb : 0 ≤ L / 18 + 1 := by linarith
    have hc : (L / 18 + 1) ^ 3 ≤ Real.exp (L / 18) ^ 3 := pow_le_pow_left₀ hb ha 3
    have hd : (L / 18) ^ 3 ≤ (L / 18 + 1) ^ 3 := by
      have ha1 : L / 18 ≤ L / 18 + 1 := by linarith
      have ha2 : 0 ≤ L / 18 := by linarith
      exact pow_le_pow_left₀ ha2 ha1 3
    have he : (L / 18) ^ 3 = L ^ 3 / 5832 := by ring
    linarith
  have hmain : L ^ 2 ≤ x1 * (y - 1) := by
    have h1 : 2 * L ^ 2 ≤ x1 * y := by
      have e1 : x1 * (L ^ 3 / 5832) ≤ x1 * y := mul_le_mul_of_nonneg_left hycub hx1.le
      have e2 : (x1 * L) * L ^ 2 / 5832 = x1 * (L ^ 3 / 5832) := by ring
      have e3 : 11664 * L ^ 2 / 5832 ≤ (x1 * L) * L ^ 2 / 5832 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hLbig (sq_nonneg L)) (by norm_num)
      have e4 : 11664 * L ^ 2 / 5832 = 2 * L ^ 2 := by ring
      linarith
    have h2 : x1 ≤ L ^ 2 := le_trans hLx (by nlinarith)
    have h3 : x1 * (y - 1) = x1 * y - x1 := by ring
    linarith
  have hN2 : 2 ≤ N := by
    have h1 : (1 : ℝ) < y := by linarith
    have h2 : (1 : ℝ) < (N : ℝ) := lt_of_lt_of_le h1 (Nat.le_ceil y)
    have h3 : 1 < N := by exact_mod_cast h2
    omega
  have hNge : y ≤ (N : ℝ) := Nat.le_ceil y
  -- structure of the screened set
  have hn1 : 1 ≤ n := by rw [hn]; exact Nat.one_le_two_pow
  have hmem : ∀ p ∈ S, (3 : ℕ) * p ≤ 2 * n ∧ Nat.Prime p ∧ n < (n - p).minFac ^ 6 ∧
      ¬Squarefree (n - p) := by
    intro p hp
    simp only [hS, Finset.mem_filter, Finset.mem_range] at hp
    obtain ⟨⟨⟨⟨_, _, h2⟩, hpp, hmin⟩, _⟩, hsq⟩ := hp
    exact ⟨h2, hpp, hmin, hsq⟩
  have hsub : ∀ p ∈ S, 1 ≤ n - p := by
    intro p hp
    have := (hmem p hp).1
    omega
  have hq : ∀ p ∈ S, ∃ q, N ≤ q ∧ q * q ∣ (n - p) := by
    intro p hp
    obtain ⟨_, _, hmin, hsq⟩ := hmem p hp
    have hnsq : ∃ q, Nat.Prime q ∧ q * q ∣ (n - p) := by
      by_contra h
      exact hsq (Nat.squarefree_iff_prime_squarefree.mpr fun q hq hq2 => h ⟨q, hq, hq2⟩)
    rcases hnsq with ⟨q, hqp, hqd⟩
    have hminle : (n - p).minFac ≤ q :=
      Nat.minFac_le_of_dvd hqp.two_le (dvd_trans (dvd_mul_right q q) hqd)
    have hq6 : n < q ^ 6 := lt_of_lt_of_le hmin (Nat.pow_le_pow_left hminle 6)
    refine ⟨q, ?_, hqd⟩
    apply Nat.ceil_le.mpr
    have hqgt : y < (q : ℝ) := by
      have hcast : (n : ℝ) = (2 : ℝ) ^ x4 := by rw [hn]; push_cast; rfl
      have hy6 : y ^ 6 = (n : ℝ) := by
        calc y ^ 6 = ((2 : ℝ) ^ ((x4 : ℝ) / 6)) ^ ((6 : ℕ) : ℝ) := by
              rw [hydef, Real.rpow_natCast]
          _ = (2 : ℝ) ^ (((x4 : ℝ) / 6) * 6) :=
              (Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) _ _).symm
          _ = (2 : ℝ) ^ (x4 : ℝ) := by congr 1; ring
          _ = (2 : ℝ) ^ x4 := Real.rpow_natCast _ _
          _ = (n : ℝ) := hcast.symm
      have hq6r : (n : ℝ) < (q : ℝ) ^ 6 := by exact_mod_cast hq6
      rw [← hy6] at hq6r
      exact lt_of_pow_lt_pow_left₀ 6 (by positivity) hq6r
    exact le_of_lt hqgt
  have hcard : (S.card : ℝ) ≤ (n : ℝ) / ((N : ℝ) - 1) := card_le hN2 hsub hq
  have hcard2 : (S.card : ℝ) ≤ (n : ℝ) / (y - 1) := by
    refine le_trans hcard (div_le_div_of_nonneg_left (Nat.cast_nonneg n) hypos ?_)
    linarith
  have hlogn : Real.log (n : ℝ) = L := by
    have hcast : (n : ℝ) = (2 : ℝ) ^ x4 := by rw [hn]; push_cast; rfl
    rw [hcast, Real.log_pow, hLdef]
  rw [hlogn]
  have hLpos : 0 < L := by linarith
  rw [le_div_iff₀ (by positivity)]
  calc (S.card : ℝ) * L ^ 2 ≤ (S.card : ℝ) * (x1 * (y - 1)) :=
        mul_le_mul_of_nonneg_left hmain (Nat.cast_nonneg _)
    _ ≤ ((n : ℝ) / (y - 1)) * (x1 * (y - 1)) :=
        mul_le_mul_of_nonneg_right hcard2 (by positivity)
    _ = x1 * (n : ℝ) := by field_simp

