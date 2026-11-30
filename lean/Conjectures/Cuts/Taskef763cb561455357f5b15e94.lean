import Mathlib
import Conjectures.Goldbach.BinaryShiftExceptionUnion

/-!
Power saving for the plain Goldbach exceptional set.

Adapted from the fleet proof of the cut L-goldbach-cut-794dae9e0e7d51226f6065c0 and from
`Conjectures.Cuts.Task3c38d8424d0c1d1166c1e09d`, both of which rest on the verified dyadic
result of `Conjectures.Goldbach.BinaryShiftExceptionUnion`.  The oddness of the upper bound
is not needed: the bound is proved for every upper bound, so the odd case follows.

The verified dyadic theorem says that for `X` large the set of even `n ∈ [X, 2X)` such that
some shift `n - 2^e` (`1 ≤ e ≤ log₂ X / 2`) has no two-prime representation has fifth power
at most `X^4`.  Shifting an exceptional `m ∈ [2^k, 2^(k+1))` up to `n = m + 2`, an even
number in the dyadic window of `X = 2^k + 2` where the shift `e = 1` is available, shows
that the exceptional set of the block has at most `(2^k + 2)^(4/5)` elements.  Summing the
dyadic blocks gives `(log₂ X + 1) (2 X₀ + 2 X^(4/5))` for the exceptional set in `[4, X]`, and
one extra twentieth of an exponent pays for the logarithm and the constant.
-/

namespace Conjectures.Cuts.Taskef763cb561455357f5b15e94_aux

/-- The Goldbach representation count of `m`. -/
def gcount (m : ℕ) : ℕ :=
  ((Finset.range (m + 1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (m - p))).card

/-- The exceptional set of the statement. -/
def exc (X : ℕ) : Finset ℕ :=
  (Finset.Icc 4 X).filter (fun m => Even m ∧ gcount m = 0)

/-- The exceptional set of the dyadic block `[2^k, 2^(k+1))`. -/
def block (k : ℕ) : Finset ℕ :=
  (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter (fun m => Even m ∧ gcount m = 0)

/-- The exceptional set of the dyadic theorem. -/
def shiftExc (X : ℕ) : Finset ℕ :=
  (Finset.Ico X (2 * X)).filter (fun n => Even n ∧
    0 < ((Finset.Icc 1 (Nat.log 2 X / 2)).filter (fun e => gcount (n - 2 ^ e) = 0)).card)

/-- Fifth root of a fifth-power bound. -/
lemma card_le_rpow {a b : ℕ} (h : a ^ 5 ≤ b ^ 4) :
    (a : ℝ) ≤ (b : ℝ) ^ (4 / 5 : ℝ) := by
  have hc : (a : ℝ) ^ (5 : ℕ) ≤ (b : ℝ) ^ (4 : ℕ) := by
    have hc' : ((a ^ 5 : ℕ) : ℝ) ≤ ((b ^ 4 : ℕ) : ℝ) := by exact_mod_cast h
    simpa only [Nat.cast_pow] using hc'
  have hroot : ((a : ℝ) ^ (5 : ℕ)) ^ (1 / 5 : ℝ) ≤ ((b : ℝ) ^ (4 : ℕ)) ^ (1 / 5 : ℝ) :=
    Real.rpow_le_rpow (by positivity) hc (by norm_num)
  have h1 : ((a : ℝ) ^ (5 : ℕ)) ^ (1 / 5 : ℝ) = (a : ℝ) := by
    rw [← Real.rpow_natCast (a : ℝ) 5, ← Real.rpow_mul (Nat.cast_nonneg a)]
    have he : ((5 : ℕ) : ℝ) * (1 / 5) = 1 := by norm_num
    rw [he, Real.rpow_one]
  have h2 : ((b : ℝ) ^ (4 : ℕ)) ^ (1 / 5 : ℝ) = (b : ℝ) ^ (4 / 5 : ℝ) := by
    rw [← Real.rpow_natCast (b : ℝ) 4, ← Real.rpow_mul (Nat.cast_nonneg b)]
    have he : ((4 : ℕ) : ℝ) * (1 / 5) = 4 / 5 := by norm_num
    rw [he]
  rw [h1, h2] at hroot
  exact hroot

/-- A shift by two preserves evenness. -/
lemma even_add_two {m : ℕ} (h : Even m) : Even (m + 2) := by
  obtain ⟨r, hr⟩ := h
  exact ⟨r + 1, by omega⟩

/-- Shifting a block exception up by two lands in the dyadic exception set. -/
lemma card_block_le_shiftExc {k : ℕ} (hk : 4 ≤ 2 ^ k + 2) :
    (block k).card ≤ (shiftExc (2 ^ k + 2)).card := by
  refine Finset.card_le_card_of_injOn (fun m => m + 2) ?_ ?_
  · intro m hm
    obtain ⟨hm1, hev, hG⟩ := Finset.mem_filter.mp hm
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hm1
    have hlog : 2 ≤ Nat.log 2 (2 ^ k + 2) := by
      rw [Nat.le_log_iff_pow_le (by norm_num) (by omega)]
      omega
    have hL : 1 ≤ Nat.log 2 (2 ^ k + 2) / 2 := by omega
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have hlow : 2 ^ k + 2 ≤ m + 2 := by omega
    have hupp : m + 2 < 2 * (2 ^ k + 2) := by omega
    have htwo : (2 : ℕ) ^ 1 = 2 := by norm_num
    have hsub : m + 2 - 2 ^ 1 = m := by
      rw [htwo]
      exact Nat.add_sub_cancel_right m 2
    have hzero : gcount (m + 2 - 2 ^ 1) = 0 := by
      rw [hsub]
      exact hG
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hlow, hupp⟩, even_add_two hev, ?_⟩
    refine Finset.card_pos.mpr
      ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hL⟩, hzero⟩⟩
  · intro a _ b _ hab
    dsimp only at hab
    omega

/-- Each block is either covered by the dyadic theorem or is one of finitely many small blocks. -/
lemma card_block_le {k X X₀ : ℕ} (hX₀ : 4 ≤ X₀) (hX : 2 ≤ X) (hkX : 2 ^ k ≤ X)
    (hd : ∀ Y : ℕ, X₀ ≤ Y → (shiftExc Y).card ^ 5 ≤ Y ^ 4) :
    ((block k).card : ℝ) ≤ 2 * (X₀ : ℝ) + 2 * (X : ℝ) ^ (4 / 5 : ℝ) := by
  by_cases hk : 1 ≤ k ∧ X₀ ≤ 2 ^ k + 2
  · have hcard : (block k).card ≤ (shiftExc (2 ^ k + 2)).card :=
      card_block_le_shiftExc (by omega)
    have hrp : ((block k).card : ℝ) ≤ ((2 ^ k + 2 : ℕ) : ℝ) ^ (4 / 5 : ℝ) :=
      le_trans (by exact_mod_cast hcard) (card_le_rpow (hd (2 ^ k + 2) hk.2))
    have hle : ((2 ^ k + 2 : ℕ) : ℝ) ≤ 2 * (X : ℝ) := by
      have hnat : (2 ^ k + 2 : ℕ) ≤ 2 * X := by omega
      exact_mod_cast hnat
    have hmono : ((2 ^ k + 2 : ℕ) : ℝ) ^ (4 / 5 : ℝ) ≤ (2 * (X : ℝ)) ^ (4 / 5 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hle (by norm_num)
    have hsplit : (2 * (X : ℝ)) ^ (4 / 5 : ℝ) = (2 : ℝ) ^ (4 / 5 : ℝ) * (X : ℝ) ^ (4 / 5 : ℝ) :=
      Real.mul_rpow (by norm_num) (Nat.cast_nonneg X)
    have h2 : (2 : ℝ) ^ (4 / 5 : ℝ) ≤ 2 := by
      have h := Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ)) (by norm_num : (1 : ℝ) ≤ 2)
        (by norm_num : (4 / 5 : ℝ) ≤ 1)
      rw [Real.rpow_one] at h
      exact h
    have hXp : (0 : ℝ) ≤ (X : ℝ) ^ (4 / 5 : ℝ) := by positivity
    have hX₀p : (0 : ℝ) ≤ 2 * (X₀ : ℝ) := by positivity
    have hstep : (2 : ℝ) ^ (4 / 5 : ℝ) * (X : ℝ) ^ (4 / 5 : ℝ) ≤
        2 * (X : ℝ) ^ (4 / 5 : ℝ) := mul_le_mul_of_nonneg_right h2 hXp
    linarith
  · have hbound : (block k).card ≤ 2 ^ (k + 1) := by
      calc (block k).card ≤ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
        _ = 2 ^ (k + 1) - 2 ^ k := Nat.card_Ico _ _
        _ ≤ 2 ^ (k + 1) := Nat.sub_le _ _
    have hpow : 2 ^ (k + 1) ≤ 2 * X₀ := by
      have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      rcases Nat.lt_or_ge k 1 with hk0 | hk1
      · have hk0' : k = 0 := by omega
        have hval : 2 ^ (k + 1) = 2 := by rw [hk0']; norm_num
        omega
      · have hk2 : 2 ^ k + 2 < X₀ := by omega
        have hle : 2 ^ k ≤ X₀ := by omega
        omega
    have hreal : ((block k).card : ℝ) ≤ 2 * (X₀ : ℝ) := by
      have hnat : (block k).card ≤ 2 * X₀ := le_trans hbound hpow
      exact_mod_cast hnat
    have hXp : (0 : ℝ) ≤ 2 * (X : ℝ) ^ (4 / 5 : ℝ) := by positivity
    linarith

/-- The exceptional set is covered by the dyadic blocks. -/
lemma exc_subset_biUnion (X : ℕ) :
    exc X ⊆ (Finset.Icc 0 (Nat.log 2 X)).biUnion block := by
  intro m hm
  obtain ⟨hm1, hev, hG⟩ := Finset.mem_filter.mp hm
  obtain ⟨h4, hX⟩ := Finset.mem_Icc.mp hm1
  have hlo : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 (by omega : m ≠ 0)
  have hhi : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by omega) m
  have hk : Nat.log 2 m ≤ Nat.log 2 X := Nat.log_mono_right hX
  refine Finset.mem_biUnion.mpr ⟨Nat.log 2 m, Finset.mem_Icc.mpr ⟨Nat.zero_le _, hk⟩, ?_⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hlo, hhi⟩, hev, hG⟩

/-- Summing the dyadic blocks. -/
lemma card_exc_le (X X₀ : ℕ) (hX₀ : 4 ≤ X₀) (hX : 2 ≤ X)
    (hd : ∀ Y : ℕ, X₀ ≤ Y → (shiftExc Y).card ^ 5 ≤ Y ^ 4) :
    ((exc X).card : ℝ) ≤
      ((Nat.log 2 X + 1 : ℕ) : ℝ) * (2 * (X₀ : ℝ) + 2 * (X : ℝ) ^ (4 / 5 : ℝ)) := by
  have hsub : (exc X).card ≤ ∑ k ∈ Finset.Icc 0 (Nat.log 2 X), (block k).card :=
    (Finset.card_le_card (exc_subset_biUnion X)).trans Finset.card_biUnion_le
  have hcast : ((exc X).card : ℝ) ≤ ∑ k ∈ Finset.Icc 0 (Nat.log 2 X), ((block k).card : ℝ) := by
    have h1 : ((exc X).card : ℝ) ≤
        ((∑ k ∈ Finset.Icc 0 (Nat.log 2 X), (block k).card : ℕ) : ℝ) := Nat.cast_le.mpr hsub
    rwa [Nat.cast_sum] at h1
  refine hcast.trans ?_
  have hterm : ∀ k ∈ Finset.Icc 0 (Nat.log 2 X),
      ((block k).card : ℝ) ≤ 2 * (X₀ : ℝ) + 2 * (X : ℝ) ^ (4 / 5 : ℝ) := by
    intro k hk
    have hkK : k ≤ Nat.log 2 X := (Finset.mem_Icc.mp hk).2
    have hkX : 2 ^ k ≤ X := by
      calc 2 ^ k ≤ 2 ^ Nat.log 2 X := Nat.pow_le_pow_right (by omega) hkK
        _ ≤ X := Nat.pow_log_le_self 2 (by omega : X ≠ 0)
    exact card_block_le hX₀ hX hkX hd
  calc ∑ k ∈ Finset.Icc 0 (Nat.log 2 X), ((block k).card : ℝ)
      ≤ ∑ _k ∈ Finset.Icc 0 (Nat.log 2 X), (2 * (X₀ : ℝ) + 2 * (X : ℝ) ^ (4 / 5 : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = ((Finset.Icc 0 (Nat.log 2 X)).card : ℝ) *
          (2 * (X₀ : ℝ) + 2 * (X : ℝ) ^ (4 / 5 : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = ((Nat.log 2 X + 1 : ℕ) : ℝ) * (2 * (X₀ : ℝ) + 2 * (X : ℝ) ^ (4 / 5 : ℝ)) := by
        rw [Nat.card_Icc]
        have hcard : Nat.log 2 X + 1 - 0 = Nat.log 2 X + 1 := by omega
        rw [hcard]

/-- A logarithm is beaten by a small power. -/
lemma log_bound {X : ℕ} (hX : 2 ≤ X) :
    ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤ 41 * (X : ℝ) ^ (1 / 20 : ℝ) := by
  have hcast : ((Nat.log 2 X + 1 : ℕ) : ℝ) = ((Nat.log 2 X : ℕ) : ℝ) + 1 := by
    push_cast
    ring
  have h1 : 2 ^ Nat.log 2 X ≤ X := Nat.pow_log_le_self 2 (by omega : X ≠ 0)
  have h1r : (2 : ℝ) ^ (Nat.log 2 X : ℕ) ≤ (X : ℝ) := by exact_mod_cast h1
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  have hlog : Real.log ((2 : ℝ) ^ (Nat.log 2 X : ℕ)) ≤ Real.log (X : ℝ) :=
    Real.log_le_log (by positivity) h1r
  have hlog2 : Real.log ((2 : ℝ) ^ (Nat.log 2 X : ℕ)) = ((Nat.log 2 X : ℕ) : ℝ) * Real.log 2 := by
    rw [Real.log_pow]
  have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hK0 : (0 : ℝ) ≤ ((Nat.log 2 X : ℕ) : ℝ) := Nat.cast_nonneg _
  have hK : ((Nat.log 2 X : ℕ) : ℝ) ≤ 2 * Real.log (X : ℝ) := by
    have hstep : ((Nat.log 2 X : ℕ) : ℝ) * Real.log 2 ≤ Real.log (X : ℝ) := by linarith
    have hhalf : ((Nat.log 2 X : ℕ) : ℝ) * (1 / 2 : ℝ) ≤ ((Nat.log 2 X : ℕ) : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left hl2 hK0
    linarith
  have hrp : Real.log (X : ℝ) = 20 * Real.log ((X : ℝ) ^ (1 / 20 : ℝ)) := by
    rw [Real.log_rpow hXpos]
    ring
  have hsub : Real.log ((X : ℝ) ^ (1 / 20 : ℝ)) ≤ (X : ℝ) ^ (1 / 20 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hrp1 : (1 : ℝ) ≤ (X : ℝ) ^ (1 / 20 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ X)) (by norm_num)
  rw [hcast]
  linarith

/-- The block sum with the logarithm and the constant kept explicit. -/
lemma exc_le_17_20 (X X₀ : ℕ) (hX₀ : 4 ≤ X₀) (hX : 2 ≤ X)
    (hd : ∀ Y : ℕ, X₀ ≤ Y → (shiftExc Y).card ^ 5 ≤ Y ^ 4) :
    ((exc X).card : ℝ) ≤ 41 * (2 * (X₀ : ℝ) + 2) * (X : ℝ) ^ (17 / 20 : ℝ) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  have hrp1 : (1 : ℝ) ≤ (X : ℝ) ^ (4 / 5 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ X)) (by norm_num)
  have hfac : 2 * (X₀ : ℝ) + 2 * (X : ℝ) ^ (4 / 5 : ℝ) ≤
      (2 * (X₀ : ℝ) + 2) * (X : ℝ) ^ (4 / 5 : ℝ) := by
    have hA : 2 * (X₀ : ℝ) ≤ 2 * (X₀ : ℝ) * (X : ℝ) ^ (4 / 5 : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hrp1 (by positivity : (0 : ℝ) ≤ 2 * (X₀ : ℝ))
      linarith
    linarith
  have hmul : (X : ℝ) ^ (1 / 20 : ℝ) * (X : ℝ) ^ (4 / 5 : ℝ) = (X : ℝ) ^ (17 / 20 : ℝ) := by
    rw [← Real.rpow_add hXpos, show (1 / 20 : ℝ) + 4 / 5 = 17 / 20 by norm_num]
  have hA : ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤ 41 * (X : ℝ) ^ (1 / 20 : ℝ) := log_bound hX
  have hB : (0 : ℝ) ≤ ((Nat.log 2 X + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hC : (0 : ℝ) ≤ 2 * (X₀ : ℝ) + 2 * (X : ℝ) ^ (4 / 5 : ℝ) := by positivity
  have hprod := mul_le_mul hA hfac hC (by positivity)
  calc ((exc X).card : ℝ)
      ≤ ((Nat.log 2 X + 1 : ℕ) : ℝ) * (2 * (X₀ : ℝ) + 2 * (X : ℝ) ^ (4 / 5 : ℝ)) :=
        card_exc_le X X₀ hX₀ hX hd
    _ ≤ (41 * (X : ℝ) ^ (1 / 20 : ℝ)) * ((2 * (X₀ : ℝ) + 2) * (X : ℝ) ^ (4 / 5 : ℝ)) :=
        hprod
    _ = 41 * (2 * (X₀ : ℝ) + 2) * ((X : ℝ) ^ (1 / 20 : ℝ) * (X : ℝ) ^ (4 / 5 : ℝ)) := by ring
    _ = 41 * (2 * (X₀ : ℝ) + 2) * (X : ℝ) ^ (17 / 20 : ℝ) := by rw [hmul]

/-- A constant is eventually beaten by a small power. -/
lemma const_absorb (C : ℝ) (hC : 0 ≤ C) :
    ∃ N : ℕ, ∀ X : ℕ, N ≤ X → C ≤ (X : ℝ) ^ (1 / 20 : ℝ) := by
  refine ⟨max 1 ⌈C ^ 20⌉₊, ?_⟩
  intro X hX
  have hXc : C ^ 20 ≤ (X : ℝ) := by
    have h1 : (⌈C ^ 20⌉₊ : ℝ) ≤ (X : ℝ) := by
      exact_mod_cast le_trans (le_max_right _ _) hX
    have h2 : C ^ 20 ≤ (⌈C ^ 20⌉₊ : ℝ) := Nat.le_ceil _
    linarith
  have h3 := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ C ^ 20) hXc
    (by norm_num : (0 : ℝ) ≤ 1 / 20)
  have hcc : ((C : ℝ) ^ 20) ^ (1 / 20 : ℝ) = C := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hC]
    norm_num [Real.rpow_one]
  linarith

/-- The final power saving. -/
lemma exc_bound (X₀ : ℕ) (hX₀ : 4 ≤ X₀)
    (hd : ∀ Y : ℕ, X₀ ≤ Y → (shiftExc Y).card ^ 5 ≤ Y ^ 4) :
    ∃ N : ℕ, ∀ X : ℕ, N ≤ X → ((exc X).card : ℝ) ≤ (X : ℝ) ^ (9 / 10 : ℝ) := by
  obtain ⟨N, hN⟩ := const_absorb (41 * (2 * (X₀ : ℝ) + 2)) (by positivity)
  refine ⟨max 2 N, ?_⟩
  intro X hX
  have hX2 : 2 ≤ X := le_trans (le_max_left _ _) hX
  have hC : 41 * (2 * (X₀ : ℝ) + 2) ≤ (X : ℝ) ^ (1 / 20 : ℝ) :=
    hN X (le_trans (le_max_right _ _) hX)
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  calc ((exc X).card : ℝ)
      ≤ 41 * (2 * (X₀ : ℝ) + 2) * (X : ℝ) ^ (17 / 20 : ℝ) :=
        exc_le_17_20 X X₀ hX₀ hX2 hd
    _ ≤ (X : ℝ) ^ (1 / 20 : ℝ) * (X : ℝ) ^ (17 / 20 : ℝ) :=
        mul_le_mul_of_nonneg_right hC (by positivity)
    _ = (X : ℝ) ^ (9 / 10 : ℝ) := by
        rw [← Real.rpow_add hXpos, show (1 / 20 : ℝ) + 17 / 20 = 9 / 10 by norm_num]

end Conjectures.Cuts.Taskef763cb561455357f5b15e94_aux

theorem Conjectures.Cuts.Taskef763cb561455357f5b15e94 :
    ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ x1 < (1 : ℝ) ∧ ∃ (x2 : ℕ), ∀ (x3 : ℕ), x2 ≤ x3 → Odd x3 → (↑{x6 ∈ Finset.Icc (4 : ℕ) x3 | Even x6 ∧ {x7 ∈ Finset.range (x6 + (1 : ℕ)) | Nat.Prime x7 ∧ Nat.Prime (x6 - x7)}.card = (0 : ℕ)}.card : ℝ) ≤ (↑x3 : ℝ) ^ ((1 : ℝ) - x1) := by
  obtain ⟨X₀, hX₀⟩ := Conjectures.Goldbach.BinaryShiftExceptionUnion
  have hX₀' : 4 ≤ max X₀ 4 := le_max_right _ _
  have hd : ∀ Y : ℕ, max X₀ 4 ≤ Y →
      (Conjectures.Cuts.Taskef763cb561455357f5b15e94_aux.shiftExc Y).card ^ 5 ≤ Y ^ 4 := by
    intro Y hY
    exact hX₀ Y (le_trans (le_max_left _ _) hY)
  obtain ⟨N, hN⟩ := Conjectures.Cuts.Taskef763cb561455357f5b15e94_aux.exc_bound
    (max X₀ 4) hX₀' hd
  refine ⟨1 / 10, by norm_num, by norm_num, N, ?_⟩
  intro x3 hx3 _
  have hmain : ((Conjectures.Cuts.Taskef763cb561455357f5b15e94_aux.exc x3).card : ℝ) ≤
      (x3 : ℝ) ^ (9 / 10 : ℝ) := hN x3 hx3
  have hset : {x6 ∈ Finset.Icc (4 : ℕ) x3 | Even x6 ∧
      {x7 ∈ Finset.range (x6 + (1 : ℕ)) | Nat.Prime x7 ∧ Nat.Prime (x6 - x7)}.card = (0 : ℕ)} =
      Conjectures.Cuts.Taskef763cb561455357f5b15e94_aux.exc x3 := rfl
  rw [hset]
  have hexp : (1 : ℝ) - (1 / 10 : ℝ) = 9 / 10 := by norm_num
  rw [hexp]
  exact hmain
