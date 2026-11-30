import Mathlib
import Conjectures.Goldbach.BinaryShiftExceptionUnion
import Conjectures.Cuts.Task1a8aa0206aba2aaafc6f8c68

-- The smooth prime estimates and divisor classes use the Goldbach community
-- module BinaryShiftExceptionUnion, from commit
-- 95e6a12b38ad50f4ab7d1b22ef41cff1a7f82ee6, under Apache-2.0.
-- The upstream analytical and arithmetic credits apply to the adapted estimates.
-- The adaptations of GoldbachSignedPairs.signed_floor_from_fixed_modulus_bound
-- and its cutoff construction follow upstream lines 21304-21397 and 21612-21640.
-- The common prime weight is retained on both arcs.
-- The exact digit population and Fourier identity use the community result
-- Task1a8aa0206aba2aaafc6f8c68, commit ee23b0f49e17f4f3b8508915bbb7f38d2ee0898c.
-- Public method observations: https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/5940
-- All finite block contraction, carry counting, density and transfer steps below
-- are included here as ordinary mathematical declarations.

-- Component Conjectures.Cuts.Cut89f9896619e9fd0e6c76a5cd
section

theorem Conjectures.Cuts.Cut89f9896619e9fd0e6c76a5cd
    (h_moment :
      let e : ℕ → ℝ → ℂ := fun n t =>
        Complex.exp (((2 * Real.pi * ((n : ℝ) * t) : ℝ) : ℂ) * Complex.I)
      ∀ b : ℕ, 2 ≤ b → ∀ D ⊆ Finset.range b, 3 ≤ D.card →
      let A : ℕ → Finset ℕ := fun j =>
        {n ∈ Finset.range (b ^ (j + 1)) |
          (∀ i < j + 1, n / b ^ i % b ∈ D) ∧
          ∀ i < (j + 1) - 1, n / b ^ i % b ≠ n / b ^ (i + 1) % b}
      ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ s : ℕ, 0 < s ∧ ∃ K : ℝ, 0 < K ∧ ∀ j : ℕ,
        (∫ t : ℝ in (0 : ℝ)..1, ‖∑ n ∈ A j, e n t‖ ^ (2 * s)) ≤
          K * ((A j).card : ℝ) ^ (2 * s) * ((b ^ (j + 1) : ℕ) : ℝ) ^ (-1 + ε))
    (h_geometry :
      ∀ b : ℕ, 2 ≤ b → ∀ D ⊆ Finset.range b, 3 ≤ D.card →
      let A : ℕ → Finset ℕ := fun j =>
        {n ∈ Finset.range (b ^ (j + 1)) |
          (∀ i < j + 1, n / b ^ i % b ∈ D) ∧
          ∀ i < (j + 1) - 1, n / b ^ i % b ≠ n / b ^ (i + 1) % b}
      (∀ j : ℕ, 0 < j → ∀ n ∈ A j, b ^ (j + 1) ≤ b ^ 2 * n) ∧
      (∃ η K : ℝ, 0 < η ∧ 0 < K ∧ ∀ j m : ℕ, 1 ≤ m → m ≤ b ^ (j + 1) →
        (((A j).filter (fun n => m ∣ n)).card : ℝ) ≤ K * ((A j).card : ℝ) * (m : ℝ) ^ (-η)))
    (h_transfer :
      let e : ℕ → ℝ → ℂ := fun n t =>
        Complex.exp (((2 * Real.pi * ((n : ℝ) * t) : ℝ) : ℂ) * Complex.I)
      let bad : ℕ → Prop := fun n =>
        Even n ∧ ¬ ∃ p < n + 1, Nat.Prime p ∧ Nat.Prime (n - p)
      ∀ b d : ℕ, 2 ≤ b → 3 ≤ d → d ≤ b → ∀ A : ℕ → Finset ℕ,
      (∀ j, A j ⊆ Finset.range (b ^ (j + 1))) →
      (∀ j, (A j).card = d * (d - 1) ^ j) →
      (∀ j : ℕ, 0 < j → ∀ n ∈ A j, b ^ (j + 1) ≤ b ^ 2 * n) →
      (∃ η K : ℝ, 0 < η ∧ 0 < K ∧ ∀ j m : ℕ, 1 ≤ m → m ≤ b ^ (j + 1) →
        (((A j).filter (fun n => m ∣ n)).card : ℝ) ≤ K * ((A j).card : ℝ) * (m : ℝ) ^ (-η)) →
      (∀ ε : ℝ, 0 < ε → ε < 1 → ∃ s : ℕ, 0 < s ∧ ∃ K : ℝ, 0 < K ∧ ∀ j : ℕ,
        (∫ t : ℝ in (0 : ℝ)..1, ‖∑ n ∈ A j, e n t‖ ^ (2 * s)) ≤
          K * ((A j).card : ℝ) ^ (2 * s) * ((b ^ (j + 1) : ℕ) : ℝ) ^ (-1 + ε)) →
      ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∀ j : ℕ,
        (∫ t : ℝ in (0 : ℝ)..1, (∑ n ∈ A j, e n t) *
          (starRingEnd ℂ : ℂ → ℂ) (∑ n ∈ Finset.range (b ^ (j + 1)) with bad n, e n t)).re ≤
          C * (1 + (↑(d * (d - 1) ^ j) : ℝ)) ^ (1 - δ)) :
    (have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * ((↑x1 : ℝ) * x2)) : ℂ) * Complex.I); have x2 : ℕ → Finset ℕ → ℕ → ℕ → ℝ → ℂ := fun (x2 : ℕ) (x3 : Finset ℕ) (x4 : ℕ) => Nat.rec (motive := fun (x5 : ℕ) => ℕ → ℝ → ℂ) x1 (fun (x5 : ℕ) (x6 : ℕ → ℝ → ℂ) (x7 : ℕ) (x8 : ℝ) => x1 (x7 * x2 ^ (x5 + (1 : ℕ))) x8 * ∑ x9 ∈ x3 with x9 ≠ x7, x6 x9 x8) x4; let x3 : ℕ → Prop := fun (x3 : ℕ) => Even x3 ∧ ¬∃ x4 < x3 + (1 : ℕ), Nat.Prime x4 ∧ Nat.Prime (x3 - x4); ∀ (x4 : ℕ), (2 : ℕ) ≤ x4 → ∀ x6 ⊆ Finset.range x4, (3 : ℕ) ≤ x6.card → ∃ (x9 : ℝ) (x10 : ℝ), (0 : ℝ) < x9 ∧ x9 < (1 : ℝ) ∧ (0 : ℝ) < x10 ∧ ∀ (x11 : ℕ), (∫ (x12 : ℝ) in (0 : ℝ)..(1 : ℝ), (∑ x13 ∈ x6, x2 x4 x6 x11 x13 x12) * (starRingEnd ℂ : ℂ → ℂ) (∑ x13 ∈ Finset.range (x4 ^ (x11 + (1 : ℕ))) with x3 x13, x1 x13 x12)).re ≤ x10 * ((1 : ℝ) + (↑(x6.card * (x6.card - (1 : ℕ)) ^ x11) : ℝ)) ^ ((1 : ℝ) - x9)) := by
  intro e P bad b hb D hDb hd
  classical
  let A : ℕ → Finset ℕ := fun j =>
    {n ∈ Finset.range (b ^ (j + 1)) |
      (∀ i < j + 1, n / b ^ i % b ∈ D) ∧
      ∀ i < (j + 1) - 1, n / b ^ i % b ≠ n / b ^ (i + 1) % b}
  have htwo : 2 ≤ D.card := by omega
  have hdb : D.card ≤ b := by simpa using Finset.card_le_card hDb
  have hsub : ∀ j, A j ⊆ Finset.range (b ^ (j + 1)) := fun _ => Finset.filter_subset _ _
  have hpop : ∀ j, (A j).card = D.card * (D.card - 1) ^ j := fun j =>
    (Conjectures.Cuts.Task1a8aa0206aba2aaafc6f8c68 b hb D hDb htwo j).2
  obtain ⟨haway, hdiv⟩ := h_geometry b hb D hDb hd
  obtain ⟨δ, C, hδ, hδ1, hC, hbound⟩ :=
    h_transfer b D.card hb hd hdb A hsub hpop haway hdiv (h_moment b hb D hDb hd)
  refine ⟨δ, C, hδ, hδ1, hC, fun j => ?_⟩
  have hpoly : ∀ t : ℝ, (∑ n ∈ A j, e n t) = ∑ a ∈ D, P b D j a t :=
    (Conjectures.Cuts.Task1a8aa0206aba2aaafc6f8c68 b hb D hDb htwo j).1
  simp_rw [← hpoly]
  exact hbound j

end

-- Component GeometryComplete
section

namespace DigitDensity

theorem prefix_scale_bound {b r k m T A : ℕ}
    (hb : 2 ≤ b) (hr : 2 ≤ r) (hm : 0 < m)
    (hscale : m ≤ b ^ (k + 1)) (hcount : T * r ^ k ≤ A) :
    (T : ℝ) ≤ (r : ℝ) * (A : ℝ) * (m : ℝ) ^ (-(Real.log r / Real.log b)) := by
  have hb' : 1 < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hr' : 1 < (r : ℝ) := by exact_mod_cast (by omega : 1 < r)
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hη : 0 < Real.log (r : ℝ) / Real.log (b : ℝ) :=
    div_pos (Real.log_pos hr') (Real.log_pos hb')
  have hbase : (b : ℝ) ^ (Real.log r / Real.log b) = r := by
    rw [Real.rpow_def_of_pos (by positivity)]
    have hlog : Real.log (b : ℝ) * (Real.log r / Real.log b) = Real.log r := by
      field_simp [(Real.log_pos hb').ne']
    rw [hlog, Real.exp_log (by positivity)]
  have hpow : (m : ℝ) ^ (Real.log r / Real.log b) ≤ (r : ℝ) ^ (k + 1) := by
    calc
      _ ≤ ((b : ℝ) ^ (k + 1)) ^ (Real.log r / Real.log b) :=
        Real.rpow_le_rpow hm'.le (by exact_mod_cast hscale) hη.le
      _ = (r : ℝ) ^ (k + 1) := by
        rw [← Real.rpow_natCast_mul (by positivity), mul_comm, Real.rpow_mul_natCast (by positivity), hbase]
  rw [Real.rpow_neg hm'.le, ← div_eq_mul_inv]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hm' _)).2
  calc
    _ ≤ (T : ℝ) * (r : ℝ) ^ (k + 1) := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = (r : ℝ) * ((T : ℝ) * (r : ℝ) ^ k) := by rw [pow_succ]; ring
    _ ≤ (r : ℝ) * (A : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hcount) (by positivity)

end DigitDensity

namespace DigitGeometry

abbrev Words (b : ℕ) (D : Finset ℕ) (L : ℕ) : Finset ℕ :=
  Conjectures.Cuts.Task1a8aa0206aba2aaafc6f8c68_aux.W b D L

theorem mem_words {b L n : ℕ} {D : Finset ℕ} :
    n ∈ Words b D L ↔ n < b ^ L ∧
      (∀ i < L, n / b ^ i % b ∈ D) ∧
      ∀ i < L - 1, n / b ^ i % b ≠ n / b ^ (i + 1) % b := by
  simp [Words, Conjectures.Cuts.Task1a8aa0206aba2aaafc6f8c68_aux.W]

theorem population (b : ℕ) (hb : 2 ≤ b) (D : Finset ℕ)
    (hD : D ⊆ Finset.range b) (hd : 2 ≤ D.card) (j : ℕ) :
    (Words b D (j + 1)).card = D.card * (D.card - 1) ^ j :=
  (Conjectures.Cuts.Task1a8aa0206aba2aaafc6f8c68 b hb D hD hd j).2

theorem prefix_mem (b : ℕ) (hb : 0 < b) (D : Finset ℕ)
    (L k n : ℕ) (hn : n ∈ Words b D (L + k)) :
    n / b ^ k ∈ Words b D L := by
  obtain ⟨hnlt, hdigits, hadj⟩ := mem_words.mp hn
  apply mem_words.mpr
  refine ⟨?_, ?_, ?_⟩
  · apply (Nat.div_lt_iff_lt_mul (pow_pos hb k)).mpr
    simpa only [pow_add] using hnlt
  · intro i hi
    have h := hdigits (k + i) (by omega)
    simpa only [Nat.div_div_eq_div_mul, ← pow_add] using h
  · intro i hi
    have h := hadj (k + i) (by omega)
    simpa only [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_assoc] using h

theorem eq_of_dvd_of_div_eq {q m x y : ℕ} (hq : 0 < q) (hqm : q ≤ m)
    (hx : m ∣ x) (hy : m ∣ y) (hdiv : x / q = y / q) : x = y := by
  have hxy : y - x < q := by
    have h1 := Nat.mod_add_div x q
    have h2 := Nat.mod_add_div y q
    have hr := Nat.mod_lt y hq
    rw [hdiv] at h1
    omega
  have hyx : x - y < q := by
    have h1 := Nat.mod_add_div x q
    have h2 := Nat.mod_add_div y q
    have hr := Nat.mod_lt x hq
    rw [hdiv] at h1
    omega
  have h1 := Nat.eq_zero_of_dvd_of_lt (Nat.dvd_sub hy hx) (hxy.trans_le hqm)
  have h2 := Nat.eq_zero_of_dvd_of_lt (Nat.dvd_sub hx hy) (hyx.trans_le hqm)
  omega

theorem multiples_le_prefixes (b : ℕ) (hb : 0 < b) (D : Finset ℕ)
    (L k m : ℕ) (hscale : b ^ k ≤ m) :
    ((Words b D (L + k)).filter (fun n => m ∣ n)).card ≤ (Words b D L).card := by
  classical
  apply Finset.card_le_card_of_injOn (fun n => n / b ^ k)
  · intro n hn
    exact prefix_mem b hb D L k n (Finset.mem_filter.mp hn).1
  · intro x hx y hy hxy
    exact eq_of_dvd_of_div_eq (pow_pos hb k) hscale
      (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 hxy

theorem multiples_scaled_le_population (b : ℕ) (hb : 2 ≤ b) (D : Finset ℕ)
    (hD : D ⊆ Finset.range b) (hd : 2 ≤ D.card) (j k m : ℕ)
    (hkj : k ≤ j) (hscale : b ^ k ≤ m) :
    (((Words b D (j + 1)).filter (fun n => m ∣ n)).card) * (D.card - 1) ^ k ≤
      (Words b D (j + 1)).card := by
  have hlen : (j - k + 1) + k = j + 1 := by omega
  have hc := multiples_le_prefixes b (by omega) D (j - k + 1) k m hscale
  rw [hlen, population b hb D hD hd (j - k)] at hc
  rw [population b hb D hD hd j]
  calc
    _ ≤ (D.card * (D.card - 1) ^ (j - k)) * (D.card - 1) ^ k :=
      Nat.mul_le_mul_right _ hc
    _ = D.card * (D.card - 1) ^ j := by
      rw [Nat.mul_assoc, ← pow_add, Nat.sub_add_cancel hkj]

theorem exists_prefix_scale (b j m : ℕ) (hm : 1 ≤ m) (hcap : m ≤ b ^ (j + 1)) :
    ∃ k : ℕ, k ≤ j ∧ b ^ k ≤ m ∧ m ≤ b ^ (k + 1) := by
  induction j with
  | zero => exact ⟨0, le_rfl, by simpa using hm, hcap⟩
  | succ j ih =>
    by_cases hsmall : m ≤ b ^ (j + 1)
    · obtain ⟨k, hkj, hk, hkm⟩ := ih hsmall
      exact ⟨k, by omega, hk, hkm⟩
    · exact ⟨j + 1, le_rfl, by omega, hcap⟩

theorem away_from_zero (b : ℕ) (hb : 2 ≤ b) (D : Finset ℕ)
    (j : ℕ) (hj : 0 < j) (n : ℕ) (hn : n ∈ Words b D (j + 1)) :
    b ^ (j + 1) ≤ b ^ 2 * n := by
  have hnlow : b ^ (j - 1) ≤ n := by
    by_contra h
    have hlt : n < b ^ (j - 1) := by omega
    have hmid : n < b ^ j :=
      hlt.trans_le (pow_le_pow_right' (by omega : 1 ≤ b) (Nat.sub_le j 1))
    have hadj := (mem_words.mp hn).2.2 (j - 1) (by omega)
    have hj' : j - 1 + 1 = j := by omega
    simp only [hj', Nat.div_eq_of_lt hlt, Nat.div_eq_of_lt hmid, Nat.zero_mod] at hadj
    exact hadj rfl
  have hexp : 2 + (j - 1) = j + 1 := by omega
  calc
    b ^ (j + 1) = b ^ 2 * b ^ (j - 1) := by rw [← pow_add, hexp]
    _ ≤ b ^ 2 * n := Nat.mul_le_mul_left _ hnlow

end DigitGeometry

namespace DigitGeometry

theorem geometry :
    ∀ b : ℕ, 2 ≤ b → ∀ D ⊆ Finset.range b, 3 ≤ D.card →
    let A : ℕ → Finset ℕ := fun j =>
      {n ∈ Finset.range (b ^ (j + 1)) |
        (∀ i < j + 1, n / b ^ i % b ∈ D) ∧
        ∀ i < (j + 1) - 1, n / b ^ i % b ≠ n / b ^ (i + 1) % b}
    (∀ j : ℕ, 0 < j → ∀ n ∈ A j, b ^ (j + 1) ≤ b ^ 2 * n) ∧
    (∃ η K : ℝ, 0 < η ∧ 0 < K ∧ ∀ j m : ℕ, 1 ≤ m → m ≤ b ^ (j + 1) →
      (((A j).filter (fun n => m ∣ n)).card : ℝ) ≤
        K * ((A j).card : ℝ) * (m : ℝ) ^ (-η)) := by
  intro b hb D hD hd A
  constructor
  · intro j hj n hn
    exact away_from_zero b hb D j hj n hn
  · have hr : 2 ≤ D.card - 1 := by omega
    have hrR : 1 < ((D.card - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 1 < D.card - 1 by omega)
    have hbR : 1 < (b : ℝ) := by exact_mod_cast (show 1 < b by omega)
    refine ⟨Real.log (D.card - 1 : ℕ) / Real.log b, (D.card - 1 : ℕ),
      div_pos (Real.log_pos hrR) (Real.log_pos hbR), by positivity, ?_⟩
    intro j m hm hcap
    obtain ⟨k, hkj, hlo, hhi⟩ := exists_prefix_scale b j m hm hcap
    exact DigitDensity.prefix_scale_bound hb hr (by omega) hhi
      (multiples_scaled_le_population b hb D hD (by omega) j k m hkj hlo)

end DigitGeometry

end

-- Component StructuredMajorFloor
section

namespace GoldbachA2a55.StructuredMajorFloor

open Finset Filter Complex
open GoldbachSignedPairs GoldbachWeightedMajorResidual
open GoldbachWeightedException (majorCoefficient)
open scoped Classical

noncomputable section

private theorem three_point_norm (a b c : ℂ) :
    ‖a - c‖ ≤ ‖a - b‖ + ‖b - c‖ := by
  rw [show a - c = (a - b) + (b - c) by ring]
  exact norm_add_le _ _

private theorem bootstrap_cutoff_bounds (X : ℕ) (hX : 2 ^ 200 ≤ 4 * X) :
    let x := (((4 * X : ℕ) : ℝ))
    let y := x ^ (41 / 200 : ℝ)
    x ^ (203 / 1000 : ℝ) ≤ 2 * (⌊y⌋₊ : ℝ) ∧
      x ^ (1 / 5 : ℝ) ≤ (⌊y⌋₊ : ℝ) ∧ (⌊y⌋₊ : ℝ) ≤ y := by
  intro x y
  have hXr : (2 : ℝ) ^ 200 ≤ x := by
    change (2 : ℝ) ^ 200 ≤ ((4 * X : ℕ) : ℝ)
    exact_mod_cast hX
  have hx1 : 1 ≤ x := (show (1 : ℝ) ≤ (2 : ℝ) ^ 200 by norm_num).trans hXr
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have ha := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ (2 : ℝ) ^ 200) hXr
    (by norm_num : (0 : ℝ) ≤ 1 / 200)
  rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)] at ha
  norm_num at ha
  have hm : 2 * x ^ (1 / 5 : ℝ) ≤ y := calc
    _ ≤ x ^ (1 / 200 : ℝ) * x ^ (1 / 5 : ℝ) :=
      mul_le_mul_of_nonneg_right ha (by positivity)
    _ = y := by rw [← Real.rpow_add hx0]; norm_num [y]
  have hy0 : 0 ≤ y := Real.rpow_nonneg hx0.le _
  have h1 : 1 ≤ x ^ (1 / 5 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hfloor : y < (⌊y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one y
  have hpow : x ^ (203 / 1000 : ℝ) ≤ y :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  refine ⟨hpow.trans ?_, ?_, Nat.floor_le hy0⟩
  · linarith only [hfloor, hm, h1]
  · linarith only [hfloor, hm, h1]

private def bootstrapCutoff : GoldbachMajorCutoff where
  value X := ⌊((4 * X : ℕ) : ℝ) ^ (41 / 200 : ℝ)⌋₊
  lower X hX := (bootstrap_cutoff_bounds X hX).1
  principalLower X hX := (bootstrap_cutoff_bounds X hX).2.1
  upper X hX := (bootstrap_cutoff_bounds X hX).2.2

section FixedCutoff

variable [C : GoldbachMajorCutoff]

set_option maxHeartbeats 3500000 in
theorem signed_floor_under_class_modulus {θ η L : ℝ}
    (hθ : 0 ≤ θ) (hθ₁ : θ < 1)
    (hSharp : FixedModulusClassBound θ) (hη : 0 < η) (hL : 0 ≤ L)
    (hSep : SeparatedSpectralCutoff η L)
    (hCapped : ∀ᶠ X : ℕ in atTop, ∀ m : ℕ, 0 < m → Even m →
      ‖shortSmoothCoefficient X m - cappedSmoothCoefficient X m L‖ ≤
        ((1 - θ) / 40) * (X : ℝ) * globalOrdinarySingularSeries m) :
    ∃ (H : ℕ) (c : ℝ), 0 < H ∧ 0 < c ∧
      ∀ᶠ X : ℕ in atTop,
        ∀ m ∈ GoldbachCenterWindows.centralWindow X, Even m →
          (classModulus (cappedGlobalModes X L) globalLevel H m : ℝ) ≤
            (X : ℝ) ^ (81 / 400 : ℝ) →
          c * (X : ℝ) ≤ (shortSignedCoefficient X m).re := by
  classical
  let ε := (1 - θ) / 40
  have hε : 0 < ε := div_pos (sub_pos.mpr hθ₁) (by norm_num)
  obtain ⟨K, H, hK, hH, hSupport⟩ := eventually_norm_capped_sub_supported_le hε L
  obtain ⟨A, hA, hFull⟩ := eventually_norm_supportedSmooth_sub_full_le hη hSep (H := H) hK
  obtain ⟨T, hT, hCompact⟩ := eventually_norm_supportedFull_sub_compact_le hε L K H
  obtain ⟨s, hs, hSing⟩ := globalOrdinarySingularSeries_pos_uniform
  have hSharp' := eventually_compact_class_mass_bound (K := K) hθ hSharp hH hL
    (zero_le_one.trans hT)
  refine ⟨H, ((1 - θ) / 8) * s, hH, mul_pos (by linarith only [hθ₁]) hs, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_norm_shortSigned_sub_smooth_le hε,
    hCapped, hSupport, hFull, hCompact, hSharp',
    eventually_const_mul_neg_power_le (div_pos hη (by norm_num : (0 : ℝ) < 16)) hε A,
    eventually_compactFullCoefficient_re_lower hK hH hL (zero_le_one.trans hT) hθ₁.le]
    with X hX hsmooth hcap hsupp hfull hcompact hsharp hSmall hP m hm he hMod
  obtain ⟨hm₁, hm₂⟩ := GoldbachCenterWindows.mem_centralWindow.mp hm
  have hm0 : 0 < m := by omega
  have hmX : m ≤ 4 * X := by omega
  have hx : (0 : ℝ) < X := by exact_mod_cast (show 0 < X from hX)
  have hLeft : (5 / 2 : ℝ) * (X : ℝ) ≤ (m : ℝ) := by
    have h' : (5 : ℝ) * (X : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hm₁
    linarith only [h']
  have hRight : (m : ℝ) ≤ (7 / 2 : ℝ) * (X : ℝ) := by
    have h' : 2 * (m : ℝ) ≤ (7 : ℝ) * (X : ℝ) := by exact_mod_cast hm₂
    linarith only [h']
  let S := globalOrdinarySingularSeries m
  have hS : 0 ≤ S := (hs.trans (hSing m hm0 he)).le
  have a₁ := hsmooth m hm0 he
  have a₂ := hcap m hm0 he
  have a₃ := hsupp m hm0 he
  have a₄ : ‖supportedSmoothCoefficient X m L K H - supportedFullCoefficient X m L K H‖ ≤
      ε * (X : ℝ) * S := (hfull m hm0 hmX he hLeft hRight).trans (by
    change A * (X : ℝ) * S * (X : ℝ) ^ (-(η / 16)) ≤ ε * (X : ℝ) * S
    calc
      _ = (A * (X : ℝ) ^ (-(η / 16))) * ((X : ℝ) * S) := by ring
      _ ≤ ε * ((X : ℝ) * S) := mul_le_mul_of_nonneg_right hSmall (mul_nonneg hx.le hS)
      _ = _ := by ring)
  have a₅ := hcompact m hm0 hLeft hRight
  have hErr : ‖shortSignedCoefficient X m - compactFullCoefficient X m L T K H‖ ≤
      5 * ε * (X : ℝ) * S := by
    calc
      _ ≤ ‖shortSignedCoefficient X m - shortSmoothCoefficient X m‖ +
        ‖shortSmoothCoefficient X m - cappedSmoothCoefficient X m L‖ +
        ‖cappedSmoothCoefficient X m L - supportedSmoothCoefficient X m L K H‖ +
        ‖supportedSmoothCoefficient X m L K H - supportedFullCoefficient X m L K H‖ +
        ‖supportedFullCoefficient X m L K H - compactFullCoefficient X m L T K H‖ := by
          have h₁ := three_point_norm (shortSignedCoefficient X m)
            (supportedFullCoefficient X m L K H) (compactFullCoefficient X m L T K H)
          have h₂ := three_point_norm (shortSignedCoefficient X m)
            (supportedSmoothCoefficient X m L K H) (supportedFullCoefficient X m L K H)
          have h₃ := three_point_norm (shortSignedCoefficient X m)
            (cappedSmoothCoefficient X m L) (supportedSmoothCoefficient X m L K H)
          have h₄ := three_point_norm (shortSignedCoefficient X m)
            (shortSmoothCoefficient X m) (cappedSmoothCoefficient X m L)
          linarith only [h₁, h₂, h₃, h₄]
      _ ≤ _ := by linarith only [a₁, a₂, a₃, a₄, a₅,
        show (1 - θ) / 40 * (X : ℝ) * S = ε * (X : ℝ) * S by rfl]
  have hRe : (compactFullCoefficient X m L T K H).re - 5 * ε * (X : ℝ) * S ≤
      (shortSignedCoefficient X m).re := by
    have hh := (neg_le_neg (Complex.abs_re_le_norm
      (shortSignedCoefficient X m - compactFullCoefficient X m L T K H))).trans
      (neg_abs_le (shortSignedCoefficient X m - compactFullCoefficient X m L T K H).re)
    rw [Complex.sub_re] at hh
    linarith only [hErr, hh]
  have hFloor := hP m hm0 he hLeft hRight (hsharp m hm0 hMod)
  calc
    _ ≤ ((1 - θ) / 8) * (X : ℝ) * S := by
      have hs' := (hSing m hm0 he).le
      have hfac : 0 ≤ ((1 - θ) / 8) * (X : ℝ) :=
        mul_nonneg (div_nonneg (sub_nonneg.mpr hθ₁.le) (by norm_num)) hx.le
      calc
        _ = ((1 - θ) / 8) * (X : ℝ) * s := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hs' hfac
    _ ≤ _ := by
      have hr : ((1 - θ) / 8) * (X : ℝ) * S =
          (1 - θ) * ((X : ℝ) / 4) * S - 5 * ε * (X : ℝ) * S := by
        dsimp only [ε]
        ring
      linarith only [hFloor, hRe, hr]

theorem actual_floor_under_class_modulus {L : ℝ} {H : ℕ} {c : ℝ}
    (hc : 0 < c)
    (hFloor : ∀ᶠ X : ℕ in atTop,
      ∀ m ∈ GoldbachCenterWindows.centralWindow X, Even m →
        (classModulus (cappedGlobalModes X L) globalLevel H m : ℝ) ≤
          (X : ℝ) ^ (81 / 400 : ℝ) →
        c * (X : ℝ) ≤ (shortSignedCoefficient X m).re) :
    ∀ᶠ X : ℕ in atTop,
      ∀ m ∈ GoldbachCenterWindows.centralWindow X, Even m →
        (classModulus (cappedGlobalModes X L) globalLevel H m : ℝ) ≤
          (X : ℝ) ^ (81 / 400 : ℝ) →
        (c / 2) * (X : ℝ) ≤ (majorCoefficient X m).re := by
  filter_upwards [hFloor,
    signed_coefficient_error_le_eventually shortNearArcCorrection
      continuous_shortNearArcCorrection short_near_model_remainder_log_saving hc]
    with X hf herr
  intro m hm he hMod
  have hs := hf m hm he hMod
  change c * (X : ℝ) ≤ (signedModelCoefficient shortNearArcCorrection X m).re at hs
  have hd := herr m
  have hreal := (abs_le.mp (Complex.abs_re_le_norm
    (majorCoefficient X m - signedModelCoefficient shortNearArcCorrection X m))).1
  simp only [Complex.sub_re] at hreal
  linarith only [hs, hd, hreal]

end FixedCutoff

theorem exists_actual_floor :
    ∃ (C : GoldbachMajorCutoff) (L : ℝ) (H M : ℕ) (c : ℝ),
      0 ≤ L ∧ 0 < H ∧ 0 < c ∧
      (∀ᶠ X : ℕ in atTop, (@cappedGlobalModes C X L).card ≤ M) ∧
      (∀ᶠ X : ℕ in atTop,
        ∀ m ∈ GoldbachCenterWindows.centralWindow X, Even m →
          (classModulus (@cappedGlobalModes C X L) globalLevel H m : ℝ) ≤
            (X : ℝ) ^ (81 / 400 : ℝ) →
          c * (X : ℝ) ≤ (@majorCoefficient C X m).re) := by
  letI : GoldbachMajorCutoff := bootstrapCutoff
  obtain ⟨θ, hθ, hθ₁, hSharp⟩ := fixedModulusClassBound_via_public_square
  have hε : 0 < (1 - θ) / 40 := div_pos (sub_pos.mpr hθ₁) (by norm_num)
  obtain ⟨L, hL, hLBound⟩ := exists_uniform_gap_cap hε
  obtain ⟨C, η, hη, hSep⟩ := exists_majorCutoff_separated L
  letI : GoldbachMajorCutoff := C
  have hCap := hLBound.mono (fun X h => h C)
  obtain ⟨H, c, hH, hc, hFloor⟩ :=
    signed_floor_under_class_modulus hθ hθ₁ hSharp hη hL hSep hCap
  obtain ⟨M, hM⟩ := eventually_capped_mode_card_bounded L
  refine ⟨C, L, H, M, c / 2, hL, hH, by positivity, hM, ?_⟩
  exact actual_floor_under_class_modulus hc hFloor

end
end GoldbachA2a55.StructuredMajorFloor

end

-- Component SparseClassModulus
section

namespace SparseClassModulus

open Finset

private theorem dilution {A : Finset ℕ} {X C q : ℕ} {T η B : ℝ}
    (hsupport : ∀ n ∈ A, 0 < n ∧ n ≤ X) (hC : 0 < C)
    (hT : 0 < T) (hη : 0 ≤ η) (hB : 0 ≤ B) (hq : T < (q : ℝ))
    (hdiv : ∀ m : ℕ, 0 < m → m ≤ X →
      ((A.filter (fun n => m ∣ n)).card : ℝ) ≤ B * (m : ℝ)^(-η)) :
    ((A.filter (fun n => q ∣ C * n)).card : ℝ) ≤ B * (T / C)^(-η) := by
  let F := A.filter (fun n => q ∣ C * n)
  change (F.card : ℝ) ≤ _
  by_cases hf : F.Nonempty
  · let g := q.gcd C
    let d := q / g
    have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hC
    have hqpos : 0 < q := by exact_mod_cast hT.trans hq
    have hgq : g ∣ q := Nat.gcd_dvd_left _ _
    have hdg : d * g = q := Nat.div_mul_cancel hgq
    have hd : 0 < d := Nat.div_pos (Nat.le_of_dvd hqpos hgq) hg
    have hsub : F ⊆ A.filter (fun n => d ∣ n) := by
      intro n hn
      obtain ⟨hnA, hqn⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨hnA, (Nat.div_dvd_iff_dvd_mul hgq hg).2 (Nat.dvd_gcd_mul_iff_dvd_mul.2 hqn)⟩
    obtain ⟨n, hn⟩ := hf
    obtain ⟨hnA, hdn⟩ := mem_filter.mp (hsub hn)
    obtain ⟨hnpos, hnX⟩ := hsupport n hnA
    have hdX := (Nat.le_of_dvd hnpos hdn).trans hnX
    have hqC : q ≤ d * C := hdg ▸ Nat.mul_le_mul_left d (Nat.gcd_le_right q hC)
    have htl : T / C ≤ (d : ℝ) := (div_le_iff₀ (by positivity)).2
      (hq.le.trans (by exact_mod_cast hqC))
    calc
      _ ≤ ((A.filter (fun n => d ∣ n)).card : ℝ) := by exact_mod_cast card_le_card hsub
      _ ≤ _ := hdiv d hd hdX
      _ ≤ B * (T / C)^(-η) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (div_pos hT (by positivity)) htl (by linarith)) hB
  · rw [not_nonempty_iff_eq_empty.mp hf, card_empty, Nat.cast_zero]
    positivity

theorem large_modulus_bound {ι : Type*} [DecidableEq ι] (S : Finset ι) (level : ι → ℕ)
    {A : Finset ℕ} {X C : ℕ} {T η B : ℝ}
    (hsupport : ∀ n ∈ A, 0 < n ∧ n ≤ X) (hC : 0 < C)
    (hT : 0 < T) (hη : 0 ≤ η) (hB : 0 ≤ B)
    (hdiv : ∀ m : ℕ, 0 < m → m ≤ X →
      ((A.filter (fun n => m ∣ n)).card : ℝ) ≤ B * (m : ℝ)^(-η)) :
    ((A.filter (fun n => T < (((S.filter (fun i => level i ∣ C * n)).lcm level : ℕ) : ℝ))).card : ℝ)
      ≤ (2 : ℝ)^S.card * (B * (T / C)^(-η)) := by
  classical
  let key (n : ℕ) := S.filter (fun i => level i ∣ C * n)
  let E := A.filter (fun n => T < (((key n).lcm level : ℕ) : ℝ))
  change (E.card : ℝ) ≤ _
  have hmap : (E : Set ℕ).MapsTo key S.powerset :=
    fun _ _ => mem_powerset.mpr (filter_subset _ _)
  have hfiber (U : Finset ι) (_ : U ∈ S.powerset) :
      ((E.filter (fun n => key n = U)).card : ℝ) ≤ B * (T / C)^(-η) := by
    by_cases hq : T < ((U.lcm level : ℕ) : ℝ)
    · have hsub : E.filter (fun n => key n = U) ⊆ A.filter (fun n => U.lcm level ∣ C * n) := by
        intro n hn
        obtain ⟨hnE, heq⟩ := mem_filter.mp hn
        apply mem_filter.mpr
        refine ⟨(mem_filter.mp hnE).1, ?_⟩
        rw [← heq]
        exact lcm_dvd (fun i hi => (mem_filter.mp hi).2)
      exact (show ((E.filter (fun n => key n = U)).card : ℝ) ≤
          ((A.filter (fun n => U.lcm level ∣ C * n)).card : ℝ) by
            exact_mod_cast card_le_card hsub).trans (dilution hsupport hC hT hη hB hq hdiv)
    · have he : E.filter (fun n => key n = U) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro n hn
        obtain ⟨hnE, heq⟩ := mem_filter.mp hn
        have hlarge : T < (((key n).lcm level : ℕ) : ℝ) := (mem_filter.mp hnE).2
        exact hq (heq ▸ hlarge)
      rw [he,card_empty,Nat.cast_zero]
      positivity
  calc
    _ = ∑ n ∈ E, (1 : ℝ) := by simp
    _ = ∑ U ∈ S.powerset, ∑ n ∈ E.filter (fun n => key n = U), (1 : ℝ) :=
      (sum_fiberwise_of_maps_to hmap _).symm
    _ = ∑ U ∈ S.powerset, ((E.filter (fun n => key n = U)).card : ℝ) := by simp
    _ ≤ ∑ _U ∈ S.powerset, (B * (T / C)^(-η)) := sum_le_sum hfiber
    _ = _ := by simp [nsmul_eq_mul]

end SparseClassModulus

end

-- Component SparseMajorTransfer
section

namespace GoldbachA2a55.SparseMajorTransfer

open Finset Filter
open GoldbachSignedPairs
open GoldbachWeightedException (majorCoefficient)
open scoped Classical

noncomputable section

section FixedCutoff

variable [C : GoldbachMajorCutoff]

theorem transfer_at_scale {Y H M : ℕ} {L c : ℝ}
    (hY : 1 ≤ Y) (hH : 0 < H)
    (hModes : (cappedGlobalModes Y L).card ≤ M)
    (hFloor : ∀ n ∈ GoldbachCenterWindows.centralWindow Y, Even n →
      (classModulus (cappedGlobalModes Y L) globalLevel H n : ℝ) ≤
        (Y : ℝ) ^ (81 / 400 : ℝ) →
      c * (Y : ℝ) ≤ (majorCoefficient Y n).re)
    (A : Finset ℕ) (Xambient : ℕ) (B η : ℝ)
    (hsupport : ∀ n ∈ A, n ≤ Xambient) (hη : 0 ≤ η) (hB : 0 ≤ B)
    (hdiv : ∀ m : ℕ, 0 < m → m ≤ Xambient →
      ((A.filter (fun n => m ∣ n)).card : ℝ) ≤ B * (m : ℝ) ^ (-η)) :
    ∃ E : Finset ℕ,
      E ⊆ A ∩ GoldbachCenterWindows.centralWindow Y ∧
      (E.card : ℝ) ≤ (2 : ℝ) ^ M *
        (B * (((Y : ℝ) ^ (81 / 400 : ℝ)) / (H : ℝ)) ^ (-η)) ∧
      ∀ n ∈ A ∩ GoldbachCenterWindows.centralWindow Y, Even n → n ∉ E →
        c * (Y : ℝ) ≤ (majorCoefficient Y n).re := by
  classical
  let W := A ∩ GoldbachCenterWindows.centralWindow Y
  let E := W.filter (fun n =>
    (Y : ℝ) ^ (81 / 400 : ℝ) <
      (classModulus (cappedGlobalModes Y L) globalLevel H n : ℝ))
  have hWsupport : ∀ n ∈ W, 0 < n ∧ n ≤ Xambient := by
    intro n hn
    obtain ⟨hnA, hnWindow⟩ := mem_inter.mp hn
    obtain ⟨hnlo, _⟩ := GoldbachCenterWindows.mem_centralWindow.mp hnWindow
    exact ⟨by omega, hsupport n hnA⟩
  have hWdiv : ∀ m : ℕ, 0 < m → m ≤ Xambient →
      ((W.filter (fun n => m ∣ n)).card : ℝ) ≤ B * (m : ℝ) ^ (-η) := by
    intro m hm hmX
    have hsub : W.filter (fun n => m ∣ n) ⊆ A.filter (fun n => m ∣ n) := by
      intro n hn
      obtain ⟨hnW, hmn⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨(mem_inter.mp hnW).1, hmn⟩
    exact (show ((W.filter (fun n => m ∣ n)).card : ℝ) ≤
        ((A.filter (fun n => m ∣ n)).card : ℝ) by exact_mod_cast card_le_card hsub).trans
      (hdiv m hm hmX)
  have hT : 0 < (Y : ℝ) ^ (81 / 400 : ℝ) :=
    Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < Y by omega)) _
  have hCount := SparseClassModulus.large_modulus_bound (cappedGlobalModes Y L) globalLevel
    (A := W) (X := Xambient) (C := H) (T := (Y : ℝ) ^ (81 / 400 : ℝ))
    (η := η) (B := B) hWsupport hH hT hη hB hWdiv
  have hE : (E.card : ℝ) ≤ (2 : ℝ) ^ (cappedGlobalModes Y L).card *
      (B * (((Y : ℝ) ^ (81 / 400 : ℝ)) / (H : ℝ)) ^ (-η)) := by
    convert hCount using 1 <;> rfl
  refine ⟨E, filter_subset _ _, hE.trans ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hModes)
      (mul_nonneg hB (Real.rpow_nonneg (by positivity) _))
  · intro n hn he hnot
    have hMod : (classModulus (cappedGlobalModes Y L) globalLevel H n : ℝ) ≤
        (Y : ℝ) ^ (81 / 400 : ℝ) := by
      apply le_of_not_gt
      intro hlarge
      exact hnot (mem_filter.mpr ⟨hn, hlarge⟩)
    exact hFloor n (mem_inter.mp hn).2 he hMod

end FixedCutoff

theorem exists_sparse_actual_floor :
    ∃ (C : GoldbachMajorCutoff) (L : ℝ) (H M : ℕ) (c : ℝ),
      0 ≤ L ∧ 0 < H ∧ 0 < c ∧
      (∀ᶠ Y : ℕ in atTop, (@cappedGlobalModes C Y L).card ≤ M) ∧
      (∀ᶠ Y : ℕ in atTop,
        ∀ (A : Finset ℕ) (Xambient : ℕ) (B η : ℝ),
          (∀ n ∈ A, n ≤ Xambient) → 0 ≤ η → 0 ≤ B →
          (∀ m : ℕ, 0 < m → m ≤ Xambient →
            ((A.filter (fun n => m ∣ n)).card : ℝ) ≤ B * (m : ℝ) ^ (-η)) →
          ∃ E : Finset ℕ,
            E ⊆ A ∩ GoldbachCenterWindows.centralWindow Y ∧
            (E.card : ℝ) ≤ (2 : ℝ) ^ M *
              (B * (((Y : ℝ) ^ (81 / 400 : ℝ)) / (H : ℝ)) ^ (-η)) ∧
            ∀ n ∈ A ∩ GoldbachCenterWindows.centralWindow Y,
              Even n → n ∉ E → c * (Y : ℝ) ≤ (@majorCoefficient C Y n).re) := by
  obtain ⟨C, L, H, M, c, hL, hH, hc, hModes, hFloor⟩ :=
    StructuredMajorFloor.exists_actual_floor
  letI : GoldbachMajorCutoff := C
  refine ⟨C, L, H, M, c, hL, hH, hc, hModes, ?_⟩
  filter_upwards [hModes, hFloor, eventually_ge_atTop (1 : ℕ)] with Y hM hF hY
  intro A Xambient B η hsupport hη hB hdiv
  exact transfer_at_scale hY hH hM hF A Xambient B η hsupport hη hB hdiv

end
end GoldbachA2a55.SparseMajorTransfer

end

-- Component PopulationSaving
section

namespace DigitPopulationSaving

open Filter

theorem convert_scale {N X a δ : ℝ} (hN : 1 ≤ N) (hX : N ≤ X)
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (ha : δ ≤ a) :
    N * X ^ (-a) ≤ (1 + N) ^ (1 - δ) := by
  have hNp : 0 < N := zero_lt_one.trans_le hN
  have hXp : 1 ≤ X := hN.trans hX
  calc
    _ ≤ N * X ^ (-δ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hXp (neg_le_neg ha)) hNp.le
    _ ≤ N * N ^ (-δ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hNp hX (neg_nonpos.mpr hδ)) hNp.le
    _ = N ^ (1 - δ) := by rw [sub_eq_add_neg, Real.rpow_add hNp, Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow hNp.le (by linarith) (sub_nonneg.mpr hδ1)

theorem all_layers (E N X : ℕ → ℝ) {D a : ℝ} (hD : 0 ≤ D) (ha : 0 < a)
    (hN : ∀ j, 1 ≤ N j) (hX : ∀ j, N j ≤ X j)
    (h : ∀ᶠ j : ℕ in atTop, E j ≤ D * (N j * (X j)^(-a))) :
    ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∀ j,
      E j ≤ C * (1 + N j)^(1 - δ) := by
  let δ := min a (1/2 : ℝ)
  have hδ : 0 < δ := lt_min ha (by norm_num)
  have hδ1 : δ < 1 := (min_le_right a _).trans_lt (by norm_num)
  obtain ⟨J, hJ⟩ := eventually_atTop.mp h
  let M := ∑ k ∈ Finset.range J, |E k|
  have hM : 0 ≤ M := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨δ, D + M + 1, hδ, hδ1, by linarith, fun j => ?_⟩
  have hpow : 1 ≤ (1 + N j)^(1 - δ) :=
    Real.one_le_rpow (by linarith [hN j]) (sub_nonneg.mpr hδ1.le)
  by_cases hj : J ≤ j
  · calc
      _ ≤ _ := hJ j hj
      _ ≤ D * (1 + N j)^(1 - δ) := mul_le_mul_of_nonneg_left
        (convert_scale (hN j) (hX j) hδ.le hδ1.le (min_le_left ..)) hD
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (zero_le_one.trans hpow)
  · have hjM : |E j| ≤ M := Finset.single_le_sum
      (fun k (_ : k ∈ Finset.range J) => abs_nonneg (E k)) (Finset.mem_range.mpr (by omega))
    calc
      _ ≤ M := (le_abs_self _).trans hjM
      _ ≤ D + M + 1 := by linarith
      _ ≤ _ := le_mul_of_one_le_right (by linarith) hpow

end DigitPopulationSaving

end

-- Component CentralCover
section

namespace SparseCentralCover

theorem cover (X K : ℕ) (hK : 0 < K) (hX : 24 * K ≤ X) :
    ∃ Y : Finset ℕ, Y.card ≤ 48 * K + 1 ∧
      (∀ y ∈ Y, 0 < y ∧ y ≤ X ∧ X ≤ (48 * K) * y) ∧
      ∀ m : ℕ, X ≤ K * m → m ≤ X →
        ∃ y ∈ Y, 5 * y ≤ 2 * m ∧ 2 * m ≤ 7 * y := by
  let q := X / (24 * K)
  have hbase : 0 < 24 * K := by positivity
  have hq : 0 < q := Nat.div_pos hX hbase
  have hlo : q * (24 * K) ≤ X := Nat.div_mul_le_self _ _
  have htop : X < (q+1) * (24*K) := by
    simpa only [q, Nat.mul_comm (X / (24*K) + 1) (24*K)] using Nat.lt_mul_div_succ X hbase
  have hXq : X ≤ (48 * K) * q := by nlinarith [Nat.mul_le_mul_left (24*K) (show 1 ≤ q from hq)]
  let centers := (Finset.range (48 * K + 1)).image (fun i => i * q)
  let Y := centers.filter (fun y => 0 < y ∧ y ≤ X ∧ X ≤ (48 * K) * y)
  refine ⟨Y, ?_, fun y hy => (Finset.mem_filter.mp hy).2, ?_⟩
  · exact (Finset.card_filter_le ..).trans (Finset.card_image_le.trans (by simp))
  intro m hm hmX
  let i := m / (3*q)
  let y := i*q
  have hperiod : 0 < 3*q := by positivity
  have him : i*(3*q) ≤ m := Nat.div_mul_le_self _ _
  have hnext : m < (i+1)*(3*q) := by
    simpa only [i, Nat.mul_comm (m / (3*q) + 1) (3*q)] using Nat.lt_mul_div_succ m hperiod
  have hmq : 24*q ≤ m := by
    apply Nat.le_of_mul_le_mul_left (c := K) _ hK
    nlinarith [hlo.trans hm]
  have hi : 6 ≤ i := (Nat.le_div_iff_mul_le hperiod).2 (by omega)
  have hy : 0 < y := Nat.mul_pos (by omega) hq
  have hyX : y ≤ X := by dsimp only [y]; nlinarith [him.trans hmX]
  have hiy : i ≤ 48*K := Nat.le_of_mul_le_mul_right (hyX.trans hXq) hq
  have hqy : q ≤ y := by simpa [y] using Nat.mul_le_mul_right q (show 1 ≤ i by omega)
  refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩,
    hy, hyX, hXq.trans (Nat.mul_le_mul_left _ hqy)⟩, ?_, ?_⟩
  · dsimp only [y]
    nlinarith
  · dsimp only [y]
    nlinarith [Nat.mul_le_mul_right q hi]

end SparseCentralCover

end

-- Component WindowAssembly
section

open Finset Filter

namespace WindowAssembly

theorem all_layers_of_central (A : ℕ → Finset ℕ) (b L : ℕ) (hb : 2 ≤ b) (hL : 0 < L)
    (bad : ℕ → Prop) [DecidablePred bad]
    (hsub : ∀ j, A j ⊆ range (b^(j+1)))
    (hpop : ∀ j, 1 ≤ (A j).card)
    (haway : ∀ j : ℕ, 0 < j → ∀ n ∈ A j, b^(j+1) ≤ L*n)
    (hcentral : ∃ K a : ℝ, 0 ≤ K ∧ 0 < a ∧ ∃ J Y₀ : ℕ, ∀ j ≥ J, ∀ y ≥ Y₀,
        y ≤ b^(j+1) → b^(j+1) ≤ (48*L)*y →
        (((A j ∩ GoldbachCenterWindows.centralWindow y).filter bad).card : ℝ) ≤
          K*((A j).card:ℝ)*((b^(j+1):ℕ):ℝ)^(-a)) :
    ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∀ j,
      (((A j).filter bad).card:ℝ) ≤ C*(1+((A j).card:ℝ))^(1-δ) := by
  classical
  obtain ⟨K,a,hK,ha,J,Y₀,hu⟩ := hcentral
  let D := ((48*L+1:ℕ):ℝ)*K
  apply DigitPopulationSaving.all_layers (fun j => (((A j).filter bad).card:ℝ))
    (fun j => ((A j).card:ℝ)) (fun j => ((b^(j+1):ℕ):ℝ)) (D:=D) (a:=a)
    (by dsimp [D]; positivity) ha (fun j => by exact_mod_cast hpop j)
    (fun j => by exact_mod_cast (show (A j).card ≤ b^(j+1) by simpa using card_le_card (hsub j)))
  apply eventually_atTop.mpr
  refine ⟨max J (max 1 (max (24*L) ((48*L)*Y₀))), fun j hj => ?_⟩
  let X := b^(j+1)
  have hjX : j ≤ X := by
    change j ≤ b^(j+1)
    exact (Nat.le_of_lt (Nat.lt_two_pow_self (n:=j))).trans
      ((Nat.pow_le_pow_left hb j).trans (Nat.pow_le_pow_right (by omega : 0 < b) (by omega : j ≤ j+1)))
  have hjpos : 0 < j := by omega
  have hjJ : J ≤ j := by omega
  have hlarge : 24*L ≤ X := by omega
  have hlarge' : (48*L)*Y₀ ≤ X := by omega
  obtain ⟨Y,hcard,hy,hcover⟩ := SparseCentralCover.cover X L hL hlarge
  let E (y : ℕ) := (A j ∩ GoldbachCenterWindows.centralWindow y).filter bad
  have hcover' : (A j).filter bad ⊆ Y.biUnion E := by
    intro n hn
    obtain ⟨hA,hbad⟩ := mem_filter.mp hn
    obtain ⟨y,hy,hlo,hhi⟩ := hcover n (haway j hjpos n hA)
      (Nat.le_of_lt (mem_range.mp (hsub j hA)))
    have hwin : n ∈ GoldbachCenterWindows.centralWindow y :=
      mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, hlo, hhi⟩
    exact mem_biUnion.mpr ⟨y,hy,mem_filter.mpr ⟨mem_inter.mpr ⟨hA,hwin⟩,hbad⟩⟩
  have hsum : (((A j).filter bad).card:ℝ) ≤ ∑ y ∈ Y, ((E y).card:ℝ) := by
    exact_mod_cast (card_le_card hcover').trans card_biUnion_le
  have hterm (y : ℕ) (hyY : y ∈ Y) :
      ((E y).card:ℝ) ≤ K*((A j).card:ℝ)*(X:ℝ)^(-a) := by
    obtain ⟨_,hyX, hXy⟩ := hy y hyY
    have hy₀ := Nat.le_of_mul_le_mul_left (hlarge'.trans hXy) (by positivity : 0 < 48*L)
    exact hu j hjJ y hy₀ hyX hXy
  calc
    _ ≤ _ := hsum.trans (sum_le_sum hterm)
    _ = (Y.card:ℝ)*(K*((A j).card:ℝ)*(X:ℝ)^(-a)) := by simp
    _ ≤ ((48*L+1:ℕ):ℝ)*(K*((A j).card:ℝ)*(X:ℝ)^(-a)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = D * (((A j).card:ℝ) * (X:ℝ)^(-a)) := by dsimp only [D]; ring

end WindowAssembly

end

-- Component WeightedEvenMoment
section

open scoped BigOperators ComplexConjugate
open MeasureTheory

namespace DigitBlocks.WeightedEvenMoment

noncomputable def phase (n : ℤ) (t : ℝ) : ℂ := fourier n (t : AddCircle (1 : ℝ))

lemma phase_zero (t : ℝ) : phase 0 t = 1 := by simp [phase]
lemma phase_add (n m : ℤ) (t : ℝ) : phase (n + m) t = phase n t * phase m t := by
  exact fourier_add
lemma phase_neg (n : ℤ) (t : ℝ) : phase (-n) t = conj (phase n t) := by
  exact fourier_neg
lemma phase_continuous (n : ℤ) : Continuous (phase n) := by
  unfold phase
  exact (fourier n).continuous.comp (AddCircle.continuous_mk' (1 : ℝ))

lemma phase_integral (n : ℤ) :
    (∫ t in (0 : ℝ)..1, phase n t) = if n = 0 then 1 else 0 := by
  have h := congrFun (fourierCoeff_fourier (T := (1 : ℝ)) n) 0
  rw [fourierCoeff_eq_intervalIntegral _ _ 0] at h
  simpa [phase, Pi.single_apply, eq_comm] using h

lemma phase_pair_integral (n m : ℤ) :
    (∫ t in (0 : ℝ)..1, phase n t * conj (phase m t)) =
      if n = m then 1 else 0 := by
  simp_rw [← phase_neg, ← phase_add]
  simpa only [sub_eq_add_neg, add_neg_eq_zero] using phase_integral (n - m)

lemma square_integral {ι : Type*} [Fintype ι]
    (n : ι → ℤ) (c : ι → ℂ) :
    ((∫ t in (0 : ℝ)..1, ‖∑ i, c i * phase (n i) t‖ ^ 2 : ℝ) : ℂ) =
      ∑ i, ∑ j, if n i = n j then c i * conj (c j) else 0 := by
  classical
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, map_mul,
    Finset.sum_mul, Finset.mul_sum]
  have hc (i j : ι) : Continuous (fun t =>
      c i * phase (n i) t * (conj (c j) * conj (phase (n j) t))) := by
    exact (continuous_const.mul (phase_continuous _)).mul
      (continuous_const.mul (continuous_star.comp (phase_continuous _)))
  rw [intervalIntegral.integral_finsetSum (fun i _ =>
    (continuous_finsetSum _ (fun j _ => hc i j)).intervalIntegrable _ _)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [intervalIntegral.integral_finsetSum (fun j _ => (hc i j).intervalIntegrable _ _)]
  apply Finset.sum_congr rfl
  intro j hj
  have he : (fun t => c i * phase (n i) t * (conj (c j) * conj (phase (n j) t))) =
      (fun t => (c i * conj (c j)) * (phase (n i) t * conj (phase (n j) t))) := by
    funext t
    ring
  rw [he, intervalIntegral.integral_const_mul, phase_pair_integral]
  split_ifs <;> simp

lemma square_integral_re {ι : Type*} [Fintype ι]
    (n : ι → ℤ) (c : ι → ℂ) :
    (∫ t in (0 : ℝ)..1, ‖∑ i, c i * phase (n i) t‖ ^ 2) =
      ∑ i, ∑ j, if n i = n j then (c i * conj (c j)).re else 0 := by
  have h := congrArg Complex.re (square_integral n c)
  simpa [apply_ite] using h

lemma square_integral_le {ι : Type*} [Fintype ι]
    (n : ι → ℤ) (c : ι → ℂ) (hc : ∀ i, ‖c i‖ ≤ 1) :
    (∫ t in (0 : ℝ)..1, ‖∑ i, c i * phase (n i) t‖ ^ 2) ≤
      (∫ t in (0 : ℝ)..1, ‖∑ i, phase (n i) t‖ ^ 2) := by
  classical
  rw [square_integral_re]
  have h := square_integral_re n (fun _ => (1 : ℂ))
  simp only [one_mul, map_one, Complex.one_re] at h
  rw [h]
  apply Finset.sum_le_sum
  intro i hi
  apply Finset.sum_le_sum
  intro j hj
  split_ifs
  · calc
      (c i * conj (c j)).re ≤ ‖c i * conj (c j)‖ := Complex.re_le_norm _
      _ = ‖c i‖ * ‖c j‖ := by rw [norm_mul, Complex.norm_conj]
      _ ≤ 1 := by nlinarith [norm_nonneg (c i), norm_nonneg (c j), hc i, hc j]
  · exact le_rfl

lemma phase_sum {ι : Type*} (S : Finset ι) (n : ι → ℤ) (t : ℝ) :
    phase (∑ i ∈ S, n i) t = ∏ i ∈ S, phase (n i) t := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [phase_zero]
  | @insert i S hi ih => simp [hi, phase_add, ih]

lemma sum_power {ι : Type*} [Fintype ι]
    (n : ι → ℤ) (c : ι → ℂ) (s : ℕ) (t : ℝ) :
    (∑ i, c i * phase (n i) t) ^ s =
      ∑ p : Fin s → ι, (∏ a, c (p a)) * phase (∑ a, n (p a)) t := by
  rw [Fintype.sum_pow]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.prod_mul_distrib, phase_sum]

lemma norm_even_power (z : ℂ) (s : ℕ) : ‖z‖ ^ (2 * s) = ‖z ^ s‖ ^ 2 := by
  rw [norm_pow, ← pow_mul]
  congr 1
  omega

theorem fintype_even_moment_le {ι : Type*} [Fintype ι]
    (n : ι → ℤ) (c : ι → ℂ) (hc : ∀ i, ‖c i‖ ≤ 1) (s : ℕ) :
    (∫ t in (0 : ℝ)..1, ‖∑ i, c i * phase (n i) t‖ ^ (2 * s)) ≤
      (∫ t in (0 : ℝ)..1, ‖∑ i, phase (n i) t‖ ^ (2 * s)) := by
  classical
  calc
    _ = ∫ t in (0 : ℝ)..1,
        ‖∑ p : Fin s → ι, (∏ a, c (p a)) * phase (∑ a, n (p a)) t‖ ^ 2 := by
      congr 1
      funext t
      rw [norm_even_power, sum_power]
    _ ≤ ∫ t in (0 : ℝ)..1,
        ‖∑ p : Fin s → ι, phase (∑ a, n (p a)) t‖ ^ 2 := by
      apply square_integral_le
      intro p
      exact (Finset.norm_prod_le _ _).trans (Finset.prod_le_one₀ (fun a _ => norm_nonneg _) (fun a _ => hc (p a)))
    _ = _ := by
      congr 1
      funext t
      have h := sum_power n (fun _ => (1 : ℂ)) s t
      simp only [one_mul, Finset.prod_const_one] at h
      rw [← h, ← norm_even_power]

theorem finset_even_moment_le (A : Finset ℕ) (w : ℕ → ℂ)
    (hw : ∀ n ∈ A, ‖w n‖ ≤ 1) (s : ℕ) :
    (∫ t in (0 : ℝ)..1, ‖∑ n ∈ A, w n * phase (n : ℤ) t‖ ^ (2 * s)) ≤
      (∫ t in (0 : ℝ)..1, ‖∑ n ∈ A, phase (n : ℤ) t‖ ^ (2 * s)) := by
  have h := fintype_even_moment_le (ι := A) (fun n => (n.val : ℤ))
    (fun n => w n.val) (fun n => hw n.val n.property) s
  simpa only [Finset.sum_subtype A (fun _ => Iff.rfl)] using h

lemma phase_eq_exp (n : ℤ) (t : ℝ) :
    phase n t = Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ)) := by
  simp [phase]

theorem fintype_even_moment_eq_collisions {ι : Type*} [Fintype ι]
    (n : ι → ℤ) (s : ℕ) :
    (∫ t in (0 : ℝ)..1, ‖∑ i, phase (n i) t‖ ^ (2 * s)) =
      ∑ p : Fin s → ι, ∑ q : Fin s → ι,
        if (∑ a, n (p a)) = ∑ a, n (q a) then (1 : ℝ) else 0 := by
  classical
  have hp (t : ℝ) :
      (∑ i, phase (n i) t) ^ s = ∑ p : Fin s → ι, phase (∑ a, n (p a)) t := by
    simpa only [one_mul, Finset.prod_const_one] using sum_power n (fun _ => 1) s t
  simp_rw [norm_even_power, hp]
  simpa only [one_mul, map_one, Complex.one_re] using
    square_integral_re (fun p : Fin s → ι => ∑ a, n (p a)) (fun _ => 1)

theorem finset_exp_even_moment_le (A : Finset ℕ) (w : ℕ → ℂ)
    (hw : ∀ n ∈ A, ‖w n‖ ≤ 1) (s : ℕ) :
    (∫ t in (0 : ℝ)..1,
      ‖∑ n ∈ A, w n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ))‖ ^
        (2 * s)) ≤
    (∫ t in (0 : ℝ)..1,
      ‖∑ n ∈ A, Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ))‖ ^
        (2 * s)) := by
  simpa only [phase_eq_exp, Int.cast_natCast] using finset_even_moment_le A w hw s

end DigitBlocks.WeightedEvenMoment

end

-- Component PolynomialPairing
section

open scoped ComplexConjugate
open DigitBlocks.WeightedEvenMoment

namespace DigitIntegerPolynomial

theorem pairing (A B : Finset ℕ) :
    (∫ t in (0 : ℝ)..1, (∑ n ∈ A, phase (n : ℤ) t) * conj (∑ m ∈ B, phase (m : ℤ) t)) =
      ((A.filter (fun n => n ∈ B)).card : ℂ) := by
  classical
  simp_rw [map_sum, Finset.sum_mul, Finset.mul_sum]
  have hc (n m : ℕ) : Continuous (fun t => phase (n : ℤ) t * conj (phase (m : ℤ) t)) :=
    (phase_continuous _).mul (continuous_star.comp (phase_continuous _))
  rw [intervalIntegral.integral_finsetSum (fun n _ =>
    (continuous_finsetSum B (fun m _ => hc n m)).intervalIntegrable _ _)]
  simp_rw [intervalIntegral.integral_finsetSum (fun m _ => (hc _ m).intervalIntegrable _ _),
    phase_pair_integral, Int.natCast_inj]
  simp only [Finset.sum_ite_eq, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

theorem bad_count (A : Finset ℕ) (X : ℕ) (hA : A ⊆ Finset.range X) (bad : ℕ → Prop)
    [DecidablePred bad] :
    (∫ t in (0 : ℝ)..1,
       (∑ n ∈ A, Complex.exp (((2 * Real.pi * ((n : ℝ) * t) : ℝ) : ℂ) * Complex.I)) *
       (starRingEnd ℂ : ℂ → ℂ) (∑ n ∈ Finset.range X with bad n,
          Complex.exp (((2 * Real.pi * ((n : ℝ) * t) : ℝ) : ℂ) * Complex.I))).re
      = ((A.filter bad).card : ℝ) := by
  classical
  have he (n : ℕ) (t : ℝ) :
      Complex.exp (((2 * Real.pi * ((n : ℝ) * t) : ℝ) : ℂ) * Complex.I) = phase (n : ℤ) t := by
    rw [phase_eq_exp]
    push_cast
    ring_nf
  simp_rw [he]
  rw [pairing]
  have hfilter : A.filter (fun n => n ∈ (Finset.range X).filter bad) = A.filter bad := by
    ext n
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hA h.1, h.2⟩⟩
  simp only [hfilter, Complex.natCast_re]

end DigitIntegerPolynomial

end

-- Component HolderSaving
section

namespace DigitHolderSaving

theorem product_bound {X N p : ℝ} (hX : 1 ≤ X) (hN : 0 < N) (hp : 2 ≤ p) :
    (N ^ p * X ^ (-1 + 1/40 : ℝ)) ^ (1/p) *
      (X ^ (1 + (1/p)/80)) ^ (1 - 1/p) *
      (X ^ (19/20:ℝ)) ^ (2/p)
      ≤ N * X ^ (1 - (1/p)/20) := by
  have hp0 : 0 < p := by linarith
  have hr : 0 < 1/p := one_div_pos.mpr hp0
  have hXp : 0 < X := zero_lt_one.trans_le hX
  rw [Real.mul_rpow (Real.rpow_nonneg hN.le _) (Real.rpow_nonneg hXp.le _),
    ← Real.rpow_mul hN.le, show p * (1 / p) = 1 by field_simp, Real.rpow_one,
    ← Real.rpow_mul hXp.le, ← Real.rpow_mul hXp.le, ← Real.rpow_mul hXp.le,
    mul_assoc N, ← Real.rpow_add hXp, mul_assoc N, ← Real.rpow_add hXp]
  apply mul_le_mul_of_nonneg_left _ hN.le
  apply Real.rpow_le_rpow_of_exponent_le hX
  rw [show 2/p = 2*(1/p) by ring]
  nlinarith [sq_nonneg (1/p)]

theorem bounded_moments {X N p W V U KW KV KU : ℝ}
    (hX : 1 ≤ X) (hN : 0 < N) (hp : 2 ≤ p)
    (hW : 0 ≤ W) (hV : 0 ≤ V) (hU : 0 ≤ U)
    (hKW : 0 ≤ KW) (hKV : 0 ≤ KV) (hKU : 0 ≤ KU)
    (hw : W ≤ KW * (N ^ p * X ^ (-1 + 1/40 : ℝ)))
    (hv : V ≤ KV * X ^ (1 + (1/p)/80))
    (hu : U ≤ KU * X ^ (19/20:ℝ)) :
    W ^ (1/p) * V ^ (1-1/p) * U ^ (2/p) ≤
      (KW^(1/p) * KV^(1-1/p) * KU^(2/p)) * (N * X^(1-(1/p)/20)) := by
  have hp1 : 1 ≤ p := by linarith
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have hXp : 0 ≤ X := zero_le_one.trans hX
  have hr : 0 < 1/p := one_div_pos.mpr hp0
  have hcomp : 0 ≤ 1-1/p := sub_nonneg.mpr ((div_le_one hp0).2 hp1)
  calc
    _ ≤ (KW*(N^p*X^(-1+1/40:ℝ)))^(1/p) * (KV*X^(1+(1/p)/80))^(1-1/p) *
        (KU*X^(19/20:ℝ))^(2/p) := by gcongr
    _ = (KW^(1/p) * KV^(1-1/p) * KU^(2/p)) *
        ((N^p*X^(-1+1/40:ℝ))^(1/p)*(X^(1+(1/p)/80))^(1-1/p)*(X^(19/20:ℝ))^(2/p)) := by
        rw [Real.mul_rpow hKW (by positivity), Real.mul_rpow hKV (by positivity),
          Real.mul_rpow hKU (by positivity)]
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (product_bound hX hN hp) (by positivity)

end DigitHolderSaving

end

-- Component LocalScale
section

namespace DigitLocalScale

theorem remove_floor {E N X Y L H K a : ℝ} (hE : 0 ≤ E) (hX : 0 < X)
    (hL : 0 ≤ L) (hH : 0 < H) (hscale : X ≤ L*Y)
    (h : E * (H*Y) ≤ K*(N*X^(1-a))) :
    E ≤ (K*L/H) * (N*X^(-a)) := by
  have hX' : X^(1-a) = X * X^(-a) := by rw [sub_eq_add_neg, Real.rpow_add hX, Real.rpow_one]
  have h1 := mul_le_mul_of_nonneg_left hscale (mul_nonneg hE hH.le)
  have h2 := mul_le_mul_of_nonneg_right h hL
  rw [hX'] at h2
  apply (mul_le_mul_iff_left₀ (mul_pos hH hX)).mp
  calc
    _ ≤ K*L*(N*X^(-a))*X := by nlinarith only [h1,h2]
    _ = _ := by field_simp

theorem exceptional_factor {X Y L H θ η : ℝ} (hX : 0 < X) (hY : 0 < Y)
    (hL : 0 < L) (hH : 0 < H) (hθ : 0 ≤ θ) (hη : 0 ≤ η) (hscale : X ≤ L*Y) :
    (Y^θ/H)^(-η) ≤ (H^η*L^(θ*η))*X^(-(θ*η)) := by
  have hcmp : X/L ≤ Y := (div_le_iff₀ hL).2 (by simpa only [mul_comm Y L] using hscale)
  have h := Real.rpow_le_rpow_of_nonpos (div_pos hX hL) hcmp (neg_nonpos.mpr (mul_nonneg hθ hη))
  calc
    _ = H^η * Y^(-(θ*η)) := by
      rw [Real.div_rpow (Real.rpow_nonneg hY.le _) hH.le, ← Real.rpow_mul hY.le,
        Real.rpow_neg hH.le, div_inv_eq_mul, mul_neg, mul_comm]
    _ ≤ H^η * (X/L)^(-(θ*η)) := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hH.le _)
    _ = _ := by rw [Real.div_rpow hX.le hL.le, Real.rpow_neg hL.le, div_inv_eq_mul]; ring

theorem raise_upper_scale {X Y K a : ℝ} (hY : 0 ≤ Y) (hX : 0 ≤ X) (hK : 0 ≤ K)
    (h : Y ≤ X) (ha : 0 ≤ a) :
    K*(4*Y)^a ≤ (K*(4:ℝ)^a)*X^a := by
  rw [mul_assoc K, ← Real.mul_rpow (by norm_num) hX]
  apply mul_le_mul_of_nonneg_left _ hK
  apply Real.rpow_le_rpow (mul_nonneg (by norm_num) hY) _ ha
  linarith

end DigitLocalScale

end

-- Component SmoothMinorInputs
section

namespace DigitSmoothMinor
open Finset Set Filter MeasureTheory
open GoldbachSmoothWindow GoldbachPrincipalSeries GoldbachWeightedException
open GoldbachPolynomialMinor205 (series wave scale representations)
open GoldbachMovingWindows (primeLog primeLog_energy)
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open scoped Topology

noncomputable section
variable [GoldbachMajorCutoff]

private theorem smooth_weight_variation : ∃ K : ℝ, 0 ≤ K ∧ ∀ X : ℕ, 0 < X →
    totalVariation (fun j => scaledWeight (X : ℝ) (j : ℝ)) (2 * X) ≤ 4 * K := by
  obtain ⟨M, hM, hderiv⟩ := weight_derivative_bound 1
  refine ⟨M, hM, ?_⟩
  intro X hX
  have hXR : 0 < (X : ℝ) := by exact_mod_cast hX
  have hLip (x y : ℝ) : |weight y - weight x| ≤ M * |y - x| := by
    have hb (t : ℝ) : ‖deriv weight t‖ ≤ M := by
      simpa only [iteratedDeriv_one] using hderiv t
    simpa only [Real.norm_eq_abs] using
      (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun t _ => (weight_smooth (n := 1)).differentiable (by norm_num) t)
      (fun t _ => hb t) (mem_univ x) (mem_univ y)
  have h0 : scaledWeight (X : ℝ) ((0 : ℕ) : ℝ) = 0 := by
    apply weight_zero
    left
    norm_num
  have h2 : scaledWeight (X : ℝ) ((2 * X : ℕ) : ℝ) = 0 := by
    apply weight_zero
    right
    push_cast
    exact (le_div_iff₀ hXR).mpr (by linarith)
  have hs (j : ℕ) :
      |scaledWeight (X : ℝ) ((j + 1 : ℕ) : ℝ) - scaledWeight (X : ℝ) (j : ℝ)| ≤ M / (X : ℝ) := by
    unfold scaledWeight
    have he : ((j + 1 : ℕ) : ℝ) / (X : ℝ) - (j : ℝ) / (X : ℝ) = 1 / (X : ℝ) := by
      push_cast
      rw [← sub_div]
      ring
    simpa only [he, abs_of_pos (one_div_pos.mpr hXR), mul_one_div] using
      hLip ((j : ℝ) / (X : ℝ)) (((j + 1 : ℕ) : ℝ) / (X : ℝ))
  unfold totalVariation
  dsimp only
  rw [h0, h2, abs_zero, zero_add, add_zero]
  calc
    _ ≤ ∑ _j ∈ Finset.range (2 * X), M / (X : ℝ) := Finset.sum_le_sum fun j _ => hs j
    _ = 2 * M := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      field_simp
    _ ≤ _ := by linarith

private theorem weight_energy (X : ℕ) :
    (∑ k ∈ Finset.range (4 * X + 1), (primeWeight X k)^2) ≤
      Real.log 4 * ((4 * X : ℕ) : ℝ) * Real.log ((4 * X : ℕ) : ℝ) := by
  refine (Finset.sum_le_sum (g := fun k => (primeLog k)^2) fun k _ => ?_).trans (primeLog_energy (4 * X))
  obtain ⟨hl, hu⟩ := weight_range ((k : ℝ) / (X : ℝ))
  rw [primeWeight, mul_pow]
  have hw : (scaledWeight (X : ℝ) (k : ℝ)) ^ 2 ≤ 1 := by
    simpa only [scaledWeight, one_pow] using pow_le_pow_left₀ hl hu 2
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hw (sq_nonneg (primeLog k))

private theorem weight_variation : ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 0 < X →
    GoldbachNarrowMajor.abelVariation X (2 * X - 1)
       (fun k => (scaledWeight (X : ℝ) (k : ℝ) : ℂ)) ≤ C := by
  obtain ⟨K, hK, hvar⟩ := smooth_weight_variation
  refine ⟨1 + 4 * K, by positivity, ?_⟩
  intro X hX
  let w (k : ℕ) := scaledWeight (X : ℝ) (k : ℝ)
  have hw (k : ℕ) : 0 ≤ w k ∧ w k ≤ 1 := weight_range ((k : ℝ) / (X : ℝ))
  have hsub : Finset.Ioc X (2 * X - 1 - 1) ⊆ Finset.range (2 * X) := by
    intro k hk
    have hh := (mem_Ioc.mp hk).2
    exact mem_range.mpr (by omega)
  have hterm (k : ℕ) : ‖((w k : ℝ) : ℂ) - ((w (k + 1) : ℝ) : ℂ)‖ = |w (k + 1) - w k| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  change ‖(w (2 * X - 1) : ℂ)‖ + ∑ j ∈ Finset.Ioc X (2 * X - 1 - 1),
    ‖(w j : ℂ) - (w (j + 1) : ℂ)‖ ≤ 1 + 4 * K
  simp_rw [hterm]
  refine add_le_add ?_ ?_
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw _).1]
    exact (hw _).2
  · apply (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)).trans
    have hh := hvar X hX
    change |w 0| + (∑ j ∈ Finset.range (2 * X), |w (j + 1) - w j|) + |w (2 * X)| ≤ 4 * K at hh
    linarith only [hh, abs_nonneg (w 0), abs_nonneg (w (2 * X))]

private theorem arc_measurable (X : ℕ) : MeasurableSet (GoldbachNarrowMajor.arcs (4 * X) (cutoff X)) :=
  GoldbachEstermann.measurable_block_arcs (cutoff X) (4 * X)

private theorem integrand_continuous (X m : ℕ) : Continuous (integrand X m) := by
  unfold integrand primeSeries series wave
  fun_prop

theorem coefficients_cancel {X m : ℕ} (hm : representations m = 0) :
    majorCoefficient X m + minorCoefficient X m = 0 := by
  have hpairs (i j : ℕ) (he : i + j = m) : primeWeight X i * primeWeight X j = 0 := by
    have hn : ¬ (i.Prime ∧ j.Prime) := by
      intro h
      have hf : i ∈ (Finset.range (m + 1)).filter (fun p => p.Prime ∧ (m - p).Prime) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h.1, ?_⟩
        rw [show m - i = j by omega]
        exact h.2
      exact (Nat.ne_of_gt (Finset.card_pos.mpr ⟨i, hf⟩)) hm
    by_cases hi : i.Prime
    · have hj : ¬ j.Prime := fun h => hn ⟨hi, h⟩
      simp [primeWeight, primeLog, hj]
    · simp [primeWeight, primeLog, hi]
  have hz : (∫ t in (0 : ℝ)..1, integrand X m t) = 0 :=
    WindowBessel.ExceptionalCoefficients.zero_from_pairs (primeWeight X) m (4 * X) hpairs
  rw [major_eq_indicator]
  exact (WindowBessel.ExceptionalCoefficients.indicator_integral_split
    (arc_measurable X) ((integrand_continuous X m).intervalIntegrable 0 1)).trans hz

theorem energy (X : ℕ) :
    (∫ t in (0:ℝ)..1, ‖primeSeries X t‖ ^ 2) ≤
    Real.log 4 * ((4*X:ℕ):ℝ) * Real.log ((4*X:ℕ):ℝ) := by
  have h := Conjectures.Goldbach.ContinuousParseval (4*X) (primeWeight X)
  exact h.le.trans (weight_energy X)

theorem minor_supremum :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop,
    ∀ t ∈ Set.Icc (0:ℝ) 1, t ∉ GoldbachNarrowMajor.arcs (4*X) (cutoff X) →
      ‖primeSeries X t‖ ≤ D * (100000 * (Real.log ((4*X:ℕ):ℝ)) ^ 4 *
        scale (4*X) (cutoff X)) := by
  obtain ⟨D, hD, hvar⟩ := weight_variation
  obtain ⟨N, hN⟩ := eventually_atTop.1 GoldbachNarrowMajor.weighted_minor_prefix
  refine ⟨D, hD, ?_⟩
  filter_upwards [eventually_ge_atTop (max N (2 ^ 200))] with X hX
  let n := 4 * X
  let P := cutoff X
  have hX0 : 0 < X := by
    have h := (le_max_right N (2 ^ 200)).trans hX
    exact (by positivity : 0 < (2 ^ 200 : ℕ)).trans_le h
  have hn : 2 ^ 200 ≤ n := ((le_max_right N _).trans hX).trans (by dsimp [n]; omega)
  have hnN : N ≤ n := ((le_max_left N _).trans hX).trans (by dsimp [n]; omega)
  obtain ⟨hP, _, _, hPn, _⟩ := GoldbachWeightedException.chosen_cutoff_bounds (X:=X) hn
  have hPN : P ≤ n := by change 2 * P ≤ n at hPn; omega
  have hP' : 1 ≤ P := hP
  let B := 100000 * Real.log (n : ℝ) ^ 4 * scale n P
  have hB : 0 ≤ B := by unfold B scale; positivity
  have hminor : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∉ GoldbachNarrowMajor.arcs n P →
      ‖series n (primeWeight X) t‖ ≤ D * B := by
    intro t ht hnot
    change ‖primeSeries X t‖ ≤ D * B
    rw [primeSeries_eq_block hX0]
    have hab : X < 2 * X - 1 := by
      have h : 2 ≤ X := (by norm_num : 2 ≤ 2 ^ (200 : ℕ)).trans ((le_max_right N _).trans hX)
      omega
    have h := hN n hnN P hP' hPN t ht hnot X (2 * X - 1) hab (by dsimp [n]; omega)
      (fun k => (scaledWeight (X : ℝ) (k : ℝ) : ℂ))
    exact h.trans (mul_le_mul_of_nonneg_right (hvar X hX0) hB)

  exact hminor

theorem scale_bound {n P : ℕ} (hn : 1 ≤ (n:ℝ)) (hP : (n:ℝ)^(1/5:ℝ) ≤ P) :
    scale n P ≤ 2 * (n:ℝ)^(9/10:ℝ) := by
  have hpos : 0 < (n:ℝ) := zero_lt_one.trans_le hn
  have hs := Real.sqrt_le_sqrt hP
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
    show (1/5:ℝ)*(1/2)=1/10 by norm_num] at hs
  have hden : 0 < Real.sqrt P := (Real.rpow_pos_of_pos hpos (1/10:ℝ)).trans_le hs
  have hfirst : (n:ℝ) / Real.sqrt P ≤ (n:ℝ)^(9/10:ℝ) := by
    apply (div_le_iff₀ hden).2
    calc
      _ = (n:ℝ)^(9/10:ℝ) * (n:ℝ)^(1/10:ℝ) := by rw [← Real.rpow_add hpos]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)
  have hsecond := Real.rpow_le_rpow_of_exponent_le hn (by norm_num : (4/5:ℝ) ≤ 9/10)
  change (n:ℝ)/Real.sqrt P + (n:ℝ)^(4/5:ℝ) ≤ _
  linarith

theorem log_le_power {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, Real.log (n:ℝ) ≤ (n:ℝ)^a := by
  have h := ((isLittleO_log_rpow_atTop ha).comp_tendsto
    (tendsto_natCast_atTop_atTop (R:=ℝ))).bound (by norm_num : (0:ℝ) < 1)
  filter_upwards [h] with n hn
  simpa only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (Real.log_natCast_nonneg n),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) a), one_mul] using hn

theorem minor_power :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop,
    ∀ t ∈ Set.Icc (0:ℝ) 1, t ∉ GoldbachNarrowMajor.arcs (4*X) (cutoff X) →
      ‖primeSeries X t‖ ≤ D * ((4*X:ℕ):ℝ)^(19/20:ℝ) := by
  obtain ⟨D,hD,hU⟩ := minor_supremum
  obtain ⟨N,hN⟩ := eventually_atTop.mp (log_le_power (by norm_num : (0:ℝ) < 1/80))
  refine ⟨200000*D, by positivity, ?_⟩
  filter_upwards [hU,eventually_ge_atTop (max N (2^200:ℕ))] with X hU hX
  intro t ht hminor
  let n := 4*X
  have hbig : 2^200 ≤ n := by dsimp [n]; have := (le_max_right N (2^200:ℕ)).trans hX; omega
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hnpos : 0 < (n:ℝ) := zero_lt_one.trans_le hn
  have hlog := hN n (by dsimp [n]; have := (le_max_left N (2^200:ℕ)).trans hX; omega)
  have hp := pow_le_pow_left₀ (Real.log_natCast_nonneg n) hlog 4
  rw [← Real.rpow_mul_natCast hnpos.le, show (1/80:ℝ)*(4:ℕ)=1/20 by norm_num] at hp
  have hscale := scale_bound hn (chosen_cutoff_bounds (X:=X) hbig).2.1
  have hs : 0 ≤ scale n (cutoff X) := by unfold scale; positivity
  calc
    _ ≤ D * (100000 * (Real.log (n:ℝ))^4 * scale n (cutoff X)) := hU t ht hminor
    _ ≤ D * (100000 * (n:ℝ)^(1/20:ℝ) * (2*(n:ℝ)^(9/10:ℝ))) := by gcongr
    _ = 200000*D*((n:ℝ)^(1/20:ℝ)*(n:ℝ)^(9/10:ℝ)) := by ring
    _ = _ := by rw [← Real.rpow_add hnpos, show (1/20:ℝ) + 9/10 = 19/20 by norm_num]

end
end DigitSmoothMinor

end

-- Component ExceptionTest
section

namespace DigitExceptionTest

open Finset MeasureTheory

theorem count_le_minor_sum {ι : Type*} (E : Finset ι) (major minor : ι → ℂ) {H : ℝ}
    (hcancel : ∀ n ∈ E, major n + minor n = 0)
    (hfloor : ∀ n ∈ E, H ≤ (major n).re) :
    (E.card : ℝ) * H ≤ ‖∑ n ∈ E, minor n‖ := by
  have hneg : ∑ n ∈ E, minor n = -(∑ n ∈ E, major n) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl (fun n hn => ?_)
    exact eq_neg_of_add_eq_zero_left (by simpa [add_comm] using hcancel n hn)
  rw [hneg, norm_neg]
  calc
    _ = ∑ _ ∈ E, H := by simp
    _ ≤ ∑ n ∈ E, (major n).re := sum_le_sum hfloor
    _ = (∑ n ∈ E, major n).re := (Complex.re_sum ..).symm
    _ ≤ _ := (le_abs_self _).trans (Complex.abs_re_le_norm _)

theorem sum_coefficients_eq_test {ι α : Type*} [MeasurableSpace α]
    (μ : Measure α) (E : Finset ι) (P : α → ℂ) (e : ι → α → ℂ)
    (h : ∀ n ∈ E, Integrable (fun t => P t ^ 2 * e n t) μ) :
    (∑ n ∈ E, ∫ t, P t ^ 2 * e n t ∂μ) =
      ∫ t, P t ^ 2 * (∑ n ∈ E, e n t) ∂μ := by
  rw [← integral_finsetSum E h]
  simp only [mul_sum]

theorem count_le_test_integral {ι α : Type*} [MeasurableSpace α]
    (μ : Measure α) (E : Finset ι) (P : α → ℂ) (e : ι → α → ℂ)
    (major : ι → ℂ) {H : ℝ}
    (hint : ∀ n ∈ E, Integrable (fun t => P t ^ 2 * e n t) μ)
    (hcancel : ∀ n ∈ E, major n + (∫ t, P t ^ 2 * e n t ∂μ) = 0)
    (hfloor : ∀ n ∈ E, H ≤ (major n).re) :
    (E.card : ℝ) * H ≤ ‖∫ t, P t ^ 2 * (∑ n ∈ E, e n t) ∂μ‖ := by
  rw [← sum_coefficients_eq_test μ E P e hint]
  exact count_le_minor_sum E major _ hcancel hfloor

end DigitExceptionTest

end

-- Component MinorArcHolder
section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace DigitBlocks.MinorArcHolder

theorem holder_sup_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p q U : ℝ} (hpq : p.HolderConjugate q) (hU : 0 ≤ U)
    (P F J : α → ℂ) (hP : AEStronglyMeasurable P μ)
    (hP2 : Integrable (fun x => ‖P x‖ ^ 2) μ)
    (hF : MemLp F (ENNReal.ofReal p) μ)
    (hPsup : ∀ᵐ x ∂μ, ‖P x‖ ≤ U)
    (hJ : ∀ᵐ x ∂μ, ‖J x‖ ≤ ‖P x‖ ^ 2 * ‖F x‖) :
    ‖∫ x, J x ∂μ‖ ≤
      (∫ x, ‖F x‖ ^ p ∂μ) ^ (1 / p) *
      (∫ x, ‖P x‖ ^ 2 ∂μ) ^ (1 / q) * U ^ (2 / p) := by
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  let f : α → ℝ := fun x => ‖F x‖
  let g : α → ℝ := fun x => ‖P x‖ ^ (2 / q)
  have hg_nonneg (x : α) : 0 ≤ g x := Real.rpow_nonneg (norm_nonneg _) _
  have hg_meas : AEStronglyMeasurable g μ :=
    (hP.norm.aemeasurable.pow_const _).aestronglyMeasurable
  have hg_power (x : α) : ‖g x‖ ^ q = ‖P x‖ ^ 2 := by
    rw [Real.norm_of_nonneg (hg_nonneg x)]
    dsimp [g]
    rw [← Real.rpow_mul (norm_nonneg _)]
    have he : 2 / q * q = 2 := by field_simp [hpq.symm.pos.ne']
    rw [he, Real.rpow_two]
  have hg : MemLp g (ENNReal.ofReal q) μ := by
    rw [← integrable_norm_rpow_iff hg_meas (by simp [hpq.symm.pos]) (by simp)]
    simpa only [ENNReal.toReal_ofReal hpq.symm.nonneg, hg_power] using hP2
  have hf : MemLp f (ENNReal.ofReal p) μ := hF.norm
  let : ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal q) :=
    hpq.ennrealOfReal
  have hfg : Integrable (fun x => f x * g x) μ := hf.integrable_mul hg
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Eventually.of_forall (fun x => norm_nonneg (F x)))
    (Eventually.of_forall hg_nonneg) hf hg
  have hgp : (fun x => g x ^ q) = (fun x => ‖P x‖ ^ 2) := by
    funext x
    simpa only [Real.norm_of_nonneg (hg_nonneg x)] using hg_power x
  rw [hgp] at hholder
  have hexp : 2 / p + 2 / q = 2 := by
    simp only [div_eq_mul_inv]
    nlinarith [hpq.inv_add_inv_eq_one]
  have hdom : ∀ᵐ x ∂μ, ‖J x‖ ≤ U ^ (2 / p) * (f x * g x) := by
    filter_upwards [hPsup, hJ] with x hx hxJ
    have hsplit : ‖P x‖ ^ 2 = ‖P x‖ ^ (2 / p) * g x := by
      dsimp [g]
      rw [← Real.rpow_add' (norm_nonneg _) (by linarith [hexp]), hexp, Real.rpow_two]
    calc
      ‖J x‖ ≤ ‖P x‖ ^ 2 * ‖F x‖ := hxJ
      _ = (‖P x‖ ^ (2 / p)) * (f x * g x) := by rw [hsplit]; dsimp [f]; ring
      _ ≤ U ^ (2 / p) * (f x * g x) := by
        apply mul_le_mul_of_nonneg_right
        · exact Real.rpow_le_rpow (norm_nonneg _) hx (by positivity)
        · exact mul_nonneg (norm_nonneg _) (hg_nonneg _)
  calc
    ‖∫ x, J x ∂μ‖ ≤ ∫ x, U ^ (2 / p) * (f x * g x) ∂μ :=
      norm_integral_le_of_norm_le (hfg.const_mul _) hdom
    _ = U ^ (2 / p) * ∫ x, f x * g x ∂μ := integral_const_mul _ _
    _ ≤ U ^ (2 / p) * ((∫ x, ‖F x‖ ^ p ∂μ) ^ (1 / p) *
        (∫ x, ‖P x‖ ^ 2 ∂μ) ^ (1 / q)) := by
      exact mul_le_mul_of_nonneg_left hholder (Real.rpow_nonneg hU _)
    _ = _ := by ring

theorem even_moment_sup_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : ℕ) (hs : 1 ≤ s) {U V W : ℝ} (hU : 0 ≤ U)
    (P F J : α → ℂ) (hP : AEStronglyMeasurable P μ)
    (hF : AEStronglyMeasurable F μ)
    (hP2 : Integrable (fun x => ‖P x‖ ^ 2) μ)
    (hF2s : Integrable (fun x => ‖F x‖ ^ (2 * s)) μ)
    (hPsup : ∀ᵐ x ∂μ, ‖P x‖ ≤ U)
    (hV : (∫ x, ‖P x‖ ^ 2 ∂μ) ≤ V)
    (hW : (∫ x, ‖F x‖ ^ (2 * s) ∂μ) ≤ W)
    (hJ : ∀ᵐ x ∂μ, ‖J x‖ ≤ ‖P x‖ ^ 2 * ‖F x‖) :
    ‖∫ x, J x ∂μ‖ ≤
      W ^ (1 / (2 * (s : ℝ))) * V ^ (1 - 1 / (2 * (s : ℝ))) * U ^ (1 / (s : ℝ)) := by
  have hsR : 1 ≤ (s : ℝ) := by exact_mod_cast hs
  have hs0 : (0 : ℝ) < s := by linarith
  let p : ℝ := 2 * (s : ℝ)
  let q : ℝ := Real.conjExponent p
  have hp1 : 1 < p := by dsimp [p]; linarith
  have hp0 : 0 < p := lt_trans zero_lt_one hp1
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp1
  have hpc : p = ((2 * s : ℕ) : ℝ) := by dsimp [p]; push_cast; rfl
  have hFmem : MemLp F (ENNReal.ofReal p) μ := by
    rw [← integrable_norm_rpow_iff hF (by simp [hp0]) (by simp)]
    rw [ENNReal.toReal_ofReal hp0.le]
    simpa only [hpc, Real.rpow_natCast] using hF2s
  have hraw := holder_sup_bound hpq hU P F J hP hP2 hFmem hPsup hJ
  have hW' : (∫ x, ‖F x‖ ^ p ∂μ) ≤ W := by
    simpa only [hpc, Real.rpow_natCast] using hW
  have hP0 : 0 ≤ ∫ x, ‖P x‖ ^ 2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  have hF0 : 0 ≤ ∫ x, ‖F x‖ ^ p ∂μ :=
    integral_nonneg (fun _ => Real.rpow_nonneg (norm_nonneg _) _)
  have hW0 : 0 ≤ W := hF0.trans hW'
  have hV0 : 0 ≤ V := hP0.trans hV
  have hbound : (∫ x, ‖F x‖ ^ p ∂μ) ^ (1 / p) *
      (∫ x, ‖P x‖ ^ 2 ∂μ) ^ (1 / q) * U ^ (2 / p) ≤
      W ^ (1 / p) * V ^ (1 / q) * U ^ (2 / p) := by
    have hq0 := hpq.symm.pos
    gcongr
  have heq : 1 / q = 1 - 1 / p := by
    simpa only [one_div] using hpq.one_sub_inv.symm
  have heu : 2 / p = 1 / (s : ℝ) := by
    dsimp [p]
    field_simp
  simpa only [heq, heu, p] using hraw.trans hbound

theorem small_arc_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (M : Set α) (s : ℕ) (hs : 1 ≤ s) {U V W : ℝ} (hU : 0 ≤ U)
    (P F J : α → ℂ) (hP : AEStronglyMeasurable P μ)
    (hF : AEStronglyMeasurable F μ)
    (hP2 : Integrable (fun x => ‖P x‖ ^ 2) μ)
    (hF2s : Integrable (fun x => ‖F x‖ ^ (2 * s)) μ)
    (hPsup : ∀ᵐ x ∂μ.restrict M, ‖P x‖ ≤ U)
    (hV : (∫ x, ‖P x‖ ^ 2 ∂μ) ≤ V)
    (hW : (∫ x, ‖F x‖ ^ (2 * s) ∂μ) ≤ W)
    (hJ : ∀ᵐ x ∂μ.restrict M, ‖J x‖ ≤ ‖P x‖ ^ 2 * ‖F x‖) :
    ‖∫ x in M, J x ∂μ‖ ≤
      W ^ (1 / (2 * (s : ℝ))) * V ^ (1 - 1 / (2 * (s : ℝ))) * U ^ (1 / (s : ℝ)) := by
  apply even_moment_sup_bound s hs hU P F J hP.restrict hF.restrict
    (hP2.mono_measure Measure.restrict_le_self)
    (hF2s.mono_measure Measure.restrict_le_self) hPsup
  · exact (integral_mono_measure Measure.restrict_le_self
      (Eventually.of_forall (fun _ => sq_nonneg _)) hP2).trans hV
  · exact (integral_mono_measure Measure.restrict_le_self
      (Eventually.of_forall (fun _ => pow_nonneg (norm_nonneg _) _)) hF2s).trans hW
  · exact hJ

theorem small_arc_square_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (M : Set α) (s : ℕ) (hs : 1 ≤ s) {U V W : ℝ} (hU : 0 ≤ U)
    (P F : α → ℂ) (hP : AEStronglyMeasurable P μ)
    (hF : AEStronglyMeasurable F μ)
    (hP2 : Integrable (fun x => ‖P x‖ ^ 2) μ)
    (hF2s : Integrable (fun x => ‖F x‖ ^ (2 * s)) μ)
    (hPsup : ∀ᵐ x ∂μ.restrict M, ‖P x‖ ≤ U)
    (hV : (∫ x, ‖P x‖ ^ 2 ∂μ) ≤ V)
    (hW : (∫ x, ‖F x‖ ^ (2 * s) ∂μ) ≤ W) :
    ‖∫ x in M, P x ^ 2 * F x ∂μ‖ ≤
      W ^ (1 / (2 * (s : ℝ))) * V ^ (1 - 1 / (2 * (s : ℝ))) * U ^ (1 / (s : ℝ)) := by
  apply small_arc_bound M s hs hU P F _ hP hF hP2 hF2s hPsup hV hW
  exact Eventually.of_forall (fun x => by simp only [norm_mul, norm_pow]; exact le_rfl)

theorem small_arc_square_conj_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (M : Set α) (s : ℕ) (hs : 1 ≤ s) {U V W : ℝ} (hU : 0 ≤ U)
    (P F : α → ℂ) (hP : AEStronglyMeasurable P μ)
    (hF : AEStronglyMeasurable F μ)
    (hP2 : Integrable (fun x => ‖P x‖ ^ 2) μ)
    (hF2s : Integrable (fun x => ‖F x‖ ^ (2 * s)) μ)
    (hPsup : ∀ᵐ x ∂μ.restrict M, ‖P x‖ ≤ U)
    (hV : (∫ x, ‖P x‖ ^ 2 ∂μ) ≤ V)
    (hW : (∫ x, ‖F x‖ ^ (2 * s) ∂μ) ≤ W) :
    ‖∫ x in M, P x ^ 2 * (starRingEnd ℂ) (F x) ∂μ‖ ≤
      W ^ (1 / (2 * (s : ℝ))) * V ^ (1 - 1 / (2 * (s : ℝ))) * U ^ (1 / (s : ℝ)) := by
  apply small_arc_bound M s hs hU P F _ hP hF hP2 hF2s hPsup hV hW
  exact Eventually.of_forall (fun x => by
    simp only [norm_mul, norm_pow, Complex.norm_conj]; exact le_rfl)

end DigitBlocks.MinorArcHolder

end

-- Component CentralMinorTransfer
section

open Finset Set MeasureTheory Filter
open scoped BigOperators ComplexConjugate

namespace DigitCentralMinor
open GoldbachWeightedException
open GoldbachPolynomialMinor205 (series wave representations)
open DigitBlocks.WeightedEvenMoment
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux

noncomputable section

def unitMeasure : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
def smallArcs [GoldbachMajorCutoff] (Y : ℕ) : Set ℝ := (GoldbachNarrowMajor.arcs (4 * Y) (cutoff Y))ᶜ

def digitSeries (A : Finset ℕ) (t : ℝ) : ℂ := ∑ n ∈ A, wave ((n : ℝ) * t)
def negativeTest (E : Finset ℕ) (t : ℝ) : ℂ := ∑ n ∈ E, wave (-(n : ℝ) * t)
def moment (A : Finset ℕ) (s : ℕ) : ℝ :=
  ∫ t in (0 : ℝ)..1, ‖digitSeries A t‖ ^ (2 * s)

lemma unit_integral {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] (f : ℝ → B) :
    (∫ t, f t ∂unitMeasure) = ∫ t in (0 : ℝ)..1, f t := by
  exact (intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)).symm

lemma smallArcs_measurable [GoldbachMajorCutoff] (Y : ℕ) : MeasurableSet (smallArcs Y) :=
  (GoldbachEstermann.measurable_block_arcs (cutoff Y) (4 * Y)).compl

lemma wave_nat (n : ℕ) (t : ℝ) : wave ((n : ℝ) * t) = phase (n : ℤ) t := by
  rw [phase_eq_exp]
  unfold wave
  congr 1
  push_cast
  ring

lemma wave_neg_nat (n : ℕ) (t : ℝ) : wave (-(n : ℝ) * t) = conj (phase (n : ℤ) t) := by
  rw [← phase_neg, phase_eq_exp]
  unfold wave
  congr 1
  push_cast
  ring

lemma negativeTest_eq_conj (E : Finset ℕ) (t : ℝ) :
    negativeTest E t = conj (digitSeries E t) := by
  simp only [negativeTest, digitSeries, wave_neg_nat, wave_nat, map_sum]

lemma digitSeries_continuous (A : Finset ℕ) : Continuous (digitSeries A) := by
  unfold digitSeries wave
  fun_prop

lemma negativeTest_continuous (E : Finset ℕ) : Continuous (negativeTest E) := by
  unfold negativeTest wave
  fun_prop

lemma primeSeries_continuous (Y : ℕ) : Continuous (primeSeries Y) := by
  unfold primeSeries series wave
  fun_prop

lemma subset_moment_le {E A : Finset ℕ} (hEA : E ⊆ A) (s : ℕ) :
    moment E s ≤ moment A s := by
  classical
  let w : ℕ → ℂ := fun n => if n ∈ E then 1 else 0
  have hw (n : ℕ) (_hn : n ∈ A) : ‖w n‖ ≤ 1 := by
    dsimp [w]
    split_ifs <;> norm_num
  have he (t : ℝ) : (∑ n ∈ A, w n * phase (n : ℤ) t) =
      ∑ n ∈ E, phase (n : ℤ) t := by
    symm
    calc
      _ = ∑ n ∈ E, w n * phase (n : ℤ) t := by
        apply Finset.sum_congr rfl
        intro n hn
        simp [w, hn]
      _ = _ := Finset.sum_subset hEA (fun n _ hn => by simp [w, hn])
  have h := finset_even_moment_le A w hw s
  simpa only [moment, digitSeries, wave_nat, he] using h

lemma negative_moment_le {E A : Finset ℕ} (hEA : E ⊆ A) (s : ℕ) :
    (∫ t, ‖negativeTest E t‖ ^ (2 * s) ∂unitMeasure) ≤ moment A s := by
  rw [unit_integral]
  simp_rw [negativeTest_eq_conj, Complex.norm_conj]
  exact subset_moment_le hEA s

lemma minorCoefficient_eq [GoldbachMajorCutoff] (Y n : ℕ) :
    minorCoefficient Y n =
      ∫ t in smallArcs Y, primeSeries Y t ^ 2 * wave (-(n : ℝ) * t) ∂unitMeasure := by
  unfold minorCoefficient
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  change (∫ t, (smallArcs Y).indicator (integrand Y n) t ∂unitMeasure) = _
  rw [integral_indicator (smallArcs_measurable Y)]
  rfl

theorem bad_targets_bound [GoldbachMajorCutoff] (Y : ℕ) (A E : Finset ℕ) (hEA : E ⊆ A)
    (s : ℕ) (hs : 1 ≤ s) {H U V W : ℝ} (hU : 0 ≤ U)
    (hbad : ∀ n ∈ E, representations n = 0)
    (hmajor : ∀ n ∈ E, H ≤ (majorCoefficient Y n).re)
    (hsup : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∈ smallArcs Y → ‖primeSeries Y t‖ ≤ U)
    (henergy : (∫ t in (0 : ℝ)..1, ‖primeSeries Y t‖ ^ 2) ≤ V)
    (hmoment : moment A s ≤ W) :
    (E.card : ℝ) * H ≤
      W ^ (1 / (2 * (s : ℝ))) * V ^ (1 - 1 / (2 * (s : ℝ))) * U ^ (1 / (s : ℝ)) := by
  have hP := primeSeries_continuous Y
  have hF := negativeTest_continuous E
  have hP2 : Integrable (fun t => ‖primeSeries Y t‖ ^ 2) unitMeasure :=
    ((hP.norm.pow 2).intervalIntegrable 0 1).1
  have hF2s : Integrable (fun t => ‖negativeTest E t‖ ^ (2 * s)) unitMeasure :=
    ((hF.norm.pow (2 * s)).intervalIntegrable 0 1).1
  have hsupa : ∀ᵐ t ∂unitMeasure.restrict (smallArcs Y), ‖primeSeries Y t‖ ≤ U := by
    rw [unitMeasure, Measure.restrict_restrict (smallArcs_measurable Y)]
    filter_upwards [ae_restrict_mem ((smallArcs_measurable Y).inter measurableSet_Ioc)] with t ht
    exact hsup t ⟨ht.2.1.le, ht.2.2⟩ ht.1
  have hupper := DigitBlocks.MinorArcHolder.small_arc_square_bound
    (μ := unitMeasure) (smallArcs Y) s hs hU (primeSeries Y) (negativeTest E)
    hP.aestronglyMeasurable hF.aestronglyMeasurable hP2 hF2s hsupa
    (by simpa only [unit_integral] using henergy) ((negative_moment_le hEA s).trans hmoment)
  have hint (n : ℕ) (_hn : n ∈ E) :
      Integrable (fun t => primeSeries Y t ^ 2 * wave (-(n : ℝ) * t))
        (unitMeasure.restrict (smallArcs Y)) := by
    have hc : Continuous (fun t => primeSeries Y t ^ 2 * wave (-(n : ℝ) * t)) := by
      unfold primeSeries series wave
      fun_prop
    have hi : Integrable (fun t => primeSeries Y t ^ 2 * wave (-(n : ℝ) * t)) unitMeasure :=
      (hc.intervalIntegrable (μ := volume) 0 1).1
    exact Integrable.mono_measure hi Measure.restrict_le_self
  have hcancel (n : ℕ) (hn : n ∈ E) : majorCoefficient Y n +
      (∫ t, primeSeries Y t ^ 2 * wave (-(n : ℝ) * t)
        ∂unitMeasure.restrict (smallArcs Y)) = 0 := by
    rw [← minorCoefficient_eq]
    exact DigitSmoothMinor.coefficients_cancel (hbad n hn)
  have hlower := DigitExceptionTest.count_le_test_integral
    (unitMeasure.restrict (smallArcs Y)) E (primeSeries Y)
    (fun n t => wave (-(n : ℝ) * t)) (majorCoefficient Y) hint hcancel hmajor
  exact hlower.trans hupper

end
end DigitCentralMinor

end

-- Component TransferAssembly
section

namespace GoldbachA2a55.TransferAssembly

open Finset Filter MeasureTheory
open GoldbachWeightedException
open scoped Topology
open scoped Classical

noncomputable section

def bad (n : ℕ) : Prop :=
  Even n ∧ ¬ ∃ p < n + 1, Nat.Prime p ∧ Nat.Prime (n-p)

theorem representations_zero {n : ℕ} (hn : bad n) :
    GoldbachPolynomialMinor205.representations n = 0 := by
  classical
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨hp, hprime⟩ := Finset.mem_filter.mp hp
  exact hn.2 ⟨p, Finset.mem_range.mp hp, hprime⟩

theorem count_split (W E : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((W.filter P).card : ℝ) ≤ (E.card : ℝ) + (((W.filter P) \ E).card : ℝ) := by
  have hs : W.filter P ⊆ E ∪ ((W.filter P) \ E) := by
    intro n hn
    by_cases hE : n ∈ E
    · exact mem_union_left _ hE
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hn,hE⟩)
  exact_mod_cast (card_le_card hs).trans (card_union_le _ _)

theorem sum_savings {X N K₁ K₂ a₁ a₂ : ℝ}
    (hX : 1 ≤ X) (hN : 0 ≤ N) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) :
    K₁*N*X^(-a₁) + K₂*N*X^(-a₂) ≤
      (K₁+K₂)*N*X^(-(min a₁ a₂)) := by
  have h₁ := Real.rpow_le_rpow_of_exponent_le hX (neg_le_neg (min_le_left a₁ a₂))
  have h₂ := Real.rpow_le_rpow_of_exponent_le hX (neg_le_neg (min_le_right a₁ a₂))
  calc
    _ ≤ K₁*N*X^(-(min a₁ a₂)) + K₂*N*X^(-(min a₁ a₂)) := by
      exact add_le_add (mul_le_mul_of_nonneg_left h₁ (mul_nonneg hK₁ hN))
        (mul_le_mul_of_nonneg_left h₂ (mul_nonneg hK₂ hN))
    _ = _ := by ring

theorem energy_uniform [GoldbachMajorCutoff] (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ KV : ℝ, 0 < KV ∧ ∀ᶠ Y : ℕ in atTop, ∀ X : ℕ, Y ≤ X →
      (∫ t in (0:ℝ)..1, ‖primeSeries Y t‖^2) ≤
        KV*(X:ℝ)^(1+ρ) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (DigitSmoothMinor.log_le_power hρ)
  refine ⟨Real.log 4 * (4:ℝ)^(1+ρ), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max N 1)] with Y hY
  intro X hYX
  have hYpos : 0 < Y := by omega
  have hn : 0 < ((4*Y:ℕ):ℝ) := by positivity
  have hlog := hN (4*Y) (by omega)
  have hraw : (∫ t in (0:ℝ)..1, ‖primeSeries Y t‖^2) ≤
      Real.log 4 * (4*(Y:ℝ))^(1+ρ) := by
    calc
      _ ≤ Real.log 4 * ((4*Y:ℕ):ℝ) * Real.log ((4*Y:ℕ):ℝ) := DigitSmoothMinor.energy Y
      _ ≤ Real.log 4 * ((4*Y:ℕ):ℝ) * ((4*Y:ℕ):ℝ)^ρ :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = _ := by rw [Real.rpow_add (by positivity), Real.rpow_one]; push_cast; ring
  exact hraw.trans (DigitLocalScale.raise_upper_scale (by positivity) (by positivity)
    (by positivity) (by exact_mod_cast hYX) (by linarith))

theorem major_count_normalize {E N X Y L H K η : ℝ} {M : ℕ}
    (hN : 0 ≤ N) (hX : 0 < X) (hY : 0 < Y)
    (hL : 0 < L) (hH : 0 < H) (hK : 0 ≤ K) (hη : 0 ≤ η)
    (hscale : X ≤ L*Y)
    (h : E ≤ (2:ℝ)^M * ((K*N)*(Y^(81/400:ℝ)/H)^(-η))) :
    E ≤ ((2:ℝ)^M*K*H^η*L^((81/400:ℝ)*η))*N*X^(-((81/400:ℝ)*η)) := by
  have hf := DigitLocalScale.exceptional_factor hX hY hL hH
    (by norm_num : (0:ℝ) ≤ 81/400) hη hscale
  calc
    _ ≤ _ := h
    _ ≤ (2:ℝ)^M * ((K*N)*((H^η*L^((81/400:ℝ)*η))*X^(-((81/400:ℝ)*η)))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hf (mul_nonneg hK hN)) (by positivity)
    _ = _ := by ring

theorem minor_count_normalize {E N X Y L c p W V U KW KV KU : ℝ}
    (hE : 0 ≤ E) (hN : 0 < N) (hX : 1 ≤ X)
    (hL : 0 ≤ L) (hc : 0 < c) (hp : 2 ≤ p) (hscale : X ≤ L*Y)
    (hW : 0 ≤ W) (hV : 0 ≤ V) (hU : 0 ≤ U)
    (hKW : 0 ≤ KW) (hKV : 0 ≤ KV) (hKU : 0 ≤ KU)
    (hw : W ≤ KW * (N^p*X^(-1+1/40:ℝ)))
    (hv : V ≤ KV * X^(1+(1/p)/80))
    (hu : U ≤ KU * X^(19/20:ℝ))
    (h : E*(c*Y) ≤ W^(1/p)*V^(1-1/p)*U^(2/p)) :
    E ≤ ((KW^(1/p)*KV^(1-1/p)*KU^(2/p))*L/c)*
      N*X^(-((1/p)/20)) := by
  have hm := DigitHolderSaving.bounded_moments hX hN hp hW hV hU hKW hKV hKU hw hv hu
  have hn := DigitLocalScale.remove_floor hE (zero_lt_one.trans_le hX) hL hc hscale
    (h.trans hm)
  simpa only [mul_assoc] using hn

theorem sparse_count (A : ℕ → Finset ℕ) (b L : ℕ) (hb : 2 ≤ b) (hL : 0 < L)
    (hsub : ∀ j, A j ⊆ range (b^(j+1)))
    (hpop : ∀ j, 1 ≤ (A j).card)
    (haway : ∀ j : ℕ, 0 < j → ∀ n ∈ A j, b^(j+1) ≤ L*n)
    (hdiv : ∃ η K : ℝ, 0 < η ∧ 0 < K ∧ ∀ j m : ℕ, 1 ≤ m → m ≤ b^(j+1) →
      (((A j).filter (fun n => m ∣ n)).card : ℝ) ≤ K*((A j).card:ℝ)*(m:ℝ)^(-η))
    (hmom : ∃ s : ℕ, 0 < s ∧ ∃ KW : ℝ, 0 < KW ∧ ∀ j,
      DigitCentralMinor.moment (A j) s ≤
        KW*((A j).card:ℝ)^(2*s)*((b^(j+1):ℕ):ℝ)^(-1+1/40:ℝ)) :
    ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∀ j,
      (((A j).filter bad).card:ℝ) ≤ C*(1+((A j).card:ℝ))^(1-δ) := by
  classical
  obtain ⟨η,Kd,hη,hKd,hdiv⟩ := hdiv
  obtain ⟨s,hs,KW,hKW,hmom⟩ := hmom
  obtain ⟨C,Lmode,H,M,c,_hLmode,hH,hc,_hModes,hFloor⟩ :=
    SparseMajorTransfer.exists_sparse_actual_floor
  letI : GoldbachMajorCutoff := C
  let p : ℝ := 2*(s:ℝ)
  have hp : 2 ≤ p := by
    dsimp [p]
    have : (1:ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
    linarith
  have hp0 : 0 < p := by linarith
  let ρ : ℝ := (1/p)/80
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  obtain ⟨KV,hKV,henergy⟩ := energy_uniform ρ hρ
  obtain ⟨D,hD,hminor⟩ := DigitSmoothMinor.minor_power
  let ℓ : ℝ := ((48*L:ℕ):ℝ)
  have hℓ : 0 < ℓ := by dsimp [ℓ]; positivity
  let KU : ℝ := D*(4:ℝ)^(19/20:ℝ)
  have hKU : 0 < KU := by dsimp [KU]; positivity
  let aMajor : ℝ := (81/400:ℝ)*η
  let aMinor : ℝ := (1/p)/20
  have haMajor : 0 < aMajor := by dsimp [aMajor]; positivity
  have haMinor : 0 < aMinor := by dsimp [aMinor]; positivity
  let KMajor : ℝ := (2:ℝ)^M*Kd*(H:ℝ)^η*ℓ^aMajor
  let KMinor : ℝ := (KW^(1/p)*KV^(1-1/p)*KU^(2/p))*ℓ/c
  have hKMajor : 0 ≤ KMajor := by dsimp [KMajor]; positivity
  have hKMinor : 0 ≤ KMinor := by dsimp [KMinor]; positivity
  obtain ⟨Y₀,hY₀⟩ := eventually_atTop.mp
    (hFloor.and (hminor.and (henergy.and (eventually_ge_atTop (1:ℕ)))))
  apply WindowAssembly.all_layers_of_central A b L hb hL bad hsub hpop haway
  refine ⟨KMajor+KMinor, min aMajor aMinor, add_nonneg hKMajor hKMinor,
    lt_min haMajor haMinor, 0, Y₀, ?_⟩
  intro j _hj Y hY₀' hYX hXY
  obtain ⟨hmajor, hminorY, henergyY, hY⟩ := hY₀ Y hY₀'
  let X : ℕ := b^(j+1)
  let N : ℝ := ((A j).card:ℝ)
  have hN : 1 ≤ N := by dsimp [N]; exact_mod_cast hpop j
  have hNp : 0 < N := zero_lt_one.trans_le hN
  have hX : 1 ≤ (X:ℝ) := by
    have : 0 < X := pow_pos (by omega : 0 < b) _
    exact_mod_cast (show 1 ≤ X by omega)
  have hXp : 0 < (X:ℝ) := zero_lt_one.trans_le hX
  have hYp : 0 < (Y:ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hscale : (X:ℝ) ≤ ℓ*(Y:ℝ) := by dsimp [X,ℓ]; exact_mod_cast hXY
  have hsupport : ∀ n ∈ A j, n ≤ X := fun n hn => (mem_range.mp (hsub j hn)).le
  obtain ⟨E,hEsub,hEcount,hEfloor⟩ := hmajor (A j) X (Kd*N) η hsupport hη.le
    (mul_nonneg hKd.le hNp.le) (fun m hm hmX => hdiv j m (by omega) hmX)
  have hMajCount : (E.card:ℝ) ≤ KMajor*N*(X:ℝ)^(-aMajor) :=
    major_count_normalize hNp.le hXp hYp hℓ (by exact_mod_cast hH) hKd.le hη.le hscale hEcount
  let F : Finset ℕ := ((A j ∩ GoldbachCenterWindows.centralWindow Y).filter bad) \ E
  have hFA : F ⊆ A j := by
    intro n hn
    exact (mem_inter.mp (mem_filter.mp (mem_sdiff.mp hn).1).1).1
  have hFbad : ∀ n ∈ F, GoldbachPolynomialMinor205.representations n = 0 := by
    intro n hn
    exact representations_zero (mem_filter.mp (mem_sdiff.mp hn).1).2
  have hFfloor : ∀ n ∈ F, c*(Y:ℝ) ≤ (majorCoefficient Y n).re := by
    intro n hn
    obtain ⟨hn,hnot⟩ := mem_sdiff.mp hn
    obtain ⟨hn,hbad⟩ := mem_filter.mp hn
    exact hEfloor n hn hbad.1 hnot
  let W : ℝ := KW*(N^p*(X:ℝ)^(-1+1/40:ℝ))
  let V : ℝ := KV*(X:ℝ)^(1+ρ)
  let U : ℝ := KU*(X:ℝ)^(19/20:ℝ)
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hUbound : ∀ t ∈ Set.Icc (0:ℝ) 1, t ∈ DigitCentralMinor.smallArcs Y →
      ‖primeSeries Y t‖ ≤ U := by
    intro t ht hnot
    apply (hminorY t ht hnot).trans
    have h := DigitLocalScale.raise_upper_scale (by positivity : (0:ℝ) ≤ Y)
      hXp.le hD.le (by exact_mod_cast hYX) (by norm_num : (0:ℝ) ≤ 19/20)
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using h
  have hmoment : DigitCentralMinor.moment (A j) s ≤ W := by
    have hpow : N^p = N^(2*s) := by
      rw [show p = ((2*s:ℕ):ℝ) by dsimp [p]; push_cast; rfl, Real.rpow_natCast]
    simpa only [W,hpow,mul_assoc] using hmom j
  have hraw := DigitCentralMinor.bad_targets_bound Y (A j) F hFA s (by omega) hU
    hFbad hFfloor hUbound (henergyY X hYX) hmoment
  have hexp : 1/(s:ℝ) = 2/p := by dsimp [p]; field_simp
  rw [hexp] at hraw
  have hMinCount : (F.card:ℝ) ≤ KMinor*N*(X:ℝ)^(-aMinor) :=
    minor_count_normalize (by positivity) hNp hX hℓ.le hc hp hscale hW hV hU
      hKW.le hKV.le hKU.le le_rfl le_rfl le_rfl hraw
  calc
    _ ≤ (E.card:ℝ)+(F.card:ℝ) := count_split _ E bad
    _ ≤ KMajor*N*(X:ℝ)^(-aMajor)+KMinor*N*(X:ℝ)^(-aMinor) := add_le_add hMajCount hMinCount
    _ ≤ _ := sum_savings hX hNp.le hKMajor hKMinor

theorem manifest_child_three :
  have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * (↑x1 * x2)) * Complex.I); let x2 : ℕ → Prop := fun (x2 : ℕ) => Even x2 ∧ ¬∃ x3 < x2 + (1 : ℕ), Nat.Prime x3 ∧ Nat.Prime (x2 - x3); ∀ (x3 x4 : ℕ), (2 : ℕ) ≤ x3 → (3 : ℕ) ≤ x4 → x4 ≤ x3 → ∀ (x8 : ℕ → Finset ℕ), (∀ (x9 : ℕ), x8 x9 ⊆ Finset.range (x3 ^ (x9 + (1 : ℕ)))) → (∀ (x10 : ℕ), (x8 x10).card = x4 * (x4 - (1 : ℕ)) ^ x10) → (∀ (x11 : ℕ), (0 : ℕ) < x11 → ∀ x13 ∈ x8 x11, x3 ^ (x11 + (1 : ℕ)) ≤ x3 ^ (2 : ℕ) * x13) → (∃ (x12 : ℝ) (x13 : ℝ), (0 : ℝ) < x12 ∧ (0 : ℝ) < x13 ∧ ∀ (x14 x15 : ℕ), (1 : ℕ) ≤ x15 → x15 ≤ x3 ^ (x14 + (1 : ℕ)) → ↑{x18 ∈ x8 x14 | x15 ∣ x18}.card ≤ x13 * ↑(x8 x14).card * ↑x15 ^ (-x12)) → (∀ (x13 : ℝ), (0 : ℝ) < x13 → x13 < (1 : ℝ) → ∃ (x16 : ℕ), (0 : ℕ) < x16 ∧ ∃ (x17 : ℝ), (0 : ℝ) < x17 ∧ ∀ (x18 : ℕ), ∫ (x19 : ℝ) in (0 : ℝ)..(1 : ℝ), ‖∑ x20 ∈ x8 x18, x1 x20 x19‖ ^ ((2 : ℕ) * x16) ≤ x17 * ↑(x8 x18).card ^ ((2 : ℕ) * x16) * ↑(x3 ^ (x18 + (1 : ℕ))) ^ ((-1 : ℝ) + x13)) → ∃ (x14 : ℝ) (x15 : ℝ), (0 : ℝ) < x14 ∧ x14 < (1 : ℝ) ∧ (0 : ℝ) < x15 ∧ ∀ (x16 : ℕ), (∫ (x17 : ℝ) in (0 : ℝ)..(1 : ℝ), (∑ x18 ∈ x8 x16, x1 x18 x17) * (starRingEnd ℂ) (∑ x18 ∈ Finset.range (x3 ^ (x16 + (1 : ℕ))) with x2 x18, x1 x18 x17)).re ≤ x15 * ((1 : ℝ) + ↑(x4 * (x4 - (1 : ℕ)) ^ x16)) ^ ((1 : ℝ) - x14) := by
  dsimp only
  intro b d hb hd _hdb A hsub hpop haway hdiv hmom
  have hpositive (j : ℕ) : 1 ≤ (A j).card := by
    rw [hpop j]
    exact Nat.succ_le_of_lt (Nat.mul_pos (by omega) (pow_pos (by omega) _))
  have hmom' : ∃ s : ℕ, 0 < s ∧ ∃ KW : ℝ, 0 < KW ∧ ∀ j,
      DigitCentralMinor.moment (A j) s ≤
        KW*((A j).card:ℝ)^(2*s)*((b^(j+1):ℕ):ℝ)^(-1+1/40:ℝ) := by
    obtain ⟨s,hs,KW,hKW,h⟩ := hmom (1/40) (by norm_num) (by norm_num)
    refine ⟨s,hs,KW,hKW,?_⟩
    intro j
    simpa only [DigitCentralMinor.moment, DigitCentralMinor.digitSeries,
      GoldbachPolynomialMinor205.wave] using h j
  obtain ⟨δ,C,hδ,hδ1,hC,h⟩ := sparse_count A b (b^2) hb
    (pow_pos (by omega : 0 < b) _) hsub hpositive haway hdiv hmom'
  refine ⟨δ,C,hδ,hδ1,hC,?_⟩
  intro j
  have hpair := DigitIntegerPolynomial.bad_count (A j) (b^(j+1)) (hsub j) bad
  simp only [bad] at hpair
  have hbound : (((A j).filter bad).card:ℝ) ≤ C*(1+(d*(d-1)^j:ℕ))^(1-δ) := by
    simpa only [hpop j] using h j
  convert hpair.le.trans hbound using 1 <;> congr 8
  funext t
  congr 8

end
end GoldbachA2a55.TransferAssembly

end

-- Component ParentAssembly
section

namespace DigitParentAssembly

theorem parent_of_first_child
    (h_moment :
have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * (↑x1 * x2)) * Complex.I); ∀ (x2 : ℕ),   (2 : ℕ) ≤ x2 →     ∀ x4 ⊆ Finset.range x2,       (3 : ℕ) ≤ x4.card →         have x7 : ℕ → Finset ℕ := fun (x7 : ℕ) => {x8 ∈ Finset.range (x2 ^ (x7 + (1 : ℕ))) | (∀ x9 < x7 + (1 : ℕ), x8 / x2 ^ x9 % x2 ∈ x4) ∧ ∀ x9 < x7 + (1 : ℕ) - (1 : ℕ), x8 / x2 ^ x9 % x2 ≠ x8 / x2 ^ (x9 + (1 : ℕ)) % x2};         ∀ (x8 : ℝ), (0 : ℝ) < x8 → x8 < (1 : ℝ) → ∃ (x11 : ℕ), (0 : ℕ) < x11 ∧ ∃ (x12 : ℝ), (0 : ℝ) < x12 ∧ ∀ (x13 : ℕ), ∫ (x14 : ℝ) in (0 : ℝ)..(1 : ℝ), ‖∑ x15 ∈ x7 x13, x1 x15 x14‖ ^ ((2 : ℕ) * x11) ≤ x12 * ↑(x7 x13).card ^ ((2 : ℕ) * x11) * ↑(x2 ^ (x13 + (1 : ℕ))) ^ ((-1 : ℝ) + x8)) :
have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * ((↑x1 : ℝ) * x2)) : ℂ) * Complex.I); have x2 : ℕ → Finset ℕ → ℕ → ℕ → ℝ → ℂ := fun (x2 : ℕ) (x3 : Finset ℕ) (x4 : ℕ) => Nat.rec (motive := fun (x5 : ℕ) => ℕ → ℝ → ℂ) x1 (fun (x5 : ℕ) (x6 : ℕ → ℝ → ℂ) (x7 : ℕ) (x8 : ℝ) => x1 (x7 * x2 ^ (x5 + (1 : ℕ))) x8 * ∑ x9 ∈ x3 with x9 ≠ x7, x6 x9 x8) x4; let x3 : ℕ → Prop := fun (x3 : ℕ) => Even x3 ∧ ¬∃ x4 < x3 + (1 : ℕ), Nat.Prime x4 ∧ Nat.Prime (x3 - x4); ∀ (x4 : ℕ), (2 : ℕ) ≤ x4 → ∀ x6 ⊆ Finset.range x4, (3 : ℕ) ≤ x6.card → ∃ (x9 : ℝ) (x10 : ℝ), (0 : ℝ) < x9 ∧ x9 < (1 : ℝ) ∧ (0 : ℝ) < x10 ∧ ∀ (x11 : ℕ), (∫ (x12 : ℝ) in (0 : ℝ)..(1 : ℝ), (∑ x13 ∈ x6, x2 x4 x6 x11 x13 x12) * (starRingEnd ℂ : ℂ → ℂ) (∑ x13 ∈ Finset.range (x4 ^ (x11 + (1 : ℕ))) with x3 x13, x1 x13 x12)).re ≤ x10 * ((1 : ℝ) + (↑(x6.card * (x6.card - (1 : ℕ)) ^ x11) : ℝ)) ^ ((1 : ℝ) - x9) := by
  have h_geometry :
∀ (x1 : ℕ),   (2 : ℕ) ≤ x1 →     ∀ x3 ⊆ Finset.range x1,       (3 : ℕ) ≤ x3.card →         have x6 : ℕ → Finset ℕ := fun (x6 : ℕ) => {x7 ∈ Finset.range (x1 ^ (x6 + (1 : ℕ))) | (∀ x8 < x6 + (1 : ℕ), x7 / x1 ^ x8 % x1 ∈ x3) ∧ ∀ x8 < x6 + (1 : ℕ) - (1 : ℕ), x7 / x1 ^ x8 % x1 ≠ x7 / x1 ^ (x8 + (1 : ℕ)) % x1};         (∀ (x7 : ℕ), (0 : ℕ) < x7 → ∀ x9 ∈ x6 x7, x1 ^ (x7 + (1 : ℕ)) ≤ x1 ^ (2 : ℕ) * x9) ∧ ∃ (x7 : ℝ) (x8 : ℝ), (0 : ℝ) < x7 ∧ (0 : ℝ) < x8 ∧ ∀ (x9 x10 : ℕ), (1 : ℕ) ≤ x10 → x10 ≤ x1 ^ (x9 + (1 : ℕ)) → ↑{x13 ∈ x6 x9 | x10 ∣ x13}.card ≤ x8 * ↑(x6 x9).card * ↑x10 ^ (-x7) := DigitGeometry.geometry
  have h_transfer :
have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * (↑x1 * x2)) * Complex.I); let x2 : ℕ → Prop := fun (x2 : ℕ) => Even x2 ∧ ¬∃ x3 < x2 + (1 : ℕ), Nat.Prime x3 ∧ Nat.Prime (x2 - x3); ∀ (x3 x4 : ℕ), (2 : ℕ) ≤ x3 → (3 : ℕ) ≤ x4 → x4 ≤ x3 → ∀ (x8 : ℕ → Finset ℕ), (∀ (x9 : ℕ), x8 x9 ⊆ Finset.range (x3 ^ (x9 + (1 : ℕ)))) → (∀ (x10 : ℕ), (x8 x10).card = x4 * (x4 - (1 : ℕ)) ^ x10) → (∀ (x11 : ℕ), (0 : ℕ) < x11 → ∀ x13 ∈ x8 x11, x3 ^ (x11 + (1 : ℕ)) ≤ x3 ^ (2 : ℕ) * x13) → (∃ (x12 : ℝ) (x13 : ℝ), (0 : ℝ) < x12 ∧ (0 : ℝ) < x13 ∧ ∀ (x14 x15 : ℕ), (1 : ℕ) ≤ x15 → x15 ≤ x3 ^ (x14 + (1 : ℕ)) → ↑{x18 ∈ x8 x14 | x15 ∣ x18}.card ≤ x13 * ↑(x8 x14).card * ↑x15 ^ (-x12)) → (∀ (x13 : ℝ), (0 : ℝ) < x13 → x13 < (1 : ℝ) → ∃ (x16 : ℕ), (0 : ℕ) < x16 ∧ ∃ (x17 : ℝ), (0 : ℝ) < x17 ∧ ∀ (x18 : ℕ), ∫ (x19 : ℝ) in (0 : ℝ)..(1 : ℝ), ‖∑ x20 ∈ x8 x18, x1 x20 x19‖ ^ ((2 : ℕ) * x16) ≤ x17 * ↑(x8 x18).card ^ ((2 : ℕ) * x16) * ↑(x3 ^ (x18 + (1 : ℕ))) ^ ((-1 : ℝ) + x13)) → ∃ (x14 : ℝ) (x15 : ℝ), (0 : ℝ) < x14 ∧ x14 < (1 : ℝ) ∧ (0 : ℝ) < x15 ∧ ∀ (x16 : ℕ), (∫ (x17 : ℝ) in (0 : ℝ)..(1 : ℝ), (∑ x18 ∈ x8 x16, x1 x18 x17) * (starRingEnd ℂ) (∑ x18 ∈ Finset.range (x3 ^ (x16 + (1 : ℕ))) with x2 x18, x1 x18 x17)).re ≤ x15 * ((1 : ℝ) + ↑(x4 * (x4 - (1 : ℕ)) ^ x16)) ^ ((1 : ℝ) - x14) := GoldbachA2a55.TransferAssembly.manifest_child_three
  exact Conjectures.Cuts.Cut89f9896619e9fd0e6c76a5cd h_moment h_geometry h_transfer

end DigitParentAssembly

end

-- Component CollisionMoment
section

namespace DigitCollisionMoment
open Finset MeasureTheory DigitBlocks.WeightedEvenMoment
open scoped Classical

abbrev Index (s : ℕ) := Fin s ⊕ Fin s

def sign (s : ℕ) : Index s → ℤ := Sum.elim (fun _ => 1) (fun _ => -1)

def signedValue {ι : Type*} (f : ι → ℤ) (s : ℕ) (w : Index s → ι) : ℤ :=
  ∑ i, sign s i * f (w i)

theorem signedValue_eq {ι : Type*} (f : ι → ℤ) (s : ℕ) (w : Index s → ι) :
    signedValue f s w = (∑ i : Fin s, f (w (.inl i))) - ∑ i : Fin s, f (w (.inr i)) := by
  simp [signedValue, Fintype.sum_sum_type, sign, sub_eq_add_neg]

theorem moment_eq_signed_count {ι : Type*} [Fintype ι] (f : ι → ℤ) (s : ℕ) :
    (∫ t in (0:ℝ)..1, ‖∑ i, phase (f i) t‖^(2*s)) =
      ∑ w : Index s → ι, if signedValue f s w = 0 then (1:ℝ) else 0 := by
  classical
  rw [fintype_even_moment_eq_collisions,
    ← Fintype.sum_prod_type (fun pq : (Fin s → ι) × (Fin s → ι) =>
      if (∑ i, f (pq.1 i)) = ∑ i, f (pq.2 i) then (1:ℝ) else 0)]
  apply Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow (Fin s) (Fin s) ι).symm
  rintro ⟨p,q⟩
  simp only [signedValue_eq, Equiv.sumArrowEquivProdArrow_symm_apply_inl,
    Equiv.sumArrowEquivProdArrow_symm_apply_inr, sub_eq_zero]

theorem moment_le_cover (A : Finset ℕ) {ι : Type*} [Fintype ι]
    (f : ι → ℤ) (hcover : ∀ n : A, ∃ i, f i = (n.val:ℤ)) (s : ℕ) :
    (∫ t in (0:ℝ)..1, ‖∑ n ∈ A, phase (n:ℤ) t‖^(2*s)) ≤
      (∫ t in (0:ℝ)..1, ‖∑ i, phase (f i) t‖^(2*s)) := by
  classical
  choose lift hlift using hcover
  have hinj : Function.Injective lift := by
    intro n m he
    apply Subtype.ext
    exact_mod_cast (hlift n).symm.trans ((congrArg f he).trans (hlift m))
  let S : Finset ι := univ.image lift
  let w : ι → ℂ := fun i => if i ∈ S then 1 else 0
  have hw : ∀ i, ‖w i‖ ≤ 1 := by intro i; dsimp [w]; split_ifs <;> norm_num
  have he (t : ℝ) : (∑ i, w i*phase (f i) t) = ∑ n ∈ A, phase (n:ℤ) t := by
    calc
      _ = ∑ i ∈ S, phase (f i) t := by
        simp only [w, ite_mul, one_mul, zero_mul, ← sum_filter]
        simp
      _ = ∑ n : A, phase (n.val:ℤ) t := by
        dsimp only [S]
        rw [sum_image (fun n _ m _ h => hinj h)]
        simp only [hlift]
      _ = _ := sum_coe_sort A (fun n : ℕ => phase (n:ℤ) t)
  have h := fintype_even_moment_le f w hw s
  simpa only [he] using h

end DigitCollisionMoment

end

-- Component BlockDifferenceWitness
section

namespace DigitBlockWitness

def Legal (D : Finset ℕ) (x : ℕ) {L : ℕ} (w : Fin L → ℕ) : Prop :=
  (∀ i, w i ∈ D) ∧
  (∀ i, i.val = 0 → w i ≠ x) ∧
  ∀ i j, j.val = i.val + 1 → w i ≠ w j

def value (b : ℕ) {L : ℕ} (w : Fin L → ℕ) : ℕ :=
  ∑ i : Fin L, w i * b ^ i.val

def switchedWord (a e u z : ℕ) {L : ℕ} (i : Fin L) : ℕ :=
  if i.val = 0 then a else
  if i.val = 1 then e else
  if i.val = 2 then z else
  if i.val % 2 = 0 then u else e

theorem switchedWord_legal (D : Finset ℕ) (x a e u z : ℕ) (L : ℕ)
    (ha : a ∈ D) (he : e ∈ D) (hu : u ∈ D) (hz : z ∈ D)
    (hax : a ≠ x) (hae : a ≠ e) (hue : u ≠ e) (hze : z ≠ e) :
    Legal D x (@switchedWord a e u z L) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    simp only [switchedWord]
    split_ifs <;> assumption
  · intro i hi
    simpa [switchedWord, hi] using hax
  · intro i j hij
    simp only [switchedWord]
    split_ifs <;> omega

theorem switchedWord_agree_off_two (a e u v : ℕ) {L : ℕ} (i : Fin L)
    (hi : i.val ≠ 2) : switchedWord a e u u i = switchedWord a e u v i := by
  simp only [switchedWord, ite_eq_right hi]

theorem value_difference_at_two (b : ℕ) {L : ℕ} (hL : 3 ≤ L)
    (wU wV : Fin L → ℕ)
    (hag : ∀ i, i.val ≠ 2 → wU i = wV i) :
    (value b wV : ℤ) - (value b wU : ℤ) =
      (b : ℤ) ^ 2 * ((wV ⟨2, by omega⟩ : ℤ) - (wU ⟨2, by omega⟩ : ℤ)) := by
  let two : Fin L := ⟨2, by omega⟩
  simp only [value, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single two]
  · dsimp [two]
    ring
  · intro i _ hi
    have hi' : i.val ≠ 2 := by
      intro h
      apply hi
      exact Fin.ext h
    rw [hag i hi']
    simp
  · simp

theorem exists_words (b : ℕ) (D : Finset ℕ) (L : ℕ) (hL : 3 ≤ L)
    (x u v e : ℕ) (hu : u ∈ D) (hv : v ∈ D) (he : e ∈ D)
    (huv : u ≠ v) (hue : u ≠ e) (hve : v ≠ e) :
    ∃ wU wV : Fin L → ℕ,
      Legal D x wU ∧ Legal D x wV ∧
      (∀ i, i.val ≠ 2 → wU i = wV i) ∧
      wU ⟨2, by omega⟩ = u ∧ wV ⟨2, by omega⟩ = v ∧
      (value b wV : ℤ) - (value b wU : ℤ) =
        (b : ℤ) ^ 2 * ((v : ℤ) - (u : ℤ)) := by
  let a := if u = x then v else u
  have ha : a ∈ D := by dsimp [a]; split_ifs <;> assumption
  have hax : a ≠ x := by dsimp [a]; split_ifs <;> omega
  have hae : a ≠ e := by dsimp [a]; split_ifs <;> assumption
  let wU : Fin L → ℕ := switchedWord a e u u
  let wV : Fin L → ℕ := switchedWord a e u v
  have hU : Legal D x wU := switchedWord_legal D x a e u u L ha he hu hu hax hae hue hue
  have hV : Legal D x wV := switchedWord_legal D x a e u v L ha he hu hv hax hae hue hve
  have hag : ∀ i : Fin L, i.val ≠ 2 → wU i = wV i :=
    fun i hi => switchedWord_agree_off_two a e u v i hi
  have htwoU : wU ⟨2, by omega⟩ = u := by simp [wU, switchedWord]
  have htwoV : wV ⟨2, by omega⟩ = v := by simp [wV, switchedWord]
  refine ⟨wU, wV, hU, hV, hag, htwoU, htwoV, ?_⟩
  simpa only [htwoU, htwoV] using value_difference_at_two b hL wU wV hag

theorem value_eq_ofDigits (b : ℕ) {L : ℕ} (w : Fin L → ℕ) :
    value b w = Nat.ofDigits b (List.ofFn w) := by
  have hmap : (List.ofFn w).mapIdx (fun i a => a * b ^ i) =
      List.ofFn (fun i : Fin L => w i * b ^ i.val) := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp
  rw [Nat.ofDigits_eq_sum_mapIdx, hmap, List.sum_ofFn]
  rfl

theorem value_lt_pow (b : ℕ) (hb : 2 ≤ b) {L : ℕ} (w : Fin L → ℕ)
    (hw : ∀ i, w i < b) : value b w < b ^ L := by
  rw [value_eq_ofDigits]
  have h := Nat.ofDigits_lt_base_pow_length (by omega : 1 < b)
    (l := List.ofFn w) (by simpa only [List.forall_mem_ofFn_iff] using hw)
  simpa only [List.length_ofFn] using h

theorem digit_value (b : ℕ) (hb : 2 ≤ b) {L : ℕ} (w : Fin L → ℕ)
    (hw : ∀ i, w i < b) (i : Fin L) :
    value b w / b ^ i.val % b = w i := by
  rw [value_eq_ofDigits, Nat.ofDigits_div_pow_eq_ofDigits_drop i.val (by omega)
    (List.ofFn w) (by simpa only [List.forall_mem_ofFn_iff] using hw)]
  rw [Nat.ofDigits_mod_eq_head!]
  rw [List.drop_eq_getElem_cons (by simpa using i.isLt)]
  simp only [List.head!_cons, List.getElem_ofFn]
  exact Nat.mod_eq_of_lt (hw i)

theorem value_mem_words (b : ℕ) (hb : 2 ≤ b) (D : Finset ℕ)
    (hD : D ⊆ Finset.range b) (x : ℕ) {L : ℕ} (w : Fin L → ℕ)
    (hw : Legal D x w) :
    value b w ∈ Conjectures.Cuts.Task1a8aa0206aba2aaafc6f8c68_aux.W b D L := by
  have hlt : ∀ i, w i < b := fun i => Finset.mem_range.mp (hD (hw.1 i))
  simp only [Conjectures.Cuts.Task1a8aa0206aba2aaafc6f8c68_aux.W,
    Finset.mem_filter, Finset.mem_range]
  refine ⟨value_lt_pow b hb w hlt, ?_, ?_⟩
  · intro i hi
    rw [digit_value b hb w hlt ⟨i, hi⟩]
    exact hw.1 ⟨i, hi⟩
  · intro i hi
    have hi0 : i < L := by omega
    have hi1 : i + 1 < L := by omega
    rw [digit_value b hb w hlt ⟨i, hi0⟩, digit_value b hb w hlt ⟨i + 1, hi1⟩]
    exact hw.2.2 ⟨i, hi0⟩ ⟨i + 1, hi1⟩ rfl

theorem exists_integer_blocks (b : ℕ) (hb : 2 ≤ b) (D : Finset ℕ)
    (hD : D ⊆ Finset.range b) (L : ℕ) (hL : 3 ≤ L)
    (x u v e : ℕ) (hu : u ∈ D) (hv : v ∈ D) (he : e ∈ D)
    (huv : u ≠ v) (hue : u ≠ e) (hve : v ≠ e) :
    ∃ nU nV : ℕ,
      nU ∈ Conjectures.Cuts.Task1a8aa0206aba2aaafc6f8c68_aux.W b D L ∧
      nV ∈ Conjectures.Cuts.Task1a8aa0206aba2aaafc6f8c68_aux.W b D L ∧
      nU % b ≠ x ∧ nV % b ≠ x ∧
      (∀ i < L, i ≠ 2 → nU / b ^ i % b = nV / b ^ i % b) ∧
      nU / b ^ 2 % b = u ∧ nV / b ^ 2 % b = v ∧
      nU ≠ nV ∧
      (nV : ℤ) - (nU : ℤ) = (b : ℤ) ^ 2 * ((v : ℤ) - (u : ℤ)) := by
  obtain ⟨wU, wV, hU, hV, hag, htwoU, htwoV, hdiff⟩ :=
    exists_words b D L hL x u v e hu hv he huv hue hve
  have hltU : ∀ i, wU i < b := fun i => Finset.mem_range.mp (hD (hU.1 i))
  have hltV : ∀ i, wV i < b := fun i => Finset.mem_range.mp (hD (hV.1 i))
  have hdU : value b wU / b ^ 2 % b = u :=
    (digit_value b hb wU hltU ⟨2, by omega⟩).trans htwoU
  have hdV : value b wV / b ^ 2 % b = v :=
    (digit_value b hb wV hltV ⟨2, by omega⟩).trans htwoV
  have hneq : value b wU ≠ value b wV := by
    intro h
    have hc := congrArg (fun n => n / b ^ 2 % b) h
    rw [hdU, hdV] at hc
    exact huv hc
  refine ⟨value b wU, value b wV, value_mem_words b hb D hD x wU hU,
    value_mem_words b hb D hD x wV hV, ?_, ?_, ?_, hdU, hdV, hneq, hdiff⟩
  · have h0 : value b wU % b = wU ⟨0, by omega⟩ := by
      simpa only [pow_zero, Nat.div_one] using digit_value b hb wU hltU ⟨0, by omega⟩
    rw [h0]
    exact hU.2.1 ⟨0, by omega⟩ rfl
  · have h0 : value b wV % b = wV ⟨0, by omega⟩ := by
      simpa only [pow_zero, Nat.div_one] using digit_value b hb wV hltV ⟨0, by omega⟩
    rw [h0]
    exact hV.2.1 ⟨0, by omega⟩ rfl
  · intro i hi hne
    rw [digit_value b hb wU hltU ⟨i, hi⟩, digit_value b hb wV hltV ⟨i, hi⟩]
    exact hag ⟨i, hi⟩ hne

end DigitBlockWitness

end

-- Component BlockFourierContraction
section

namespace DigitBlockContraction

noncomputable def mean {ι : Type*} (S : Finset ι) (f : ι → ℂ) : ℂ :=
  (S.card : ℂ)⁻¹ * ∑ i ∈ S, f i

theorem norm_sum_eq_card_iff {ι : Type*} (S : Finset ι) (f : ι → ℂ)
    (hf : ∀ i ∈ S, ‖f i‖ = 1) :
    ‖∑ i ∈ S, f i‖ = (S.card : ℝ) ↔ ∃ c : ℂ, ∀ i ∈ S, f i = c := by
  have hsum : (∑ i ∈ S, ‖f i‖) = (S.card : ℝ) := by
    simp only [Finset.sum_congr rfl hf, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [← hsum, norm_sum_eq_iff_exists_smul]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, fun i hi => by simpa only [hf i hi, one_smul] using hc i hi⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, fun i hi => by simpa only [hf i hi, one_smul] using hc i hi⟩

theorem norm_mean_lt_one {ι : Type*} (S : Finset ι) (f : ι → ℂ)
    (hf : ∀ i ∈ S, ‖f i‖ = 1) {a c : ι} (ha : a ∈ S) (hc : c ∈ S)
    (hne : f a ≠ f c) : ‖mean S f‖ < 1 := by
  have hcard : 0 < (S.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨a, ha⟩
  have hle : ‖∑ i ∈ S, f i‖ ≤ (S.card : ℝ) := by
    calc
      _ ≤ ∑ i ∈ S, ‖f i‖ := norm_sum_le _ _
      _ = _ := by simp only [Finset.sum_congr rfl hf, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hneq : ‖∑ i ∈ S, f i‖ ≠ (S.card : ℝ) := by
    intro heq
    obtain ⟨z, hz⟩ := (norm_sum_eq_card_iff S f hf).mp heq
    exact hne ((hz a ha).trans (hz c hc).symm)
  have hlt := lt_of_le_of_ne hle hneq
  simp only [mean, norm_mul, norm_inv, Complex.norm_natCast]
  rw [mul_comm, ← div_eq_mul_inv]
  exact (div_lt_one hcard).mpr hlt

theorem finite_uniform_bound {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ S, f i < 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ i ∈ S, f i ≤ ρ := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1 / 2, by norm_num, by norm_num, by simp⟩
  | @insert a S ha ih =>
    obtain ⟨ρ, hρ0, hρ1, hρ⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    refine ⟨max (f a) ρ, lt_max_of_lt_right hρ0,
      max_lt (hf a (Finset.mem_insert_self a S)) hρ1, ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact le_max_left _ _
    · exact (hρ i hi).trans (le_max_right _ _)

noncomputable def phase (B j n : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (n : ℂ) / (B : ℂ))

theorem norm_phase (B j n : ℕ) : ‖phase B j n‖ = 1 := by
  have h : (2 * Real.pi * Complex.I * (j : ℂ) * (n : ℂ) / (B : ℂ)) =
      ((2 * Real.pi * (j : ℝ) * (n : ℝ) / (B : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [phase, h]
  exact Complex.norm_exp_ofReal_mul_I _

theorem exp_int_eq_one_iff {k : ℤ} {B : ℕ} (hB : B ≠ 0) :
    Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (B : ℂ)) = 1 ↔ (B : ℤ) ∣ k := by
  rw [Complex.exp_eq_one_iff]
  conv in _ = _ =>
    rw [← mul_comm (2 * Real.pi * Complex.I), mul_div_assoc,
      mul_right_inj' (by simp)]
  field_simp [Nat.cast_ne_zero.mpr hB]
  norm_cast

theorem phase_eq_iff_dvd_sub {B : ℕ} (hB : B ≠ 0) (j nV nU : ℕ) :
    phase B j nV = phase B j nU ↔ (B : ℤ) ∣ (j : ℤ) * ((nV : ℤ) - (nU : ℤ)) := by
  rw [phase, phase, Complex.exp_eq_exp_iff_exp_sub_eq_one]
  have h :
      2 * Real.pi * Complex.I * (j : ℂ) * (nV : ℂ) / (B : ℂ) -
          2 * Real.pi * Complex.I * (j : ℂ) * (nU : ℂ) / (B : ℂ) =
        2 * Real.pi * Complex.I * (((j : ℤ) * ((nV : ℤ) - (nU : ℤ)) : ℤ) : ℂ) /
          (B : ℂ) := by
    push_cast
    ring
  rw [h]
  exact exp_int_eq_one_iff hB

def blocks (b : ℕ) (D : Finset ℕ) (L x : ℕ) : Finset ℕ :=
  (Conjectures.Cuts.Task1a8aa0206aba2aaafc6f8c68_aux.W b D L).filter
    (fun n => n % b ≠ x)

noncomputable def blockMean (b : ℕ) (D : Finset ℕ) (L x j : ℕ) : ℂ :=
  mean (blocks b D L x) (phase (b ^ L) j)

theorem block_contraction (b : ℕ) (hb : 2 ≤ b) (D : Finset ℕ)
    (hD : D ⊆ Finset.range b) (L : ℕ) (hL : 3 ≤ L)
    (x u v e j : ℕ) (hu : u ∈ D) (hv : v ∈ D) (he : e ∈ D)
    (huv : u < v) (hue : u ≠ e) (hve : v ≠ e)
    (hbad : ¬ b ^ L ∣ j * b ^ 2 * (v - u)) :
    ‖blockMean b D L x j‖ < 1 := by
  obtain ⟨nU, nV, hU, hV, hUx, hVx, _, _, _, _, hdiff⟩ :=
    DigitBlockWitness.exists_integer_blocks b hb D hD L hL x u v e hu hv he
      huv.ne hue hve
  have hUne : nU ∈ blocks b D L x := Finset.mem_filter.mpr ⟨hU, hUx⟩
  have hVne : nV ∈ blocks b D L x := Finset.mem_filter.mpr ⟨hV, hVx⟩
  apply norm_mean_lt_one (blocks b D L x) (phase (b ^ L) j)
    (fun n _ => norm_phase _ _ _) hVne hUne
  intro heq
  have hdiv := (phase_eq_iff_dvd_sub (by positivity : b ^ L ≠ 0) j nV nU).mp heq
  rw [hdiff] at hdiv
  have hcast : ((j * b ^ 2 * (v - u) : ℕ) : ℤ) =
      (j : ℤ) * ((b : ℤ) ^ 2 * ((v : ℤ) - (u : ℤ))) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub huv.le]
    ring
  apply hbad
  exact_mod_cast (show (b ^ L : ℕ) ∣ j * b ^ 2 * (v - u) from by
    exact_mod_cast (hcast.symm ▸ hdiv))

theorem uniform_block_contraction (b : ℕ) (hb : 2 ≤ b) (D : Finset ℕ)
    (hD : D ⊆ Finset.range b) (L : ℕ) (hL : 3 ≤ L)
    (u v e : ℕ) (hu : u ∈ D) (hv : v ∈ D) (he : e ∈ D)
    (huv : u < v) (hue : u ≠ e) (hve : v ≠ e) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ x ∈ D, ∀ j < b ^ L,
      ¬ b ^ L ∣ j * b ^ 2 * (v - u) → ‖blockMean b D L x j‖ ≤ ρ := by
  classical
  let S := (D ×ˢ Finset.range (b ^ L)).filter
    (fun q => ¬ b ^ L ∣ q.2 * b ^ 2 * (v - u))
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := finite_uniform_bound S
    (fun q => ‖blockMean b D L q.1 q.2‖) (by
      intro q hq
      exact block_contraction b hb D hD L hL q.1 u v e q.2 hu hv he huv hue hve
        (Finset.mem_filter.mp hq).2)
  refine ⟨ρ, hρ0, hρ1, ?_⟩
  intro x hx j hj hbad
  exact hρ (x, j) (Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨hx, Finset.mem_range.mpr hj⟩, hbad⟩)

end DigitBlockContraction

end

-- Component BlockCollisionIteration
section

open scoped BigOperators
namespace DigitBlockIteration

def Good (D : Finset ℕ) (x : ℕ) {k : ℕ} (w : Fin k → D) : Prop :=
  (∀ i, i.val = 0 → (w i : ℕ) ≠ x) ∧
  ∀ i j, j.val = i.val + 1 → (w i : ℕ) ≠ (w j : ℕ)

abbrev Word (D : Finset ℕ) (x k : ℕ) := {w : Fin k → D // Good D x w}
noncomputable instance (D : Finset ℕ) (x k : ℕ) : Fintype (Word D x k) := Fintype.ofFinite _

def last {D : Finset ℕ} {L : ℕ} (hL : 0 < L) (w : Fin L → D) : ℕ :=
  w ⟨L - 1, by omega⟩

def join {D : Finset ℕ} {L k : ℕ} (u : Fin L → D) (v : Fin k → D) : Fin (L + k) → D :=
  Fin.addCases u v

@[simp] lemma join_left {D : Finset ℕ} {L k : ℕ} (u : Fin L → D) (v : Fin k → D) (i : Fin L) :
    join u v (i.castAdd k) = u i := by simp [join]
@[simp] lemma join_right {D : Finset ℕ} {L k : ℕ} (u : Fin L → D) (v : Fin k → D) (i : Fin k) :
    join u v (i.natAdd L) = v i := by simp [join]

lemma good_join_iff {D : Finset ℕ} {L k x : ℕ} (hL : 0 < L)
    (u : Fin L → D) (v : Fin k → D) :
    Good D x (join u v) ↔ Good D x u ∧ Good D (last hL u) v := by
  constructor
  · intro h
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro i hi
      simpa using h.1 (i.castAdd k) hi
    · intro i j hij
      simpa using h.2 (i.castAdd k) (j.castAdd k) hij
    · intro i hi
      have he : (i.natAdd L).val = (⟨L - 1, by omega⟩ : Fin (L + k)).val + 1 := by
        simp only [Fin.val_natAdd]
        omega
      have hh := h.2 (⟨L - 1, by omega⟩ : Fin (L + k)) (i.natAdd L) he
      have hid : (⟨L - 1, by omega⟩ : Fin (L + k)) =
          (⟨L - 1, by omega⟩ : Fin L).castAdd k := rfl
      rw [hid, join_left, join_right] at hh
      exact hh.symm
    · intro i j hij
      have hh := h.2 (i.natAdd L) (j.natAdd L) (by simp only [Fin.val_natAdd]; omega)
      simpa using hh
  · rintro ⟨hu, hv⟩
    refine ⟨?_, ?_⟩
    · intro i
      refine Fin.addCases (fun a ha => ?_) (fun a ha => ?_) i
      · simpa using hu.1 a ha
      · simp only [Fin.val_natAdd] at ha
        omega
    · intro i j
      refine Fin.addCases (fun a => ?_) (fun a => ?_) i
      · refine Fin.addCases (fun c hac => ?_) (fun c hac => ?_) j
        · simpa using hu.2 a c hac
        · have ha : a.val = L - 1 := by simp only [Fin.val_natAdd, Fin.val_castAdd] at hac; omega
          have hc : c.val = 0 := by simp only [Fin.val_natAdd, Fin.val_castAdd] at hac; omega
          have hae : a = ⟨L - 1, by omega⟩ := Fin.ext ha
          rw [join_left, join_right]
          simpa [hae, last] using (hv.1 c hc).symm
      · refine Fin.addCases (fun c hac => ?_) (fun c hac => ?_) j
        · simp only [Fin.val_natAdd, Fin.val_castAdd] at hac
          omega
        · have hh := hv.2 a c (by simp only [Fin.val_natAdd] at hac; omega)
          simpa using hh

lemma join_split {D : Finset ℕ} {L k : ℕ} (w : Fin (L + k) → D) :
    join (fun i => w (i.castAdd k)) (fun i => w (i.natAdd L)) = w := by
  funext i
  exact Fin.addCases (fun a => by simp) (fun a => by simp) i

def joinWord {D : Finset ℕ} {L k x : ℕ} (hL : 0 < L)
    (p : Σ u : Word D x L, Word D (last hL u.val) k) : Word D x (L + k) :=
  ⟨join p.1.val p.2.val, (good_join_iff hL _ _).mpr ⟨p.1.property, p.2.property⟩⟩

theorem joinWord_bijective {D : Finset ℕ} {L k x : ℕ} (hL : 0 < L) :
    Function.Bijective (@joinWord D L k x hL) := by
  constructor
  · rintro ⟨u, v⟩ ⟨u', v'⟩ he
    have hew := congrArg Subtype.val he
    have hu : u = u' := by
      apply Subtype.ext
      funext i
      have hh := congrFun hew (i.castAdd k)
      simpa only [joinWord, join_left] using hh
    subst u'
    have hv : v = v' := by
      apply Subtype.ext
      funext i
      have hh := congrFun hew (i.natAdd L)
      simpa only [joinWord, join_right] using hh
    subst v'
    rfl
  · intro w
    let u : Fin L → D := fun i => w.val (i.castAdd k)
    let v : Fin k → D := fun i => w.val (i.natAdd L)
    have hgood : Good D x (join u v) := by rw [join_split]; exact w.property
    have h := (good_join_iff hL u v).mp hgood
    refine ⟨⟨⟨u, h.1⟩, ⟨v, h.2⟩⟩, ?_⟩
    apply Subtype.ext
    exact join_split w.val

noncomputable def splitEquiv {D : Finset ℕ} {L k x : ℕ} (hL : 0 < L) :
    Word D x (L + k) ≃ Σ u : Word D x L, Word D (last hL u.val) k :=
  (Equiv.ofBijective (joinWord hL) (joinWord_bijective hL)).symm

noncomputable def oneWordEquiv (D : Finset ℕ) (x : ℕ) : Word D x 1 ≃ (D.erase x) where
  toFun w := ⟨w.val 0, Finset.mem_erase.mpr ⟨w.property.1 0 rfl, (w.val 0).property⟩⟩
  invFun y := ⟨fun _ => ⟨y.val, (Finset.mem_erase.mp y.property).2⟩, by
    constructor
    · intro i hi
      exact (Finset.mem_erase.mp y.property).1
    · intro i j hij
      have hi := i.isLt
      have hj := j.isLt
      omega⟩
  left_inv w := by
    apply Subtype.ext
    funext i
    have hi : i = 0 := Fin.eq_zero i
    subst i
    rfl
  right_inv y := by apply Subtype.ext; rfl

theorem card_word (D : Finset ℕ) (k : ℕ) (x : ℕ) (hx : x ∈ D) :
    Fintype.card (Word D x k) = (D.card - 1) ^ k := by
  classical
  induction k generalizing x with
  | zero =>
    have hu : ∃ w : Word D x 0, ∀ v, v = w := by
      refine ⟨⟨Fin.elim0, ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩⟩, ?_⟩
      intro v
      apply Subtype.ext
      funext i
      exact Fin.elim0 i
    simpa using Fintype.card_eq_one_iff.mpr hu
  | succ k ih =>
    have hc := Fintype.card_congr (@splitEquiv D 1 k x (by omega))
    rw [Fintype.card_sigma] at hc
    have hlast (u : Word D x 1) : last (by omega : 0 < 1) u.val ∈ D :=
      (u.val ⟨0, by omega⟩).property
    simp_rw [ih _ (hlast _)] at hc
    have h1 : Fintype.card (Word D x 1) = D.card - 1 := by
      rw [Fintype.card_congr (oneWordEquiv D x), Fintype.card_coe, Finset.card_erase_of_mem hx]
    simpa [Nat.add_comm, h1, pow_succ, mul_comm] using hc

def eval (b : ℕ) {D : Finset ℕ} {x k : ℕ} (w : Word D x k) : ℕ :=
  DigitBlockWitness.value b (fun i => (w.val i : ℕ))

lemma eval_joinWord (b : ℕ) {D : Finset ℕ} {L k x : ℕ} (hL : 0 < L)
    (p : Σ u : Word D x L, Word D (last hL u.val) k) :
    eval b (joinWord hL p) = eval b p.1 + b ^ L * eval b p.2 := by
  simp only [eval, DigitBlockWitness.value, Fin.sum_univ_add, joinWord,
    join_left, join_right, Fin.val_castAdd, Fin.val_natAdd, pow_add]
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  ring

lemma legal_of_word {D : Finset ℕ} {x k : ℕ} (w : Word D x k) :
    DigitBlockWitness.Legal D x (fun i => (w.val i : ℕ)) :=
  ⟨fun i => (w.val i).property, w.property⟩

lemma eval_injective (b : ℕ) (hb : 2 ≤ b) (D : Finset ℕ)
    (hD : D ⊆ Finset.range b) (x k : ℕ) : Function.Injective (@eval b D x k) := by
  intro u v huv
  apply Subtype.ext
  funext i
  apply Subtype.ext
  have hu := DigitBlockWitness.digit_value b hb (fun j => (u.val j : ℕ))
    (fun j => Finset.mem_range.mp (hD (u.val j).property)) i
  have hv := DigitBlockWitness.digit_value b hb (fun j => (v.val j : ℕ))
    (fun j => Finset.mem_range.mp (hD (v.val j).property)) i
  exact hu.symm.trans ((congrArg (fun n => n / b ^ i.val % b) huv).trans hv)

lemma eval_mem_blocks (b : ℕ) (hb : 2 ≤ b) (D : Finset ℕ)
    (hD : D ⊆ Finset.range b) (x k : ℕ) (hk : 0 < k) (w : Word D x k) :
    eval b w ∈ DigitBlockContraction.blocks b D k x := by
  apply Finset.mem_filter.mpr
  refine ⟨DigitBlockWitness.value_mem_words b hb D hD x _ (legal_of_word w), ?_⟩
  have hd := DigitBlockWitness.digit_value b hb (fun j => (w.val j : ℕ))
    (fun j => Finset.mem_range.mp (hD (w.val j).property)) ⟨0, hk⟩
  change eval b w % b ≠ x
  simpa only [eval, Fin.val_mk, pow_zero, Nat.div_one] using hd.trans_ne (w.property.1 ⟨0, hk⟩ rfl)

lemma exists_eval_of_mem_blocks (b : ℕ) (D : Finset ℕ) (x k n : ℕ)
    (hn : n ∈ DigitBlockContraction.blocks b D k x) :
    ∃ w : Word D x k, eval b w = n := by
  obtain ⟨hnW, hnfirst⟩ := Finset.mem_filter.mp hn
  simp only [Conjectures.Cuts.Task1a8aa0206aba2aaafc6f8c68_aux.W,
    Finset.mem_filter, Finset.mem_range] at hnW
  let w : Fin k → D := fun i => ⟨n / b ^ i.val % b, hnW.2.1 i.val i.isLt⟩
  have hg : Good D x w := by
    constructor
    · intro i hi
      simpa only [w, hi, pow_zero, Nat.div_one] using hnfirst
    · intro i j hij
      have hi : i.val < k - 1 := by omega
      simpa only [w, hij] using hnW.2.2 i.val hi
  refine ⟨⟨w, hg⟩, ?_⟩
  have he := congrArg Fin.val
    (@finFunctionFinEquiv b k |>.apply_symm_apply (⟨n, hnW.1⟩ : Fin (b ^ k)))
  exact he

noncomputable def blocksEquiv (b : ℕ) (hb : 2 ≤ b) (D : Finset ℕ)
    (hD : D ⊆ Finset.range b) (x k : ℕ) (hk : 0 < k) :
    Word D x k ≃ (DigitBlockContraction.blocks b D k x) :=
  Equiv.ofBijective (fun w => ⟨eval b w, eval_mem_blocks b hb D hD x k hk w⟩) (by
    constructor
    · intro u v huv
      exact eval_injective b hb D hD x k (congrArg Subtype.val huv)
    · intro n
      obtain ⟨w, hw⟩ := exists_eval_of_mem_blocks b D x k n.val n.property
      exact ⟨w, Subtype.ext hw⟩)

theorem card_blocks (b : ℕ) (hb : 2 ≤ b) (D : Finset ℕ)
    (hD : D ⊆ Finset.range b) (x k : ℕ) (hx : x ∈ D) (hk : 0 < k) :
    (DigitBlockContraction.blocks b D k x).card = (D.card - 1) ^ k := by
  rw [← Fintype.card_coe, ← Fintype.card_congr (blocksEquiv b hb D hD x k hk), card_word D k x hx]

abbrev Tuple (D : Finset ℕ) {ι : Type*} (x : ι → ℕ) (k : ℕ) := ∀ i, Word D (x i) k

noncomputable instance tupleFintype {ι : Type*} [Fintype ι] (D : Finset ℕ) (x : ι → ℕ) (k : ℕ) :
    Fintype (Tuple D x k) := Fintype.ofFinite _

def signature {ι : Type*} [Fintype ι] (b : ℕ) (σ : ι → ℤ)
    {D : Finset ℕ} {x : ι → ℕ} {k : ℕ} (w : Tuple D x k) : ℤ :=
  ∑ i, σ i * (eval b (w i) : ℤ)

def exits {ι : Type*} {D : Finset ℕ} {x : ι → ℕ} {L : ℕ}
    (hL : 0 < L) (u : Tuple D x L) : ι → ℕ := fun i => last hL (u i).val

def joinTuple {ι : Type*} {D : Finset ℕ} {x : ι → ℕ} {L k : ℕ}
    (hL : 0 < L) (p : Σ u : Tuple D x L, Tuple D (exits hL u) k) : Tuple D x (L + k) :=
  fun i => joinWord hL ⟨p.1 i, p.2 i⟩

theorem signature_join {ι : Type*} [Fintype ι] (b : ℕ) (σ : ι → ℤ)
    {D : Finset ℕ} {x : ι → ℕ} {L k : ℕ} (hL : 0 < L)
    (p : Σ u : Tuple D x L, Tuple D (exits hL u) k) :
    signature b σ (joinTuple hL p) = signature b σ p.1 + (b : ℤ) ^ L * signature b σ p.2 := by
  simp only [signature, joinTuple, eval_joinWord, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  dsimp [eval, exits]
  ring

theorem joinTuple_bijective {ι : Type*} {D : Finset ℕ} {x : ι → ℕ} {L k : ℕ}
    (hL : 0 < L) : Function.Bijective (@joinTuple ι D x L k hL) := by
  constructor
  · rintro ⟨u, v⟩ ⟨u', v'⟩ he
    have hu : u = u' := by
      funext i
      apply Subtype.ext
      funext j
      have hh := congrArg (fun w => (w i).val (j.castAdd k)) he
      simpa only [joinTuple, joinWord, join_left] using hh
    subst u'
    have hv : v = v' := by
      funext i
      apply Subtype.ext
      funext j
      have hh := congrArg (fun w => (w i).val (j.natAdd L)) he
      simpa only [joinTuple, joinWord, join_right] using hh
    subst v'
    rfl
  · intro w
    let z := fun i => (splitEquiv hL) (w i)
    refine ⟨⟨fun i => (z i).1, fun i => (z i).2⟩, ?_⟩
    funext i
    exact (splitEquiv hL).symm_apply_apply (w i)

noncomputable def tupleSplitEquiv {ι : Type*} {D : Finset ℕ} {x : ι → ℕ} {L k : ℕ}
    (hL : 0 < L) :
    Tuple D x (L + k) ≃ Σ u : Tuple D x L, Tuple D (exits hL u) k :=
  (Equiv.ofBijective (joinTuple hL) (joinTuple_bijective hL)).symm

noncomputable def count {ι : Type*} [Fintype ι] (b : ℕ) (D : Finset ℕ)
    (σ : ι → ℤ) (x : ι → ℕ) (k : ℕ) (t : ℤ) : ℝ :=
  ∑ w : Tuple D x k, if signature b σ w = t then 1 else 0

noncomputable def residueCount {ι : Type*} [Fintype ι] (b : ℕ) (D : Finset ℕ)
    (σ : ι → ℤ) (x : ι → ℕ) (L : ℕ) (t : ℤ) : ℝ :=
  ∑ w : Tuple D x L, if signature b σ w % (b : ℤ) ^ L = t % (b : ℤ) ^ L then 1 else 0

lemma carry_iff {a B z t : ℤ} (hB : B ≠ 0) :
    a + B * z = t ↔ a % B = t % B ∧ z = (t - a) / B := by
  constructor
  · intro h
    have he : t - a = B * z := by linarith
    constructor
    · rw [← h]
      simp [Int.add_emod]
    · rw [he, Int.mul_ediv_cancel_left _ hB]
  · rintro ⟨hr, rfl⟩
    have hz : (t - a) % B = 0 := by rw [Int.sub_emod, ← hr]; simp
    have hd := Int.emod_add_mul_ediv (t - a) B
    rw [hz, zero_add] at hd
    linarith

theorem count_split {ι : Type*} [Fintype ι] (b : ℕ) (hb : 0 < b)
    (D : Finset ℕ) (σ : ι → ℤ) (x : ι → ℕ) {L k : ℕ} (hL : 0 < L) (t : ℤ) :
    count b D σ x (L + k) t =
      ∑ u : Tuple D x L,
        if signature b σ u % (b : ℤ) ^ L = t % (b : ℤ) ^ L then
          count b D σ (exits hL u) k ((t - signature b σ u) / (b : ℤ) ^ L) else 0 := by
  classical
  have hB : (b : ℤ) ^ L ≠ 0 := pow_ne_zero _ (by exact_mod_cast hb.ne')
  unfold count
  rw [← (tupleSplitEquiv (k := k) (x := x) hL).symm.sum_comp, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro u hu
  have hsig (v : Tuple D (exits hL u) k) :
      signature b σ ((tupleSplitEquiv hL).symm ⟨u, v⟩) =
        signature b σ u + (b : ℤ) ^ L * signature b σ v := signature_join b σ hL ⟨u, v⟩
  simp_rw [hsig, carry_iff hB]
  split_ifs with hr <;> simp [hr]

lemma exits_mem {ι : Type*} {D : Finset ℕ} {x : ι → ℕ} {L : ℕ}
    (hL : 0 < L) (u : Tuple D x L) (i : ι) : exits hL u i ∈ D :=
  ((u i).val ⟨L - 1, by omega⟩).property

theorem count_step {ι : Type*} [Fintype ι] (b : ℕ) (hb : 0 < b)
    (D : Finset ℕ) (σ : ι → ℤ) (x : ι → ℕ) {L k : ℕ} (hL : 0 < L) (t : ℤ)
    {C : ℝ} (hhigh : ∀ y : ι → ℕ, (∀ i, y i ∈ D) → ∀ z, count b D σ y k z ≤ C) :
    count b D σ x (L + k) t ≤ residueCount b D σ x L t * C := by
  rw [count_split b hb D σ x hL t, residueCount, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro u hu
  split_ifs with hr
  · simpa using hhigh (exits hL u) (exits_mem hL u) _
  · simp

theorem count_iterate {ι : Type*} [Fintype ι] (b : ℕ) (hb : 0 < b)
    (D : Finset ℕ) (σ : ι → ℤ) (L : ℕ) (hL : 0 < L) {R C : ℝ}
    (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hres : ∀ x : ι → ℕ, (∀ i, x i ∈ D) → ∀ t, residueCount b D σ x L t ≤ R)
    (k : ℕ) (hbase : ∀ x : ι → ℕ, (∀ i, x i ∈ D) → ∀ t, count b D σ x k t ≤ C)
    (q : ℕ) (x : ι → ℕ) (hx : ∀ i, x i ∈ D) (t : ℤ) :
    count b D σ x (L * q + k) t ≤ R ^ q * C := by
  induction q generalizing x t with
  | zero => simpa using hbase x hx t
  | succ q ih =>
    have he : L * (q + 1) + k = L + (L * q + k) := by ring
    rw [he]
    calc
      _ ≤ residueCount b D σ x L t * (R ^ q * C) :=
        count_step b hb D σ x hL t (fun y hy z => ih y hy z)
      _ ≤ R * (R ^ q * C) := mul_le_mul_of_nonneg_right (hres x hx t) (by positivity)
      _ = _ := by rw [pow_succ]; ring

end DigitBlockIteration

end

-- Component BlockParameters
section

namespace DigitBlockParameters

open Finset Filter

theorem resonant_card (B K : ℕ) [NeZero B] (hK : 0 < K) :
    ((univ : Finset (ZMod B)).filter (fun j => B ∣ j.val * K)).card ≤ K := by
  classical
  let S := (univ : Finset (ZMod B)).filter (fun j => B ∣ j.val*K)
  let f (j : ZMod B) := j.val*K/B
  have hB : 0 < B := Nat.pos_of_ne_zero (NeZero.ne B)
  have hmap : (S : Set (ZMod B)).MapsTo f (range K) := by
    intro j _
    apply mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul hB).2
    simpa only [Nat.mul_comm K B] using Nat.mul_lt_mul_of_pos_right j.val_lt hK
  have hinj : Set.InjOn f S := by
    intro u hu v hv h
    have h' := congrArg (fun t => t*B) h
    dsimp [f] at h'
    rw [Nat.div_mul_cancel (mem_filter.mp hu).2, Nat.div_mul_cancel (mem_filter.mp hv).2] at h'
    exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_right hK h')
  simpa using card_le_card_of_injOn f hmap hinj

theorem choose_length {b : ℕ} (hb : 2 ≤ b) (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℕ, 3 ≤ L ∧ (K:ℝ)+1 ≤ ((b^L:ℕ):ℝ)^ε := by
  have hb' : 1 < (b:ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hh := (tendsto_pow_atTop_atTop_of_one_lt (Real.one_lt_rpow hb' hε)).eventually_ge_atTop
    ((K:ℝ)+1)
  obtain ⟨L,hL,hk⟩ := (eventually_ge_atTop (3:ℕ)).and hh |>.exists
  refine ⟨L,hL,?_⟩
  push_cast
  rw [← Real.rpow_natCast_mul (by positivity), mul_comm, Real.rpow_mul_natCast (by positivity)]
  exact hk

theorem choose_copies {B : ℕ} (hB : 0 < B) {ρ : ℝ} (hρ : 0 ≤ ρ) (h1 : ρ < 1) :
    ∃ s : ℕ, 0 < s ∧ (B:ℝ)*ρ^(2*s) ≤ 1 := by
  have hB' : 0 < (B:ℝ) := by exact_mod_cast hB
  have hmix := tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg ρ)
    (show ρ^2 < 1 by nlinarith [mul_pos (sub_pos.mpr h1) (by linarith : 0 < 1+ρ)])
  have hsmall := hmix.eventually (gt_mem_nhds (one_div_pos.mpr hB'))
  obtain ⟨s,hs,hz⟩ := ((eventually_ge_atTop (1:ℕ)).and hsmall).exists
  refine ⟨s,hs,?_⟩
  rw [pow_mul,mul_comm]
  exact (le_div_iff₀ hB').mp (le_of_lt hz)

theorem single_block {B K : ℕ} (hB : 0 < B) {ρ ε : ℝ} {s : ℕ}
    (hlen : (K:ℝ)+1 ≤ (B:ℝ)^ε) (hcopies : (B:ℝ)*ρ^(2*s) ≤ 1) :
    ((K:ℝ)+(B:ℝ)*ρ^(2*s)) / B ≤ (B:ℝ)^(-1+ε) := by
  have hB' : 0 < (B:ℝ) := by exact_mod_cast hB
  apply (div_le_iff₀ hB').2
  calc
    _ ≤ (B:ℝ)^ε := by linarith only [hcopies,hlen]
    _ = (B:ℝ)^(-1+ε) * B := by
      rw [← Real.rpow_add_one hB'.ne', show -1+ε+1=ε by ring]

theorem discard_residual {b L : ℕ} (hb : 1 ≤ b) (hL : 0 < L) {ε : ℝ} (hε : ε ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
      ((((b^L:ℕ):ℝ)^(-1+ε))^(k/L)) ≤ C * (((b^k:ℕ):ℝ)^(-1+ε)) := by
  let R := (b:ℝ)^(-1+ε)
  have hb' : 1 ≤ (b:ℝ) := by exact_mod_cast hb
  have hR : 0 < R := Real.rpow_pos_of_pos (zero_lt_one.trans_le hb') _
  have hR1 : R ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hb' (by linarith)
  have hswitch (l : ℕ) : ((b^l:ℕ):ℝ)^(-1+ε) = R^l := by
    push_cast
    rw [← Real.rpow_natCast_mul (by positivity), mul_comm, Real.rpow_mul_natCast (by positivity)]
  refine ⟨(R^L)⁻¹, by positivity, fun k => ?_⟩
  rw [hswitch,hswitch,mul_comm ((R^L)⁻¹),← div_eq_mul_inv,le_div_iff₀ (pow_pos hR _),
    ← pow_mul,← pow_add]
  apply pow_le_pow_of_le_one hR.le hR1
  have hbound := Nat.lt_mul_div_succ k hL
  nlinarith only [hbound]

end DigitBlockParameters

end

-- Component BlockMomentTransfer
section

namespace DigitBlockMoment
open Finset MeasureTheory DigitBlockIteration DigitCollisionMoment
open DigitBlocks.WeightedEvenMoment
open scoped Classical

noncomputable section

abbrev TaggedWord (D : Finset ℕ) (k : ℕ) := Σ x : D, Word D x.val k

def taggedEval (b : ℕ) {D : Finset ℕ} {k : ℕ} (w : TaggedWord D k) : ℤ :=
  (eval b w.2:ℤ)

def packEquiv (ι : Type*) (D : Finset ℕ) (k : ℕ) :
    (ι → TaggedWord D k) ≃ Σ x : ι → D, Tuple D (fun i => (x i).val) k where
  toFun w := ⟨fun i => (w i).1, fun i => (w i).2⟩
  invFun z i := ⟨z.1 i, z.2 i⟩
  left_inv w := by funext i; rfl
  right_inv z := by cases z; rfl

theorem tagged_moment_eq (b : ℕ) (D : Finset ℕ) (k s : ℕ) :
    (∫ t in (0:ℝ)..1, ‖∑ w : TaggedWord D k, phase (taggedEval b w) t‖^(2*s)) =
      ∑ x : Index s → D, count b D (sign s) (fun i => (x i).val) k 0 := by
  rw [moment_eq_signed_count]
  calc
    _ = ∑ z : Σ x : Index s → D, Tuple D (fun i => (x i).val) k,
        if signature b (sign s) z.2 = 0 then (1:ℝ) else 0 := by
      apply Fintype.sum_equiv (packEquiv (Index s) D k)
      intro w
      rfl
    _ = _ := Fintype.sum_sigma _

theorem words_moment_le_counts (b : ℕ) (D : Finset ℕ) (hd : 2 ≤ D.card) (k s : ℕ) :
    (∫ t in (0:ℝ)..1, ‖∑ n ∈ DigitGeometry.Words b D k, phase (n:ℤ) t‖^(2*s)) ≤
      ∑ x : Index s → D, count b D (sign s) (fun i => (x i).val) k 0 := by
  rw [← tagged_moment_eq]
  apply moment_le_cover
  intro n
  obtain ⟨x,hx,hxn⟩ := Finset.exists_mem_ne (by omega : 1 < D.card) (n.val % b)
  have hn : n.val ∈ DigitBlockContraction.blocks b D k x :=
    mem_filter.mpr ⟨n.property,hxn.symm⟩
  obtain ⟨w,hw⟩ := exists_eval_of_mem_blocks b D x k n.val hn
  exact ⟨⟨⟨x,hx⟩,w⟩, by dsimp [taggedEval]; exact_mod_cast hw⟩

theorem words_moment_bound (b : ℕ) (D : Finset ℕ) (hd : 2 ≤ D.card) (k s : ℕ)
    (R : ℝ)
    (hcount : ∀ x : Index s → ℕ, (∀ i, x i ∈ D) →
      count b D (sign s) x k 0 ≤ R) :
    (∫ t in (0:ℝ)..1, ‖∑ n ∈ DigitGeometry.Words b D k, phase (n:ℤ) t‖^(2*s)) ≤
      (D.card:ℝ)^(2*s)*R := by
  apply (words_moment_le_counts b D hd k s).trans
  calc
    _ ≤ ∑ _x : Index s → D, R := sum_le_sum (fun x _ => hcount _ (fun i => (x i).property))
    _ = _ := by simp [Index, Fintype.card_fun, Fintype.card_sum, two_mul]

theorem entrance_population_le (b : ℕ) (hb : 2 ≤ b) (D : Finset ℕ)
    (hD : D ⊆ range b) (hd : 2 ≤ D.card) (j : ℕ) :
    (D.card-1)^(j+1) ≤ (DigitGeometry.Words b D (j+1)).card := by
  rw [DigitGeometry.population b hb D hD hd, pow_succ]
  simpa only [Nat.mul_comm] using Nat.mul_le_mul_right ((D.card-1)^j) (Nat.sub_le D.card 1)

end
end DigitBlockMoment

end

-- Component BlockCollisionTail
section

open scoped BigOperators
namespace DigitBlockIteration

lemma card_tuple {ι : Type*} [Fintype ι] (D : Finset ℕ) (x : ι → ℕ)
    (hx : ∀ i, x i ∈ D) (k : ℕ) :
    Fintype.card (Tuple D x k) = (D.card - 1) ^ (k * Fintype.card ι) := by
  classical
  rw [← Nat.card_eq_fintype_card]
  change Nat.card (∀ i, Word D (x i) k) = _
  rw [Nat.card_pi]
  simp_rw [Nat.card_eq_fintype_card, card_word D k _ (hx _)]
  simp [pow_mul]

lemma count_le_population {ι : Type*} [Fintype ι] (b : ℕ) (D : Finset ℕ)
    (σ : ι → ℤ) (x : ι → ℕ) (hx : ∀ i, x i ∈ D) (k : ℕ) (t : ℤ) :
    count b D σ x k t ≤ ((D.card - 1 : ℕ) : ℝ) ^ (k * Fintype.card ι) := by
  classical
  unfold count
  calc
    _ ≤ ∑ _w : Tuple D x k, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro w hw
      split_ifs <;> norm_num
    _ = _ := by simp [card_tuple D x hx k]

theorem count_blocks_tail {ι : Type*} [Fintype ι] (b : ℕ) (hb : 0 < b)
    (D : Finset ℕ) (σ : ι → ℤ) (L : ℕ) (hL : 0 < L) {lam : ℝ} (hlam : 0 ≤ lam)
    (hres : ∀ x : ι → ℕ, (∀ i, x i ∈ D) → ∀ t,
      residueCount b D σ x L t ≤ ((D.card - 1 : ℕ) : ℝ) ^ (L * Fintype.card ι) * lam)
    (q k : ℕ) (x : ι → ℕ) (hx : ∀ i, x i ∈ D) (t : ℤ) :
    count b D σ x (L * q + k) t ≤
      ((D.card - 1 : ℕ) : ℝ) ^ ((L * q + k) * Fintype.card ι) * lam ^ q := by
  have h := count_iterate b hb D σ L hL
    (by positivity : 0 ≤ ((D.card - 1 : ℕ) : ℝ) ^ (L * Fintype.card ι) * lam)
    (by positivity : 0 ≤ ((D.card - 1 : ℕ) : ℝ) ^ (k * Fintype.card ι))
    hres k (fun y hy z => count_le_population b D σ y hy k z) q x hx t
  refine h.trans_eq ?_
  rw [mul_pow, ← pow_mul]
  calc
    _ = (((D.card - 1 : ℕ) : ℝ) ^ ((L * Fintype.card ι) * q) *
        ((D.card - 1 : ℕ) : ℝ) ^ (k * Fintype.card ι)) * lam ^ q := by ring
    _ = _ := by rw [← pow_add]; congr 2; ring

theorem count_div_blocks {ι : Type*} [Fintype ι] (b : ℕ) (hb : 0 < b)
    (D : Finset ℕ) (σ : ι → ℤ) (L : ℕ) (hL : 0 < L) {lam : ℝ} (hlam : 0 ≤ lam)
    (hres : ∀ x : ι → ℕ, (∀ i, x i ∈ D) → ∀ t,
      residueCount b D σ x L t ≤ ((D.card - 1 : ℕ) : ℝ) ^ (L * Fintype.card ι) * lam)
    (k : ℕ) (x : ι → ℕ) (hx : ∀ i, x i ∈ D) (t : ℤ) :
    count b D σ x k t ≤ ((D.card - 1 : ℕ) : ℝ) ^ (k * Fintype.card ι) * lam ^ (k / L) := by
  have h := count_blocks_tail b hb D σ L hL hlam hres (k / L) (k % L) x hx t
  have he : L * (k / L) + k % L = k := Nat.div_add_mod k L
  simpa only [he] using h

lemma rpow_discard_tail (b : ℕ) (hb : 1 ≤ b) (L : ℕ) (hL : 0 < L)
    (k : ℕ) (ε : ℝ) (hε : 0 ≤ ε) :
    (((b ^ L : ℕ) : ℝ) ^ (-1 + ε)) ^ (k / L) ≤
      ((b ^ L : ℕ) : ℝ) * ((b ^ k : ℕ) : ℝ) ^ (-1 + ε) := by
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := zero_lt_one.trans_le hbR
  have hmod : ((k % L : ℕ) : ℝ) < L := by exact_mod_cast Nat.mod_lt k hL
  have hmod0 : (0 : ℝ) ≤ (k % L : ℕ) := Nat.cast_nonneg _
  have he : (L : ℝ) * (k / L : ℕ) + (k % L : ℕ) = k := by
    exact_mod_cast Nat.div_add_mod k L
  simp only [Nat.cast_pow]
  rw [← Real.rpow_natCast_mul hb0.le, ← Real.rpow_mul_natCast hb0.le,
    ← Real.rpow_natCast_mul hb0.le, ← Real.rpow_natCast (b : ℝ) L,
    ← Real.rpow_add hb0]
  apply Real.rpow_le_rpow_of_exponent_le hbR
  nlinarith [mul_nonneg hmod0 hε]

theorem count_power_bound {ι : Type*} [Fintype ι] (b : ℕ) (hb : 1 ≤ b)
    (D : Finset ℕ) (σ : ι → ℤ) (L : ℕ) (hL : 0 < L)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hres : ∀ x : ι → ℕ, (∀ i, x i ∈ D) → ∀ t,
      residueCount b D σ x L t ≤ ((D.card - 1 : ℕ) : ℝ) ^ (L * Fintype.card ι) *
        ((b ^ L : ℕ) : ℝ) ^ (-1 + ε))
    (k : ℕ) (x : ι → ℕ) (hx : ∀ i, x i ∈ D) (t : ℤ) :
    count b D σ x k t ≤ ((b ^ L : ℕ) : ℝ) *
      ((D.card - 1 : ℕ) : ℝ) ^ (k * Fintype.card ι) * ((b ^ k : ℕ) : ℝ) ^ (-1 + ε) := by
  have hi := count_div_blocks b (by omega) D σ L hL
    (Real.rpow_nonneg (Nat.cast_nonneg _) _) hres k x hx t
  refine hi.trans ?_
  have hh := mul_le_mul_of_nonneg_left (rpow_discard_tail b hb L hL k ε hε)
    (show 0 ≤ ((D.card - 1 : ℕ) : ℝ) ^ (k * Fintype.card ι) by positivity)
  convert hh using 1; ring

end DigitBlockIteration

end

-- Component BlockMass
section

namespace DigitBlockMass
open Finset

variable {B : ℕ} [NeZero B]

noncomputable def charMean (f : ZMod B → ℝ) (j : ZMod B) : ℂ :=
  ∑ x, (f x : ℂ) * ZMod.stdAddChar (x*j)

private theorem orthog (t : ZMod B) :
    ∑ j : ZMod B, ZMod.stdAddChar (t*j) = if t=0 then (B:ℂ) else 0 := by
  by_cases h : t = 0
  · simp [h]
  · simpa only [h, ite_false, AddChar.mulShift_apply] using AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar B h)

private theorem char_norm (t : ZMod B) : ‖ZMod.stdAddChar t‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

theorem mean_norm_le_one (f : ZMod B → ℝ) (hf : ∀ x, 0 ≤ f x) (ht : ∑ x, f x = 1)
    (j : ZMod B) : ‖charMean f j‖ ≤ 1 := by
  refine (norm_sum_le _ _).trans_eq ?_
  simpa only [norm_mul, char_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (hf _)] using ht

theorem residue_mass {m : ℕ} (f : Fin m → ZMod B → ℝ) (hf : ∀ i x, 0 ≤ f i x)
    (ht : ∀ i, ∑ x, f i x = 1) (S : Finset (ZMod B)) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hcontract : ∀ j ∉ S, ∀ i, ‖charMean (f i) j‖ ≤ ρ) (r : ZMod B) :
    (∑ w : Fin m → ZMod B, if ∑ i, w i = r then ∏ i, f i (w i) else 0) ≤
      ((S.card:ℝ) + (B:ℝ)*ρ^m) / B := by
  classical
  let M := ∑ w : Fin m → ZMod B, if ∑ i, w i = r then ∏ i, f i (w i) else 0
  have hM : 0 ≤ M := sum_nonneg (fun w _ => ite_nonneg (prod_nonneg (fun i _ => hf i (w i))) le_rfl)
  have hphase (w : Fin m → ZMod B) (j : ZMod B) :
      (∏ i, ZMod.stdAddChar (w i*j)) * ZMod.stdAddChar (-r*j) =
        ZMod.stdAddChar (((∑ i, w i)-r)*j) := by
    have hsum (T : Finset (Fin m)) :
        ZMod.stdAddChar (∑ i ∈ T, w i*j) = ∏ i ∈ T, ZMod.stdAddChar (w i*j) := by
      induction T using Finset.induction_on with
      | empty => simp
      | @insert i T hi ih => simp only [sum_insert hi, prod_insert hi, AddChar.map_add_eq_mul, ih]
    rw [sub_eq_add_neg, add_mul, AddChar.map_add_eq_mul, sum_mul, hsum]
  have he (j : ZMod B) :
      (∏ i, charMean (f i) j) * ZMod.stdAddChar (-r*j) =
      ∑ w : Fin m → ZMod B, (∏ i, (f i (w i):ℂ)) * ZMod.stdAddChar (((∑ i, w i)-r)*j) := by
    simp only [charMean, Fintype.prod_sum, sum_mul, prod_mul_distrib, mul_assoc, hphase]
  have horth :
      ∑ j : ZMod B, (∏ i, charMean (f i) j) * ZMod.stdAddChar (-r*j) = (M:ℂ) * B := by
    simp_rw [he]
    rw [sum_comm]
    simp_rw [← mul_sum, orthog, sub_eq_zero]
    dsimp only [M]
    push_cast
    rw [sum_mul]
    apply sum_congr rfl
    intro w _
    split_ifs <;> simp
  have hbound (j : ZMod B) : ‖(∏ i, charMean (f i) j) * ZMod.stdAddChar (-r*j)‖ ≤
      (if j ∈ S then (1:ℝ) else 0) + ρ^m := by
    rw [norm_mul, char_norm, mul_one, norm_prod]
    by_cases hj : j ∈ S
    · rw [if_pos hj]
      have ht1 : (∏ i, ‖charMean (f i) j‖) ≤ ∏ _i : Fin m, (1:ℝ) :=
        prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => mean_norm_le_one _ (hf i) (ht i) j)
      simpa using ht1.trans (by simp; positivity : (∏ _i : Fin m, (1:ℝ)) ≤ 1+ρ^m)
    · rw [if_neg hj,zero_add]
      have htρ : (∏ i, ‖charMean (f i) j‖) ≤ ∏ _i : Fin m, ρ :=
        prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hcontract j hj i)
      simpa using htρ
  apply (le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne B) : 0 < (B:ℝ))).2
  calc
    _ = ‖(M:ℂ)*(B:ℂ)‖ := by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hM]; simp [M]
    _ ≤ ∑ j : ZMod B, ‖(∏ i, charMean (f i) j) * ZMod.stdAddChar (-r*j)‖ := by
      rw [← horth]; apply norm_sum_le
    _ ≤ ∑ j : ZMod B, ((if j ∈ S then (1:ℝ) else 0) + ρ^m) := sum_le_sum (fun j _ => hbound j)
    _ = _ := by simp [sum_add_distrib]

theorem residue_mass_family {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ZMod B → ℝ) (hf : ∀ i x, 0 ≤ f i x)
    (ht : ∀ i, ∑ x, f i x = 1) (S : Finset (ZMod B)) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hcontract : ∀ j ∉ S, ∀ i, ‖charMean (f i) j‖ ≤ ρ) (r : ZMod B) :
    (∑ w : ι → ZMod B, if ∑ i, w i = r then ∏ i, f i (w i) else 0) ≤
      ((S.card:ℝ) + (B:ℝ)*ρ^Fintype.card ι) / B := by
  classical
  let M := ∑ w : ι → ZMod B, if ∑ i, w i = r then ∏ i, f i (w i) else 0
  have hM : 0 ≤ M := sum_nonneg (fun w _ => ite_nonneg (prod_nonneg (fun i _ => hf i (w i))) le_rfl)
  have hphase (w : ι → ZMod B) (j : ZMod B) :
      (∏ i, ZMod.stdAddChar (w i*j)) * ZMod.stdAddChar (-r*j) =
        ZMod.stdAddChar (((∑ i, w i)-r)*j) := by
    have hsum (T : Finset ι) :
        ZMod.stdAddChar (∑ i ∈ T, w i*j) = ∏ i ∈ T, ZMod.stdAddChar (w i*j) := by
      induction T using Finset.induction_on with
      | empty => simp
      | @insert i T hi ih => simp only [sum_insert hi, prod_insert hi, AddChar.map_add_eq_mul, ih]
    rw [sub_eq_add_neg, add_mul, AddChar.map_add_eq_mul, sum_mul, hsum]
  have he (j : ZMod B) :
      (∏ i, charMean (f i) j) * ZMod.stdAddChar (-r*j) =
      ∑ w : ι → ZMod B, (∏ i, (f i (w i):ℂ)) * ZMod.stdAddChar (((∑ i, w i)-r)*j) := by
    simp only [charMean, Fintype.prod_sum, sum_mul, prod_mul_distrib, mul_assoc, hphase]
  have horth :
      ∑ j : ZMod B, (∏ i, charMean (f i) j) * ZMod.stdAddChar (-r*j) = (M:ℂ) * B := by
    simp_rw [he]
    rw [sum_comm]
    simp_rw [← mul_sum, orthog, sub_eq_zero]
    dsimp only [M]
    push_cast
    rw [sum_mul]
    apply sum_congr rfl
    intro w _
    split_ifs <;> simp
  have hbound (j : ZMod B) : ‖(∏ i, charMean (f i) j) * ZMod.stdAddChar (-r*j)‖ ≤
      (if j ∈ S then (1:ℝ) else 0) + ρ^Fintype.card ι := by
    rw [norm_mul, char_norm, mul_one, norm_prod]
    by_cases hj : j ∈ S
    · rw [if_pos hj]
      have ht1 : (∏ i, ‖charMean (f i) j‖) ≤ ∏ _i : ι, (1:ℝ) :=
        prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => mean_norm_le_one _ (hf i) (ht i) j)
      simpa using ht1.trans (by simp; positivity : (∏ _i : ι, (1:ℝ)) ≤ 1+ρ^Fintype.card ι)
    · rw [if_neg hj,zero_add]
      have htρ : (∏ i, ‖charMean (f i) j‖) ≤ ∏ _i : ι, ρ :=
        prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hcontract j hj i)
      simpa using htρ
  apply (le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne B) : 0 < (B:ℝ))).2
  calc
    _ = ‖(M:ℂ)*(B:ℂ)‖ := by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hM]; simp [M]
    _ ≤ ∑ j : ZMod B, ‖(∏ i, charMean (f i) j) * ZMod.stdAddChar (-r*j)‖ := by
      rw [← horth]; apply norm_sum_le
    _ ≤ ∑ j : ZMod B, ((if j ∈ S then (1:ℝ) else 0) + ρ^Fintype.card ι) := sum_le_sum (fun j _ => hbound j)
    _ = _ := by simp [sum_add_distrib]

end DigitBlockMass

end

-- Component BlockLawBridge
section

namespace DigitBlockLaw

noncomputable def uniformLaw {ι : Type*} {B : ℕ} (S : Finset ι)
    (g : ι → ZMod B) (z : ZMod B) : ℝ :=
  ∑ n ∈ S, if g n = z then (S.card : ℝ)⁻¹ else 0

theorem uniformLaw_nonneg {ι : Type*} {B : ℕ} (S : Finset ι)
    (g : ι → ZMod B) (z : ZMod B) : 0 ≤ uniformLaw S g z := by
  apply Finset.sum_nonneg
  intro n _
  split_ifs <;> positivity

theorem uniformLaw_eq_card {ι : Type*} {B : ℕ} (S : Finset ι)
    (g : ι → ZMod B) (z : ZMod B) :
    uniformLaw S g z = ((S.filter (fun n => g n = z)).card : ℝ) / S.card := by
  classical
  rw [uniformLaw, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

theorem uniformLaw_total {ι : Type*} {B : ℕ} [NeZero B] (S : Finset ι)
    (hS : S.Nonempty) (g : ι → ZMod B) : ∑ z, uniformLaw S g z = 1 := by
  have hc : (S.card : ℝ) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr hS
  simp only [uniformLaw]
  rw [Finset.sum_comm]
  simp [hc]

theorem charMean_uniformLaw {ι : Type*} {B : ℕ} [NeZero B] (S : Finset ι)
    (g : ι → ZMod B) (j : ZMod B) :
    DigitBlockMass.charMean (uniformLaw S g) j =
      (S.card : ℂ)⁻¹ * ∑ n ∈ S, ZMod.stdAddChar (g n * j) := by
  unfold DigitBlockMass.charMean uniformLaw
  push_cast
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Finset.sum_eq_single (g n)]
  · simp
  · intro z _ hz
    simp [Ne.symm hz]
  · simp

theorem uniformLaw_neg {ι : Type*} {B : ℕ} (S : Finset ι)
    (g : ι → ZMod B) (z : ZMod B) :
    uniformLaw S (fun n => -g n) z = uniformLaw S g (-z) := by
  simp only [uniformLaw, neg_eq_iff_eq_neg]

theorem charMean_neg_law {ι : Type*} {B : ℕ} [NeZero B] (S : Finset ι)
    (g : ι → ZMod B) (j : ZMod B) :
    DigitBlockMass.charMean (uniformLaw S (fun n => -g n)) j =
      DigitBlockMass.charMean (uniformLaw S g) (-j) := by
  simp only [charMean_uniformLaw, neg_mul, mul_neg]

theorem charMean_neg_frequency {B : ℕ} [NeZero B] (f : ZMod B → ℝ) (j : ZMod B) :
    DigitBlockMass.charMean f (-j) =
      (starRingEnd ℂ) (DigitBlockMass.charMean f j) := by
  have hc (z : ZMod B) : ZMod.stdAddChar (-z) = (starRingEnd ℂ) (ZMod.stdAddChar z) := by
    rw [AddChar.map_neg_eq_inv]
    apply Complex.inv_eq_conj
    rw [ZMod.stdAddChar_apply]
    exact Circle.norm_coe _
  simp only [DigitBlockMass.charMean, mul_neg, hc, map_sum, map_mul, Complex.conj_ofReal]

theorem norm_charMean_neg_law {ι : Type*} {B : ℕ} [NeZero B] (S : Finset ι)
    (g : ι → ZMod B) (j : ZMod B) :
    ‖DigitBlockMass.charMean (uniformLaw S (fun n => -g n)) j‖ =
      ‖DigitBlockMass.charMean (uniformLaw S g) j‖ := by
  rw [charMean_neg_law, charMean_neg_frequency]
  exact Complex.norm_conj _

theorem phase_eq_stdAddChar {B : ℕ} [NeZero B] (j n : ℕ) :
    DigitBlockContraction.phase B j n = ZMod.stdAddChar ((n : ZMod B) * (j : ZMod B)) := by
  have h : (n : ZMod B) * (j : ZMod B) = (((j * n : ℕ) : ℤ) : ZMod B) := by
    push_cast
    ring
  rw [h, ZMod.stdAddChar_coe]
  unfold DigitBlockContraction.phase
  push_cast
  congr 1
  ring

noncomputable def blockLaw (b : ℕ) (D : Finset ℕ) (L x : ℕ) : ZMod (b ^ L) → ℝ :=
  uniformLaw (DigitBlockContraction.blocks b D L x) (fun n : ℕ => (n : ZMod (b ^ L)))

noncomputable def negativeBlockLaw (b : ℕ) (D : Finset ℕ) (L x : ℕ) : ZMod (b ^ L) → ℝ :=
  uniformLaw (DigitBlockContraction.blocks b D L x) (fun n : ℕ => -(n : ZMod (b ^ L)))

theorem blockLaw_nonneg (b : ℕ) (D : Finset ℕ) (L x : ℕ) (z : ZMod (b ^ L)) :
    0 ≤ blockLaw b D L x z := uniformLaw_nonneg _ _ _

theorem negativeBlockLaw_nonneg (b : ℕ) (D : Finset ℕ) (L x : ℕ) (z : ZMod (b ^ L)) :
    0 ≤ negativeBlockLaw b D L x z := uniformLaw_nonneg _ _ _

theorem charMean_blockLaw_nat (b : ℕ) (D : Finset ℕ) (L x j : ℕ) [NeZero (b ^ L)] :
    DigitBlockMass.charMean (blockLaw b D L x) (j : ZMod (b ^ L)) =
      DigitBlockContraction.blockMean b D L x j := by
  rw [blockLaw, charMean_uniformLaw]
  simp only [← phase_eq_stdAddChar]
  rfl

theorem charMean_blockLaw (b : ℕ) (D : Finset ℕ) (L x : ℕ) [NeZero (b ^ L)]
    (j : ZMod (b ^ L)) :
    DigitBlockMass.charMean (blockLaw b D L x) j =
      DigitBlockContraction.blockMean b D L x j.val := by
  simpa only [ZMod.natCast_zmod_val] using charMean_blockLaw_nat b D L x j.val

theorem charMean_negativeBlockLaw (b : ℕ) (D : Finset ℕ) (L x : ℕ) [NeZero (b ^ L)]
    (j : ZMod (b ^ L)) :
    DigitBlockMass.charMean (negativeBlockLaw b D L x) j =
      DigitBlockMass.charMean (blockLaw b D L x) (-j) :=
  charMean_neg_law _ _ _

theorem norm_charMean_negativeBlockLaw (b : ℕ) (D : Finset ℕ) (L x : ℕ) [NeZero (b ^ L)]
    (j : ZMod (b ^ L)) :
    ‖DigitBlockMass.charMean (negativeBlockLaw b D L x) j‖ =
      ‖DigitBlockMass.charMean (blockLaw b D L x) j‖ :=
  norm_charMean_neg_law _ _ _

theorem blocks_nonempty (b : ℕ) (hb : 2 ≤ b) (D : Finset ℕ)
    (hD : D ⊆ Finset.range b) (L : ℕ) (hL : 3 ≤ L)
    (x u v e : ℕ) (hu : u ∈ D) (hv : v ∈ D) (he : e ∈ D)
    (huv : u ≠ v) (hue : u ≠ e) (hve : v ≠ e) :
    (DigitBlockContraction.blocks b D L x).Nonempty := by
  obtain ⟨nU, nV, hU, _, hUx, _⟩ :=
    DigitBlockWitness.exists_integer_blocks b hb D hD L hL x u v e hu hv he huv hue hve
  exact ⟨nU, Finset.mem_filter.mpr ⟨hU, hUx⟩⟩

theorem blockLaw_total (b : ℕ) (D : Finset ℕ) (L x : ℕ) [NeZero (b ^ L)]
    (hS : (DigitBlockContraction.blocks b D L x).Nonempty) :
    ∑ z, blockLaw b D L x z = 1 := uniformLaw_total _ hS _

theorem negativeBlockLaw_total (b : ℕ) (D : Finset ℕ) (L x : ℕ) [NeZero (b ^ L)]
    (hS : (DigitBlockContraction.blocks b D L x).Nonempty) :
    ∑ z, negativeBlockLaw b D L x z = 1 := uniformLaw_total _ hS _

noncomputable def signedBlockLaw (b : ℕ) (D : Finset ℕ) (L x : ℕ)
    (negative : Bool) : ZMod (b ^ L) → ℝ :=
  if negative then negativeBlockLaw b D L x else blockLaw b D L x

theorem signedBlockLaw_nonneg (b : ℕ) (D : Finset ℕ) (L x : ℕ)
    (negative : Bool) (z : ZMod (b ^ L)) : 0 ≤ signedBlockLaw b D L x negative z := by
  cases negative
  · exact blockLaw_nonneg b D L x z
  · exact negativeBlockLaw_nonneg b D L x z

theorem signedBlockLaw_total (b : ℕ) (D : Finset ℕ) (L x : ℕ) [NeZero (b ^ L)]
    (negative : Bool) (hS : (DigitBlockContraction.blocks b D L x).Nonempty) :
    ∑ z, signedBlockLaw b D L x negative z = 1 := by
  cases negative
  · exact blockLaw_total b D L x hS
  · exact negativeBlockLaw_total b D L x hS

theorem norm_charMean_signedBlockLaw (b : ℕ) (D : Finset ℕ) (L x : ℕ)
    [NeZero (b ^ L)] (negative : Bool) (j : ZMod (b ^ L)) :
    ‖DigitBlockMass.charMean (signedBlockLaw b D L x negative) j‖ =
      ‖DigitBlockMass.charMean (blockLaw b D L x) j‖ := by
  cases negative
  · rfl
  · exact norm_charMean_negativeBlockLaw b D L x j

theorem uniform_signed_block_laws (b : ℕ) (hb : 2 ≤ b) (D : Finset ℕ)
    (hD : D ⊆ Finset.range b) (L : ℕ) (hL : 3 ≤ L) [NeZero (b ^ L)]
    (u v e : ℕ) (hu : u ∈ D) (hv : v ∈ D) (he : e ∈ D)
    (huv : u < v) (hue : u ≠ e) (hve : v ≠ e) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ x ∈ D, ∀ negative : Bool,
      (∀ z, 0 ≤ signedBlockLaw b D L x negative z) ∧
      (∑ z, signedBlockLaw b D L x negative z) = 1 ∧
      ∀ j : ZMod (b ^ L), ¬ b ^ L ∣ j.val * b ^ 2 * (v - u) →
        ‖DigitBlockMass.charMean (signedBlockLaw b D L x negative) j‖ ≤ ρ := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ :=
    DigitBlockContraction.uniform_block_contraction b hb D hD L hL u v e
      hu hv he huv hue hve
  refine ⟨ρ, hρ0, hρ1, ?_⟩
  intro x hx negative
  have hS := blocks_nonempty b hb D hD L hL x u v e hu hv he huv.ne hue hve
  refine ⟨signedBlockLaw_nonneg b D L x negative,
    signedBlockLaw_total b D L x negative hS, ?_⟩
  intro j hj
  rw [norm_charMean_signedBlockLaw, charMean_blockLaw]
  exact hρ x hx j.val (ZMod.val_lt j) hj

end DigitBlockLaw

end

-- Component BlockLeaf
section

namespace DigitBlockLeaf

def negativeSign {s : ℕ} : Fin s ⊕ Fin s → Bool :=
  Sum.elim (fun _ => false) (fun _ => true)

noncomputable def pairedLaw (b : ℕ) (D : Finset ℕ) (L s : ℕ)
    (x : (Fin s ⊕ Fin s) → D) (i : Fin s ⊕ Fin s) : ZMod (b ^ L) → ℝ :=
  DigitBlockLaw.signedBlockLaw b D L (x i).val (negativeSign i)

noncomputable def pairedBlockMass (b : ℕ) (D : Finset ℕ) (L s : ℕ)
    [NeZero (b ^ L)] (x : (Fin s ⊕ Fin s) → D) (a : ZMod (b ^ L)) : ℝ :=
  ∑ w : (Fin s ⊕ Fin s) → ZMod (b ^ L),
    if ∑ i, w i = a then ∏ i, pairedLaw b D L s x i (w i) else 0

theorem exists_ordered_digits (D : Finset ℕ) (hd : 3 ≤ D.card) :
    ∃ u v e : ℕ, u ∈ D ∧ v ∈ D ∧ e ∈ D ∧ u < v ∧ u ≠ e ∧ v ≠ e := by
  obtain ⟨u, v, e, hu, hv, he, huv, hue, hve⟩ :=
    Finset.two_lt_card_iff.mp (show 2 < D.card by omega)
  rcases lt_or_gt_of_ne huv with huv | hvu
  · exact ⟨u, v, e, hu, hv, he, huv, hue, hve⟩
  · exact ⟨v, u, e, hv, hu, he, hvu, hve, hue⟩

theorem exists_single_block (b : ℕ) (hb : 2 ≤ b) (D : Finset ℕ)
    (hD : D ⊆ Finset.range b) (hd : 3 ≤ D.card) (ε : ℝ) (hε : 0 < ε) :
    letI : NeZero b := ⟨by omega⟩
    ∃ L : ℕ, 3 ≤ L ∧ ∃ s : ℕ, 0 < s ∧
      ∀ (x : (Fin s ⊕ Fin s) → D) (a : ZMod (b ^ L)),
        pairedBlockMass b D L s x a ≤ ((b ^ L : ℕ) : ℝ) ^ ((-1 : ℝ) + ε) := by
  classical
  letI : NeZero b := ⟨by omega⟩
  obtain ⟨u, v, e, hu, hv, he, huv, hue, hve⟩ := exists_ordered_digits D hd
  let K := b ^ 2 * (v - u)
  have hK : 0 < K := Nat.mul_pos (pow_pos (by omega) _) (Nat.sub_pos_of_lt huv)
  obtain ⟨L, hL, hlength⟩ := DigitBlockParameters.choose_length hb K hε
  have hB : 0 < b ^ L := pow_pos (by omega) _
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ :=
    DigitBlockLaw.uniform_signed_block_laws b hb D hD L hL u v e hu hv he huv hue hve
  obtain ⟨s, hs, hcopies⟩ := DigitBlockParameters.choose_copies hB hρ0.le hρ1
  refine ⟨L, hL, s, hs, ?_⟩
  intro x a
  let S : Finset (ZMod (b ^ L)) := Finset.univ.filter (fun j => b ^ L ∣ j.val * K)
  have hcard : S.card ≤ K := DigitBlockParameters.resonant_card (b ^ L) K hK
  have hf : ∀ i z, 0 ≤ pairedLaw b D L s x i z := by
    intro i z
    exact (hρ (x i).val (x i).property (negativeSign i)).1 z
  have ht : ∀ i, ∑ z, pairedLaw b D L s x i z = 1 := by
    intro i
    exact (hρ (x i).val (x i).property (negativeSign i)).2.1
  have hc : ∀ j ∉ S, ∀ i,
      ‖DigitBlockMass.charMean (pairedLaw b D L s x i) j‖ ≤ ρ := by
    intro j hj i
    apply (hρ (x i).val (x i).property (negativeSign i)).2.2 j
    simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and, K, Nat.mul_assoc] using hj
  have hm := DigitBlockMass.residue_mass_family (pairedLaw b D L s x) hf ht S hρ0.le hc a
  change pairedBlockMass b D L s x a ≤ _ at hm
  have hdimension : Fintype.card (Fin s ⊕ Fin s) = 2 * s := by simp [two_mul]
  rw [hdimension] at hm
  calc
    pairedBlockMass b D L s x a ≤ ((S.card : ℝ) + (b ^ L : ℕ) * ρ ^ (2 * s)) / (b ^ L : ℕ) := hm
    _ ≤ ((K : ℝ) + (b ^ L : ℕ) * ρ ^ (2 * s)) / (b ^ L : ℕ) := by
      gcongr
    _ ≤ ((b ^ L : ℕ) : ℝ) ^ ((-1 : ℝ) + ε) :=
      DigitBlockParameters.single_block hB hlength hcopies

end DigitBlockLeaf

end

-- Component ProductPushforward
section

namespace DigitProductMeasure
open Finset

theorem mass_eq_count {ι G : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommMonoid G] [Fintype G] [DecidableEq G]
    {U : ι → Type*} [∀ i, Fintype (U i)] (g : ∀ i, U i → G) (c : ℝ) (r : G) :
    (∑ w : ι → G, if ∑ i, w i = r then
      ∏ i, (∑ u : U i, if g i u = w i then c else 0) else 0) =
    ((univ : Finset (∀ i, U i)).filter (fun u => ∑ i, g i (u i) = r)).card *
      c ^ Fintype.card ι := by
  classical
  let vec (u : ∀ i, U i) : ι → G := fun i => g i (u i)
  have hprod (w : ι → G) : (∏ i, ∑ u : U i, if g i u = w i then c else 0) =
      ∑ u : ∀ i, U i, if vec u = w then c ^ Fintype.card ι else 0 := by
    rw [Fintype.prod_sum]
    apply sum_congr rfl
    intro u _
    by_cases hu : vec u = w
    · subst w
      simp [vec]
    · rw [if_neg hu]
      obtain ⟨i, hi⟩ : ∃ i, g i (u i) ≠ w i := by
        by_contra! hall
        exact hu (funext hall)
      exact prod_eq_zero (mem_univ i) (if_neg hi)
  simp_rw [hprod]
  have hd (w : ι → G) : (if ∑ i, w i = r then
      ∑ u : ∀ i, U i, if vec u = w then c ^ Fintype.card ι else 0 else 0) =
      ∑ u : ∀ i, U i, if vec u = w then
        (if ∑ i, g i (u i) = r then c ^ Fintype.card ι else 0) else 0 := by
    by_cases hw : ∑ i, w i = r
    · rw [if_pos hw]
      apply sum_congr rfl
      intro u _
      by_cases h : vec u = w
      · subst w
        change ∑ i, g i (u i) = r at hw
        simp only [ite_true, hw, ↓reduceIte]
      · simp [h]
    · rw [if_neg hw]
      symm
      apply sum_eq_zero
      intro u _
      by_cases h : vec u = w
      · subst w
        change ¬ ∑ i, g i (u i) = r at hw
        simp only [hw, ↓reduceIte]
      · simp [h]
  simp_rw [hd]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, if_true, ← sum_filter, sum_const, nsmul_eq_mul]

end DigitProductMeasure

end

-- Component DigitWordMass
section

namespace DigitWordMass
open DigitBlockIteration Finset

def sign (s : ℕ) : Fin s ⊕ Fin s → ℤ :=
  Sum.elim (fun _ => 1) (fun _ => -1)

theorem row {b : ℕ} (hb : 2 ≤ b) (D : Finset ℕ) (hD : D ⊆ range b)
    {L : ℕ} (hL : 0 < L) {s : ℕ} (x : (Fin s ⊕ Fin s) → D) (i : Fin s ⊕ Fin s)
    (z : ZMod (b^L)) :
    DigitBlockLeaf.pairedLaw b D L s x i z =
      ∑ u : Word D (x i) L,
        if ((sign s i * (eval b u : ℤ) : ℤ) : ZMod (b^L)) = z
        then ((((D.card-1)^L : ℕ) : ℝ))⁻¹ else 0 := by
  classical
  let S := DigitBlockContraction.blocks b D L (x i)
  let f (n : ℕ) : ℝ := if ((sign s i * (n : ℤ) : ℤ) : ZMod (b^L)) = z
    then ((((D.card-1)^L : ℕ) : ℝ))⁻¹ else 0
  have hcard : S.card = (D.card-1)^L := card_blocks b hb D hD _ L (x i).property hL
  calc
    _ = ∑ n ∈ S, f n := by
      cases i with
      | inl j =>
        simpa only [DigitBlockLeaf.pairedLaw, DigitBlockLeaf.negativeSign, Sum.elim_inl,
          DigitBlockLaw.signedBlockLaw, Bool.false_eq_true, ↓reduceIte, DigitBlockLaw.blockLaw,
          DigitBlockLaw.uniformLaw, sign, f, one_mul, Int.cast_natCast] using
          congrArg (fun c : ℕ => ∑ n ∈ S, if (n : ZMod (b ^ L)) = z then (c : ℝ)⁻¹ else 0)
            hcard
      | inr j =>
        simpa only [DigitBlockLeaf.pairedLaw, DigitBlockLeaf.negativeSign, Sum.elim_inr,
          DigitBlockLaw.signedBlockLaw, ↓reduceIte, DigitBlockLaw.negativeBlockLaw,
          DigitBlockLaw.uniformLaw, sign, f, neg_one_mul, Int.cast_neg, Int.cast_natCast] using
          congrArg (fun c : ℕ => ∑ n ∈ S, if -(n : ZMod (b ^ L)) = z then (c : ℝ)⁻¹ else 0)
            hcard
    _ = ∑ n : S, f n := (sum_coe_sort S f).symm
    _ = _ := ((blocksEquiv b hb D hD (x i) L hL).sum_comp (fun n => f n.val)).symm

theorem paired_mass {b : ℕ} (hb : 2 ≤ b) (D : Finset ℕ) (hD : D ⊆ range b)
    {L : ℕ} (hL : 0 < L) [NeZero (b^L)] {s : ℕ} (x : (Fin s ⊕ Fin s) → D) (t : ℤ) :
    DigitBlockLeaf.pairedBlockMass b D L s x (t : ZMod (b^L)) =
    residueCount b D (sign s) (fun i => (x i : ℕ)) L t /
      ((((D.card-1)^L:ℕ):ℝ)^(2*s)) := by
  classical
  let g (i : Fin s ⊕ Fin s) (u : Word D (x i) L) : ZMod (b^L) :=
    ((sign s i * (eval b u : ℤ) : ℤ) : ZMod (b^L))
  have hsum (u : Tuple D (fun i => (x i:ℕ)) L) :
      ∑ i, g i (u i) = ((signature b (sign s) u : ℤ) : ZMod (b^L)) := by
    simp only [g, signature, Int.cast_sum]
  unfold DigitBlockLeaf.pairedBlockMass
  simp_rw [row hb D hD hL]
  change (∑ w : (Fin s ⊕ Fin s) → ZMod (b^L), if ∑ i, w i = (t : ZMod (b^L)) then
    ∏ i, (∑ u : Word D (x i) L, if g i u = w i then ((((D.card-1)^L:ℕ):ℝ))⁻¹ else 0) else 0) = _
  rw [DigitProductMeasure.mass_eq_count]
  simp_rw [hsum, ZMod.intCast_eq_intCast_iff', Nat.cast_pow]
  rw [residueCount, sum_boole, div_eq_mul_inv, inv_pow]
  simp only [Fintype.card_sum, Fintype.card_fin, two_mul]
  congr 3
  ext z
  simp only [mem_filter, mem_univ, true_and]

theorem word_residue_bound (b : ℕ) (hb : 2 ≤ b) (D : Finset ℕ)
    (hD : D ⊆ range b) (hd : 3 ≤ D.card) (ε : ℝ) (hε : 0 < ε) :
    ∃ L : ℕ, 3 ≤ L ∧ ∃ s : ℕ, 0 < s ∧ ∀ x : (Fin s ⊕ Fin s) → ℕ,
      (∀ i, x i ∈ D) → ∀ t : ℤ, residueCount b D (sign s) x L t ≤
      (((((D.card-1)^L:ℕ):ℝ)^(2*s))) * ((b^L:ℕ):ℝ)^(-1+ε) := by
  letI : NeZero b := ⟨by omega⟩
  obtain ⟨L,hL,s,hs,h⟩ := DigitBlockLeaf.exists_single_block b hb D hD hd ε hε
  refine ⟨L,hL,s,hs,?_⟩
  intro x hx t
  let y (i : Fin s ⊕ Fin s) : D := ⟨x i, hx i⟩
  have hm := h y (t : ZMod (b^L))
  rw [paired_mass hb D hD (by omega : 0 < L)] at hm
  have hr : 0 < D.card-1 := by omega
  simpa only [mul_comm] using (div_le_iff₀ (show 0 < ((((D.card-1)^L:ℕ):ℝ)^(2*s)) by positivity)).mp hm

end DigitWordMass

end

-- Component FirstMomentAssembly
section

namespace GoldbachA2a55.FirstMomentAssembly

open Finset MeasureTheory
open DigitBlockIteration DigitCollisionMoment DigitBlocks.WeightedEvenMoment
open scoped Classical

noncomputable section

theorem all_lengths (b : ℕ) (hb : 2 ≤ b) (D : Finset ℕ)
    (hD : D ⊆ range b) (hd : 3 ≤ D.card) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ s : ℕ, 0 < s ∧ ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ,
      (∫ t in (0:ℝ)..1,
        ‖∑ n ∈ DigitGeometry.Words b D (j+1), phase (n:ℤ) t‖^(2*s)) ≤
      C*((DigitGeometry.Words b D (j+1)).card:ℝ)^(2*s)*
        ((b^(j+1):ℕ):ℝ)^(-1+ε) := by
  obtain ⟨L,hL,s,hs,hres⟩ := DigitWordMass.word_residue_bound b hb D hD hd ε hε
  obtain ⟨C₀,hC₀,hdiscard⟩ := DigitBlockParameters.discard_residual
    (by omega : 1 ≤ b) (by omega : 0 < L) hε1.le
  have hdim : Fintype.card (Index s) = 2*s := by simp [Index, two_mul]
  have hnorm (k : ℕ) : ((D.card-1:ℕ):ℝ)^(k*Fintype.card (Index s)) =
      (((D.card-1)^k:ℕ):ℝ)^(2*s) := by
    rw [hdim, Nat.cast_pow, pow_mul]
  have hres' : ∀ x : Index s → ℕ, (∀ i, x i ∈ D) → ∀ t : ℤ,
      residueCount b D (sign s) x L t ≤
        ((D.card-1:ℕ):ℝ)^(L*Fintype.card (Index s))*((b^L:ℕ):ℝ)^(-1+ε) := by
    intro x hx t
    rw [hnorm L]
    exact hres x hx t
  have hcount (k : ℕ) (x : Index s → ℕ) (hx : ∀ i, x i ∈ D) (t : ℤ) :
      count b D (sign s) x k t ≤
        C₀*(((D.card-1)^k:ℕ):ℝ)^(2*s)*((b^k:ℕ):ℝ)^(-1+ε) := by
    have hc := count_div_blocks b (by omega : 0 < b) D (sign s) L (by omega : 0 < L)
      (by positivity : 0 ≤ ((b^L:ℕ):ℝ)^(-1+ε)) hres' k x hx t
    rw [hnorm k] at hc
    calc
      _ ≤ _ := hc
      _ ≤ (((D.card-1)^k:ℕ):ℝ)^(2*s)*(C₀*((b^k:ℕ):ℝ)^(-1+ε)) :=
        mul_le_mul_of_nonneg_left (hdiscard k) (by positivity)
      _ = _ := by ring
  refine ⟨s,hs,(D.card:ℝ)^(2*s)*C₀,by positivity,?_⟩
  intro j
  have hpop : (((D.card-1)^(j+1):ℕ):ℝ) ≤ ((DigitGeometry.Words b D (j+1)).card:ℝ) := by
    exact_mod_cast DigitBlockMoment.entrance_population_le b hb D hD (by omega) j
  calc
    _ ≤ (D.card:ℝ)^(2*s)*
        (C₀*(((D.card-1)^(j+1):ℕ):ℝ)^(2*s)*((b^(j+1):ℕ):ℝ)^(-1+ε)) :=
      DigitBlockMoment.words_moment_bound b D (by omega) (j+1) s _ (fun x hx => hcount _ x hx 0)
    _ ≤ (D.card:ℝ)^(2*s)*
        (C₀*((DigitGeometry.Words b D (j+1)).card:ℝ)^(2*s)*((b^(j+1):ℕ):ℝ)^(-1+ε)) := by
      gcongr
    _ = _ := by ring

theorem manifest_child_one :
  have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * (↑x1 * x2)) * Complex.I); ∀ (x2 : ℕ),   (2 : ℕ) ≤ x2 →     ∀ x4 ⊆ Finset.range x2,       (3 : ℕ) ≤ x4.card →         have x7 : ℕ → Finset ℕ := fun (x7 : ℕ) => {x8 ∈ Finset.range (x2 ^ (x7 + (1 : ℕ))) | (∀ x9 < x7 + (1 : ℕ), x8 / x2 ^ x9 % x2 ∈ x4) ∧ ∀ x9 < x7 + (1 : ℕ) - (1 : ℕ), x8 / x2 ^ x9 % x2 ≠ x8 / x2 ^ (x9 + (1 : ℕ)) % x2};         ∀ (x8 : ℝ), (0 : ℝ) < x8 → x8 < (1 : ℝ) → ∃ (x11 : ℕ), (0 : ℕ) < x11 ∧ ∃ (x12 : ℝ), (0 : ℝ) < x12 ∧ ∀ (x13 : ℕ), ∫ (x14 : ℝ) in (0 : ℝ)..(1 : ℝ), ‖∑ x15 ∈ x7 x13, x1 x15 x14‖ ^ ((2 : ℕ) * x11) ≤ x12 * ↑(x7 x13).card ^ ((2 : ℕ) * x11) * ↑(x2 ^ (x13 + (1 : ℕ))) ^ ((-1 : ℝ) + x8) := by
  dsimp only
  intro b hb D hD hd ε hε hε1
  obtain ⟨s,hs,C,hC,h⟩ := all_lengths b hb D hD hd ε hε hε1
  refine ⟨s,hs,C,hC,?_⟩
  intro j
  have he (n : ℕ) (t : ℝ) : phase (n:ℤ) t =
      Complex.exp (↑((2:ℝ)*Real.pi*((n:ℝ)*t))*Complex.I) := by
    rw [phase_eq_exp]
    congr 1
    push_cast
    ring
  simpa only [he,DigitGeometry.Words,
    Conjectures.Cuts.Task1a8aa0206aba2aaafc6f8c68_aux.W] using h j

end
end GoldbachA2a55.FirstMomentAssembly

end

theorem Conjectures.Cuts.Taska2a55ce928759fea1d1b2800 :
  have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * ((↑x1 : ℝ) * x2)) : ℂ) * Complex.I); have x2 : ℕ → Finset ℕ → ℕ → ℕ → ℝ → ℂ := fun (x2 : ℕ) (x3 : Finset ℕ) (x4 : ℕ) => Nat.rec (motive := fun (x5 : ℕ) => ℕ → ℝ → ℂ) x1 (fun (x5 : ℕ) (x6 : ℕ → ℝ → ℂ) (x7 : ℕ) (x8 : ℝ) => x1 (x7 * x2 ^ (x5 + (1 : ℕ))) x8 * ∑ x9 ∈ x3 with x9 ≠ x7, x6 x9 x8) x4; let x3 : ℕ → Prop := fun (x3 : ℕ) => Even x3 ∧ ¬∃ x4 < x3 + (1 : ℕ), Nat.Prime x4 ∧ Nat.Prime (x3 - x4); ∀ (x4 : ℕ), (2 : ℕ) ≤ x4 → ∀ x6 ⊆ Finset.range x4, (3 : ℕ) ≤ x6.card → ∃ (x9 : ℝ) (x10 : ℝ), (0 : ℝ) < x9 ∧ x9 < (1 : ℝ) ∧ (0 : ℝ) < x10 ∧ ∀ (x11 : ℕ), (∫ (x12 : ℝ) in (0 : ℝ)..(1 : ℝ), (∑ x13 ∈ x6, x2 x4 x6 x11 x13 x12) * (starRingEnd ℂ : ℂ → ℂ) (∑ x13 ∈ Finset.range (x4 ^ (x11 + (1 : ℕ))) with x3 x13, x1 x13 x12)).re ≤ x10 * ((1 : ℝ) + (↑(x6.card * (x6.card - (1 : ℕ)) ^ x11) : ℝ)) ^ ((1 : ℝ) - x9) :=
  DigitParentAssembly.parent_of_first_child
    GoldbachA2a55.FirstMomentAssembly.manifest_child_one
