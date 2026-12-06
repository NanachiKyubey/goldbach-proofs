import Goldbach.DoubleSieve5LocalFourierAuxContinuous
import Goldbach.DoubleSieve5LocalFourierAuxSide
import Goldbach.DoubleSieve5Perron

namespace Goldbach.DoubleSieve5TypeI2Shell

open Finset DS5Plan DoubleSieve5LocalFourier ModelMajor
open scoped Classical

noncomputable section

private def dividedAtoms (v : ℕ) (l r : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊r⌋₊).filter (fun n : ℕ => l < (n : ℝ) ∧ n.Coprime v)

private theorem mem_dividedAtoms {v u : ℕ} {l r : ℝ} :
    u ∈ dividedAtoms v l r ↔ 1 ≤ u ∧ l < (u : ℝ) ∧ (u : ℝ) ≤ r ∧ u.Coprime v := by
  by_cases hu : u = 0
  · simp [hu, dividedAtoms]
  · simp only [dividedAtoms, Finset.mem_filter, Finset.mem_Icc, Nat.le_floor_iff' hu]
    tauto

private theorem mem_scaledAtoms {d v n : ℕ} (hd : 0 < d) {a b : ℝ} :
    n ∈ (dividedAtoms v (a / d) (b / d)).image (fun u => d * u) ↔
      1 ≤ n ∧ d ∣ n ∧ (n / d).Coprime v ∧ a < (n : ℝ) ∧ (n : ℝ) ≤ b := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  constructor
  · intro hn
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hu₀, ha, hb, hm⟩ := mem_dividedAtoms.mp hu
    rw [div_lt_iff₀ hdR] at ha
    rw [le_div_iff₀ hdR] at hb
    refine ⟨Nat.mul_pos hd hu₀, dvd_mul_right d u, ?_, ?_, ?_⟩
    · simpa only [Nat.mul_div_cancel_left _ hd] using hm
    · simpa only [Nat.cast_mul, mul_comm (d : ℝ)] using ha
    · simpa only [Nat.cast_mul, mul_comm (d : ℝ)] using hb
  · rintro ⟨hn, ⟨u, rfl⟩, hm, ha, hb⟩
    have hu : 1 ≤ u := by
      by_contra! h
      have he : u = 0 := by omega
      simp [he] at hn
    refine Finset.mem_image.mpr ⟨u, mem_dividedAtoms.mpr ⟨hu, ?_, ?_, ?_⟩, rfl⟩
    · apply (div_lt_iff₀ hdR).mpr
      simpa only [Nat.cast_mul, mul_comm (d : ℝ)] using ha
    · apply (le_div_iff₀ hdR).mpr
      simpa only [Nat.cast_mul, mul_comm (d : ℝ)] using hb
    · simpa only [Nat.mul_div_cancel_left _ hd] using hm

private theorem endpoint_atom_difference (X d v : ℕ) (hX : 3 ≤ X) (D l r : ℝ) (hd : 0 < d)
    (logWeight : Bool) {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) :
    let a := max D l
    let b := min (min (2 * D) (x (Y X))) r
    ‖atomicSide X d v D (Set.Ioc l r) logWeight (fun y => χ ((⌊y⌋₊ / d : ℕ) : ZMod q) * DS5Plan.mellin (y / D) t) -
      ∑ u ∈ dividedAtoms v (a / d) (b / d),
        smooth logWeight ((d : ℝ) * u) * (χ (u : ZMod q) * DS5Plan.mellin ((u : ℝ) / (D / d)) t)‖ ≤ 2 * L X := by
  let a := max D l
  let b := min (min (2 * D) (x (Y X))) r
  let A := maskedAtoms X d v D (Set.Ioc l r)
  let B := (dividedAtoms v (a / d) (b / d)).image (fun u => d * u)
  let w (n : ℕ) := smooth logWeight n * (χ ((n / d : ℕ) : ZMod q) * DS5Plan.mellin ((n : ℝ) / D) t)
  have hb (n : ℕ) : n ∈ B ↔ 1 ≤ n ∧ d ∣ n ∧ (n / d).Coprime v ∧ a < (n : ℝ) ∧ (n : ℝ) ≤ b :=
    mem_scaledAtoms hd
  have hA (n : ℕ) : n ∈ A ↔
      1 ≤ n ∧ n ≤ Y X ∧ D ≤ (n : ℝ) ∧ (n : ℝ) < 2 * D ∧
        l < (n : ℝ) ∧ (n : ℝ) ≤ r ∧ d ∣ n ∧ (n / d).Coprime v := by
    simp only [A, maskedAtoms, dyad, Finset.mem_filter, Finset.mem_Icc, Set.mem_Ioc]
    tauto
  have hAb (n : ℕ) (hn : n ∈ A \ B) : (n : ℝ) = D := by
    obtain ⟨hnA, hnB⟩ := Finset.mem_sdiff.mp hn
    obtain ⟨hn₀, hnY, hnD, hn2D, hnl, hnr, hnd, hnv⟩ := (hA n).mp hnA
    apply le_antisymm _ hnD
    by_contra! H
    apply hnB
    exact (hb n).mpr ⟨hn₀, hnd, hnv, max_lt H hnl,
      le_min (le_min hn2D.le (by unfold x; exact_mod_cast hnY)) hnr⟩
  have hBa (n : ℕ) (hn : n ∈ B \ A) : (n : ℝ) = 2 * D := by
    obtain ⟨hnB, hnA⟩ := Finset.mem_sdiff.mp hn
    obtain ⟨hn₀, hnd, hnv, hna, hnb⟩ := (hb n).mp hnB
    have h2D := hnb.trans ((min_le_left _ _).trans (min_le_left _ _))
    apply le_antisymm h2D
    by_contra! H
    apply hnA
    have hnY := hnb.trans ((min_le_left _ _).trans (min_le_right _ _))
    exact (hA n).mpr ⟨hn₀, by unfold x at hnY; exact_mod_cast hnY,
      (le_max_left _ _).trans hna.le, H, lt_of_le_of_lt (le_max_right _ _) hna, hnb.trans (min_le_right _ _),
      hnd, hnv⟩
  have hAcard : (A \ B).card ≤ 1 :=
    Finset.card_le_one_iff.mpr (fun {n m} hn hm => by exact_mod_cast (hAb n hn).trans (hAb m hm).symm)
  have hBcard : (B \ A).card ≤ 1 :=
    Finset.card_le_one_iff.mpr (fun {n m} hn hm => by exact_mod_cast (hBa n hn).trans (hBa m hm).symm)
  have hnorm (n : ℕ) (hn₀ : 1 ≤ n) (hnY : (n : ℝ) ≤ x (Y X)) : ‖w n‖ ≤ L X := by
    simp only [w, norm_mul, DS5Plan.mellin, norm_e, mul_one]
    exact (mul_le_mul_of_nonneg_left (DirichletCharacter.norm_le_one χ _) (norm_nonneg _)).trans
      (by simpa only [mul_one] using smooth_weight_le X logWeight (by exact_mod_cast hn₀) hnY)
  have hsum (S : Finset ℕ) (hc : S.card ≤ 1) (hS : ∀ n ∈ S, ‖w n‖ ≤ L X) :
      ‖∑ n ∈ S, w n‖ ≤ L X := by
    calc
      _ ≤ ∑ n ∈ S, ‖w n‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ S, L X := Finset.sum_le_sum hS
      _ = (S.card : ℝ) * L X := by simp
      _ ≤ 1 * L X := mul_le_mul_of_nonneg_right (by exact_mod_cast hc)
        (zero_le_one.trans (smooth_height_le_log X hX))
      _ = _ := one_mul _
  have hA₁ := hsum _ hAcard (fun n hn => by
    have hnA := (hA n).mp (Finset.mem_sdiff.mp hn).1
    exact hnorm n hnA.1 (by unfold x; exact_mod_cast hnA.2.1))
  have hB₁ := hsum _ hBcard (fun n hn => by
    have hnB := (hb n).mp (Finset.mem_sdiff.mp hn).1
    exact hnorm n hnB.1 (hnB.2.2.2.2.trans ((min_le_left _ _).trans (min_le_right _ _))))
  have hBsum : (∑ n ∈ B, w n) = ∑ u ∈ dividedAtoms v (a / d) (b / d),
      smooth logWeight ((d : ℝ) * u) * (χ (u : ZMod q) * DS5Plan.mellin ((u : ℝ) / (D / d)) t) := by
    rw [show B = (dividedAtoms v (a / d) (b / d)).image (fun u => d * u) from rfl, sum_image]
    · apply Finset.sum_congr rfl
      intro u _
      simp only [w, Nat.mul_div_cancel_left _ hd, Nat.cast_mul, div_div_eq_mul_div, mul_comm (d : ℝ)]
    · exact (mul_right_injective₀ hd.ne').injOn
  simp only [atomicSide, Nat.floor_natCast]
  change ‖(∑ n ∈ A, w n) -
    ∑ u ∈ dividedAtoms v (a / d) (b / d), smooth logWeight ((d : ℝ) * u) *
      (χ (u : ZMod q) * DS5Plan.mellin ((u : ℝ) / (D / d)) t)‖ ≤ _
  rw [← hBsum, ← Finset.sum_sdiff_sub_sum_sdiff]
  exact (norm_sub_le _ _).trans (by linarith)

/-- The nonprincipal GRH estimate with the exact original-unit dyad conventions.
Either endpoint adjustment can cost at most one atom. -/
theorem smooth_atomic_twist (H : DirichletLZerosOnLine) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X q d v : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (D l r : ℝ) (withLog : Bool) (t : ℝ),
      3 ≤ X → χ ≠ 1 → (q : ℝ) ≤ x X ^ (4 : ℕ) →
      1 ≤ d → 1 ≤ v → (d : ℝ) ≤ x X ^ (4 : ℕ) → (v : ℝ) ≤ x X ^ (4 : ℕ) →
      1 ≤ D → (d : ℝ) ≤ 2 * D → |t| ≤ x X ^ (4 : ℕ) →
      ‖∑ n ∈ maskedAtoms X d v D (Set.Ioc l r),
        smooth withLog n * (χ ((n / d : ℕ) : ZMod q) * DS5Plan.mellin ((n : ℝ) / D) t)‖ ≤
        C * Real.sqrt (D / d) * x X ^ ε := by
  obtain ⟨C, hC, hc⟩ := ds5_smooth_twist H ε 4 hε (by norm_num)
  obtain ⟨C₁, hC₁, hL⟩ := height_subpower ε hε
  refine ⟨C + 4 * C₁, by positivity,
    fun X q d v _ χ D l r withLog t hX hχ hq hd hv hdX hvX hD hdD ht => ?_⟩
  have hx : 0 ≤ x X := by unfold x; positivity
  let l' := max D l
  let r' := min (min (2 * D) (x (Y X))) r
  have hd₀ : 0 < d := hd
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd₀
  have hD' : 1 / 2 ≤ D / (d : ℝ) := (le_div_iff₀ hd').mpr (by linarith)
  have hs : 1 / 2 ≤ Real.sqrt (D / (d : ℝ)) := by
    have HH : (1 / 2 : ℝ) ^ 2 ≤ D / (d : ℝ) := by linarith
    simpa only [Real.sqrt_sq (by norm_num : 0 ≤ (1 / 2 : ℝ))] using Real.sqrt_le_sqrt HH
  have hdiff := endpoint_atom_difference X d v hX D l r hd₀ withLog χ t
  simp only [atomicSide, Nat.floor_natCast] at hdiff
  let U := ∑ u ∈ dividedAtoms v (l' / d) (r' / d),
    smooth withLog ((d : ℝ) * u) * (χ (u : ZMod q) * DS5Plan.mellin ((u : ℝ) / (D / d)) t)
  let F := ∑ n ∈ maskedAtoms X d v D (Set.Ioc l r),
    smooth withLog (n : ℝ) * (χ ((n / d : ℕ) : ZMod q) * DS5Plan.mellin ((n : ℝ) / D) t)
  have hU : ‖U‖ ≤ C * Real.sqrt (D / d) * x X ^ ε := by
    by_cases hlr : l' ≤ r'
    · have hX' : 3 ≤ x X := by unfold x; exact_mod_cast hX
      have he : 2 * x X ≤ x X ^ (4 : ℕ) := calc
        _ ≤ (x X) ^ 2 := by nlinarith
        _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)
      have hll : D / (d : ℝ) ≤ l' / (d : ℝ) :=
        div_le_div_of_nonneg_right (le_max_left _ _) hd'.le
      have hrr : r' / (d : ℝ) ≤ 2 * (D / (d : ℝ)) := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) hd'.le
      have hr' : r' / (d : ℝ) ≤ x X ^ (4 : ℕ) := calc
        _ ≤ r' := div_le_self (by dsimp [l'] at hlr; linarith [le_max_left D l]) (by exact_mod_cast hd)
        _ ≤ x (Y X) := (min_le_left _ _).trans (min_le_right _ _)
        _ = 2 * x X := by simp [x, Y]
        _ ≤ _ := he
      have hLr := div_le_div_of_nonneg_right hlr hd'.le
      have hn := hc X q v d χ withLog (D / d) (l' / d) (r' / d) t hX
        (by simpa [Real.rpow_ofNat] using hq) hv (by simpa [Real.rpow_ofNat] using hvX) hd
        (by simpa [Real.rpow_ofNat] using hdX) hD' hll hLr hrr
        (by simpa [Real.rpow_ofNat] using hr') (by simpa [Real.rpow_ofNat] using ht)
      simpa only [U, dividedAtoms, if_neg hχ, sub_zero, mul_assoc, smooth, DS5Plan.mellin] using hn
    · have hEmpty : dividedAtoms v (l' / d) (r' / d) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro u hu
        have hu' := mem_dividedAtoms.mp hu
        exact hlr ((div_le_div_iff_of_pos_right hd').mp (hu'.2.1.le.trans hu'.2.2.1))
      simp only [U, hEmpty, Finset.sum_empty, norm_zero]
      positivity
  have hE : 2 * L X ≤ (4 * C₁) * Real.sqrt (D / d) * x X ^ ε := by
    have HH := mul_le_mul_of_nonneg_right hs (show 0 ≤ x X ^ ε by positivity)
    nlinarith only [hL X hX, mul_le_mul_of_nonneg_left HH (show 0 ≤ 4 * C₁ by positivity)]
  change ‖F‖ ≤ _
  calc
    _ = ‖(F - U) + U‖ := by rw [sub_add_cancel]
    _ ≤ ‖F - U‖ + ‖U‖ := norm_add_le _ _
    _ ≤ (4 * C₁) * Real.sqrt (D / d) * x X ^ ε + C * Real.sqrt (D / d) * x X ^ ε :=
      add_le_add (hdiff.trans hE) hU
    _ = _ := by ring

end

end Goldbach.DoubleSieve5TypeI2Shell
