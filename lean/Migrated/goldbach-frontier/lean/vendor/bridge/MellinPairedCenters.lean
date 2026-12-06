import MellinGoldbachDensity
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace GoldbachBridge.GRHTransfer

open Finset
open scoped BigOperators Classical

/-- Centers whose windows fit in the central part of the first summand range. -/
def mellinPairedCenterDomain (X : ℕ) : Finset ℕ := Ioc (7 * X / 16) (15 * X / 32)

/-- Actual prime integers in a translated window of length `h`. -/
def mellinWindowPrimeSet (y h : ℕ) : Finset ℕ := (Ioc y (y + h)).filter Nat.Prime

private theorem central_of_paired_center {X H h y p : ℕ} (hH : H ≤ X) (hh : h ≤ H / 128)
    (hy : y ∈ mellinPairedCenterDomain X) (hp : p ∈ mellinWindowPrimeSet y h) :
    p ∈ mellinCentralPrimes X := by
  obtain ⟨hyl, hyu⟩ := mem_Ioc.mp hy
  obtain ⟨hpI, hpPrime⟩ := mem_filter.mp hp
  obtain ⟨hpl, hpu⟩ := mem_Ioc.mp hpI
  change 7 * X / 16 < y at hyl
  change y ≤ 15 * X / 32 at hyu
  have hlow : X < 4 * p := by omega
  have hupp : 2 * p ≤ X := by omega
  have hlow' : (X : ℝ) < 4 * (p : ℝ) := by exact_mod_cast hlow
  have hupp' : 2 * (p : ℝ) ≤ X := by exact_mod_cast hupp
  refine mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor ?_, hpPrime⟩, ?_⟩
  · linarith only [hupp']
  · intro h
    have hle := (Nat.le_floor_iff (by positivity : 0 ≤ (1 / 4 : ℝ) * (X : ℝ))).mp
      (Nat.mem_primesLE.mp h).1
    linarith only [hle, hlow']

/-- A surviving central representation can be counted by at most `h` matched windows. -/
theorem mellin_surviving_paired_centers_double_count {X H h : ℕ} {G F1 F2 : Finset ℕ}
    (hH : H ≤ X) (hh : h ≤ H / 128) (hG : G ⊆ mellinPairedCenterDomain X) :
    (∑ y ∈ G, (mellinWindowPrimeSet y h \ F1).card * (mellinWindowPrimeSet (X - y) h \ F2).card) ≤
      h * ∑ Y ∈ Ioc X (X + H), (mellinSurvivingPairs X Y F1 F2).card := by
  let S : Finset (Σ _ : ℕ, ℕ × ℕ) := G.sigma fun y =>
    (mellinWindowPrimeSet y h \ F1) ×ˢ (mellinWindowPrimeSet (X - y) h \ F2)
  let T : Finset (Σ _ : ℕ, ℕ) := (Ioc X (X + H)).sigma fun Y => mellinSurvivingPairs X Y F1 F2
  let π : (Σ _ : ℕ, ℕ × ℕ) → (Σ _ : ℕ, ℕ) := fun a => ⟨a.2.1 + a.2.2, a.2.1⟩
  have maps : Set.MapsTo π (S : Set (Σ _ : ℕ, ℕ × ℕ)) (T : Set (Σ _ : ℕ, ℕ)) := by
    rintro ⟨y, p, q⟩ ha
    obtain ⟨hy, hpq⟩ := mem_sigma.mp ha
    obtain ⟨hp, hq⟩ := mem_product.mp hpq
    obtain ⟨hp, hpAvoid⟩ := mem_sdiff.mp hp
    obtain ⟨hq, hqAvoid⟩ := mem_sdiff.mp hq
    have hpc := central_of_paired_center hH hh (hG hy) hp
    have hyTop : y ≤ 15 * X / 32 := (mem_Ioc.mp (hG hy)).2
    have hyX : y ≤ X := by omega
    obtain ⟨hpl, hpu⟩ := mem_Ioc.mp (mem_filter.mp hp).1
    obtain ⟨hqI, hqPrime⟩ := mem_filter.mp hq
    obtain ⟨hql, hqu⟩ := mem_Ioc.mp hqI
    change y < p at hpl
    change p ≤ y + h at hpu
    change X - y < q at hql
    change q ≤ X - y + h at hqu
    have htarget : p + q ∈ Ioc X (X + H) := mem_Ioc.mpr ⟨by omega, by omega⟩
    have hpartner : (p + q - p).Prime := by simpa only [Nat.add_sub_cancel_left] using hqPrime
    have hpartnerAvoid : p + q - p ∉ F2 := by simpa only [Nat.add_sub_cancel_left] using hqAvoid
    show (⟨p + q, p⟩ : Σ _ : ℕ, ℕ) ∈ T
    exact mem_sigma.mpr ⟨htarget, mellin_mem_surviving_pairs.mpr
      ⟨mem_filter.mpr ⟨hpc, hpartner⟩, hpAvoid, hpartnerAvoid⟩⟩
  have fiberBound (t : Σ _ : ℕ, ℕ) : ((S.filter fun a => π a = t).card) ≤ h := by
    rcases t with ⟨Y, p⟩
    let B := S.filter fun a => π a = ⟨Y, p⟩
    have data (a : Σ _ : ℕ, ℕ × ℕ) (ha : a ∈ B) :
        a.2.1 = p ∧ a.2.1 + a.2.2 = Y ∧ a.1 < p ∧ p ≤ a.1 + h := by
      obtain ⟨haS, hπ⟩ := mem_filter.mp ha
      have hp : a.2.1 = p := congrArg (fun z : Σ _ : ℕ, ℕ => z.2) hπ
      have hsum : a.2.1 + a.2.2 = Y := congrArg Sigma.fst hπ
      have haP := (mem_product.mp (mem_sigma.mp haS).2).1
      obtain ⟨hlo, hhi⟩ := mem_Ioc.mp (mem_filter.mp (mem_sdiff.mp haP).1).1
      exact ⟨hp, hsum, by simpa only [hp] using hlo, by simpa only [hp] using hhi⟩
    have hcard : B.card ≤ (Ico (p - h) p).card := by
      apply card_le_card_of_injOn (fun a : Σ _ : ℕ, ℕ × ℕ => a.1)
      · intro a ha
        obtain ⟨_, _, hlo, hhi⟩ := data a ha
        change a.1 ∈ Ico (p - h) p
        exact mem_Ico.mpr ⟨by omega, hlo⟩
      · rintro ⟨y, a, b⟩ ha ⟨z, c, d⟩ hb hz
        obtain ⟨hap, hab, _, _⟩ := data ⟨y, a, b⟩ ha
        obtain ⟨hcp, hcd, _, _⟩ := data ⟨z, c, d⟩ hb
        simp only at hap hab hcp hcd hz
        have hac : a = c := by omega
        have hbd : b = d := by omega
        simp only [hz, hac, hbd]
    exact hcard.trans (by rw [Nat.card_Ico]; omega)
  calc
    _ = S.card := by simp only [S, card_sigma, card_product]
    _ = ∑ t ∈ T, (S.filter fun a => π a = t).card := card_eq_sum_card_fiberwise maps
    _ ≤ ∑ _t ∈ T, h := sum_le_sum fun t _ => fiberBound t
    _ = h * T.card := by simp [mul_comm]
    _ = _ := by simp only [T, card_sigma]

theorem mellin_paired_centers_double_count {X H h : ℕ} {G : Finset ℕ}
    (hH : H ≤ X) (hh : h ≤ H / 128) (hG : G ⊆ mellinPairedCenterDomain X) :
    (∑ y ∈ G, (mellinWindowPrimeSet y h).card * (mellinWindowPrimeSet (X - y) h).card) ≤
      h * ∑ Y ∈ Ioc X (X + H), (mellinCentralGoldbachPairs X Y).card := by
  simpa [mellinSurvivingPairs] using
    mellin_surviving_paired_centers_double_count (F1 := ∅) (F2 := ∅) hH hh hG

theorem mellin_div128_ge_div256 {H : ℕ} (hH : 256 ≤ H) :
    (H : ℝ) / 256 ≤ ((H / 128 : ℕ) : ℝ) := by
  have hc : H < (H / 128 + 1) * 128 :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < 128)).mp (Nat.lt_succ_self (H / 128))
  have hc' : (H : ℝ) < (((H / 128 : ℕ) : ℝ) + 1) * 128 := by exact_mod_cast hc
  have hH' : (256 : ℝ) ≤ H := by exact_mod_cast hH
  linarith only [hc', hH']

/-- Prime populations after independent deletions in both windows at many centers
give a lower mean of distinct surviving Goldbach representations. -/
theorem mellin_surviving_mean_of_paired_centers {X H h : ℕ} {G F1 F2 : Finset ℕ} {C : ℝ}
    (hX : 2 ≤ X) (hH : H ≤ X) (hhlo : (H : ℝ) / 256 ≤ (h : ℝ)) (hhhi : h ≤ H / 128)
    (hHlarge : 256 ≤ H) (hC : 0 < C) (hG : G ⊆ mellinPairedCenterDomain X)
    (hsize : (X : ℝ) / 200 ≤ (G.card : ℝ))
    (hcounts : ∀ y ∈ G,
      (h : ℝ) / (C * Real.log (2 * (X : ℝ))) ≤ ((mellinWindowPrimeSet y h \ F1).card : ℝ) ∧
      (h : ℝ) / (C * Real.log (2 * (X : ℝ))) ≤ ((mellinWindowPrimeSet (X - y) h \ F2).card : ℝ)) :
    (1 / (204800 * C^2)) * (X : ℝ) * (H : ℝ) / (Real.log X)^2 ≤
      ∑ Y ∈ Ioc X (X + H), ((mellinSurvivingPairs X Y F1 F2).card : ℝ) := by
  let L := Real.log (X : ℝ)
  let T := Real.log (2 * (X : ℝ))
  let m := (h : ℝ) / (C * T)
  let A := ∑ Y ∈ Ioc X (X + H), ((mellinSurvivingPairs X Y F1 F2).card : ℝ)
  have hx2 : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hx : 0 < (X : ℝ) := by linarith only [hx2]
  have hL : 0 < L := Real.log_pos (by linarith only [hx2])
  have hT : 0 < T := Real.log_pos (by linarith only [hx2])
  have hTmax : T ≤ 2 * L := by
    dsimp only [T, L]
    rw [Real.log_mul (by norm_num) hx.ne']
    linarith only [Real.log_le_log (show (0 : ℝ) < 2 by norm_num) hx2]
  have hhpos : 0 < (h : ℝ) := by
    have hH' : (256 : ℝ) ≤ H := by exact_mod_cast hHlarge
    linarith only [hhlo, hH']
  have hm : 0 ≤ m := by dsimp only [m]; positivity
  have total : (G.card : ℝ) * m^2 ≤ (h : ℝ) * A := calc
    _ = ∑ _y ∈ G, m^2 := by simp
    _ ≤ ∑ y ∈ G, ((mellinWindowPrimeSet y h \ F1).card : ℝ) *
        ((mellinWindowPrimeSet (X - y) h \ F2).card : ℝ) := by
      apply sum_le_sum
      intro y hy
      obtain ⟨ha, hb⟩ := hcounts y hy
      rw [sq]
      exact mul_le_mul ha hb hm (Nat.cast_nonneg _)
    _ ≤ _ := by
      dsimp only [A]
      exact_mod_cast mellin_surviving_paired_centers_double_count (F1 := F1) (F2 := F2) hH hhhi hG
  have hnormalized : (G.card : ℝ) * (h : ℝ) / (C^2 * T^2) ≤ A := by
    have heq : (h : ℝ) * ((G.card : ℝ) * (h : ℝ) / (C^2 * T^2)) = (G.card : ℝ) * m^2 := by
      dsimp only [m]
      field_simp [hC.ne', hT.ne']
    apply (mul_le_mul_iff_right₀ hhpos).mp
    rwa [heq]
  have hnum : ((X : ℝ) / 200) * ((H : ℝ) / 256) ≤ (G.card : ℝ) * (h : ℝ) :=
    mul_le_mul hsize hhlo (by positivity) (Nat.cast_nonneg _)
  have hden : C^2 * T^2 ≤ 4 * C^2 * L^2 := calc
    _ ≤ C^2 * (2 * L)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT.le hTmax 2) (sq_nonneg _)
    _ = _ := by ring
  calc
    _ = (((X : ℝ) / 200) * ((H : ℝ) / 256)) / (4 * C^2 * L^2) := by
      change (1 / (204800 * C^2)) * (X : ℝ) * (H : ℝ) / L^2 = _
      field_simp [hC.ne', hL.ne']
      ring
    _ ≤ (G.card : ℝ) * (h : ℝ) / (C^2 * T^2) :=
      div_le_div₀ (by positivity) hnum (by positivity) hden
    _ ≤ _ := hnormalized

/-- Uniform prime populations in both windows at many centers give a lower
mean of distinct central Goldbach representations. -/
theorem mellin_prime_pair_mean_of_paired_centers {X H h : ℕ} {G : Finset ℕ} {C : ℝ}
    (hX : 2 ≤ X) (hH : H ≤ X) (hhlo : (H : ℝ) / 256 ≤ (h : ℝ)) (hhhi : h ≤ H / 128)
    (hHlarge : 256 ≤ H) (hC : 0 < C) (hG : G ⊆ mellinPairedCenterDomain X)
    (hsize : (X : ℝ) / 200 ≤ (G.card : ℝ))
    (hcounts : ∀ y ∈ G,
      (h : ℝ) / (C * Real.log (2 * (X : ℝ))) ≤ ((mellinWindowPrimeSet y h).card : ℝ) ∧
      (h : ℝ) / (C * Real.log (2 * (X : ℝ))) ≤ ((mellinWindowPrimeSet (X - y) h).card : ℝ)) :
    (1 / (204800 * C^2)) * (X : ℝ) * (H : ℝ) / (Real.log X)^2 ≤
      ∑ Y ∈ Ioc X (X + H), ((mellinCentralGoldbachPairs X Y).card : ℝ) := by
  have hcounts' : ∀ y ∈ G,
      (h : ℝ) / (C * Real.log (2 * (X : ℝ))) ≤ ((mellinWindowPrimeSet y h \ ∅).card : ℝ) ∧
      (h : ℝ) / (C * Real.log (2 * (X : ℝ))) ≤ ((mellinWindowPrimeSet (X - y) h \ ∅).card : ℝ) := by
    simpa using hcounts
  simpa [mellinSurvivingPairs] using
    mellin_surviving_mean_of_paired_centers hX hH hhlo hhhi hHlarge hC hG hsize hcounts'

end GoldbachBridge.GRHTransfer
