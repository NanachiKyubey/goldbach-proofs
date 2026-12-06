import Goldbach.DoubleSieve6PiecesBare

/-! A frozen ordered rectangle is one DS5 grid box. Both unstopped
prefixes are included in its short index. -/

namespace Goldbach.DS6.Pieces

open Finset DS5Pieces
open DS5Plan (TwoSmoothBox FixedBox dyad boxSum)
open scoped Classical

noncomputable section

private def primeCut (g : Grid) (z Y cell : ℕ) (base : ℝ) : ℝ × ℝ :=
  if h : 1 < base then
    let hI := fixed_prime_interval g cell z h Y
    (hI.choose, hI.choose_spec.choose)
  else (0, 0)

private def sideCut (g : Grid) (Y cell : ℕ) (base : ℝ) : ℝ × ℝ :=
  if h : 1 < base then
    let hI := fixed_side_interval g cell h Y
    (hI.choose, hI.choose_spec.choose)
  else (0, 0)

private theorem primeCut_spec (g : Grid) (z Y cell : ℕ) {base : ℝ} (hb : 1 < base)
    {p : ℕ} (hp : p ∈ Icc 1 Y) :
    (p : ℝ) ∈ Set.Ioc (primeCut g z Y cell base).1 (primeCut g z Y cell base).2 ↔
      z ≤ p ∧ primeTest g cell base p := by
  simp only [primeCut, dif_pos hb, Set.mem_Ioc]
  exact_mod_cast ((fixed_prime_interval g cell z hb Y).choose_spec.choose_spec.2.2 p hp).symm

private theorem sideCut_spec (g : Grid) (Y cell : ℕ) {base : ℝ} (hb : 1 < base)
    {u : ℕ} (hu : u ∈ Icc 1 Y) :
    (u : ℝ) ∈ Set.Ioc (sideCut g Y cell base).1 (sideCut g Y cell base).2 ↔
      sideTest g cell base u := by
  simp only [sideCut, dif_pos hb, Set.mem_Ioc]
  exact_mod_cast ((fixed_side_interval g cell hb Y).choose_spec.choose_spec.2.2 u hu).symm

def frozenRectangleBox (X : ℕ) (g : Grid) (p : RangeParams) (key : ℕ × ℕ × ℕ)
    (leftPrefix rightPrefix : ℕ) (sizes : ℕ × ℕ × ℕ) (out : ℝ × ℝ) (sign : ℂ) : TwoSmoothBox :=
  let P := primeCut g (sr2Z (Y X) p.t) (Y X) key.1 out.1
  let U := sideCut g (Y X) key.2.1 out.1
  let V := sideCut g (Y X) key.2.2 out.1
  frozenTwoSideBox leftPrefix rightPrefix sizes.1 sizes.2.1 sizes.2.2 P U V out
    (fun q => if q.Prime ∧ (q : ℝ) ∈ Set.Ioc P.1 P.2 then sign else 0)

def frozenTerm (X : ℕ) (g : Grid) (p : RangeParams) (key : ℕ × ℕ × ℕ)
    (leftPrefix rightPrefix : ℕ) (out : ℝ × ℝ) (q u v : ℕ) : Prop :=
  q.Prime ∧ sr2Z (Y X) p.t ≤ q ∧ primeTest g key.1 out.1 q ∧
    sideTest g key.2.1 out.1 (leftPrefix * u) ∧ sideTest g key.2.2 out.1 (rightPrefix * v) ∧
    ((q * (leftPrefix * u) * (rightPrefix * v) : ℕ) : ℝ) ∈ Set.Ioc out.1 out.2 ∧
    q * (leftPrefix * u) * (rightPrefix * v) ≤ Y X

theorem frozenRectangleBox_sum (X : ℕ) (g : Grid) (p : RangeParams) (key : ℕ × ℕ × ℕ)
    {e₁ e₂ : ℕ} (h₁ : 0 < e₁) (h₂ : 0 < e₂) (sizes : ℕ × ℕ × ℕ)
    (out : ℝ × ℝ) (hbase : 1 < out.1) (c : ℂ) (α : ℝ) :
    boxSum X (frozenRectangleBox X g p key e₁ e₂ sizes out c) α =
      ∑ q ∈ undilatedDyad X (e₁ * e₂) sizes.1, ∑ u ∈ dyad X sizes.2.1,
        ∑ v ∈ dyad X sizes.2.2, if frozenTerm X g p key e₁ e₂ out q u v then
          c * e ((q * (e₁ * u) * (e₂ * v) : ℕ) * α) else 0 := by
  dsimp only [frozenRectangleBox]
  rw [frozenTwoSideBox_sum X h₁ h₂]
  refine sum_congr rfl fun q hq => sum_congr rfl fun u hu => sum_congr rfl fun v hv => ?_
  let n := q * (e₁ * u) * (e₂ * v)
  by_cases hn : n ≤ Y X
  · have hq' := (mem_undilatedDyad (Nat.mul_pos h₁ h₂)).mp hq
    have hq0 : 0 < q := Nat.pos_of_ne_zero (fun h => by simpa [h] using (mem_Icc.mp (mem_filter.mp hq').1).1)
    have hu0 := (mem_Icc.mp (mem_filter.mp hu).1).1
    have hv0 := (mem_Icc.mp (mem_filter.mp hv).1).1
    have hU : 0 < e₁ * u := Nat.mul_pos h₁ hu0
    have hV : 0 < e₂ * v := Nat.mul_pos h₂ hv0
    have hqY : q ≤ Y X := ((Nat.le_mul_of_pos_right _ hU).trans
      (Nat.le_mul_of_pos_right _ hV)).trans hn
    have hUY : e₁ * u ≤ Y X := ((Nat.le_mul_of_pos_left _ hq0).trans
      (Nat.le_mul_of_pos_right _ hV)).trans hn
    have hVY : e₂ * v ≤ Y X :=
      (Nat.le_mul_of_pos_left _ (Nat.mul_pos hq0 hU)).trans hn
    have hpTest := primeCut_spec g (sr2Z (Y X) p.t) (Y X) key.1 hbase (mem_Icc.mpr ⟨hq0, hqY⟩)
    have hUTest := sideCut_spec g (Y X) key.2.1 hbase (mem_Icc.mpr ⟨hU, hUY⟩)
    have hVTest := sideCut_spec g (Y X) key.2.2 hbase (mem_Icc.mpr ⟨hV, hVY⟩)
    simp only [hpTest, hUTest, hVTest, frozenTerm, ← show n = q * (e₁ * u) * (e₂ * v) from rfl,
      hn, and_true]
    split_ifs <;> first | rfl | simp_all
  · have hn' : ¬q * (e₁ * u) * (e₂ * v) ≤ Y X := hn
    have h : ¬frozenTerm X g p key e₁ e₂ out q u v := fun hf => hn' hf.2.2.2.2.2.2
    simp [hn', h]

theorem frozenRectangleBox_family (X : ℕ) (hX : 3 ≤ X) (g : Grid) (p : RangeParams)
    (key : ℕ × ℕ × ℕ) {e₁ e₂ : ℕ} (h₁ : 0 < e₁) (h₂ : 0 < e₂)
    (sizes : ℕ × ℕ × ℕ) (hs : 1 ≤ sizes.1) (out : ℝ × ℝ) (c : ℂ) (hc : ‖c‖ ≤ 1) :
    frozenRectangleBox X g p key e₁ e₂ sizes out c ∈ primeBoxes X := by
  let P := primeCut g (sr2Z (Y X) p.t) (Y X) key.1 out.1
  refine ⟨by change (1 : ℝ) ≤ (sizes.1 : ℝ); exact_mod_cast hs,
    e₁ * e₂, P.1, P.2, c, Nat.mul_pos h₁ h₂,
    hc.trans (SieveRangePieces.one_le_L hX), ?_⟩
  intro n
  by_cases hd : (e₁ * e₂) ∣ n <;>
    simp only [frozenRectangleBox, frozenTwoSideBox, dilatedCoefficient, hd, if_true,
      if_false, true_and, false_and, Set.mem_Ioc, P]

theorem frozenRectangleBox_geometry (X : ℕ) (g : Grid) (p : RangeParams)
    (key : ℕ × ℕ × ℕ) {e₁ e₂ : ℕ} (h₁ : 0 < e₁) (h₂ : 0 < e₂)
    (sizes : ℕ × ℕ × ℕ) (hS : 1 ≤ sizes.1) (hU : 1 ≤ sizes.2.1) (hV : 1 ≤ sizes.2.2)
    (out : ℝ × ℝ) (h₀ : x X / 8 ≤ out.1) (h₃ : out.2 ≤ 2 * x X) (c : ℂ)
    {q u v : ℕ} (hq : q ∈ undilatedDyad X (e₁ * e₂) sizes.1) (hu : u ∈ dyad X sizes.2.1)
    (hv : v ∈ dyad X sizes.2.2) (hF : frozenTerm X g p key e₁ e₂ out q u v) :
    FixedBox X (frozenRectangleBox X g p key e₁ e₂ sizes out c) 64 := by
  let P := primeCut g (sr2Z (Y X) p.t) (Y X) key.1 out.1
  let U := sideCut g (Y X) key.2.1 out.1
  let V := sideCut g (Y X) key.2.2 out.1
  have he : (e₁ * e₂) * q * u * v = q * (e₁ * u) * (e₂ * v) := by ac_rfl
  apply fixedBox_of_witness (frozenRectangleBox X g p key e₁ e₂ sizes out c)
    (n := (e₁ * e₂) * q) (v := u) (w := v)
    (by change (1 : ℝ) ≤ (sizes.1 : ℝ); exact_mod_cast hS)
    (by change (1 : ℝ) ≤ (sizes.2.1 : ℝ); exact_mod_cast hU)
    (by change (1 : ℝ) ≤ (sizes.2.2 : ℝ); exact_mod_cast hV)
    ((mem_undilatedDyad (Nat.mul_pos h₁ h₂)).mp hq) hu hv
  · rw [he]
    exact h₀.trans (hF.2.2.2.2.2.1.1).le
  · rw [he]
    exact hF.2.2.2.2.2.2
  · exact ⟨((e₁ * e₂ : ℕ) : ℝ) * P.1, ((e₁ * e₂ : ℕ) : ℝ) * P.2, rfl⟩
  · exact ⟨U.1 / e₁, U.2 / e₁, rfl⟩
  · exact ⟨V.1 / e₂, V.2 / e₂, rfl⟩
  · exact ⟨out.1, out.2, h₀, h₃, rfl⟩

theorem frozenRectangleBox_short (g : Grid) {t : ℚ} (hV : g.Valid t)
    (p : RangeParams) (ht : (t : ℝ) = p.t) (hr : 64 * p.r ≤ p.a - p.t) :
    sr2Eventually fun X =>
      ∀ (key : ℕ × ℕ × ℕ) (e₁ e₂ : ℕ) (sizes : ℕ × ℕ × ℕ) (out : ℝ × ℝ)
        (q u v : ℕ) (c : ℂ), 0 < e₁ → 0 < e₂ → (e₁ : ℝ) ≤ x X ^ p.r → (e₂ : ℝ) ≤ x X ^ p.r →
        1 < out.1 → out.2 ≤ 2 * x X →
        q ∈ undilatedDyad X (e₁ * e₂) sizes.1 → frozenTerm X g p key e₁ e₂ out q u v →
        (frozenRectangleBox X g p key e₁ e₂ sizes out c).short ≤
          x X ^ (1 / 8 + p.a / 4 - (p.a - p.t) / 8) := by
  obtain ⟨X₀, hX₀, hshort⟩ := dilated_short_bound p hr
  refine ⟨X₀, hX₀, fun X hX key e₁ e₂ sizes out q u v c he₁ he₂ hr₁ hr₂ hbase htop hq hF => ?_⟩
  have hY : knotExponent g g.shortLimit ≤ 1 / 8 + p.t / 4 := by
    have H := (Rat.cast_le (K := ℝ)).mpr hV.short
    simpa only [Rat.cast_natCast, Rat.cast_div, Rat.cast_ofNat, Rat.cast_add, Rat.cast_one,
      knotExponent, ht] using H
  have hb := (below_iff g hV.denominator_pos hbase hF.1.pos).mp hF.2.2.1.1
  have hR : out.1 ≤ 2 * x X := hF.2.2.2.2.2.1.1.le.trans
    (hF.2.2.2.2.2.1.2.trans htop)
  have ht0 : 0 ≤ 1 / 8 + p.t / 4 := by linarith [p.eighth_lt]
  have hqcap : (q : ℝ) ≤ (2 * x X) ^ (1 / 8 + p.t / 4) :=
    hb.le.trans ((Real.rpow_le_rpow_of_exponent_le hbase.le hY).trans
      (Real.rpow_le_rpow (by linarith) hR ht0))
  have hx := zero_lt_one.trans (SieveRangePieces.one_lt_x (hX₀.trans hX))
  have hd := (mem_filter.mp ((mem_undilatedDyad (Nat.mul_pos he₁ he₂)).mp hq)).2.1
  change (sizes.1 : ℝ) ≤ _
  apply hd.trans
  push_cast
  have he : (e₁ : ℝ) * (e₂ : ℝ) ≤ x X ^ (2 * p.r) := by
    rw [show 2 * p.r = p.r + p.r by ring, Real.rpow_add hx]
    exact mul_le_mul hr₁ hr₂ (Nat.cast_nonneg _) (by positivity)
  refine (mul_le_mul he hqcap (Nat.cast_nonneg _) (by positivity)).trans ?_
  rw [mul_comm]
  exact hshort X hX

end

end Goldbach.DS6.Pieces
