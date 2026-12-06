import Goldbach.LinnikConstantsAuxTwin

/-! Correctness of the integer order-sample recurrence. -/

namespace Goldbach.Linnik

open Finset
open scoped Classical
noncomputable section

namespace OrderGrid

lemma get_constant (d u i : ℕ) : (constant u d).get i = u := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih => simp only [constant, get, ih, ite_self]

private lemma no_multiple {o first len i : ℕ} (ho : 0 < o) (hf : 0 < first) (hi : i < len)
    (h : (first + len - 1) / o = (first - 1) / o) : ¬o ∣ first + i := by
  intro hd
  have ha : (first - 1) / o < (first + i) / o := by
    apply (Nat.div_lt_iff_lt_mul ho).mpr
    rw [Nat.div_mul_cancel hd]
    omega
  have hb : (first + i) / o ≤ (first + len - 1) / o :=
    Nat.div_le_div_right (by omega)
  omega

lemma get_update {d : ℕ} (g : OrderGrid d) {p o first i : ℕ}
    (ho : 0 < o) (hf : 0 < first) (hi : i < 2 ^ d) :
    (g.update p o first).get i =
      if o ∣ first + i then roundUp (g.get i * (p - 1)) (p - 2) else g.get i := by
  induction g generalizing first i with
  | value u =>
    have hi' : i = 0 := by simpa using hi
    subst i
    simp [get, update, Nat.dvd_iff_mod_eq_zero]
  | @halves d l r ihl ihr =>
    simp only [update]
    by_cases h : (first + 2 ^ (d + 1) - 1) / o = (first - 1) / o
    · rw [if_pos h, if_neg (no_multiple ho hf hi h)]
    · rw [if_neg h]
      by_cases h' : i < 2 ^ d
      · simp only [get, if_pos h', ihl hf h']
      · have hi' : i - 2 ^ d < 2 ^ d := by rw [pow_succ] at hi; omega
        have he : first + 2 ^ d + (i - 2 ^ d) = first + i := by omega
        simp only [get, if_neg h']
        rw [ihr (first := first + 2 ^ d) (i := i - 2 ^ d) (by omega) hi', he]

lemma moments_get {d : ℕ} (g : OrderGrid d) (first : ℕ) :
    g.moments first =
      (∑ i ∈ range (2 ^ d), g.get i, ∑ i ∈ range (2 ^ d), (first + i) * g.get i) := by
  induction g generalizing first with
  | value u => simp [moments, get]
  | @halves d l r ihl ihr =>
    simp only [moments, ihl, ihr]
    rw [pow_succ, Nat.mul_two]
    simp only [sum_range_add, Prod.mk.injEq]
    have hleft (i : ℕ) (hi : i ∈ range (2 ^ d)) : (halves l r).get i = l.get i := by
      simp [get, mem_range.mp hi]
    have hright (i : ℕ) : (halves l r).get (2 ^ d + i) = r.get i := by
      simp [get, Nat.not_lt.mpr (show (2 : ℕ) ^ d ≤ 2 ^ d + i by omega)]
    constructor
    · rw [sum_congr rfl hleft]
      simp only [hright]
    · have hweighted : (∑ i ∈ range (2 ^ d), (first + i) * (halves l r).get i) =
          ∑ i ∈ range (2 ^ d), (first + i) * l.get i :=
        sum_congr rfl fun i hi => by rw [hleft i hi]
      rw [hweighted]
      simp only [hright, Nat.add_assoc]

end OrderGrid

private lemma orderEntries_append (a b c : ℕ) :
    orderEntries a b ++ orderEntries (a + b) c = orderEntries a (b + c) := by
  unfold orderEntries
  rw [← List.filterMap_append, List.range'_append_1]

private lemma flatten_blocks (b : ℕ) :
    ((List.range b).map (fun j => orderEntries (512 * j) 512)).flatten =
      orderEntries 0 (512 * b) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.flatten_append,
      List.flatten_cons, List.flatten_nil, List.append_nil, ih, Nat.mul_succ]
    have h := orderEntries_append 0 (512 * b) 512
    simpa using h

private def sampleFactor (k p : ℕ) : ℝ :=
  if 2 < p ∧ p.Prime ∧ ord p ∣ k then 1 + 1 / ((p : ℝ) - 2) else 1

private lemma sampleFactor_prod (k : ℕ) :
    (∏ i ∈ range 65536, sampleFactor k (2 * i + 1)) = orderSample 131072 k := by
  have he : (range (2 * 65536 + 1)).filter (fun p => 2 < p ∧ p.Prime ∧ ord p ∣ k) =
      (Icc 3 131072).filter (fun p => p.Prime ∧ ord p ∣ k) := by
    ext p
    simp only [mem_filter, mem_range, mem_Icc]
    constructor
    · rintro ⟨hp, h₂, hp', ho⟩
      exact ⟨⟨by omega, by omega⟩, hp', ho⟩
    · rintro ⟨⟨h₃, hp⟩, hp', ho⟩
      exact ⟨by omega, by omega, hp', ho⟩
  rw [prod_odds_eq 65536 _]
  · unfold orderSample sampleFactor
    rw [← prod_filter]
    rw [he]
  · intro p hp
    exact if_neg (fun h => hp (h.2.1.odd_iff.mpr h.1))

private lemma step_upper (g : OrderGrid 8) {first i k p : ℕ}
    (hf : 0 < first) (hi : i < 256) (hk : k = first + i)
    (hkT : k ≤ 16384) {z : ℝ} (hz : z ≤ (g.get i : ℝ)) :
    z * sampleFactor k p ≤
      ((match sampleEntry p with
        | some (q, o) => g.update q o first
        | none => g).get i : ℝ) := by
  have hk0 : 0 < k := by omega
  by_cases hpp : 2 < p ∧ p.Prime
  · have ho := ord_pos (hpp.2.odd_iff.mpr hpp.1)
    by_cases horder : ord p ≤ 16384
    · have hE : sampleEntry p = some (p, ord p) := by
        simp [sampleEntry, primeTest_eq, hpp, primeOrder_eq hpp.2 hpp.1, horder]
      rw [hE]
      dsimp only
      rw [OrderGrid.get_update g ho hf hi, ← hk]
      by_cases hd : ord p ∣ k
      · rw [if_pos hd, sampleFactor, if_pos ⟨hpp.1, hpp.2, hd⟩]
        have hp2 : (2 : ℝ) < p := by exact_mod_cast hpp.1
        have hpos : (0 : ℝ) < (p : ℝ) - 2 := by linarith
        have h_up := le_roundUp_mul (g.get i * (p - 1)) (p - 2) (by omega)
        have hr : (g.get i : ℝ) * ((p : ℝ) - 1) ≤
            (roundUp (g.get i * (p - 1)) (p - 2) : ℝ) * ((p : ℝ) - 2) := by
          have h_upR :
              (((g.get i * (p - 1)) : ℕ) : ℝ) ≤
                (((roundUp (g.get i * (p - 1)) (p - 2) * (p - 2)) : ℕ) : ℝ) := by
            exact_mod_cast h_up
          push_cast [Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_sub (show 2 ≤ p by omega)] at h_upR
          exact h_upR
        calc
          _ ≤ (g.get i : ℝ) * (1 + 1 / ((p : ℝ) - 2)) :=
            mul_le_mul_of_nonneg_right hz (by positivity)
          _ = (g.get i : ℝ) * ((p : ℝ) - 1) / ((p : ℝ) - 2) := by field_simp; ring
          _ ≤ _ := (div_le_iff₀ hpos).mpr hr
      · simpa [if_neg hd, sampleFactor, hpp.1, hpp.2, hd] using hz
    · have hd : ¬ord p ∣ k := fun hd =>
        horder ((Nat.le_of_dvd hk0 hd).trans hkT)
      have hE : sampleEntry p = none := by
        simp [sampleEntry, primeTest_eq, hpp, primeOrder_eq hpp.2 hpp.1, horder]
      simpa [hE, sampleFactor, hpp.1, hpp.2, hd] using hz
  · have hE : sampleEntry p = none := by
      simp [sampleEntry, primeTest_eq, hpp]
    have hnot : ¬(2 < p ∧ p.Prime ∧ ord p ∣ k) := fun h => hpp ⟨h.1, h.2.1⟩
    simpa [hE, sampleFactor, hnot] using hz

private lemma fold_upper (l : List ℕ) {first i k : ℕ}
    (hf : 0 < first) (hi : i < 256) (hk : k = first + i) (hkT : k ≤ 16384)
    (g : OrderGrid 8) {z : ℝ} (hz : z ≤ (g.get i : ℝ)) :
    z * (l.map (fun j => sampleFactor k (2 * j + 1))).prod ≤
      (((l.filterMap (fun j => sampleEntry (2 * j + 1))).foldl
        (fun a (p, o) => a.update p o first) g).get i : ℝ) := by
  induction l generalizing g z with
  | nil => simpa using hz
  | cons j l ih =>
    simp only [List.map_cons, List.prod_cons, List.filterMap_cons, ← mul_assoc]
    have hstep := step_upper (p := 2 * j + 1) g hf hi hk hkT hz
    cases hE : sampleEntry (2 * j + 1) with
    | none =>
      rw [hE] at hstep
      exact ih g hstep
    | some b =>
      obtain ⟨p, o⟩ := b
      rw [hE] at hstep
      exact ih (g.update p o first) hstep

private lemma list_prod_range (f : ℕ → ℝ) (n : ℕ) :
    ((List.range n).map f).prod = ∏ i ∈ range n, f i := by
  rw [← List.prod_toFinset f (l := List.range n) List.nodup_range, List.toFinset_range]

lemma order_tile_upper {blocks : List (List (ℕ × ℕ))}
    (hblocks : blocks = (List.range 128).map (fun j => orderEntries (512 * j) 512))
    {i j : ℕ} (hi : i < 64) (hj : j < 256) :
    (productGrid : ℝ) * orderSample 131072 (256 * i + 1 + j) ≤
      ((orderTile blocks i).get j : ℝ) := by
  unfold orderTile
  rw [← List.foldl_flatten, hblocks, flatten_blocks]
  rw [show (512 : ℕ) * 128 = 65536 by decide]
  unfold orderEntries
  rw [← List.range_eq_range']
  have hu := fold_upper (List.range 65536) (first := 256 * i + 1) (i := j)
    (k := 256 * i + 1 + j) (by omega) hj rfl (by omega)
    (OrderGrid.constant productGrid 8) (z := productGrid) (by rw [OrderGrid.get_constant])
  rw [list_prod_range, sampleFactor_prod] at hu
  exact hu

end
end Goldbach.Linnik
