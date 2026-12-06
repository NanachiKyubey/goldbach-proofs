import Goldbach.DoubleSieve3ProfileMassOrbit

/-! # Double sieve 3 · A2m: the weight of a cell list and `ds3ASym`

`gLk τ k b = r(b) · IH_k(524 - Σb) · ds3ASym k b`; it is symmetric, nonnegative on lists of cells
`≥ 68`, supported on the overshoot lists, and `ds3RMassK` is its box sum (`rmass_eq`).
`ds3ASym k (c₁, …, c_k) = (1/∏cᵢ)(1 - (σ/k) Σ aᵢ)`, `Σ aᵢ = e₁(y) - e₂(y)` (`asym5_fn`, `asym2_fn`). -/

namespace Goldbach

open Finset
open scoped Classical

noncomputable section

namespace Ds3Am

/-- Weight of a cell list. -/
def gLk (τ : DSTable) (k : ℕ) (b : List ℕ) : ℝ :=
  (ds3RNum τ k b : ℝ) / 100000000 * ds3IH k (524 - b.sum) * ds3ASym k b

lemma esym_zero (l : List ℕ) : ds3Esym l 0 = 1 := by cases l <;> rfl

lemma esym_perm {l l' : List ℕ} (h : l.Perm l') : ∀ j, ds3Esym l j = ds3Esym l' j := by
  induction h with
  | nil => exact fun _ => rfl
  | cons a _ ih =>
    intro j
    cases j with
    | zero => rw [esym_zero, esym_zero]
    | succ j => simp only [ds3Esym, ih]
  | swap a b l =>
    intro j
    cases j with
    | zero => rw [esym_zero, esym_zero]
    | succ j =>
      cases j with
      | zero => simp only [ds3Esym, esym_zero]; ring
      | succ j => simp only [ds3Esym]; ring
  | trans _ _ ih1 ih2 => exact fun j => (ih1 j).trans (ih2 j)

lemma asym_perm (k : ℕ) {b b' : List ℕ} (h : b.Perm b') : ds3ASym k b = ds3ASym k b' := by
  have hm : (b.map (· + 1)).Perm (b'.map (· + 1)) := h.map _
  unfold ds3ASym
  simp only [esym_perm hm, h.sum_eq, h.prod_eq, hm.prod_eq]

lemma ds3RNum_perm (τ : DSTable) (k : ℕ) {c c' : List ℕ} (h : c.Perm c') :
    ds3RNum τ k c = ds3RNum τ k c' := by
  have hs : c.insertionSort (· ≤ ·) = c'.insertionSort (· ≤ ·) :=
    List.Perm.eq_of_sortedLE List.sortedLE_insertionSort List.sortedLE_insertionSort
      (((List.perm_insertionSort (· ≤ ·) c).trans h).trans
        (List.perm_insertionSort (· ≤ ·) c').symm)
  unfold ds3RNum
  simp only [hs]

lemma gLk_perm (τ : DSTable) (k : ℕ) (b b' : List ℕ) (h : b.Perm b') :
    gLk τ k b = gLk τ k b' := by
  unfold gLk
  rw [ds3RNum_perm τ k h, h.sum_eq, asym_perm k h]

/-- Support of the overshoot numerator. -/
lemma ds3RNum_supp {τ : DSTable} {k : ℕ} {b : List ℕ} (h : ds3RNum τ k b ≠ 0) :
    b.length = k ∧ b.sum < 524 ∧ 524 < b.sum + k := by
  unfold ds3RNum at h
  dsimp only at h
  have hp : (b.insertionSort (· ≤ ·)).Perm b := List.perm_insertionSort _ _
  split_ifs at h with hc
  · rw [hp.length_eq, hp.sum_eq] at hc
    exact hc
  · exact absurd rfl h

lemma gLk_supp {τ : DSTable} {k : ℕ} {b : List ℕ} (h : gLk τ k b ≠ 0) :
    524 + 1 - k ≤ b.sum ∧ b.sum ≤ 523 := by
  have hR : ds3RNum τ k b ≠ 0 := by
    intro h0
    apply h
    unfold gLk; rw [h0]; simp
  obtain ⟨-, h1, h2⟩ := ds3RNum_supp hR
  omega

lemma ds3IH_nonneg (k σ : ℕ) : 0 ≤ ds3IH k σ := by
  unfold ds3IH
  split_ifs
  · norm_num
  · norm_num
  · exact DsA1.dsIH5_nonneg σ

/-- A list of length `k` as a tuple. -/
lemma exists_tuple {k : ℕ} {b : List ℕ} (hb : b.length = k) (hlo : ∀ v ∈ b, 68 ≤ v) :
    ∃ c : Fin k → ℕ, List.ofFn c = b ∧ ∀ i, 68 ≤ c i := by
  refine ⟨List.Vector.get (vbk b hb), ?_, fun i => hlo _ (List.Vector.get_mem i (vbk b hb))⟩
  have := List.Vector.toList_ofFn (List.Vector.get (vbk b hb))
  rw [List.Vector.ofFn_get] at this
  exact this.symm

lemma ofFn_five (c : Fin 5 → ℕ) : List.ofFn c = [c 0, c 1, c 2, c 3, c 4] := by
  simp [List.ofFn_succ]

lemma ofFn_two (c : Fin 2 → ℕ) : List.ofFn c = [c 0, c 1] := by
  simp [List.ofFn_succ]

lemma asym5_explicit {c0 c1 c2 c3 c4 : ℕ} (h0 : 68 ≤ c0) (h1 : 68 ≤ c1) (h2 : 68 ≤ c2)
    (h3 : 68 ≤ c3) (h4 : 68 ≤ c4) :
    ds3ASym 5 [c0, c1, c2, c3, c4] = 1 / ((c0 : ℝ) * c1 * c2 * c3 * c4) *
      (1 - ((ds3H - [c0, c1, c2, c3, c4].sum : ℕ) : ℝ) / 5 *
        (yv c0 * (1 - (yv c0 + yv c1 + yv c2 + yv c3 + yv c4 - yv c0) / 2) +
        yv c1 * (1 - (yv c0 + yv c1 + yv c2 + yv c3 + yv c4 - yv c1) / 2) +
        yv c2 * (1 - (yv c0 + yv c1 + yv c2 + yv c3 + yv c4 - yv c2) / 2) +
        yv c3 * (1 - (yv c0 + yv c1 + yv c2 + yv c3 + yv c4 - yv c3) / 2) +
        yv c4 * (1 - (yv c0 + yv c1 + yv c2 + yv c3 + yv c4 - yv c4) / 2))) := by
  have p0 : (0 : ℝ) < c0 := by exact_mod_cast (by omega : 0 < c0)
  have p1 : (0 : ℝ) < c1 := by exact_mod_cast (by omega : 0 < c1)
  have p2 : (0 : ℝ) < c2 := by exact_mod_cast (by omega : 0 < c2)
  have p3 : (0 : ℝ) < c3 := by exact_mod_cast (by omega : 0 < c3)
  have p4 : (0 : ℝ) < c4 := by exact_mod_cast (by omega : 0 < c4)
  unfold ds3ASym
  dsimp only
  generalize ((ds3H - [c0, c1, c2, c3, c4].sum : ℕ) : ℝ) = σ
  simp only [ds3Esym, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, yv]
  push_cast
  field_simp
  ring

lemma asym2_explicit {c0 c1 : ℕ} (h0 : 68 ≤ c0) (h1 : 68 ≤ c1) :
    ds3ASym 2 [c0, c1] = 1 / ((c0 : ℝ) * c1) *
      (1 - ((ds3H - [c0, c1].sum : ℕ) : ℝ) / 2 *
        (yv c0 * (1 - (yv c0 + yv c1 - yv c0) / 2) +
        yv c1 * (1 - (yv c0 + yv c1 - yv c1) / 2))) := by
  have p0 : (0 : ℝ) < c0 := by exact_mod_cast (by omega : 0 < c0)
  have p1 : (0 : ℝ) < c1 := by exact_mod_cast (by omega : 0 < c1)
  unfold ds3ASym
  dsimp only
  generalize ((ds3H - [c0, c1].sum : ℕ) : ℝ) = σ
  simp only [Nat.reduceSub, ds3Esym, esym_zero, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, yv]
  push_cast
  field_simp
  ring

/-- `ds3ASym` on a five-tuple: `(1/∏c)(1 - (σ/5) Σ aᵢ)`. -/
lemma asym5_fn {c : Fin 5 → ℕ} (hc : ∀ i, 68 ≤ c i) :
    ds3ASym 5 (List.ofFn c) = 1 / (∏ i, (c i : ℝ)) *
      (1 - ((524 - (List.ofFn c).sum : ℕ) : ℝ) / 5 * ∑ i, av c i) := by
  rw [ofFn_five, asym5_explicit (hc 0) (hc 1) (hc 2) (hc 3) (hc 4), Fin.prod_univ_five]
  simp only [av, Fin.sum_univ_five]
  rfl

lemma asym2_fn {c : Fin 2 → ℕ} (hc : ∀ i, 68 ≤ c i) :
    ds3ASym 2 (List.ofFn c) = 1 / (∏ i, (c i : ℝ)) *
      (1 - ((524 - (List.ofFn c).sum : ℕ) : ℝ) / 2 * ∑ i, av c i) := by
  rw [ofFn_two, asym2_explicit (hc 0) (hc 1), Fin.prod_univ_two]
  simp only [av, Fin.sum_univ_two]
  rfl

/-- Nonnegativity from the tuple form of `ds3ASym`. -/
lemma gLk_nonneg_of {τ : DSTable} {k : ℕ} (hk : k ≤ 69) (hk0 : 0 < k)
    (hasym : ∀ c : Fin k → ℕ, (∀ i, 68 ≤ c i) → ds3ASym k (List.ofFn c) =
      1 / (∏ i, (c i : ℝ)) * (1 - ((524 - (List.ofFn c).sum : ℕ) : ℝ) / k * ∑ i, av c i))
    (b : List ℕ) (hb : b.length = k) (hlo : ∀ v ∈ b, 68 ≤ v) : 0 ≤ gLk τ k b := by
  obtain ⟨c, rfl, hc⟩ := exists_tuple hb hlo
  unfold gLk
  by_cases hR : ds3RNum τ k (List.ofFn c) = 0
  · rw [hR]; simp
  obtain ⟨-, h1, h2⟩ := ds3RNum_supp hR
  have hR0 : (0 : ℝ) ≤ (ds3RNum τ k (List.ofFn c) : ℝ) / 100000000 := rnum_div_nonneg τ k _
  refine mul_nonneg (mul_nonneg hR0 (ds3IH_nonneg _ _)) ?_
  rw [hasym c hc]
  have hs := av_sum_le hk hc
  have hσ : ((524 - (List.ofFn c).sum : ℕ) : ℝ) ≤ k := by
    have : 524 - (List.ofFn c).sum ≤ k := by omega
    exact_mod_cast this
  have hσ0 : (0 : ℝ) ≤ ((524 - (List.ofFn c).sum : ℕ) : ℝ) := Nat.cast_nonneg _
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
  have hq : ((524 - (List.ofFn c).sum : ℕ) : ℝ) / k ≤ 1 := by
    rw [div_le_one hkR]; exact hσ
  have hq0 : 0 ≤ ((524 - (List.ofFn c).sum : ℕ) : ℝ) / k := div_nonneg hσ0 hkR.le
  have hprod : (0 : ℝ) ≤ ∏ i, (c i : ℝ) := Finset.prod_nonneg fun i _ => Nat.cast_nonneg _
  refine mul_nonneg (by positivity) ?_
  nlinarith [mul_le_mul hq hs.2 hs.1 zero_le_one]

lemma gL5_nonneg (τ : DSTable) (b : List ℕ) (hb : b.length = 5) (hlo : ∀ v ∈ b, 68 ≤ v) :
    0 ≤ gLk τ 5 b :=
  gLk_nonneg_of (by norm_num) (by norm_num) (fun c hc => by
    rw [asym5_fn hc]; norm_num) b hb hlo

lemma gL2_nonneg (τ : DSTable) (b : List ℕ) (hb : b.length = 2) (hlo : ∀ v ∈ b, 68 ≤ v) :
    0 ≤ gLk τ 2 b :=
  gLk_nonneg_of (by norm_num) (by norm_num) (fun c hc => by
    rw [asym2_fn hc]; norm_num) b hb hlo

/-- `ds3RMassK` as a box sum of `gLk`. -/
lemma rmass_eq (τ : DSTable) (k : ℕ) :
    ((ds3OverBoxes k).map fun b => 524 / (k.factorial : ℝ) *
      ((k.factorial : ℝ) / (dsSym b : ℝ) * gLk τ k b)).sum = ds3RMassK τ k := by
  unfold ds3RMassK gLk
  congr 1
  refine List.map_congr_left fun b _ => ?_
  have hk : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hs := (dsSym_pos b).ne'
  have hQ : ((ds3Q : ℕ) : ℝ) = 100000000 := by norm_num [ds3Q]
  have hH : ((ds3H : ℕ) : ℝ) = 524 := by norm_num [ds3H]
  rw [hQ, hH]
  show _ = _ / _ * (524 * ds3IH k (524 - b.sum)) * _ / _
  field_simp

end Ds3Am

end

end Goldbach
