import Goldbach.DoubleSieve4Defs

/-! # Double sieve 4 · V2: labels of the overshoot weight (grid `641`)

Parametrized copy of `DoubleSieveVarianceLabels` (`300 → 641`, `600 → 1282`, `dsTheta → ds4Theta`).
A label is `2 · (cell relative to X) + (thin bit)`. The reals with a given label `k` in `[Z, x)` form
the interval `[cut X k, cut X (k+1))`, where the cut points `cut X 0 = Z ≤ cut X 1 ≤ … ≤ cut X 1282 = x`
are the cell boundaries `x^{j/641}` and the thin-band boundaries `x^{(j+1)/641}/4`, clipped to
`[Z, x]`. `ds4Psi τ X 5` and `ds4Psi τ X 2` are functions `Psi5`, `Psi2` of the labels. -/

namespace Goldbach.Ds4V

open Finset
open scoped Classical

noncomputable section

/-- The roughness cutoff as a real number. -/
def zR (X : ℕ) : ℝ := (sr2Z X ds4Theta : ℝ)

/-- Cell boundary `x^{j/641}`. -/
def cellEdge (X j : ℕ) : ℝ := x X ^ ((j : ℝ) / 641)

/-- Raw cut points: cell boundaries at even indices, thin-band boundaries at odd indices. -/
def rawCut (X k : ℕ) : ℝ :=
  if k % 2 = 0 then cellEdge X (k / 2)
  else max (cellEdge X (k / 2)) (cellEdge X (k / 2 + 1) / 4)

/-- Cut points clipped to `[Z, x]`. -/
def cut (X k : ℕ) : ℝ := max (zR X) (min (rawCut X k) (x X))

/-- Label of a real: twice the cell plus the thin bit. -/
def lab (X : ℕ) (t : ℝ) : ℕ := 2 * ds4CellX X t + (if ds4Thin X t then 1 else 0)

/-- `ds4Psi · · 5` as a function of five labels. -/
def Psi5 (τ : DSTable) (k₁ k₂ k₃ k₄ k₅ : ℕ) : ℝ :=
  (ds4RNum τ 5 [k₁ / 2, k₂ / 2, k₃ / 2, k₄ / 2, k₅ / 2] : ℝ) / 100000000 +
    ds4RMax * ((k₁ % 2 + k₂ % 2 + k₃ % 2 + k₄ % 2 + k₅ % 2 : ℕ) : ℝ)

/-- `ds4Psi · · 2` as a function of two labels. -/
def Psi2 (τ : DSTable) (k₁ k₂ : ℕ) : ℝ :=
  (ds4RNum τ 2 [k₁ / 2, k₂ / 2] : ℝ) / 100000000 + ds4RMax * ((k₁ % 2 + k₂ % 2 : ℕ) : ℝ)

lemma lab_div (X : ℕ) (t : ℝ) : lab X t / 2 = ds4CellX X t := by
  unfold lab
  split_ifs <;> omega

lemma lab_mod (X : ℕ) (t : ℝ) : lab X t % 2 = if ds4Thin X t then 1 else 0 := by
  unfold lab
  split_ifs <;> omega

lemma ds4Psi_eq5 (τ : DSTable) (X : ℕ) (t₁ t₂ t₃ t₄ t₅ : ℝ) :
    ds4Psi τ X 5 [t₁, t₂, t₃, t₄, t₅] =
      Psi5 τ (lab X t₁) (lab X t₂) (lab X t₃) (lab X t₄) (lab X t₅) := by
  unfold ds4Psi Psi5
  simp only [lab_div, lab_mod, List.map_cons, List.map_nil, List.countP_cons, List.countP_nil,
    decide_eq_true_eq, zero_add]
  congr 3
  ring

lemma ds4Psi_eq2 (τ : DSTable) (X : ℕ) (t₁ t₂ : ℝ) :
    ds4Psi τ X 2 [t₁, t₂] = Psi2 τ (lab X t₁) (lab X t₂) := by
  unfold ds4Psi Psi2
  simp only [lab_div, lab_mod, List.map_cons, List.map_nil, List.countP_cons, List.countP_nil,
    decide_eq_true_eq, zero_add]
  rw [Nat.add_comm (if ds4Thin X t₂ then 1 else 0)]

/-! ### Cells as intervals -/

lemma cellEdge_pos {X : ℕ} (hx : 0 < x X) (j : ℕ) : 0 < cellEdge X j :=
  Real.rpow_pos_of_pos hx _

lemma cellEdge_mono {X : ℕ} (hx : 1 ≤ x X) : Monotone (cellEdge X) := by
  intro i j hij
  unfold cellEdge
  apply Real.rpow_le_rpow_of_exponent_le hx
  have : (i : ℝ) ≤ j := by exact_mod_cast hij
  linarith

lemma cellEdge_zero (X : ℕ) : cellEdge X 0 = 1 := by
  unfold cellEdge
  simp

lemma cellEdge_641 (X : ℕ) : cellEdge X 641 = x X := by
  unfold cellEdge
  norm_num

lemma cellEdge_le_iff {X : ℕ} (hx : 1 < x X) {t : ℝ} (ht : 0 < t) (j : ℕ) :
    cellEdge X j ≤ t ↔ (j : ℝ) * Real.log (x X) ≤ 641 * Real.log t := by
  have hx0 : 0 < x X := by linarith
  unfold cellEdge
  rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos hx0 _) ht, Real.log_rpow hx0]
  constructor <;> intro h <;> linarith

lemma lt_cellEdge_iff {X : ℕ} (hx : 1 < x X) {t : ℝ} (ht : 0 < t) (j : ℕ) :
    t < cellEdge X j ↔ 641 * Real.log t < (j : ℝ) * Real.log (x X) := by
  rw [← not_le, cellEdge_le_iff hx ht, not_le]

lemma cell_iff {X : ℕ} (hx : 1 < x X) {t : ℝ} (ht : 1 ≤ t) (j : ℕ) :
    ds4CellX X t = j ↔ cellEdge X j ≤ t ∧ t < cellEdge X (j + 1) := by
  have hl : 0 < Real.log (x X) := Real.log_pos hx
  have ht0 : 0 < t := by linarith
  have hlt : 0 ≤ Real.log t := Real.log_nonneg ht
  rw [cellEdge_le_iff hx ht0, lt_cellEdge_iff hx ht0]
  unfold ds4CellX
  rw [Nat.floor_eq_iff (by positivity), le_div_iff₀ hl, div_lt_iff₀ hl]
  push_cast
  rfl

lemma thin_iff {X : ℕ} {t : ℝ} {j : ℕ} (hj : ds4CellX X t = j) :
    ds4Thin X t ↔ cellEdge X (j + 1) ≤ 4 * t := by
  unfold ds4Thin cellEdge
  rw [hj]
  push_cast
  rfl

lemma rawCut_even (X j : ℕ) : rawCut X (2 * j) = cellEdge X j := by
  unfold rawCut
  rw [if_pos (by omega)]
  congr 1
  omega

lemma rawCut_odd (X j : ℕ) :
    rawCut X (2 * j + 1) = max (cellEdge X j) (cellEdge X (j + 1) / 4) := by
  unfold rawCut
  rw [if_neg (by omega)]
  have : (2 * j + 1) / 2 = j := by omega
  rw [this]

lemma rawCut_mono {X : ℕ} (hx : 1 ≤ x X) : Monotone (rawCut X) := by
  have hx0 : 0 < x X := by linarith
  apply monotone_nat_of_le_succ
  intro k
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
  · rw [rawCut_even, rawCut_odd]
    exact le_max_left _ _
  · rw [rawCut_odd, show 2 * j + 1 + 1 = 2 * (j + 1) by ring, rawCut_even]
    refine max_le (cellEdge_mono hx (Nat.le_succ j)) ?_
    have := cellEdge_pos hx0 (j + 1)
    linarith

/-- The label of `t ≥ 1` is `k` iff `t` lies between the raw cut points `k` and `k + 1`. -/
lemma lab_iff_raw {X : ℕ} (hx : 1 < x X) {t : ℝ} (ht : 1 ≤ t) (k : ℕ) :
    lab X t = k ↔ rawCut X k ≤ t ∧ t < rawCut X (k + 1) := by
  have hx0 : 0 < x X := by linarith
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
  · rw [rawCut_even, rawCut_odd]
    constructor
    · intro h
      have hc : ds4CellX X t = j := by
        have := lab_div X t
        rw [h] at this
        omega
      have hth : ¬ ds4Thin X t := by
        intro hthin
        have := lab_mod X t
        rw [h, if_pos hthin] at this
        omega
      obtain ⟨h1, h2⟩ := (cell_iff hx ht j).mp hc
      rw [thin_iff hc, not_le] at hth
      exact ⟨h1, lt_max_of_lt_right (by linarith)⟩
    · rintro ⟨h1, h2⟩
      have h3 : t < cellEdge X (j + 1) / 4 := by
        rcases lt_max_iff.mp h2 with h | h
        · exact absurd h (not_lt.mpr h1)
        · exact h
      have hpos := cellEdge_pos hx0 (j + 1)
      have hc : ds4CellX X t = j := (cell_iff hx ht j).mpr ⟨h1, by linarith⟩
      have hth : ¬ ds4Thin X t := by
        rw [thin_iff hc, not_le]
        linarith
      unfold lab
      rw [hc, if_neg hth]
      exact Nat.add_zero _
  · rw [rawCut_odd, show 2 * j + 1 + 1 = 2 * (j + 1) by ring, rawCut_even]
    constructor
    · intro h
      have hc : ds4CellX X t = j := by
        have := lab_div X t
        rw [h] at this
        omega
      have hth : ds4Thin X t := by
        by_contra hthin
        have := lab_mod X t
        rw [h, if_neg hthin] at this
        omega
      obtain ⟨h1, h2⟩ := (cell_iff hx ht j).mp hc
      rw [thin_iff hc] at hth
      exact ⟨max_le h1 (by linarith), h2⟩
    · rintro ⟨h1, h2⟩
      have h3 := (max_le_iff.mp h1).1
      have h4 := (max_le_iff.mp h1).2
      have hc : ds4CellX X t = j := (cell_iff hx ht j).mpr ⟨h3, h2⟩
      have hth : ds4Thin X t := by
        rw [thin_iff hc]
        linarith
      unfold lab
      rw [hc, if_pos hth]

/-! ### The clipped cut points -/

lemma cut_mono {X : ℕ} (hx : 1 ≤ x X) : Monotone (cut X) := fun _ _ h =>
  max_le_max le_rfl (min_le_min (rawCut_mono hx h) le_rfl)

lemma zR_le_cut (X k : ℕ) : zR X ≤ cut X k := le_max_left _ _

lemma cut_le_x {X : ℕ} (hZx : zR X ≤ x X) (k : ℕ) : cut X k ≤ x X :=
  max_le hZx (min_le_right _ _)

lemma cut_zero {X : ℕ} (hx : 1 ≤ x X) (hZ : 1 ≤ zR X) : cut X 0 = zR X := by
  unfold cut
  have : rawCut X 0 = 1 := by
    have := rawCut_even X 0
    rw [cellEdge_zero] at this
    simpa using this
  rw [this, min_eq_left hx, max_eq_left hZ]

lemma rawCut_1282 (X : ℕ) : rawCut X 1282 = x X := by
  have := rawCut_even X 641
  rw [cellEdge_641] at this
  simpa using this

lemma cut_1282 {X : ℕ} (hZx : zR X ≤ x X) : cut X 1282 = x X := by
  unfold cut
  have : rawCut X 1282 = x X := rawCut_1282 X
  rw [this, min_self, max_eq_right hZx]

/-- The reals of `[Z, x)` with label `k` are exactly those of `[cut X k, cut X (k+1))`. -/
lemma label_spec {X : ℕ} (hx : 1 < x X) (hZ : 1 ≤ zR X) (hZx : zR X ≤ x X) (k : ℕ) (t : ℝ) :
    (cut X k ≤ t ∧ t < cut X (k + 1)) ↔ (zR X ≤ t ∧ t < x X ∧ lab X t = k) := by
  constructor
  · rintro ⟨h1, h2⟩
    have hZt : zR X ≤ t := (zR_le_cut X k).trans h1
    have htx : t < x X := h2.trans_le (cut_le_x hZx _)
    have hr1 : rawCut X k ≤ t := by
      have : min (rawCut X k) (x X) ≤ t := (le_max_right _ _).trans h1
      rcases min_le_iff.mp this with h | h
      · exact h
      · exact absurd htx (not_lt.mpr h)
    have hr2 : t < rawCut X (k + 1) := by
      unfold cut at h2
      rcases lt_max_iff.mp h2 with h | h
      · exact absurd h (not_lt.mpr hZt)
      · exact (lt_min_iff.mp h).1
    exact ⟨hZt, htx, (lab_iff_raw hx (hZ.trans hZt) k).mpr ⟨hr1, hr2⟩⟩
  · rintro ⟨hZt, htx, hl⟩
    obtain ⟨hr1, hr2⟩ := (lab_iff_raw hx (hZ.trans hZt) k).mp hl
    refine ⟨max_le hZt ((min_le_left _ _).trans hr1), ?_⟩
    exact lt_of_lt_of_le (lt_min hr2 htx) (le_max_right _ _)

lemma lab_lt_1282 {X : ℕ} (hx : 1 < x X) {t : ℝ} (ht : 1 ≤ t) (htx : t < x X) : lab X t < 1282 := by
  by_contra hge
  have hge' : 1282 ≤ lab X t := not_lt.mp hge
  obtain ⟨hr1, -⟩ := (lab_iff_raw hx ht (lab X t)).mp rfl
  have h672 : rawCut X 1282 = x X := rawCut_1282 X
  have := rawCut_mono hx.le hge'
  linarith

/-! ### Basic facts about the cutoff -/

lemma zR_facts {X : ℕ} (hX : 3 ≤ X) : 2 ≤ zR X ∧ zR X ≤ x X ∧ 1 < x X := by
  have hx : (3 : ℝ) ≤ x X := by unfold x; exact_mod_cast hX
  have hx1 : 1 < x X := by linarith
  have hv1 : 1 < x X ^ ds4Theta := Real.one_lt_rpow hx1 (by norm_num [ds4Theta])
  have hvx : x X ^ ds4Theta ≤ x X := by
    calc x X ^ ds4Theta ≤ x X ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num [ds4Theta])
      _ = x X := Real.rpow_one _
  refine ⟨?_, ?_, hx1⟩
  · have : 1 < sr2Z X ds4Theta := Nat.lt_ceil.mpr (by exact_mod_cast hv1)
    unfold zR
    exact_mod_cast this
  · unfold zR sr2Z
    have : ⌈x X ^ ds4Theta⌉₊ ≤ X := Nat.ceil_le.mpr (by simpa [x] using hvx)
    unfold x
    exact_mod_cast this

lemma one_lt_cut {X : ℕ} (hX : 3 ≤ X) (k : ℕ) : 1 < cut X k := by
  have := (zR_facts hX).1
  have := zR_le_cut X k
  linarith

/-- For `X ≥ 4^8` the roughness cutoff is at least `5`. -/
lemma five_le_Z {X : ℕ} (hX : 65536 ≤ X) : 5 ≤ sr2Z X ds4Theta := by
  have hx : (65536 : ℝ) ≤ x X := by unfold x; exact_mod_cast hX
  have h1 : (65536 : ℝ) ^ ds4Theta ≤ x X ^ ds4Theta :=
    Real.rpow_le_rpow (by norm_num) hx (by norm_num [ds4Theta])
  have h2 : (4 : ℝ) < (65536 : ℝ) ^ ds4Theta := by
    have e : (65536 : ℝ) = (4 : ℝ) ^ (8 : ℝ) := by norm_num
    rw [e, ← Real.rpow_mul (by norm_num)]
    calc (4 : ℝ) = (4 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 4).symm
      _ < (4 : ℝ) ^ ((8 : ℝ) * ds4Theta) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num [ds4Theta])
  have h3 : (4 : ℝ) < x X ^ ds4Theta := lt_of_lt_of_le h2 h1
  unfold sr2Z
  have : 4 < ⌈x X ^ ds4Theta⌉₊ := Nat.lt_ceil.mpr (by exact_mod_cast h3)
  omega

end

end Goldbach.Ds4V
