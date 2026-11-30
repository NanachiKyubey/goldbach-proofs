import Mathlib

/-!
# Cut `L-goldbach-cut-0d38d4cca9a3c3d008b0eb8f`

Arc geometry (no primes): for `n ≥ 2^72` the outer annulus set `D(n)` lies inside `(0,1)`
and is measurable.

`D(n) = (W₁(n) \ M(n)) \ (W₂(n) \ M(n))` where `W₁` are the wide arcs with `q ≤ ⌊n^{1/3}⌋`,
`W₂` the wide arcs with `q ≤ Q(n) = (log₂(n+2))²` (same radius `256·⌊n^{1/3}⌋·Q(n)/(qn)`),
and `M` the major arcs of radius `Q(n)/(qn)`.

Key observations.

* A point of `D(n)` is in `W₁(n)` and outside `W₂(n)`.  If its witness has `q = 1` (or more
  generally `q ≤ Q(n)`), the same fraction is a witness for `W₂(n)` (radius identical, `q ≤ Q`),
  so it is excluded; hence `q ≥ 2` and the reduced numerator satisfies `1 ≤ a ≤ q-1`.
* With `H(n) = 256·⌊n^{1/3}⌋·Q(n) < n` (proved below from `n ≥ 2^72`), the arc radius
  `H(n)/(qn)` is `< 1/q`, so the point lies strictly between `0` and `1`.
* All four arc sets are countable unions of closed intervals, hence measurable; `D(n) \ x7 n`
  is a boolean combination of them.

The only arithmetic input is `256·⌊n^{1/3}⌋₊·(log₂(n+2))² < n` for `n ≥ 2^72`, obtained from
`2^(L-1) ≤ n`, `⌊n^{1/3}⌋₊³ ≤ n < (⌊n^{1/3}⌋₊+1)³` and `4913·L³ ≤ 2^(L-1)` for `L ≥ 72`.
-/

namespace Conjectures.Cuts.Task0d38d4cca9a3c3d008b0eb8f_aux

/-! ### Measurability of a union of arcs -/

lemma measurableSet_arcs (P1 P2 P3 P4 : ℕ → ℕ → Prop) (c r : ℕ → ℕ → ℝ) :
    MeasurableSet {t : ℝ | ∃ q a : ℕ, P1 q a ∧ P2 q a ∧ P3 q a ∧ P4 q a ∧
      |t - c q a| ≤ r q a} := by
  classical
  have hset : {t : ℝ | ∃ q a : ℕ, P1 q a ∧ P2 q a ∧ P3 q a ∧ P4 q a ∧
        |t - c q a| ≤ r q a} =
      ⋃ q : ℕ, ⋃ a : ℕ,
        if P1 q a ∧ P2 q a ∧ P3 q a ∧ P4 q a then
          {t : ℝ | |t - c q a| ≤ r q a} else ∅ := by
    ext t
    constructor
    · rintro ⟨q, a, h1, h2, h3, h4, h⟩
      exact Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨a, by simp [h1, h2, h3, h4, h]⟩⟩
    · intro ht
      obtain ⟨q, hq⟩ := Set.mem_iUnion.mp ht
      obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hq
      by_cases hP : P1 q a ∧ P2 q a ∧ P3 q a ∧ P4 q a
      · simp [hP] at ha
        exact ⟨q, a, hP.1, hP.2.1, hP.2.2.1, hP.2.2.2, ha⟩
      · simp [hP] at ha
  rw [hset]
  refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun a => ?_
  by_cases hP : P1 q a ∧ P2 q a ∧ P3 q a ∧ P4 q a
  · simp only [hP]
    exact (isClosed_le ((continuous_id.sub continuous_const).abs) continuous_const).measurableSet
  · simp only [hP]
    exact MeasurableSet.empty

/-! ### The arithmetic budget -/

lemma cube_pow_two (L : ℕ) (hL : 72 ≤ L) : 4913 * L ^ 3 ≤ 2 ^ (L - 1) := by
  induction L using Nat.strong_induction_on with
  | ind L ih =>
    rcases Nat.eq_or_lt_of_le hL with hL72 | hL72
    · subst hL72
      norm_num
    · obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
      have hL' : 72 ≤ L' := by omega
      have hstep : (L' + 1 : ℝ) ^ 3 ≤ 2 * (L' : ℝ) ^ 3 := by
        have hL'r : (72 : ℝ) ≤ (L' : ℝ) := by exact_mod_cast hL'
        have h1 : (L' : ℝ) ≥ 1 := by linarith
        nlinarith [sq_nonneg (L' : ℝ), mul_le_mul_of_nonneg_right hL'r (sq_nonneg (L' : ℝ))]
      have hIH : 4913 * L' ^ 3 ≤ 2 ^ (L' - 1) := ih L' (by omega) hL'
      have hcast : (4913 : ℝ) * (L' + 1 : ℝ) ^ 3 ≤ 2 * ((4913 : ℝ) * (L' : ℝ) ^ 3) := by
        nlinarith
      have h2 : (2 : ℕ) ^ (L' + 1 - 1) = 2 * 2 ^ (L' - 1) := by
        have : L' + 1 - 1 = L' := by omega
        rw [this]
        rcases Nat.eq_zero_or_pos L' with rfl | hpos
        · omega
        · have : L' = (L' - 1) + 1 := by omega
          conv_lhs => rw [this, Nat.pow_succ]
          ring
      have h2r : (2 : ℝ) ^ (L' + 1 - 1) = 2 * (2 : ℝ) ^ (L' - 1) := by exact_mod_cast h2
      have hIHr : (4913 : ℝ) * (L' : ℝ) ^ 3 ≤ (2 : ℝ) ^ (L' - 1) := by exact_mod_cast hIH
      have hgoal : (4913 : ℝ) * (L' + 1 : ℝ) ^ 3 ≤ (2 : ℝ) ^ (L' + 1 - 1) := by
        rw [h2r]
        linarith
      exact_mod_cast hgoal

lemma budget (n : ℕ) (hn : (2 : ℕ) ^ (72 : ℕ) ≤ n) :
    256 * ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ * Nat.log 2 (n + 2) ^ 2 < n := by
  set L := Nat.log 2 (n + 2)
  set R := ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
  have hn2 : (2 : ℕ) ≤ n := by
    have : (2 : ℕ) ≤ (2 : ℕ) ^ (72 : ℕ) := by norm_num
    omega
  have hL : 72 ≤ L := Nat.le_log_of_pow_le (by norm_num) (le_trans hn (Nat.le_add_right n 2))
  have hpow : 2 ^ L ≤ n + 2 := Nat.pow_log_le_self 2 (by omega)
  have h2L : 2 ^ (L - 1) ≤ n := by
    have hL1 : 1 ≤ L := by omega
    have hsplit : 2 ^ L = 2 * 2 ^ (L - 1) := by
      conv_lhs => rw [show L = (L - 1) + 1 by omega, Nat.pow_succ]
      ring
    omega
  have hcube : 4913 * L ^ 3 ≤ 2 ^ (L - 1) := cube_pow_two L hL
  have hRle : (R : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
  have hRlt : (n : ℝ) ^ (1 / 3 : ℝ) < (R : ℝ) + 1 := by
    have h := Nat.lt_floor_add_one ((n : ℝ) ^ (1 / 3 : ℝ))
    exact_mod_cast h
  have hcube_eq : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = (n : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hR3 : R ^ 3 ≤ n := by
    have h1 : (R : ℝ) ^ 3 ≤ ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hRle 3
    have h2 : (R : ℝ) ^ 3 ≤ (n : ℝ) := by linarith
    exact_mod_cast h2
  have hR3lt : n < (R + 1) ^ 3 := by
    have h1 : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 3 < ((R : ℝ) + 1) ^ 3 :=
      pow_lt_pow_left₀ hRlt (by positivity) (by norm_num)
    have h2 : (n : ℝ) < ((R : ℝ) + 1) ^ 3 := by linarith
    exact_mod_cast h2
  have hRgt : 16 * L < R := by
    by_contra hle
    have hle : R ≤ 16 * L := Nat.le_of_not_lt hle
    have h1 : (R + 1) ^ 3 ≤ (16 * L + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h2 : (16 * L + 1) ^ 3 ≤ (17 * L) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h3 : (17 * L) ^ 3 = 4913 * L ^ 3 := by ring
    omega
  have hR2 : 256 * L ^ 2 < R ^ 2 := by
    have h1 : (16 * L) ^ 2 < R ^ 2 := Nat.pow_lt_pow_left hRgt (by norm_num)
    have h2 : (16 * L) ^ 2 = 256 * L ^ 2 := by ring
    omega
  calc 256 * R * L ^ 2 = R * (256 * L ^ 2) := by ring
    _ < R * R ^ 2 := Nat.mul_lt_mul_of_pos_left hR2 (by omega)
    _ = R ^ 3 := by ring
    _ ≤ n := hR3

end Conjectures.Cuts.Task0d38d4cca9a3c3d008b0eb8f_aux

theorem Conjectures.Cuts.Task0d38d4cca9a3c3d008b0eb8f :
have x1 : ℕ → ℕ := fun (x1 : ℕ) => Nat.log (2 : ℕ) (x1 + (2 : ℕ)) ^ (2 : ℕ); have x2 : ℕ → Set ℝ := fun (x2 : ℕ) => {x3 : ℝ | ∃ (x4 : ℕ) (x5 : ℕ), (1 : ℕ) ≤ x4 ∧ x4 ≤ x1 x2 ∧ x5 ≤ x4 ∧ x5.Coprime x4 ∧ |x3 - (↑x5 : ℝ) / (↑x4 : ℝ)| ≤ (↑(x1 x2) : ℝ) / ((↑x4 : ℝ) * (↑x2 : ℝ))}; have x3 : ℕ → ℕ := fun (x3 : ℕ) => ⌊(↑x3 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x4 : ℕ → Set ℝ := fun (x4 : ℕ) => {x5 : ℝ | ∃ (x6 : ℕ) (x7 : ℕ), (1 : ℕ) ≤ x6 ∧ x6 ≤ x3 x4 ∧ x7 ≤ x6 ∧ x7.Coprime x6 ∧ |x5 - (↑x7 : ℝ) / (↑x6 : ℝ)| ≤ (↑((256 : ℕ) * x3 x4 * x1 x4) : ℝ) / ((↑x6 : ℝ) * (↑x4 : ℝ))}; have x5 : ℕ → Set ℝ := fun (x5 : ℕ) => {x6 : ℝ | ∃ (x7 : ℕ) (x8 : ℕ), (1 : ℕ) ≤ x7 ∧ x7 ≤ x1 x5 ∧ x8 ≤ x7 ∧ x8.Coprime x7 ∧ |x6 - (↑x8 : ℝ) / (↑x7 : ℝ)| ≤ (↑((256 : ℕ) * x3 x5 * x1 x5) : ℝ) / ((↑x7 : ℝ) * (↑x5 : ℝ))}; have x6 : ℕ → Set ℝ := fun (x6 : ℕ) => (x4 x6 \ x2 x6) \ (x5 x6 \ x2 x6); have x7 : ℕ → Set ℝ := fun (x7 : ℕ) => {x8 : ℝ | ∃ (x9 : ℕ) (x10 : ℕ), (1 : ℕ) ≤ x9 ∧ x9 ≤ x3 x7 ∧ x10 ≤ x9 ∧ x10.Coprime x9 ∧ |x8 - (↑x10 : ℝ) / (↑x9 : ℝ)| ≤ (↑(x1 x7) : ℝ) * (↑x7 : ℝ) ^ (1 / 6 : ℝ) / ((↑x9 : ℝ) * (↑x7 : ℝ))}; ∀ (x8 : ℕ), (2 : ℕ) ^ (72 : ℕ) ≤ x8 → x6 x8 \ x7 x8 ⊆ Set.Ioo (0 : ℝ) (1 : ℝ) ∧ MeasurableSet (x6 x8 \ x7 x8) := by
  intro x1 x2 x3 x4 x5 x6 x7 n hn
  have hmeas : MeasurableSet (x6 n \ x7 n) := by
    have h2 : MeasurableSet (x2 n) :=
      Conjectures.Cuts.Task0d38d4cca9a3c3d008b0eb8f_aux.measurableSet_arcs
        (fun q _ : ℕ => 1 ≤ q) (fun q _ => q ≤ x1 n) (fun q a => a ≤ q) (fun q a => a.Coprime q)
        (fun q a => (a : ℝ) / (q : ℝ))
        (fun q _ => (x1 n : ℝ) / ((q : ℝ) * (n : ℝ)))
    have h4 : MeasurableSet (x4 n) :=
      Conjectures.Cuts.Task0d38d4cca9a3c3d008b0eb8f_aux.measurableSet_arcs
        (fun q _ : ℕ => 1 ≤ q) (fun q _ => q ≤ x3 n) (fun q a => a ≤ q) (fun q a => a.Coprime q)
        (fun q a => (a : ℝ) / (q : ℝ))
        (fun q _ => (((256 : ℕ) * x3 n * x1 n : ℕ) : ℝ) / ((q : ℝ) * (n : ℝ)))
    have h5 : MeasurableSet (x5 n) :=
      Conjectures.Cuts.Task0d38d4cca9a3c3d008b0eb8f_aux.measurableSet_arcs
        (fun q _ : ℕ => 1 ≤ q) (fun q _ => q ≤ x1 n) (fun q a => a ≤ q) (fun q a => a.Coprime q)
        (fun q a => (a : ℝ) / (q : ℝ))
        (fun q _ => (((256 : ℕ) * x3 n * x1 n : ℕ) : ℝ) / ((q : ℝ) * (n : ℝ)))
    have h7 : MeasurableSet (x7 n) :=
      Conjectures.Cuts.Task0d38d4cca9a3c3d008b0eb8f_aux.measurableSet_arcs
        (fun q _ : ℕ => 1 ≤ q) (fun q _ => q ≤ x3 n) (fun q a => a ≤ q) (fun q a => a.Coprime q)
        (fun q a => (a : ℝ) / (q : ℝ))
        (fun q _ => (x1 n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) / ((q : ℝ) * (n : ℝ)))
    exact ((h4.diff h2).diff (h5.diff h2)).diff h7
  refine ⟨?_, hmeas⟩
  intro t ht
  obtain ⟨h6, _⟩ := ht
  obtain ⟨h4x2, ht5x⟩ := h6
  obtain ⟨ht4, ht2⟩ := h4x2
  have ht5 : t ∉ x5 n := fun h => ht5x (Set.mem_sdiff_of_mem h ht2)
  have ht4' : ∃ q a : ℕ, 1 ≤ q ∧ q ≤ x3 n ∧ a ≤ q ∧ a.Coprime q ∧
      |t - (a : ℝ) / (q : ℝ)| ≤ (((256 : ℕ) * x3 n * x1 n : ℕ) : ℝ) / ((q : ℝ) * (n : ℝ)) :=
    ht4
  obtain ⟨q, a, hq1, hqR, ha, hcop, hbd⟩ := ht4'
  have hQ1 : 1 ≤ x1 n := by
    have hL : 72 ≤ Nat.log 2 (n + 2) :=
      Nat.le_log_of_pow_le (by norm_num) (le_trans hn (Nat.le_add_right n 2))
    have h1 : 1 ≤ Nat.log 2 (n + 2) := by omega
    dsimp [x1]
    nlinarith
  by_cases hq : q = 1
  · exfalso
    apply ht5
    show ∃ q a : ℕ, 1 ≤ q ∧ q ≤ x1 n ∧ a ≤ q ∧ a.Coprime q ∧
      |t - (a : ℝ) / (q : ℝ)| ≤ (((256 : ℕ) * x3 n * x1 n : ℕ) : ℝ) / ((q : ℝ) * (n : ℝ))
    subst hq
    exact ⟨1, a, by norm_num, hQ1, ha, hcop, hbd⟩
  · have hq2 : 2 ≤ q := by omega
    have hgcd : Nat.gcd a q = 1 := hcop.gcd_eq_one
    have ha1 : 1 ≤ a := by
      rcases Nat.eq_zero_or_pos a with rfl | h
      · rw [Nat.gcd_zero_left] at hgcd
        omega
      · exact h
    have halt : a < q := by
      rcases Nat.lt_or_eq_of_le ha with h | rfl
      · exact h
      · rw [Nat.gcd_self] at hgcd
        omega
    have hbud : ((256 : ℕ) * x3 n * x1 n) < n :=
      Conjectures.Cuts.Task0d38d4cca9a3c3d008b0eb8f_aux.budget n hn
    have hH : (((256 : ℕ) * x3 n * x1 n : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast hbud
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hqnp : (0 : ℝ) < (q : ℝ) * (n : ℝ) := mul_pos hqpos hnpos
    have hsmall : (((256 : ℕ) * x3 n * x1 n : ℕ) : ℝ) / ((q : ℝ) * (n : ℝ)) < 1 / (q : ℝ) := by
      rw [div_lt_div_iff₀ hqnp hqpos]
      nlinarith
    obtain ⟨hb1, hb2⟩ := abs_le.mp hbd
    have hlo : (1 : ℝ) / (q : ℝ) ≤ (a : ℝ) / (q : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast ha1) (le_of_lt hqpos)
    have hhi : (a : ℝ) / (q : ℝ) ≤ ((q : ℝ) - 1) / (q : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast (by omega : a ≤ q - 1)) (le_of_lt hqpos)
    have hsum : ((q : ℝ) - 1) / (q : ℝ) + 1 / (q : ℝ) = 1 := by
      field_simp
      ring
    rw [Set.mem_Ioo]
    refine ⟨by linarith, by linarith⟩
