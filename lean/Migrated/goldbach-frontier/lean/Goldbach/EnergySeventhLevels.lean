import Goldbach.EnergySeventhOffset
import Batteries.Tactic.OpenPrivate

/-!
# Level counts and level energy with the `2k`-th moment

`sr_level_count` and `sr_level_energy` with `η²` replaced by `η^(2k)` and `m` by the effective size
`M_k = m^(2k) / E_k`. The rounding of the rational centres to the grid is that of
`SieveRangeLevelsAuxCount`; the count of the offsets uses (LS) for the `2k`-th moment
(`offset_l2_k`).
-/

namespace Goldbach

open Finset
open scoped Classical

namespace EnergySeventh

open EnergyK
open SieveRangeLevels (P_pos L_pos eta_pos q_le_height arc_height)

noncomputable section

open private arcShift gridCentre gridOffset grid_offset_bounds offset_height offsetFractions
  from Goldbach.SieveRangeLevelsAuxCount

open private levelIndices levelIndex level_index_mem level_indices_card_le
  from Goldbach.SieveRangeLevels

private lemma offset_fractions_bound7 {X Q' k : ℕ} {A : Finset ℕ} {Dk : ℝ} (hQ : 1 ≤ Q')
    (hA : A ⊆ Icc X (Y X)) (hη : 0 < srEta X)
    (hDk : ∀ n : ℕ, 1 ≤ n → n ≤ k * X → (n.divisors.card : ℝ) ≤ Dk) (hDk0 : 0 ≤ Dk) (u : ℤ) :
    ((offsetFractions X Q' A u).card : ℝ) * (srEta X * m A / 2) ^ (2 * k) ≤
      2 * (Q' : ℝ) ^ 2 * (energy k A : ℝ) + 2 * Q' * m A ^ (2 * k) * Dk := by
  let height (q c : ℕ) := ‖srAhat A ((c : ℝ) / q + (u : ℝ) / P X)‖
  let good (q : ℕ) := (range q).filter fun c => srEta X * m A / 2 ≤ height q c
  calc
    _ = ∑ q ∈ J_N Q', ∑ _c ∈ good q, (srEta X * m A / 2) ^ (2 * k) := by
      change (((J_N Q').sigma good).card : ℝ) * _ = _
      simp only [card_sigma, Nat.cast_sum, sum_mul, sum_const, nsmul_eq_mul]
    _ ≤ ∑ q ∈ J_N Q', ∑ c ∈ good q, height q c ^ (2 * k) := by
      refine sum_le_sum fun q _ => sum_le_sum fun c hc => ?_
      exact pow_le_pow_left₀ (by unfold m; positivity) (mem_filter.mp hc).2 _
    _ ≤ ∑ q ∈ J_N Q', ∑ c ∈ range q, height q c ^ (2 * k) := by
      exact sum_le_sum fun q _ => sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
        pow_nonneg (norm_nonneg _) _
    _ ≤ _ := offset_l2_k ((u : ℝ) / P X) hQ hA hDk hDk0

/-- The count of one pair of dyadic levels, with an explicit divisor bound. -/
private lemma level_count7 {X k : ℕ} {A : Finset ℕ} {Dk : ℝ} (hX : 3 ≤ X) (hA : A.Nonempty)
    (hsub : A ⊆ Icc X (Y X)) (hlog : L X ^ 5 ≤ x X)
    (hDk : ∀ n : ℕ, 1 ≤ n → n ≤ k * X → (n.divisors.card : ℝ) ≤ Dk) (hDk0 : 0 ≤ Dk)
    (i j : ℕ) :
    ((srLevel X A i j).card : ℝ) / P X ≤
      16 * 4 ^ k / srEta X ^ (2 * k) * ((2 : ℝ) ^ j / x X) *
        (Dk + (2 : ℝ) ^ i / effSize k A) := by
  have hx : 1 ≤ x X := Nat.one_le_cast.mpr (by omega)
  have hx0 : 0 < x X := zero_lt_one.trans_le hx
  have hη := eta_pos hx
  have hm : 0 < m A := Nat.cast_pos.mpr (card_pos.mpr hA)
  have hM := effSize_pos (k := k) hA
  have hP := P_pos X
  let Q' : ℕ := 2 ^ i
  let B' : ℝ := (2 : ℝ) ^ j
  have hQ : 1 ≤ Q' := show 0 < Q' from pow_pos (by decide) i
  have hQcast : (Q' : ℝ) = (2 : ℝ) ^ i := by simp [Q']
  have hQR : 0 < (Q' : ℝ) := Nat.cast_pos.mpr hQ
  have hB : 0 < B' := by dsimp [B']; positivity
  rw [← hQcast]
  change _ ≤ 16 * 4 ^ k / srEta X ^ (2 * k) * (B' / x X) * (Dk + (Q' : ℝ) / effSize k A)
  by_cases hne : (srLevel X A i j).Nonempty
  · have hlevel {l : ℕ} (hl : l ∈ srLevel X A i j) :
        (chosenArc X l).val.q ∈ J_N Q' ∧ B_k X l < 2 * B' := by
      have hp := (mem_filter.mp hl).2
      exact ⟨hp.1, by simpa only [B', pow_succ'] using hp.2.2⟩
    have hQB : (Q' : ℝ) ≤ 2 * B' := by
      obtain ⟨l, hl⟩ := hne
      have ⟨hq, hheight⟩ := hlevel hl
      exact ((Nat.cast_le.mpr (mem_Ico.mp hq).1).trans
        (q_le_height hx0.le (chosenArc X l).val)).trans hheight.le
    let T := (P X : ℝ) * B' / (x X * Q')
    let R := ⌈2 * T + 1 / 2⌉₊
    let offsets := Icc (-(R : ℤ)) (R : ℤ)
    have hT : 1 ≤ T := (one_le_div (mul_pos hx0 hQR)).mpr <| calc
      _ ≤ x X * (2 * B') := mul_le_mul_of_nonneg_left hQB hx0.le
      _ = (2 * x X) * B' := by ring
      _ ≤ (P X : ℝ) * B' := by
        have h := PowerSavingShell.twice_Y_lt_P X
        unfold Y at h
        have hxP : 2 * x X ≤ (P X : ℝ) := by unfold x; exact_mod_cast (show 2 * X ≤ P X by omega)
        exact mul_le_mul_of_nonneg_right hxP hB.le
    have hround : 4 * Real.pi * x X * (1 / (2 * (P X : ℝ))) ≤ srEta X / 2 := by
      have hPexp : (P X : ℝ) = 16 * x X ^ 2 + 1 := by simp [P, x]
      have hp : 4 * Real.pi * x X * L X ^ 5 ≤ (P X : ℝ) := calc
        _ ≤ 4 * Real.pi * x X * x X := mul_le_mul_of_nonneg_left hlog (by positivity)
        _ ≤ _ := by
          rw [hPexp]
          nlinarith only [mul_nonneg (sub_nonneg.mpr Real.pi_lt_four.le) (sq_nonneg (x X))]
      have hL := L_pos hx
      rw [mul_one_div, srEta, div_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      nlinarith only [hp]
    have hcardR : (offsets.card : ℝ) ≤ 8 * T := by
      have hc : (offsets.card : ℤ) = (R : ℤ) + 1 - -(R : ℤ) :=
        Int.card_Icc_of_le (-(R : ℤ)) (R : ℤ) (by omega)
      have hcR : (offsets.card : ℝ) = (R : ℝ) + 1 - -(R : ℝ) := by exact_mod_cast hc
      have hR : (R : ℝ) < 2 * T + 1 / 2 + 1 := Nat.ceil_lt_add_one (by linarith only [hT])
      linarith only [hcR, hR, hT]
    let target (l : ℕ) : Σ _ : ℤ, Σ _ : ℕ, ℕ :=
      let d := (chosenArc X l).val
      ⟨gridOffset X l d, ⟨d.q, d.num % d.q⟩⟩
    have hcard : (srLevel X A i j).card ≤ (offsets.sigma (offsetFractions X Q' A)).card := by
      apply card_le_card_of_injOn target
      · intro l hl
        have hl' : l ∈ srLevel X A i j := hl
        let d := (chosenArc X l).val
        have hd : Arc (Q X) (α_k X l) d := (chosenArc X l).property hX
        have ⟨hq, hheight⟩ := hlevel hl'
        have hβ : |d.β| ≤ 2 * B' / (x X * Q') := (le_div_iff₀ (mul_pos hx0 hQR)).mpr <| calc
          _ = (Q' : ℝ) * (x X * |d.β|) := by ring
          _ ≤ (d.q : ℝ) * (x X * |d.β|) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_Ico.mp hq).1) (by positivity)
          _ ≤ B X d := by rw [B, mul_add, mul_one]; exact le_add_of_nonneg_left (Nat.cast_nonneg _)
          _ ≤ _ := hheight.le
        have hu : |(gridOffset X l d : ℝ)| ≤ (R : ℝ) := calc
          _ ≤ (P X : ℝ) * |d.β| + 1 / 2 := (grid_offset_bounds hd).1
          _ ≤ (P X : ℝ) * (2 * B' / (x X * Q')) + 1 / 2 := by gcongr
          _ = 2 * T + 1 / 2 := by dsimp [T]; ring
          _ ≤ _ := Nat.le_ceil _
        have hu' : |gridOffset X l d| ≤ (R : ℤ) := by exact_mod_cast hu
        have hlSpec : l ∈ srSpec X A := (mem_filter.mp hl').1
        change (⟨gridOffset X l d, ⟨d.q, d.num % d.q⟩⟩ : Σ _ : ℤ, Σ _ : ℕ, ℕ) ∈
          offsets.sigma (offsetFractions X Q' A)
        refine mem_sigma.mpr ⟨mem_Icc.mpr (abs_le.mp hu'), mem_sigma.mpr ⟨hq, mem_filter.mpr ⟨?_, ?_⟩⟩⟩
        · exact mem_range.mpr (Nat.mod_lt _ hd.1)
        · exact offset_height hsub hd hlSpec hround
      · intro l hl l' hl' he
        let d := (chosenArc X l).val
        let d' := (chosenArc X l').val
        have hu : gridOffset X l d = gridOffset X l' d' := congrArg Sigma.fst he
        have hq : d.q = d'.q := congrArg (fun z => z.2.1) he
        have hc : d.num % d.q = d'.num % d'.q := congrArg (fun z => z.2.2) he
        have hcentre : gridCentre X d.q (d.num % d.q) = gridCentre X d'.q (d'.num % d'.q) :=
          congrArg₂ (gridCentre X) hq hc
        have hdvd : (P X : ℤ) ∣ (l : ℤ) - l' := by
          refine ⟨arcShift d - arcShift d', ?_⟩
          unfold gridOffset at hu
          rw [hcentre] at hu
          linear_combination hu
        have hlP := mem_range.mp (mem_filter.mp (mem_filter.mp (show l ∈ srLevel X A i j from hl)).1).1
        have hl'P := mem_range.mp (mem_filter.mp (mem_filter.mp (show l' ∈ srLevel X A i j from hl')).1).1
        have hz := Int.eq_zero_of_abs_lt_dvd hdvd (by rw [abs_lt]; constructor <;> omega)
        omega
    let budget := 2 * (Q' : ℝ) ^ 2 * (energy k A : ℝ) + 2 * Q' * m A ^ (2 * k) * Dk
    let height := srEta X * m A / 2
    have hheightpos : 0 < height := by dsimp [height]; positivity
    have hmass : ((srLevel X A i j).card : ℝ) * height ^ (2 * k) ≤ 8 * T * budget := calc
      _ ≤ (((offsets.sigma (offsetFractions X Q' A)).card : ℕ) : ℝ) * height ^ (2 * k) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (pow_nonneg hheightpos.le _)
      _ = ∑ u ∈ offsets, ((offsetFractions X Q' A u).card : ℝ) * height ^ (2 * k) := by
        rw [card_sigma, Nat.cast_sum, sum_mul]
      _ ≤ ∑ _u ∈ offsets, budget :=
        sum_le_sum fun u _ => offset_fractions_bound7 hQ hsub hη hDk hDk0 u
      _ = (offsets.card : ℝ) * budget := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcardR (by dsimp [budget]; positivity)
    have h4 : (2 : ℝ) ^ (2 * k) = 4 ^ k := by rw [pow_mul]; norm_num
    have hheight : height ^ (2 * k) = srEta X ^ (2 * k) * m A ^ (2 * k) / 4 ^ k := by
      dsimp only [height]
      rw [div_pow, mul_pow, h4]
    have heff : (Q' : ℝ) / effSize k A = Q' * (energy k A : ℝ) / m A ^ (2 * k) := by
      unfold effSize
      rw [div_div_eq_mul_div]
    rw [div_le_iff₀ hP]
    apply (mul_le_mul_iff_left₀ (pow_pos hheightpos (2 * k))).mp
    refine hmass.trans_eq ?_
    rw [hheight, heff]
    dsimp only [T, budget]
    have hηk : srEta X ^ (2 * k) ≠ 0 := (pow_pos hη _).ne'
    have hmk : m A ^ (2 * k) ≠ 0 := (pow_pos hm _).ne'
    have h4k : (4 : ℝ) ^ k ≠ 0 := by positivity
    field_simp
    ring
  · rw [not_nonempty_iff_eq_empty.mp hne, card_empty, Nat.cast_zero, zero_div]
    positivity

/-- The normalized grid count of a pair of dyadic levels, for the `2k`-th moment. -/
theorem level_count_eventually7 (δ : ℝ) (hδ : 0 < δ) (k : ℕ) (hk : 1 ≤ k) :
    ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X → k ≤ X ∧
      ∀ A : Finset ℕ, A.Nonempty → A ⊆ Icc X (Y X) → ∀ i j : ℕ,
      ((srLevel X A i j).card : ℝ) / P X ≤
        x X ^ δ / srEta X ^ (2 * k) * ((2 : ℝ) ^ j / x X) *
          (1 + (2 : ℝ) ^ i / effSize k A) := by
  obtain ⟨Xd, hXd, hdiv⟩ := divisor_budget7 (δ / 2) (by positivity) k hk
  obtain ⟨Xl, _, hlog⟩ := ps_log_budget_of 1 1 5 (by norm_num)
  obtain ⟨Xc, _, hconst⟩ := ps_log_budget_of (16 * 4 ^ k) (δ / 2) 0 (by positivity)
  refine ⟨max Xd (max Xl Xc), hXd.trans (le_max_left _ _), ?_⟩
  intro X hX
  have hXdX := (le_max_left Xd (max Xl Xc)).trans hX
  have hXlX := (le_max_left Xl Xc).trans ((le_max_right Xd _).trans hX)
  have hXcX := (le_max_right Xl Xc).trans ((le_max_right Xd _).trans hX)
  obtain ⟨hkX, hdivX⟩ := hdiv X hXdX
  refine ⟨hkX, ?_⟩
  intro A hA hsub i j
  have hX3 := hXd.trans hXdX
  have hx : 1 ≤ x X := Nat.one_le_cast.mpr (by omega)
  have hx0 : 0 < x X := zero_lt_one.trans_le hx
  have hη := eta_pos hx
  have hM := effSize_pos (k := k) hA
  have hpow : 1 ≤ x X ^ (δ / 2) := Real.one_le_rpow hx (by positivity)
  have hDk : ∀ n : ℕ, 1 ≤ n → n ≤ k * X → (n.divisors.card : ℝ) ≤ x X ^ (δ / 2) :=
    fun n hn hnk => hdivX n hn (by omega)
  have hconst' : (16 * 4 ^ k : ℝ) ≤ x X ^ (δ / 2) := by
    have h := hconst X hXcX
    rwa [abs_of_nonneg (by positivity), pow_zero, mul_one] at h
  have hc : (16 * 4 ^ k : ℝ) * x X ^ (δ / 2) ≤ x X ^ δ := calc
    _ ≤ x X ^ (δ / 2) * x X ^ (δ / 2) :=
      mul_le_mul_of_nonneg_right hconst' (by positivity)
    _ = _ := by rw [← Real.rpow_add hx0, add_halves]
  have hratio : 0 ≤ (2 : ℝ) ^ i / effSize k A := by positivity
  have hterm : x X ^ (δ / 2) + (2 : ℝ) ^ i / effSize k A ≤
      x X ^ (δ / 2) * (1 + (2 : ℝ) ^ i / effSize k A) := calc
    _ ≤ x X ^ (δ / 2) + x X ^ (δ / 2) * ((2 : ℝ) ^ i / effSize k A) :=
      add_le_add le_rfl (le_mul_of_one_le_left hratio hpow)
    _ = _ := by ring
  have hlog' : L X ^ 5 ≤ x X := by simpa using hlog X hXlX
  calc
    _ ≤ 16 * 4 ^ k / srEta X ^ (2 * k) * ((2 : ℝ) ^ j / x X) *
        (x X ^ (δ / 2) + (2 : ℝ) ^ i / effSize k A) :=
      level_count7 hX3 hA hsub hlog' hDk (by positivity) i j
    _ ≤ 16 * 4 ^ k / srEta X ^ (2 * k) * ((2 : ℝ) ^ j / x X) *
        (x X ^ (δ / 2) * (1 + (2 : ℝ) ^ i / effSize k A)) :=
      mul_le_mul_of_nonneg_left hterm (by positivity)
    _ = (16 * 4 ^ k * x X ^ (δ / 2)) / srEta X ^ (2 * k) * ((2 : ℝ) ^ j / x X) *
        (1 + (2 : ℝ) ^ i / effSize k A) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact div_le_div_of_nonneg_right hc (by positivity)

private lemma restricted_level_energy7 {X i j k : ℕ} {A E : Finset ℕ} {cut δ : ℝ}
    (hx : 0 < x X) (hη : 0 < srEta X) (hM : 0 < effSize k A) (hcut : 1 ≤ cut)
    (hE : E ⊆ srLevel X A i j) (hBcut : ∀ l ∈ E, cut ≤ B_k X l)
    (hcount : ((srLevel X A i j).card : ℝ) / P X ≤
      x X ^ δ / srEta X ^ (2 * k) * ((2 : ℝ) ^ j / x X) * (1 + (2 : ℝ) ^ i / effSize k A)) :
    srAvg X E (fun l => (x X / B_k X l) ^ 2) ≤
      2 * (x X ^ (1 + δ) / srEta X ^ (2 * k)) * (1 / cut + 1 / effSize k A) := by
  let B' := (2 : ℝ) ^ j
  let Q' := (2 : ℝ) ^ i
  have hB : 0 < B' := pow_pos (by norm_num) _
  have hcut0 : 0 < cut := zero_lt_one.trans_le hcut
  have hηk : 0 < srEta X ^ (2 * k) := pow_pos hη _
  by_cases hne : E.Nonempty
  · obtain ⟨l, hl⟩ := hne
    have hlevel := (mem_filter.mp (hE hl)).2
    have hBhigh : B_k X l < 2 * B' := by simpa only [B', pow_succ'] using hlevel.2.2
    have hcutB : cut ≤ 2 * B' := (hBcut l hl).trans hBhigh.le
    have hQB : Q' ≤ 2 * B' := by
      have hQq : Q' ≤ ((chosenArc X l).val.q : ℝ) := by
        dsimp [Q']
        exact_mod_cast (mem_Ico.mp hlevel.1).1
      exact (hQq.trans (q_le_height hx.le (chosenArc X l).val)).trans hBhigh.le
    have hBinv : 1 / B' ≤ 2 / cut := (div_le_div_iff₀ hB hcut0).mpr (by simpa using hcutB)
    have hQratio : Q' / B' ≤ 2 := (div_le_iff₀ hB).mpr hQB
    have hterm (l : ℕ) (hl : l ∈ E) : (x X / B_k X l) ^ 2 ≤ (x X / B') ^ 2 := by
      have hBk : B' ≤ B_k X l := (mem_filter.mp (hE hl)).2.2.1
      exact pow_le_pow_left₀ (div_nonneg hx.le (hB.le.trans hBk))
        (div_le_div_of_nonneg_left hx.le hB hBk) 2
    have hP := P_pos X
    calc
      _ ≤ (∑ _l ∈ E, (x X / B') ^ 2) / (P X : ℝ) :=
        div_le_div_of_nonneg_right (sum_le_sum hterm) hP.le
      _ = (E.card : ℝ) / P X * (x X / B') ^ 2 := by rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ ((srLevel X A i j).card : ℝ) / P X * (x X / B') ^ 2 := by
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hE)) hP.le) (sq_nonneg _)
      _ ≤ (x X ^ δ / srEta X ^ (2 * k) * (B' / x X) * (1 + Q' / effSize k A)) *
          (x X / B') ^ 2 :=
        mul_le_mul_of_nonneg_right hcount (sq_nonneg _)
      _ = x X ^ (1 + δ) / srEta X ^ (2 * k) * (1 / B' + (Q' / B') / effSize k A) := by
        rw [Real.rpow_add hx, Real.rpow_one]
        field_simp
      _ ≤ x X ^ (1 + δ) / srEta X ^ (2 * k) * (2 / cut + 2 / effSize k A) :=
        mul_le_mul_of_nonneg_left (add_le_add hBinv (div_le_div_of_nonneg_right hQratio hM.le))
          (by positivity)
      _ = _ := by ring
  · rw [srAvg, not_nonempty_iff_eq_empty.mp hne, sum_empty, zero_div]
    positivity

/-- Grid energy above any real lower cutoff, for the `2k`-th moment (`sr_level_energy`). -/
theorem level_energy7 (δ : ℝ) (hδ : 0 < δ) (k : ℕ) (hk : 1 ≤ k) :
    ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X → k ≤ X ∧
      ∀ A : Finset ℕ, A.Nonempty → A ⊆ Icc X (Y X) → ∀ cut : ℝ, 1 ≤ cut →
      srAvg X (srUpper X A cut) (fun l => (x X / B_k X l) ^ 2) ≤
        x X ^ (1 + δ) / srEta X ^ (2 * k) * (1 / cut + 1 / effSize k A) := by
  obtain ⟨Xc, hXc, hcount⟩ := level_count_eventually7 (δ / 2) (by positivity) k hk
  obtain ⟨Xl, _, hlog⟩ := ps_log_budget_of 8 (δ / 2) 2 (by positivity)
  refine ⟨max Xc Xl, hXc.trans (le_max_left _ _), ?_⟩
  intro X hX
  have hXcount := (le_max_left Xc Xl).trans hX
  obtain ⟨hkX, hcountX⟩ := hcount X hXcount
  refine ⟨hkX, ?_⟩
  intro A hA hsub cut hcut
  have hX3 := hXc.trans hXcount
  have hx : 1 ≤ x X := Nat.one_le_cast.mpr (by omega)
  have hx0 : 0 < x X := zero_lt_one.trans_le hx
  have hη := eta_pos hx
  have hηk : 0 < srEta X ^ (2 * k) := pow_pos hη _
  have hM := effSize_pos (k := k) hA
  have hcut0 : 0 < cut := zero_lt_one.trans_le hcut
  let E := srUpper X A cut
  let levelEnergy (l : ℕ) := (x X / B_k X l) ^ 2
  let block (ij : ℕ × ℕ) := E.filter fun l => levelIndex X l = ij
  let blockBound := 2 * (x X ^ (1 + δ / 2) / srEta X ^ (2 * k)) * (1 / cut + 1 / effSize k A)
  have hmaps (l : ℕ) (hl : l ∈ E) : levelIndex X l ∈ levelIndices X :=
    (level_index_mem hX3 (mem_filter.mp hl).1).1
  have hblock (ij : ℕ × ℕ) : srAvg X (block ij) levelEnergy ≤ blockBound := by
    apply restricted_level_energy7 hx0 hη hM hcut ?_ ?_ (hcountX A hA hsub ij.1 ij.2)
    · intro l hl
      have ⟨hlE, hidx⟩ := mem_filter.mp hl
      have hlevel := (level_index_mem hX3 (mem_filter.mp hlE).1).2
      rwa [hidx] at hlevel
    · exact fun l hl => (mem_filter.mp (mem_filter.mp hl).1).2
  have hbudget : 8 * L X ^ 2 * x X ^ (1 + δ / 2) ≤ x X ^ (1 + δ) := calc
    _ ≤ x X ^ (δ / 2) * x X ^ (1 + δ / 2) := by
      exact mul_le_mul_of_nonneg_right
        (by simpa using hlog X ((le_max_right Xc Xl).trans hX)) (by positivity)
    _ = _ := by rw [← Real.rpow_add hx0]; congr 1; ring
  calc
    _ = ∑ ij ∈ levelIndices X, srAvg X (block ij) levelEnergy := by
      simp only [srAvg, ← sum_div, E, block]
      rw [sum_fiberwise_of_maps_to hmaps]
    _ ≤ ∑ _ij ∈ levelIndices X, blockBound := sum_le_sum fun ij _ => hblock ij
    _ = ((levelIndices X).card : ℝ) * blockBound := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (4 * L X ^ 2) * blockBound :=
      mul_le_mul_of_nonneg_right (level_indices_card_le hx) (by dsimp [blockBound]; positivity)
    _ = (8 * L X ^ 2 * x X ^ (1 + δ / 2)) / srEta X ^ (2 * k) * (1 / cut + 1 / effSize k A) := by
      dsimp [blockBound]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hbudget hηk.le)
      (by positivity)

end
end EnergySeventh
end Goldbach
