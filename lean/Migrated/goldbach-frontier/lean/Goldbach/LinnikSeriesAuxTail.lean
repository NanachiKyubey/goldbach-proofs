import Goldbach.LinnikSeriesAuxRankin

/-!
# Module G, part 4: the series tail (12) for varying targets

The per-divisor bound `1/o_d + 1/l`, the pointwise split of `localMass` at a positive target,
and the proof of `lk_series_tail` from `lk_cutoff`, `lk_arithmetic` and `lk_order_sum`.
-/

namespace Goldbach.LkG

open Finset Filter Goldbach.Linnik
open scoped Classical Topology

noncomputable section

/-! ### The per-divisor bound -/

lemma card_pow_eq_le {d : ℕ} (hd : eligible d) (l : ℕ) (c : ZMod d) :
    ((range l).filter (fun a => (2 : ZMod d) ^ (a + 1) = c)).card ≤ l / ord d + 1 := by
  set A := (range l).filter (fun a => (2 : ZMod d) ^ (a + 1) = c) with hA
  rcases A.eq_empty_or_nonempty with h | ⟨a₀, ha₀⟩
  · rw [h, card_empty]
    exact Nat.zero_le _
  · have ha₀' := mem_filter.mp ha₀
    calc A.card ≤ (range (l / ord d + 1)).card := by
          apply card_le_card_of_injOn (fun a => a / ord d)
          · intro a ha
            have ha' := mem_filter.mp (mem_coe.mp ha)
            have hal : a < l := mem_range.mp ha'.1
            have : a / ord d ≤ l / ord d := Nat.div_le_div_right hal.le
            rw [mem_coe, mem_range]
            exact Nat.lt_succ_of_le this
          · intro a ha b hb hab
            have ha' := mem_filter.mp (mem_coe.mp ha)
            have hb' := mem_filter.mp (mem_coe.mp hb)
            have hma : a % ord d = a₀ % ord d :=
              Nat.ModEq.add_right_cancel' 1 (pow_two_modEq hd (ha'.2.trans ha₀'.2.symm))
            have hmb : b % ord d = a₀ % ord d :=
              Nat.ModEq.add_right_cancel' 1 (pow_two_modEq hd (hb'.2.trans ha₀'.2.symm))
            have hab' : a / ord d = b / ord d := hab
            rw [← Nat.div_add_mod a (ord d), ← Nat.div_add_mod b (ord d), hab', hma, hmb]
      _ = l / ord d + 1 := card_range _

lemma prob_one_le {d : ℕ} (hd : eligible d) {l : ℕ} (hl : 0 < l) (c : ZMod d) :
    prob l 1 d c ≤ 1 / ord d + 1 / l := by
  rw [prob_succ hl]
  simp only [prob_zero]
  rw [sum_boole]
  have hfil : (range l).filter (fun a => c - (2 : ZMod d) ^ (a + 1) = 0) =
      (range l).filter (fun a => (2 : ZMod d) ^ (a + 1) = c) := by
    apply filter_congr
    intro a _
    rw [sub_eq_zero, eq_comm]
  rw [hfil]
  have hcard := card_pow_eq_le hd l c
  have ho := (ord_pos_and_pow hd).1
  have hlR : (0 : ℝ) < l := by exact_mod_cast hl
  have hoR : (0 : ℝ) < ord d := by exact_mod_cast ho
  have h1 : (((range l).filter (fun a => (2 : ZMod d) ^ (a + 1) = c)).card : ℝ) ≤
      (l : ℝ) / ord d + 1 := by
    calc _ ≤ ((l / ord d + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
      _ = ((l / ord d : ℕ) : ℝ) + 1 := by push_cast; ring
      _ ≤ (l : ℝ) / ord d + 1 := by
          gcongr
          exact Nat.cast_div_le
  calc 1 / (l : ℝ) * (((range l).filter (fun a => (2 : ZMod d) ^ (a + 1) = c)).card : ℝ)
      ≤ 1 / (l : ℝ) * ((l : ℝ) / ord d + 1) := by gcongr
    _ = 1 / ord d + 1 / l := by field_simp

lemma prob_le_inv {d : ℕ} (hd : eligible d) {l : ℕ} (hl : 0 < l) :
    ∀ k, 1 ≤ k → ∀ c : ZMod d, prob l k d c ≤ 1 / ord d + 1 / l := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    intro c
    rcases Nat.eq_zero_or_pos k with h0 | hk'
    · subst h0
      exact prob_one_le hd hl c
    · rw [prob_succ hl]
      have hlR : (0 : ℝ) < l := by exact_mod_cast hl
      calc 1 / (l : ℝ) * ∑ a ∈ range l, prob l k d (c - 2 ^ (a + 1))
          ≤ 1 / (l : ℝ) * ∑ _a ∈ range l, (1 / (ord d : ℝ) + 1 / l) := by
            gcongr with a ha
            exact ih hk' _
        _ = 1 / ord d + 1 / l := by
            rw [sum_const, card_range, nsmul_eq_mul]
            field_simp

lemma residueProb_le_inv {d : ℕ} (hd : eligible d) {l k : ℕ} (hl : 0 < l) (hk : 1 ≤ k)
    (n : ℕ) : residueProb l k d n ≤ 1 / ord d + 1 / l := by
  rw [residueProb_eq]
  exact prob_le_inv hd hl k hk _

lemma residueProb_nonneg (l k d n : ℕ) : 0 ≤ residueProb l k d n := by
  unfold residueProb
  positivity

/-! ### Pointwise split of the divisor sum -/

lemma localMass_split {n : ℕ} (hn : n ≠ 0) (D : Finset ℕ) {B : ℝ} (hB : 0 ≤ B) :
    localMass n = ∑ d ∈ D, (if d ∣ n then hWeight d else 0) +
      ∑ d ∈ (Icc 1 ⌊B⌋₊).filter (fun d => d ∉ D), (if d ∣ n then hWeight d else 0) +
      ∑ d ∈ n.divisors.filter (fun d : ℕ => d ∉ D ∧ B < (d : ℝ)), hWeight d := by
  have e1 : ∑ d ∈ D, (if d ∣ n then hWeight d else 0) =
      ∑ d ∈ n.divisors.filter (fun d => d ∈ D), hWeight d := by
    rw [← sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext d
    simp only [mem_filter, Nat.mem_divisors]
    tauto
  have e2 : ∑ d ∈ (Icc 1 ⌊B⌋₊).filter (fun d => d ∉ D), (if d ∣ n then hWeight d else 0) =
      ∑ d ∈ n.divisors.filter (fun d : ℕ => d ∉ D ∧ (d : ℝ) ≤ B), hWeight d := by
    rw [← sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext d
    simp only [mem_filter, Nat.mem_divisors, mem_Icc]
    have hfl : d ≤ ⌊B⌋₊ ↔ (d : ℝ) ≤ B := Nat.le_floor_iff hB
    have hpos : d ∣ n → 1 ≤ d := fun h => Nat.pos_of_dvd_of_pos h (Nat.pos_of_ne_zero hn)
    constructor
    · rintro ⟨⟨⟨_, h2⟩, hdD⟩, hdn⟩
      exact ⟨⟨hdn, hn⟩, hdD, hfl.mp h2⟩
    · rintro ⟨⟨hdn, -⟩, hdD, hdB⟩
      exact ⟨⟨⟨hpos hdn, hfl.mpr hdB⟩, hdD⟩, hdn⟩
  have e3 : ∑ d ∈ n.divisors.filter (fun d : ℕ => d ∉ D ∧ (d : ℝ) ≤ B), hWeight d +
      ∑ d ∈ n.divisors.filter (fun d : ℕ => d ∉ D ∧ B < (d : ℝ)), hWeight d =
      ∑ d ∈ n.divisors.filter (fun d => d ∉ D), hWeight d := by
    rw [← sum_filter_add_sum_filter_not (n.divisors.filter (fun d => d ∉ D))
      (fun d : ℕ => (d : ℝ) ≤ B), filter_filter, filter_filter]
    congr 2
    ext d
    simp only [mem_filter, not_le]
  have e4 : ∑ d ∈ n.divisors.filter (fun d => d ∈ D), hWeight d +
      ∑ d ∈ n.divisors.filter (fun d => d ∉ D), hWeight d = localMass n := by
    unfold localMass
    exact sum_filter_add_sum_filter_not _ _ _
  rw [e1, e2, add_assoc, e3, e4]

end

end Goldbach.LkG
