import Goldbach.LinnikDefs

/-!
# Module H, part 5: uniform per-target bounds give signed bounds

If every target `N - powSum t` of a weight `v` is bounded by `B`, the signed combination
`v₄ - r ℓ v₃ - b ℓ² v₂` of the tuple sums is at most `(1 + r + b) ℓ⁴ B`. Also: the size and
parity of `powSum`, and the positivity of `hWeight`.
-/

namespace Goldbach

open Finset Filter Linnik

namespace LinnikAssembly

lemma linear_pos : (0 : ℝ) < linear := by norm_num [linear]

lemma bias_pos : (0 : ℝ) < bias := by norm_num [bias]

lemma one_add_linear_add_bias_le : 1 + linear + bias ≤ (2 : ℝ) := by norm_num [linear, bias]

lemma card_tuples (k l : ℕ) :
    ((univ : Finset (Fin k → Fin l)).card : ℝ) = (l : ℝ) ^ k := by
  rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  push_cast
  ring

lemma abs_tuples_le {N k : ℕ} {v : ℕ → ℝ} {B : ℝ}
    (h : ∀ t : Fin k → Fin (ell N), |v (N - powSum t)| ≤ B) :
    |tuples N k v| ≤ (ell N : ℝ) ^ k * B := by
  unfold tuples
  calc |∑ t : Fin k → Fin (ell N), v (N - powSum t)|
      ≤ ∑ t : Fin k → Fin (ell N), |v (N - powSum t)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t : Fin k → Fin (ell N), B := sum_le_sum fun t _ => h t
    _ = (ell N : ℝ) ^ k * B := by rw [sum_const, nsmul_eq_mul, card_tuples]

lemma abs_signed_le {l : ℕ} {v : ℕ → ℝ} {B : ℝ}
    (h4 : |v 4| ≤ (l : ℝ) ^ 4 * B) (h3 : |v 3| ≤ (l : ℝ) ^ 3 * B)
    (h2 : |v 2| ≤ (l : ℝ) ^ 2 * B) :
    |signed l v| ≤ (1 + linear + bias) * ((l : ℝ) ^ 4 * B) := by
  unfold signed
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have e3 : |linear * l * v 3| ≤ linear * ((l : ℝ) ^ 4 * B) := by
    rw [abs_mul, abs_mul, abs_of_pos linear_pos, abs_of_nonneg hl]
    calc linear * l * |v 3| ≤ linear * l * ((l : ℝ) ^ 3 * B) := by
          gcongr
          exact mul_nonneg linear_pos.le hl
      _ = linear * ((l : ℝ) ^ 4 * B) := by ring
  have e2 : |bias * (l : ℝ) ^ 2 * v 2| ≤ bias * ((l : ℝ) ^ 4 * B) := by
    rw [abs_mul, abs_mul, abs_of_pos bias_pos, abs_of_nonneg (sq_nonneg _)]
    calc bias * (l : ℝ) ^ 2 * |v 2| ≤ bias * (l : ℝ) ^ 2 * ((l : ℝ) ^ 2 * B) := by
          gcongr
          exact mul_nonneg bias_pos.le (sq_nonneg _)
      _ = bias * ((l : ℝ) ^ 4 * B) := by ring
  obtain ⟨a4, b4⟩ := abs_le.mp h4
  obtain ⟨a3, b3⟩ := abs_le.mp e3
  obtain ⟨a2, b2⟩ := abs_le.mp e2
  rw [abs_le]
  constructor <;> nlinarith

/-- A uniform bound on all targets of tuples of lengths two to four bounds the signed sum. -/
lemma abs_signed_tuples_le {N : ℕ} {v : ℕ → ℝ} {B : ℝ}
    (h : ∀ k : ℕ, k ≤ 4 → ∀ t : Fin k → Fin (ell N), |v (N - powSum t)| ≤ B) :
    |signed (ell N) (fun k => tuples N k v)| ≤ (1 + linear + bias) * ((ell N : ℝ) ^ 4 * B) :=
  abs_signed_le (abs_tuples_le (h 4 le_rfl)) (abs_tuples_le (h 3 (by norm_num)))
    (abs_tuples_le (h 2 (by norm_num)))

lemma powSum_le {k l : ℕ} (t : Fin k → Fin l) : powSum t ≤ k * 2 ^ l := by
  unfold powSum
  calc ∑ i, 2 ^ ((t i).val + 1) ≤ ∑ _i : Fin k, 2 ^ l :=
        sum_le_sum fun i _ => Nat.pow_le_pow_right (by norm_num) (t i).isLt
    _ = k * 2 ^ l := by simp

lemma powSum_even {k l : ℕ} (t : Fin k → Fin l) : Even (powSum t) := by
  have h : powSum t = 2 * ∑ i, 2 ^ (t i).val := by
    unfold powSum
    rw [mul_sum]
    exact sum_congr rfl fun i _ => pow_succ' 2 _
  rw [h]
  exact even_two_mul _

lemma hWeight_nonneg (d : ℕ) : 0 ≤ hWeight d := by
  unfold hWeight
  split_ifs with h
  · apply prod_nonneg
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hodd : Odd p := Odd.of_dvd_nat h.1 hpd
    have hp3 : 3 ≤ p := by
      have h1 := Nat.odd_iff.mp hodd
      have h2 := hpp.two_le
      omega
    have h3 : (3 : ℝ) ≤ p := by exact_mod_cast hp3
    apply div_nonneg zero_le_one
    linarith
  · exact le_refl 0

lemma localMass_nonneg (n : ℕ) : 0 ≤ localMass n :=
  sum_nonneg fun d _ => hWeight_nonneg d

lemma localMass_le_sum {n : ℕ} (hn : 0 < n) :
    localMass n ≤ ∑ d ∈ Icc 1 n, hWeight d := by
  unfold localMass
  refine sum_le_sum_of_subset_of_nonneg (fun d hd => ?_) (fun d _ _ => hWeight_nonneg d)
  have hdn := Nat.mem_divisors.mp hd
  exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hdn.1 hn, Nat.le_of_dvd hn hdn.1⟩

lemma tendsto_Y : Tendsto Y atTop atTop :=
  tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by unfold Y; omega⟩

lemma eventually_log_Y_ge (c : ℝ) : ∀ᶠ X : ℕ in atTop, c ≤ Real.log (Y X : ℝ) :=
  ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp tendsto_Y).eventually
    (eventually_ge_atTop c)

/-- The fixed signed combination of tuple sums is linear in the weight. -/
lemma tuples_sub_mul (N k : ℕ) (u w : ℕ → ℝ) (c : ℝ) :
    tuples N k (fun n => u n - c * w n) = tuples N k u - c * tuples N k w := by
  unfold tuples
  rw [sum_sub_distrib, mul_sum]

lemma signed_sub_mul (l : ℕ) (N : ℕ) (u w : ℕ → ℝ) (c : ℝ) :
    signed l (fun k => tuples N k (fun n => u n - c * w n)) =
      signed l (fun k => tuples N k u) - c * signed l (fun k => tuples N k w) := by
  unfold signed
  simp only [tuples_sub_mul]
  ring

end LinnikAssembly

end Goldbach
