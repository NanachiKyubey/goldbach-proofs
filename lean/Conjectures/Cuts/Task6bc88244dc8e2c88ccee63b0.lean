import Mathlib
import Conjectures.Cuts.Task1a8aa0206aba2aaafc6f8c68

namespace DigitDensity

theorem prefix_scale_bound {b r k m T A : ℕ}
    (hb : 2 ≤ b) (hr : 2 ≤ r) (hm : 0 < m)
    (hscale : m ≤ b ^ (k + 1)) (hcount : T * r ^ k ≤ A) :
    (T : ℝ) ≤ (r : ℝ) * (A : ℝ) * (m : ℝ) ^ (-(Real.log r / Real.log b)) := by
  have hb' : 1 < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hr' : 1 < (r : ℝ) := by exact_mod_cast (by omega : 1 < r)
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hη : 0 < Real.log (r : ℝ) / Real.log (b : ℝ) :=
    div_pos (Real.log_pos hr') (Real.log_pos hb')
  have hbase : (b : ℝ) ^ (Real.log r / Real.log b) = r := by
    rw [Real.rpow_def_of_pos (by positivity)]
    have hlog : Real.log (b : ℝ) * (Real.log r / Real.log b) = Real.log r := by
      field_simp [(Real.log_pos hb').ne']
    rw [hlog, Real.exp_log (by positivity)]
  have hpow : (m : ℝ) ^ (Real.log r / Real.log b) ≤ (r : ℝ) ^ (k + 1) := by
    calc
      _ ≤ ((b : ℝ) ^ (k + 1)) ^ (Real.log r / Real.log b) :=
        Real.rpow_le_rpow hm'.le (by exact_mod_cast hscale) hη.le
      _ = (r : ℝ) ^ (k + 1) := by
        rw [← Real.rpow_natCast_mul (by positivity), mul_comm, Real.rpow_mul_natCast (by positivity), hbase]
  rw [Real.rpow_neg hm'.le, ← div_eq_mul_inv]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hm' _)).2
  calc
    _ ≤ (T : ℝ) * (r : ℝ) ^ (k + 1) := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = (r : ℝ) * ((T : ℝ) * (r : ℝ) ^ k) := by rw [pow_succ]; ring
    _ ≤ (r : ℝ) * (A : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hcount) (by positivity)

end DigitDensity

namespace DigitGeometry

abbrev Words (b : ℕ) (D : Finset ℕ) (L : ℕ) : Finset ℕ :=
  Conjectures.Cuts.Task1a8aa0206aba2aaafc6f8c68_aux.W b D L

theorem mem_words {b L n : ℕ} {D : Finset ℕ} :
    n ∈ Words b D L ↔ n < b ^ L ∧
      (∀ i < L, n / b ^ i % b ∈ D) ∧
      ∀ i < L - 1, n / b ^ i % b ≠ n / b ^ (i + 1) % b := by
  simp [Words, Conjectures.Cuts.Task1a8aa0206aba2aaafc6f8c68_aux.W]

theorem population (b : ℕ) (hb : 2 ≤ b) (D : Finset ℕ)
    (hD : D ⊆ Finset.range b) (hd : 2 ≤ D.card) (j : ℕ) :
    (Words b D (j + 1)).card = D.card * (D.card - 1) ^ j :=
  (Conjectures.Cuts.Task1a8aa0206aba2aaafc6f8c68 b hb D hD hd j).2

theorem prefix_mem (b : ℕ) (hb : 0 < b) (D : Finset ℕ)
    (L k n : ℕ) (hn : n ∈ Words b D (L + k)) :
    n / b ^ k ∈ Words b D L := by
  obtain ⟨hnlt, hdigits, hadj⟩ := mem_words.mp hn
  apply mem_words.mpr
  refine ⟨?_, ?_, ?_⟩
  · apply (Nat.div_lt_iff_lt_mul (pow_pos hb k)).mpr
    simpa only [pow_add] using hnlt
  · intro i hi
    have h := hdigits (k + i) (by omega)
    simpa only [Nat.div_div_eq_div_mul, ← pow_add] using h
  · intro i hi
    have h := hadj (k + i) (by omega)
    simpa only [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_assoc] using h

theorem eq_of_dvd_of_div_eq {q m x y : ℕ} (hq : 0 < q) (hqm : q ≤ m)
    (hx : m ∣ x) (hy : m ∣ y) (hdiv : x / q = y / q) : x = y := by
  have hxy : y - x < q := by
    have h1 := Nat.mod_add_div x q
    have h2 := Nat.mod_add_div y q
    have hr := Nat.mod_lt y hq
    rw [hdiv] at h1
    omega
  have hyx : x - y < q := by
    have h1 := Nat.mod_add_div x q
    have h2 := Nat.mod_add_div y q
    have hr := Nat.mod_lt x hq
    rw [hdiv] at h1
    omega
  have h1 := Nat.eq_zero_of_dvd_of_lt (Nat.dvd_sub hy hx) (hxy.trans_le hqm)
  have h2 := Nat.eq_zero_of_dvd_of_lt (Nat.dvd_sub hx hy) (hyx.trans_le hqm)
  omega

theorem multiples_le_prefixes (b : ℕ) (hb : 0 < b) (D : Finset ℕ)
    (L k m : ℕ) (hscale : b ^ k ≤ m) :
    ((Words b D (L + k)).filter (fun n => m ∣ n)).card ≤ (Words b D L).card := by
  classical
  apply Finset.card_le_card_of_injOn (fun n => n / b ^ k)
  · intro n hn
    exact prefix_mem b hb D L k n (Finset.mem_filter.mp hn).1
  · intro x hx y hy hxy
    exact eq_of_dvd_of_div_eq (pow_pos hb k) hscale
      (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 hxy

theorem multiples_scaled_le_population (b : ℕ) (hb : 2 ≤ b) (D : Finset ℕ)
    (hD : D ⊆ Finset.range b) (hd : 2 ≤ D.card) (j k m : ℕ)
    (hkj : k ≤ j) (hscale : b ^ k ≤ m) :
    (((Words b D (j + 1)).filter (fun n => m ∣ n)).card) * (D.card - 1) ^ k ≤
      (Words b D (j + 1)).card := by
  have hlen : (j - k + 1) + k = j + 1 := by omega
  have hc := multiples_le_prefixes b (by omega) D (j - k + 1) k m hscale
  rw [hlen, population b hb D hD hd (j - k)] at hc
  rw [population b hb D hD hd j]
  calc
    _ ≤ (D.card * (D.card - 1) ^ (j - k)) * (D.card - 1) ^ k :=
      Nat.mul_le_mul_right _ hc
    _ = D.card * (D.card - 1) ^ j := by
      rw [Nat.mul_assoc, ← pow_add, Nat.sub_add_cancel hkj]

theorem exists_prefix_scale (b j m : ℕ) (hm : 1 ≤ m) (hcap : m ≤ b ^ (j + 1)) :
    ∃ k : ℕ, k ≤ j ∧ b ^ k ≤ m ∧ m ≤ b ^ (k + 1) := by
  induction j with
  | zero => exact ⟨0, le_rfl, by simpa using hm, hcap⟩
  | succ j ih =>
    by_cases hsmall : m ≤ b ^ (j + 1)
    · obtain ⟨k, hkj, hk, hkm⟩ := ih hsmall
      exact ⟨k, by omega, hk, hkm⟩
    · exact ⟨j + 1, le_rfl, by omega, hcap⟩

theorem away_from_zero (b : ℕ) (hb : 2 ≤ b) (D : Finset ℕ)
    (j : ℕ) (hj : 0 < j) (n : ℕ) (hn : n ∈ Words b D (j + 1)) :
    b ^ (j + 1) ≤ b ^ 2 * n := by
  have hnlow : b ^ (j - 1) ≤ n := by
    by_contra h
    have hlt : n < b ^ (j - 1) := by omega
    have hmid : n < b ^ j :=
      hlt.trans_le (pow_le_pow_right' (by omega : 1 ≤ b) (Nat.sub_le j 1))
    have hadj := (mem_words.mp hn).2.2 (j - 1) (by omega)
    have hj' : j - 1 + 1 = j := by omega
    simp only [hj', Nat.div_eq_of_lt hlt, Nat.div_eq_of_lt hmid, Nat.zero_mod] at hadj
    exact hadj rfl
  have hexp : 2 + (j - 1) = j + 1 := by omega
  calc
    b ^ (j + 1) = b ^ 2 * b ^ (j - 1) := by rw [← pow_add, hexp]
    _ ≤ b ^ 2 * n := Nat.mul_le_mul_left _ hnlow

end DigitGeometry

namespace DigitGeometry

theorem geometry :
    ∀ b : ℕ, 2 ≤ b → ∀ D ⊆ Finset.range b, 3 ≤ D.card →
    let A : ℕ → Finset ℕ := fun j =>
      {n ∈ Finset.range (b ^ (j + 1)) |
        (∀ i < j + 1, n / b ^ i % b ∈ D) ∧
        ∀ i < (j + 1) - 1, n / b ^ i % b ≠ n / b ^ (i + 1) % b}
    (∀ j : ℕ, 0 < j → ∀ n ∈ A j, b ^ (j + 1) ≤ b ^ 2 * n) ∧
    (∃ η K : ℝ, 0 < η ∧ 0 < K ∧ ∀ j m : ℕ, 1 ≤ m → m ≤ b ^ (j + 1) →
      (((A j).filter (fun n => m ∣ n)).card : ℝ) ≤
        K * ((A j).card : ℝ) * (m : ℝ) ^ (-η)) := by
  intro b hb D hD hd A
  constructor
  · intro j hj n hn
    exact away_from_zero b hb D j hj n hn
  · have hr : 2 ≤ D.card - 1 := by omega
    have hrR : 1 < ((D.card - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 1 < D.card - 1 by omega)
    have hbR : 1 < (b : ℝ) := by exact_mod_cast (show 1 < b by omega)
    refine ⟨Real.log (D.card - 1 : ℕ) / Real.log b, (D.card - 1 : ℕ),
      div_pos (Real.log_pos hrR) (Real.log_pos hbR), by positivity, ?_⟩
    intro j m hm hcap
    obtain ⟨k, hkj, hlo, hhi⟩ := exists_prefix_scale b j m hm hcap
    exact DigitDensity.prefix_scale_bound hb hr (by omega) hhi
      (multiples_scaled_le_population b hb D hD (by omega) j k m hkj hlo)

end DigitGeometry

theorem Conjectures.Cuts.Task6bc88244dc8e2c88ccee63b0 :
∀ (x1 : ℕ),   (2 : ℕ) ≤ x1 →     ∀ x3 ⊆ Finset.range x1,       (3 : ℕ) ≤ x3.card →         have x6 : ℕ → Finset ℕ := fun (x6 : ℕ) => {x7 ∈ Finset.range (x1 ^ (x6 + (1 : ℕ))) | (∀ x8 < x6 + (1 : ℕ), x7 / x1 ^ x8 % x1 ∈ x3) ∧ ∀ x8 < x6 + (1 : ℕ) - (1 : ℕ), x7 / x1 ^ x8 % x1 ≠ x7 / x1 ^ (x8 + (1 : ℕ)) % x1};         (∀ (x7 : ℕ), (0 : ℕ) < x7 → ∀ x9 ∈ x6 x7, x1 ^ (x7 + (1 : ℕ)) ≤ x1 ^ (2 : ℕ) * x9) ∧ ∃ (x7 : ℝ) (x8 : ℝ), (0 : ℝ) < x7 ∧ (0 : ℝ) < x8 ∧ ∀ (x9 x10 : ℕ), (1 : ℕ) ≤ x10 → x10 ≤ x1 ^ (x9 + (1 : ℕ)) → ↑{x13 ∈ x6 x9 | x10 ∣ x13}.card ≤ x8 * ↑(x6 x9).card * ↑x10 ^ (-x7)
:= DigitGeometry.geometry
