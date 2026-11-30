import Mathlib

namespace Conjectures.Goldbach.RepresentationWeightBridge_aux

noncomputable def w (k : ℕ) : ℝ := if Nat.Prime k then Real.log (k : ℝ) else 0

noncomputable def conv (u v : ℕ → ℝ) (n : ℕ) : ℝ :=
  Finset.sum (Finset.range (n + 1)) (fun k => u k * v (n - k))

/-- Ordered prime pairs `(p, n - p)` with `p ≤ n`. -/
def reps (n : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (n - p))

lemma w_nonneg (k : ℕ) : 0 ≤ w k := by
  unfold w
  split_ifs with hp
  · exact Real.log_nonneg (by exact_mod_cast (Nat.one_le_of_lt hp.pos))
  · exact le_rfl

lemma conv_eq_sum_reps (n : ℕ) :
    conv w w n = Finset.sum (reps n) (fun p => w p * w (n - p)) := by
  unfold conv reps
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  by_cases h : Nat.Prime p ∧ Nat.Prime (n - p)
  · simp [h]
  · have hz : w p * w (n - p) = 0 := by
      by_cases h1 : Nat.Prime p
      · have h2 : ¬ Nat.Prime (n - p) := fun hq => h ⟨h1, hq⟩
        simp [w, h2]
      · simp [w, h1]
    simp [h, hz]

lemma even_prime_eq_two {q : ℕ} (hq : Nat.Prime q) (he : Even q) : q = 2 :=
  hq.even_iff.mp he

/-- For an even `n ≥ 6` both entries of a prime pair are at least three. -/
lemma reps_mem_bounds {n p : ℕ} (hn : 6 ≤ n) (hev : Even n) (hp : p ∈ reps n) :
    3 ≤ p ∧ 3 ≤ n - p := by
  rw [reps, Finset.mem_filter] at hp
  obtain ⟨hpmem, hprime_p, hprime_q⟩ := hp
  have hple : p ≤ n := by have := Finset.mem_range.mp hpmem; omega
  have hne2p : p ≠ 2 := by
    intro hpeq
    subst hpeq
    have hevq : Even (n - 2) := by
      obtain ⟨k, hk⟩ := hev
      exact ⟨k - 1, by omega⟩
    have hq2 : n - 2 = 2 := even_prime_eq_two hprime_q hevq
    omega
  have hne2q : n - p ≠ 2 := by
    intro hqeq
    have hpeq : p = n - 2 := by omega
    have hevp : Even p := by
      obtain ⟨k, hk⟩ := hev
      refine ⟨k - 1, ?_⟩
      omega
    have hp2 : p = 2 := even_prime_eq_two hprime_p hevp
    omega
  exact ⟨by have := hprime_p.two_le; omega, by have := hprime_q.two_le; omega⟩

/-- Every ordered prime pair of an even `n ≥ 6` contributes at least `(log 3)^2`. -/
lemma log_three_sq_mul_card_le {n : ℕ} (hn : 6 ≤ n) (hev : Even n) :
    (Real.log 3) ^ 2 * ((reps n).card : ℝ) ≤ conv w w n := by
  rw [conv_eq_sum_reps]
  have hterm : ∀ p ∈ reps n, (Real.log 3) ^ 2 ≤ w p * w (n - p) := by
    intro p hp
    obtain ⟨h3p, h3q⟩ := reps_mem_bounds hn hev hp
    rw [reps, Finset.mem_filter] at hp
    obtain ⟨_, hp1, hp2⟩ := hp
    have hw1 : w p = Real.log (p : ℝ) := by simp [w, hp1]
    have hw2 : w (n - p) = Real.log ((n - p : ℕ) : ℝ) := by simp [w, hp2]
    rw [hw1, hw2]
    have hl1 : Real.log 3 ≤ Real.log (p : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast h3p)
    have hl2 : Real.log 3 ≤ Real.log ((n - p : ℕ) : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast h3q)
    have hpos : 0 < Real.log 3 := Real.log_pos (by norm_num)
    nlinarith
  calc (Real.log 3) ^ 2 * ((reps n).card : ℝ)
      = ((reps n).card : ℝ) * (Real.log 3) ^ 2 := by ring
    _ = Finset.sum (reps n) (fun _ => (Real.log 3) ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Finset.sum (reps n) (fun p => w p * w (n - p)) := Finset.sum_le_sum hterm

/-- Every ordered prime pair of `n` contributes at most `(log n)^2`. -/
lemma conv_le_log_sq_mul_card {n : ℕ} (hn : 1 ≤ n) :
    conv w w n ≤ (Real.log (n : ℝ)) ^ 2 * ((reps n).card : ℝ) := by
  rw [conv_eq_sum_reps]
  have hterm : ∀ p ∈ reps n, w p * w (n - p) ≤ (Real.log (n : ℝ)) ^ 2 := by
    intro p hp
    rw [reps, Finset.mem_filter] at hp
    obtain ⟨hpmem, hp1, hp2⟩ := hp
    have hple : p ≤ n := by have := Finset.mem_range.mp hpmem; omega
    have hqle : n - p ≤ n := Nat.sub_le n p
    have hw1 : w p = Real.log (p : ℝ) := by simp [w, hp1]
    have hw2 : w (n - p) = Real.log ((n - p : ℕ) : ℝ) := by simp [w, hp2]
    rw [hw1, hw2]
    have hl1 : Real.log (p : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by exact_mod_cast hp1.pos) (by exact_mod_cast hple)
    have hl2 : Real.log ((n - p : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by exact_mod_cast hp2.pos) (by exact_mod_cast hqle)
    have hnn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    have hpp : 0 ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (Nat.one_le_of_lt hp1.pos))
    nlinarith
  calc Finset.sum (reps n) (fun p => w p * w (n - p))
      ≤ Finset.sum (reps n) (fun _ => (Real.log (n : ℝ)) ^ 2) := Finset.sum_le_sum hterm
    _ = ((reps n).card : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (Real.log (n : ℝ)) ^ 2 * ((reps n).card : ℝ) := by ring

lemma card_pos_iff {n : ℕ} (hn : 6 ≤ n) (hev : Even n) :
    0 < conv w w n ↔ 0 < (reps n).card := by
  have hlo := log_three_sq_mul_card_le hn hev
  have hhi := conv_le_log_sq_mul_card (by omega : 1 ≤ n)
  have hlog3 : 0 < (Real.log 3) ^ 2 := by
    have : 0 < Real.log 3 := Real.log_pos (by norm_num)
    positivity
  constructor
  · intro hpos
    by_contra hzero
    have hcard : (reps n).card = 0 := by omega
    have : conv w w n ≤ 0 := by
      rw [hcard] at hhi
      simpa using hhi
    linarith
  · intro hcard
    have hcardr : (0 : ℝ) < ((reps n).card : ℝ) := by exact_mod_cast hcard
    nlinarith

end Conjectures.Goldbach.RepresentationWeightBridge_aux

theorem Conjectures.Goldbach.RepresentationWeightBridge :
    ∀ n : ℕ, 6 ≤ n → Even n →
      let w := fun k : ℕ => if Nat.Prime k then Real.log (k : ℝ) else 0
      let conv := fun (u v : ℕ → ℝ) (n : ℕ) =>
        Finset.sum (Finset.range (n + 1)) (fun k => u k * v (n - k))
      let reps := fun n : ℕ => (Finset.range (n + 1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (n - p))
      (Real.log 3) ^ 2 * ((reps n).card : ℝ) ≤ conv w w n ∧
      conv w w n ≤ (Real.log (n : ℝ)) ^ 2 * ((reps n).card : ℝ) ∧
      (0 < conv w w n ↔ 0 < (reps n).card) := by
  intro n hn hev
  dsimp only
  change (Real.log 3) ^ 2 * ((Conjectures.Goldbach.RepresentationWeightBridge_aux.reps n).card : ℝ) ≤
      Conjectures.Goldbach.RepresentationWeightBridge_aux.conv
        Conjectures.Goldbach.RepresentationWeightBridge_aux.w
        Conjectures.Goldbach.RepresentationWeightBridge_aux.w n ∧
    Conjectures.Goldbach.RepresentationWeightBridge_aux.conv
        Conjectures.Goldbach.RepresentationWeightBridge_aux.w
        Conjectures.Goldbach.RepresentationWeightBridge_aux.w n ≤
      (Real.log (n : ℝ)) ^ 2 *
        ((Conjectures.Goldbach.RepresentationWeightBridge_aux.reps n).card : ℝ) ∧
    (0 < Conjectures.Goldbach.RepresentationWeightBridge_aux.conv
        Conjectures.Goldbach.RepresentationWeightBridge_aux.w
        Conjectures.Goldbach.RepresentationWeightBridge_aux.w n ↔
      0 < (Conjectures.Goldbach.RepresentationWeightBridge_aux.reps n).card)
  exact ⟨Conjectures.Goldbach.RepresentationWeightBridge_aux.log_three_sq_mul_card_le hn hev,
    Conjectures.Goldbach.RepresentationWeightBridge_aux.conv_le_log_sq_mul_card (by omega),
    Conjectures.Goldbach.RepresentationWeightBridge_aux.card_pos_iff hn hev⟩
