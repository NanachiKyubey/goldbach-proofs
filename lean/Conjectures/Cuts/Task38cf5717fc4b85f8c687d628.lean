import Mathlib

/- adapted from Conjectures.Goldbach.RhSchoenfeldPsi (the lcmUpto_succ step) -/

namespace Conjectures.Cuts.Task38cf5717fc4b85f8c687d628_aux

theorem lcmUpto_succ (n : ℕ) : Nat.lcmUpto (n + 1) = Nat.lcm (Nat.lcmUpto n) (n + 1) := by
  rw [Nat.lcmUpto, Nat.lcmUpto, ← Finset.insert_Icc_right_eq_Icc_add_one (by omega),
    Finset.lcm_insert, id, lcm_eq_nat_lcm, Nat.lcm_comm]

theorem lcmUpto_zero : Nat.lcmUpto 0 = 1 := by simp [Nat.lcmUpto]

def g : ℕ → ℕ
  | 0 => 1
  | n + 1 => Nat.lcm (g n) (n + 1)

theorem g_zero : g 0 = 1 := rfl

theorem g_succ (n : ℕ) : g (n + 1) = Nat.lcm (g n) (n + 1) := rfl

theorem g_eq_lcmUpto : ∀ n, g n = Nat.lcmUpto n
  | 0 => by rw [g_zero, lcmUpto_zero]
  | n + 1 => by rw [g_succ, g_eq_lcmUpto n, lcmUpto_succ]

def it : ℕ → ℕ → ℕ → ℕ
  | 0, _, L => L
  | m + 1, k, L => it m (k + 1) (Nat.lcm L (k + 1))

theorem it_zero (k L : ℕ) : it 0 k L = L := rfl

theorem it_succ (m k L : ℕ) : it (m + 1) k L = it m (k + 1) (Nat.lcm L (k + 1)) := rfl

theorem it_g : ∀ m k, it m k (g k) = g (k + m)
  | 0, k => by rw [it_zero, Nat.add_zero]
  | m + 1, k => by
    rw [it_succ, ← g_succ k, it_g m (k + 1)]
    congr 1
    omega

def run : ℕ → ℕ → ℕ → ℕ → Bool × ℕ × ℕ
  | 0, _, L, P => (Nat.ble (L * L) P, L, P)
  | m + 1, k, L, P =>
      let r := run m (k + 1) (Nat.lcm L (k + 1)) (P * 8)
      (Nat.ble (L * L) P && r.1, r.2.1, r.2.2)

theorem run_state : ∀ m k L P,
    (run m k L P).2.1 = it m k L ∧ (run m k L P).2.2 = P * 8 ^ m
  | 0, k, L, P => by simp [run, it]
  | m + 1, k, L, P => by
    have h := run_state m (k + 1) (Nat.lcm L (k + 1)) (P * 8)
    simp only [run]
    refine ⟨?_, ?_⟩
    · rw [h.1, it_succ]
    · rw [h.2, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 8 (8 ^ m)]

theorem run_sound : ∀ m k L P, (run m k L P).1 = true → L = g k → P = 8 ^ k →
    ∀ j ≤ m, g (k + j) ^ 2 ≤ 8 ^ (k + j) := by
  intro m
  induction m with
  | zero =>
    intro k L P h hL hP j hj
    have hj0 : j = 0 := by omega
    subst hj0
    simp only [run] at h
    have hle : L * L ≤ P := Nat.le_of_ble_eq_true h
    have hk : g k ^ 2 ≤ 8 ^ k := by
      rw [hL, hP] at hle
      rw [Nat.pow_two]
      exact hle
    simpa using hk
  | succ m ih =>
    intro k L P h hL hP j hj
    simp only [run] at h
    rw [Bool.and_eq_true] at h
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · have hle : L * L ≤ P := Nat.le_of_ble_eq_true h.1
      have hk : g k ^ 2 ≤ 8 ^ k := by
        rw [hL, hP] at hle
        rw [Nat.pow_two]
        exact hle
      simpa using hk
    · have hL2 : Nat.lcm L (k + 1) = g (k + 1) := by rw [hL, g_succ]
      have hP2 : P * 8 = 8 ^ (k + 1) := by rw [hP, Nat.pow_succ]
      have hstep := ih (k + 1) (Nat.lcm L (k + 1)) (P * 8) h.2 hL2 hP2 (j - 1) (by omega)
      have hke : k + 1 + (j - 1) = k + j := by omega
      rw [hke] at hstep
      exact hstep

def blocks : ℕ → ℕ → ℕ → ℕ → ℕ → Bool × ℕ × ℕ
  | 0, _, _, L, P => (true, L, P)
  | b + 1, m, k, L, P =>
      let r := run m k L P
      let s := blocks b m (k + m + 1) (Nat.lcm r.2.1 (k + m + 1)) (r.2.2 * 8)
      (r.1 && s.1, s.2.1, s.2.2)

theorem blocks_sound : ∀ b m k L P, (blocks b m k L P).1 = true → L = g k → P = 8 ^ k →
    ∀ j, j < b * (m + 1) → g (k + j) ^ 2 ≤ 8 ^ (k + j) := by
  intro b
  induction b with
  | zero =>
    intro m k L P h hL hP j hj
    omega
  | succ b ih =>
    intro m k L P h hL hP j hj
    rw [Nat.succ_mul] at hj
    simp only [blocks] at h
    rw [Bool.and_eq_true] at h
    rcases Nat.lt_or_ge m j with hjm | hjm
    · have hst := run_state m k L P
      have hL2 : Nat.lcm (run m k L P).2.1 (k + m + 1) = g (k + m + 1) := by
        rw [hst.1, hL, it_g m k, ← g_succ (k + m)]
      have hP2 : (run m k L P).2.2 * 8 = 8 ^ (k + m + 1) := by
        rw [hst.2, hP, ← Nat.pow_add, Nat.pow_succ]
      have hstep := ih m (k + m + 1) (Nat.lcm (run m k L P).2.1 (k + m + 1))
        ((run m k L P).2.2 * 8) h.2 hL2 hP2 (j - (m + 1)) (by omega)
      have hke : k + m + 1 + (j - (m + 1)) = k + j := by omega
      rw [hke] at hstep
      exact hstep
    · exact run_sound m k L P h.1 hL hP j hjm

theorem cert : (blocks 101 99 0 1 1).1 = true := by decide

theorem goal : ∀ x1 ≤ (10000 : ℕ), Nat.lcmUpto x1 ^ (2 : ℕ) ≤ (8 : ℕ) ^ x1 := by
  intro x1 hx
  have h := blocks_sound 101 99 0 1 1 cert (by simp [g_zero]) (by simp) x1 (by omega)
  simpa [g_eq_lcmUpto] using h

end Conjectures.Cuts.Task38cf5717fc4b85f8c687d628_aux

theorem Conjectures.Cuts.Task38cf5717fc4b85f8c687d628 :
    ∀ x1 ≤ (10000 : ℕ), x1.lcmUpto ^ (2 : ℕ) ≤ (8 : ℕ) ^ x1 :=
  Conjectures.Cuts.Task38cf5717fc4b85f8c687d628_aux.goal
