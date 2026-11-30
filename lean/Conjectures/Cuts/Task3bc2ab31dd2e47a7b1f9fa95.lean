import Mathlib

namespace Task3bc2ab31dd2e47a7b1f9fa95Aux

theorem padd {a b x y : ℕ} (hx : ∃ e : Fin a → ℕ, x = ∑ i, 2 ^ e i)
    (hy : ∃ e : Fin b → ℕ, y = ∑ i, 2 ^ e i) :
    ∃ e : Fin (a + b) → ℕ, x + y = ∑ i, 2 ^ e i := by
  obtain ⟨e1, h1⟩ := hx
  obtain ⟨e2, h2⟩ := hy
  refine ⟨Fin.append e1 e2, ?_⟩
  rw [h1, h2, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

theorem pcast {a b x : ℕ} (h : a = b) (hx : ∃ e : Fin a → ℕ, x = ∑ i, 2 ^ e i) :
    ∃ e : Fin b → ℕ, x = ∑ i, 2 ^ e i := by
  subst h
  exact hx

theorem pone (a : ℕ) : ∃ e : Fin 1 → ℕ, 2 ^ a = ∑ i, 2 ^ e i :=
  ⟨fun _ => a, by simp⟩

theorem pzero : ∃ e : Fin 0 → ℕ, (0 : ℕ) = ∑ i, 2 ^ e i :=
  ⟨fun _ => 0, by simp⟩

theorem psplit : ∀ t a : ℕ, t ≤ a → ∃ e : Fin (t + 1) → ℕ, 2 ^ a = ∑ i, 2 ^ e i := by
  intro t
  induction t with
  | zero =>
    intro a _
    exact pone a
  | succ t ih =>
    intro a ha
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    have h1 := ih a' (by omega)
    have h2 := padd h1 (pone a')
    have h3 : 2 ^ a' + 2 ^ a' = 2 ^ (a' + 1) := by ring
    rw [h3] at h2
    exact h2

theorem pones : ∀ r : ℕ, ∃ e : Fin r → ℕ, 2 ^ r - 1 = ∑ i, 2 ^ e i := by
  intro r
  induction r with
  | zero => exact ⟨fun _ => 0, by simp⟩
  | succ r ih =>
    have h := padd ih (pone r)
    have h3 : 2 ^ r - 1 + 2 ^ r = 2 ^ (r + 1) - 1 := by
      have h4 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
      rw [pow_succ]
      omega
    rw [h3] at h
    exact h

theorem plow : ∀ r o : ℕ, o < 2 ^ (r + 1) - 1 →
    ∃ p, p ≤ r ∧ ∃ e : Fin p → ℕ, o = ∑ i, 2 ^ e i := by
  intro r
  induction r with
  | zero =>
    intro o ho
    have h2 : (2 : ℕ) ^ (0 + 1) - 1 = 1 := by norm_num
    rw [h2] at ho
    have h0 : o = 0 := by omega
    subst h0
    exact ⟨0, le_refl 0, pzero⟩
  | succ r ih =>
    intro o ho
    have hp : 2 ^ (r + 1 + 1) = 2 ^ (r + 1) + 2 ^ (r + 1) := by ring
    have h1 : 1 ≤ 2 ^ (r + 1) := Nat.one_le_two_pow
    rw [hp] at ho
    rcases lt_trichotomy o (2 ^ (r + 1) - 1) with h | h | h
    · obtain ⟨p, hp1, hp2⟩ := ih o h
      exact ⟨p, by omega, hp2⟩
    · subst h
      exact ⟨r + 1, le_refl _, pones (r + 1)⟩
    · obtain ⟨p, hp1, hp2⟩ := ih (o - 2 ^ (r + 1)) (by omega)
      have h2 := padd hp2 (pone (r + 1))
      have h3 : o - 2 ^ (r + 1) + 2 ^ (r + 1) = o := by omega
      rw [h3] at h2
      exact ⟨p + 1, by omega, h2⟩

theorem pfin (g : ℕ → ℕ) (T : Finset ℕ) :
    ∃ e : Fin T.card → ℕ, ∑ i ∈ T, 2 ^ g i = ∑ i, 2 ^ e i := by
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact pcast Finset.card_empty.symm pzero
  | insert a T ha ih =>
    have h := padd (pone (g a)) ih
    rw [Finset.sum_insert ha]
    have hc := Finset.card_insert_of_notMem ha
    exact pcast (by omega) h

theorem prep (k r : ℕ) (S : Finset ℕ) (hS : S.card = k) (hk : 0 < k) (o : ℕ)
    (ho : o < 2 ^ (r + 1) - 1) :
    ∃ e : Fin (k + r) → ℕ, 2 ^ (r + 1) * (∑ i ∈ S, 2 ^ i) + o = ∑ i, 2 ^ e i := by
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨j, hj⟩ := hne
  obtain ⟨p, hp1, hp2⟩ := plow r o ho
  have h1 := pfin (fun i => i + (r + 1)) (S.erase j)
  have h2 := psplit (r - p) (j + (r + 1)) (by omega)
  have h3 := padd (padd h1 h2) hp2
  have hce := Finset.card_erase_of_mem hj
  have hc : (S.erase j).card + (r - p + 1) + p = k + r := by omega
  have hs : ∑ i ∈ S.erase j, 2 ^ (i + (r + 1)) + 2 ^ (j + (r + 1)) + o
      = 2 ^ (r + 1) * (∑ i ∈ S, 2 ^ i) + o := by
    have e1 : ∑ i ∈ S.erase j, 2 ^ (i + (r + 1)) = ∑ i ∈ S.erase j, 2 ^ (r + 1) * 2 ^ i :=
      Finset.sum_congr rfl (fun i _ => by ring)
    have e2 : (2 : ℕ) ^ (j + (r + 1)) = 2 ^ (r + 1) * 2 ^ j := by ring
    have e3 := Finset.add_sum_erase S (fun i => 2 ^ (r + 1) * 2 ^ i) hj
    rw [e1, e2, Finset.mul_sum, ← e3]
    ring
  obtain ⟨e, he⟩ := pcast hc h3
  exact ⟨e, hs.symm.trans he⟩

end Task3bc2ab31dd2e47a7b1f9fa95Aux

theorem Conjectures.Cuts.Task3bc2ab31dd2e47a7b1f9fa95 : (∀ (x1 x2 x3 : ℕ), (0 : ℕ) < x2 → x2 ≤ x1 → ∃ (x6 : Finset ℕ), x1.choose x2 ≤ x6.card ∧ ∀ x7 ∈ x6, x7 < (2 : ℕ) ^ x1 ∧ ∀ x9 < (2 : ℕ) ^ (x3 + (1 : ℕ)) - (1 : ℕ), ∃ (x11 : Fin (x2 + x3) → ℕ), (2 : ℕ) * ((2 : ℕ) ^ (x3 + (1 : ℕ)) * x7 + x9) = ∑ x12 : Fin (x2 + x3), (2 : ℕ) ^ (x11 x12 + (1 : ℕ))) := by
  intro L k r hk hkL
  refine ⟨(Finset.powersetCard k (Finset.range L)).image (fun S => ∑ i ∈ S, 2 ^ i), ?_, ?_⟩
  · refine le_of_eq ?_
    rw [Finset.card_image_of_injective _ (Finset.geomSum_injective (le_refl 2)),
      Finset.card_powersetCard, Finset.card_range]
  · intro c hc
    rw [Finset.mem_image] at hc
    obtain ⟨S, hS, rfl⟩ := hc
    rw [Finset.mem_powersetCard] at hS
    refine ⟨Nat.geomSum_lt (le_refl 2) (fun i hi => Finset.mem_range.mp (hS.1 hi)), ?_⟩
    intro o ho
    obtain ⟨e, he⟩ := Task3bc2ab31dd2e47a7b1f9fa95Aux.prep k r S hS.2 hk o ho
    refine ⟨e, ?_⟩
    rw [he, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
