import Goldbach.DoubleSieve5VarianceAuxBox

/-! Split a list of prime intervals at dyadic endpoints with uniform logarithmic cost. -/

namespace Goldbach.DS5Variance

open Finset DSBox DS5Plan
open scoped Classical

noncomputable section

private theorem split_budget {X d h : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    {Z B : ℝ} (hZ : 2 ≤ Z) (hB : 0 ≤ B) {N : ℕ} (hN : 0 < N)
    (hbound : ∀ l : List (ℝ × ℝ), 2 ≤ l.length → l.length ≤ 7 →
      (∀ e ∈ l, Z ≤ e.1 ∧ e.1 ≤ e.2 ∧ e.2 ≤ 2 * e.1) → Var χ l (Icc (X / 8) (3 * X)) h ≤ B)
    (pre tail : List (ℝ × ℝ)) (hdeg : 2 ≤ (pre ++ tail).length) (hdeg' : (pre ++ tail).length ≤ 7)
    (hp : ∀ e ∈ pre, Z ≤ e.1 ∧ e.1 ≤ e.2 ∧ e.2 ≤ 2 * e.1)
    (ht : ∀ e ∈ tail, Z ≤ e.1 ∧ e.1 ≤ e.2 ∧ e.2 ≤ 2 ^ N) :
    Var χ (pre ++ tail) (Icc (X / 8) (3 * X)) h ≤ B * (N : ℝ) ^ (2 * tail.length) := by
  induction tail generalizing pre with
  | nil => simpa using hbound pre (by simpa using hdeg) (by simpa using hdeg') hp
  | cons e l ih =>
    have he := ht e List.mem_cons_self
    let c := cut (fun _ => e.1) (fun _ => e.2) 0
    have hc : Monotone c := cut_mono (fun _ => e.1) (fun _ => e.2) 0
    have hc₀ : c 0 = e.1 := cut_zero (by linarith [he.1]) he.2.1
    have hcN : c N = e.2 := cut_top he.2.2
    have htail (a : ℝ × ℝ) (ha : a ∈ l) := ht a (List.mem_cons_of_mem _ ha)
    have hpre₀ (a : ℝ × ℝ) (ha : a ∈ pre) : 1 < a.1 ∧ a.1 ≤ a.2 :=
      ⟨by linarith [(hp a ha).1], (hp a ha).2.1⟩
    have hsplit := Var_split_le χ pre hc N l (fun _ =>
      ⟨hpre₀, by rw [hc₀]; linarith [he.1], fun a ha => ⟨by linarith [(htail a ha).1], (htail a ha).2.1⟩⟩)
      (Icc (X / 8) (3 * X)) h (Bd := B * (N : ℝ) ^ (2 * l.length)) (fun i _ => by
        have hle : c i ≤ c (i + 1) := hc (Nat.le_succ i)
        have hlo : Z ≤ c i := he.1.trans
          (lo_le_cut (lo := fun _ => e.1) (hi := fun _ => e.2) (i := 0) he.2.1 i)
        have hhi : c (i + 1) ≤ 2 * c i := by
          rcases lt_or_eq_of_le hle with hlt | hEq
          · exact (cut_dyadic (lo := fun _ => e.1) (hi := fun _ => e.2) (i := 0) hlt).2
          · rw [← hEq]
            linarith
        let q : ℝ × ℝ := (c i, c (i + 1))
        have hp' : ∀ a ∈ pre ++ [q], Z ≤ a.1 ∧ a.1 ≤ a.2 ∧ a.2 ≤ 2 * a.1 := by
          intro a ha
          rcases List.mem_append.mp ha with ha | ha
          · exact hp a ha
          · rw [List.mem_singleton.mp ha]
            exact ⟨hlo, hle, hhi⟩
        simpa only [List.append_assoc, List.singleton_append, q] using
          (ih (pre ++ [q]) (by simpa [List.length_append] using hdeg)
            (by simpa [List.length_append] using hdeg') hp' htail))
    rw [hc₀, hcN, Prod.mk.eta] at hsplit
    refine hsplit.trans_eq ?_
    rw [List.length_cons, Nat.mul_succ, pow_add]
    ring

theorem prime_box_window_intervals (H : DirichletLZerosOnLine) {t : ℝ} (ht : 1 / 8 < t) (ht' : t < 1 / 7) :
    ∃ (C : ℝ) (K : ℕ), 0 < C ∧ ∀ (X d h : ℕ) [NeZero d]
      (χ : DirichletCharacter ℂ d) (l : List (ℝ × ℝ)),
      3 ≤ X → d ≤ X → 1 ≤ h → h ≤ X → 2 ≤ l.length → l.length ≤ 7 →
      (∀ e ∈ l, max 2 (x X ^ t) ≤ e.1 ∧ e.1 ≤ e.2 ∧ e.2 ≤ x X ^ 2) →
      Var χ l (Icc (X / 8) (3 * X)) h ≤
        C * L X ^ K * (x X * h + (if χ = 1 then x X * (h : ℝ) ^ 2 / (x X ^ t) else 0)) := by
  obtain ⟨C, K, hC, hV⟩ := ds5_prime_box_window H t ht ht'
  refine ⟨C * 4 ^ (14 : ℕ), K + 14, by positivity, ?_⟩
  intro X d h _ χ l hX hd hh1 hhX hlen hlen' hl
  let Z := max 2 (x X ^ t)
  let N := 2 * (Nat.log 2 X + 1)
  let B := C * L X ^ K * (x X * h + (if χ = 1 then x X * (h : ℝ) ^ 2 / (x X ^ t) else 0))
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  have hL := DSBox.one_le_L X (by omega)
  have hB : 0 ≤ B := by dsimp [B]; split_ifs <;> positivity
  have hN₀ : 0 < N := by dsimp [N]; omega
  have hNtop : x X ^ 2 ≤ (2 : ℝ) ^ N := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) X
    have h' : x X ≤ (2 : ℝ) ^ (Nat.log 2 X + 1) := by unfold x; exact_mod_cast h.le
    dsimp [N]
    rw [mul_comm 2, pow_mul]
    exact pow_le_pow_left₀ hx.le h' _
  have hNlog : (N : ℝ) ≤ 4 * L X := by
    dsimp [N]
    push_cast
    have hm := natLog_le_L hX
    push_cast at hm
    linarith
  have hb (m : List (ℝ × ℝ)) (hm : 2 ≤ m.length) (hm' : m.length ≤ 7)
      (hm'' : ∀ e ∈ m, Z ≤ e.1 ∧ e.1 ≤ e.2 ∧ e.2 ≤ 2 * e.1) :
      Var χ m (Icc (X / 8) (3 * X)) h ≤ B := by
    refine le_trans (le_of_eq ?_) (hV X d h χ m hX hd hh1 hhX hm hm' hm'')
    unfold Var Wbox
    refine sum_congr rfl fun s _ => ?_
    apply congrArg (fun w : ℂ => ‖w‖ ^ 2)
    split_ifs <;> push_cast <;> ring
  have hs := split_budget χ (Z := Z) (B := B) (le_max_left ..) hB hN₀ hb [] l
    (by simpa) (by simpa) (by simp)
    (fun e he => ⟨(hl e he).1, (hl e he).2.1, (hl e he).2.2.trans hNtop⟩)
  refine (by simpa using hs : Var χ l (Icc (X / 8) (3 * X)) h ≤ B * (N : ℝ) ^ (2 * l.length)).trans ?_
  have hr : (N : ℝ) ^ (2 * l.length) ≤ (4 * L X) ^ (14 : ℕ) :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hNlog _).trans
      (pow_le_pow_right₀ (by linarith) (by omega))
  exact (mul_le_mul_of_nonneg_left hr hB).trans_eq (by dsimp [B]; ring)

end

end Goldbach.DS5Variance
