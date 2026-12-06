import Goldbach.Barrier2Blocks
import Goldbach.BarrierWeight

/-! # The antithetic weight and its pointwise properties -/

namespace Goldbach.Barrier2

open Finset BarrierWeightAux

noncomputable section

/-- The six equiprobable values encode one fair bit. -/
def sign (k : Fin 6) : ℝ := if (k : ℕ) % 2 = 0 then 1 else -1

lemma abs_sign (k : Fin 6) : |sign k| = 1 := by unfold sign; split_ifs <;> norm_num

lemma sum_sign : ∑ k : Fin 6, sign k = 0 := by
  norm_num [sign, Fin.sum_univ_succ]

def atom (r n : ℕ) : ℝ := if n = r then 1 else 0

/-- The signed redistribution within one of the two intervals of a block. -/
def transfer {N : ℕ} (e : Edge N) (n : ℕ) : ℝ :=
  primeLog (left e) * (atom (left e) n - atom (right e) n)

/-- The mass clipped at the larger endpoint to give the two endpoints a common mean. -/
def gapLoss {N : ℕ} (e : Edge N) (n : ℕ) : ℝ :=
  (primeLog (right e) - primeLog (left e)) * atom (right e) n

def boundaryLoss (N n : ℕ) : ℝ := if N ≤ n ∨ 2 * n = N then primeLog n else 0

def partnerLoss (N n : ℕ) : ℝ := if n ∈ deletedPartners N then primeLog n else 0

/-- Both intervals in a block use the same bit. The retained endpoint of each interval gets
twice the smaller log. The two reflected partners use opposite endpoint positions. -/
def weight (N : ℕ) (σ : Fin N → Fin 6) (n : ℕ) : ℝ :=
  primeLog n - boundaryLoss N n - partnerLoss N n +
    ∑ e : Edge N, (sign (σ (choiceIndex e.1)) * transfer e n - gapLoss e n)

lemma primeLog_mono {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (h : a ≤ b) :
    primeLog a ≤ primeLog b := by
  rw [primeLog_of_prime ha, primeLog_of_prime hb]
  exact Real.log_le_log (by exact_mod_cast ha.pos) (by exact_mod_cast h)

lemma primeLog_le_log {n N : ℕ} (h : n ≤ N) : primeLog n ≤ Real.log N := by
  by_cases hp : n.Prime
  · rw [primeLog_of_prime hp]
    exact Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast h)
  · simpa [primeLog, hp] using Real.log_natCast_nonneg N

lemma deletedPartner_spec {N n : ℕ} (h : n ∈ deletedPartners N) :
    N < 2 * n ∧ n < N := by
  obtain ⟨p, hp, rfl⟩ := mem_image.mp h
  obtain ⟨_, hp, hlt, _⟩ := lower_mem.mp (unmatched_mem.mp hp).1
  have := hp.pos
  exact ⟨by omega, by omega⟩

lemma endpoint_not_boundary {N n : ℕ} {e : Edge N}
    (h : n = left e ∨ n = right e) : ¬ (N ≤ n ∨ 2 * n = N) := by
  obtain ⟨i, b⟩ := e
  have hf := lower_mem.mp (eligible_mem.mp (first_mem i)).1
  have hs := lower_mem.mp (eligible_mem.mp (second_mem i)).1
  have hfpos := hf.2.1.pos
  have hspos := hs.2.1.pos
  cases b <;> simp only [left, right, Bool.false_eq_true, if_false, if_true] at h <;> omega

private lemma endpoint_not_partner {N n : ℕ} {e : Edge N}
    (h : n = left e ∨ n = right e) : n ∉ deletedPartners N := by
  obtain ⟨i, b⟩ := e
  intro hm
  have hlarge := (deletedPartner_spec hm).1
  cases b
  · change n = first i ∨ n = second i at h
    have hf := (lower_mem.mp (eligible_mem.mp (first_mem i)).1).2.2.1
    have hs := (lower_mem.mp (eligible_mem.mp (second_mem i)).1).2.2.1
    omega
  · change n = N - second i ∨ n = N - first i at h
    obtain ⟨p, hp, hpn⟩ := mem_image.mp hm
    obtain ⟨hp', hnot⟩ := unmatched_mem.mp hp
    have hpN := (lower_mem.mp hp').1
    apply hnot
    exact ⟨i, by omega⟩

private lemma transfer_and_gap_zero {N n : ℕ} {e : Edge N}
    (hl : n ≠ left e) (hr : n ≠ right e) : transfer e n = 0 ∧ gapLoss e n = 0 := by
  simp [transfer, gapLoss, atom, hl, hr]

lemma weight_off_edges {N n : ℕ} (σ : Fin N → Fin 6)
    (h : ∀ e : Edge N, n ≠ left e ∧ n ≠ right e) :
    weight N σ n = primeLog n - boundaryLoss N n - partnerLoss N n := by
  unfold weight
  rw [sum_eq_zero, add_zero]
  intro e _
  obtain ⟨ht, hg⟩ := transfer_and_gap_zero (h e).1 (h e).2
  rw [ht, hg, mul_zero, sub_zero]

private lemma weight_at_edge {N n : ℕ} (σ : Fin N → Fin 6) (e : Edge N)
    (h : n = left e ∨ n = right e) :
    weight N σ n = primeLog n + (sign (σ (choiceIndex e.1)) * transfer e n - gapLoss e n) := by
  have hmem : n ∈ Icc (left e) (right e) := by
    rcases h with rfl | rfl <;> exact mem_Icc.mpr ⟨by have := left_lt_right e; omega,
      by have := left_lt_right e; omega⟩
  rw [weight, boundaryLoss, if_neg (endpoint_not_boundary h), partnerLoss,
    if_neg (endpoint_not_partner h), sub_zero, sub_zero]
  congr 1
  refine sum_eq_single e (fun f _ hfe => ?_) (by simp)
  have hd := Finset.disjoint_left.mp (intervals_disjoint hfe.symm) hmem
  have hle := (left_lt_right f).le
  have hl : n ≠ left f := fun hn => hd (mem_Icc.mpr ⟨hn.ge, hn ▸ hle⟩)
  have hr : n ≠ right f := fun hn => hd (mem_Icc.mpr ⟨hn ▸ hle, hn.le⟩)
  obtain ⟨ht, hg⟩ := transfer_and_gap_zero hl hr
  rw [ht, hg, mul_zero, sub_zero]

lemma weight_left {N : ℕ} (σ : Fin N → Fin 6) (e : Edge N) :
    weight N σ (left e) = (1 + sign (σ (choiceIndex e.1))) * primeLog (left e) := by
  rw [weight_at_edge σ e (Or.inl rfl)]
  simp [transfer, gapLoss, atom, (left_lt_right e).ne, add_mul]

lemma weight_right {N : ℕ} (σ : Fin N → Fin 6) (e : Edge N) :
    weight N σ (right e) = (1 - sign (σ (choiceIndex e.1))) * primeLog (left e) := by
  rw [weight_at_edge σ e (Or.inr rfl)]
  simp [transfer, gapLoss, atom, (left_lt_right e).ne.symm]
  ring

lemma weight_majorant (N : ℕ) (σ : Fin N → Fin 6) (n : ℕ) :
    0 ≤ weight N σ n ∧ weight N σ n ≤ 2 * primeLog n := by
  by_cases he : ∃ e : Edge N, n = left e ∨ n = right e
  · obtain ⟨e, he | he⟩ := he
    · rw [he, weight_left]
      have h0 := primeLog_nonneg (left e)
      unfold sign
      split_ifs <;> constructor <;> linarith
    · rw [he, weight_right]
      have h0 := primeLog_nonneg (left e)
      have h1 := primeLog_mono (endpoints e).1 (endpoints e).2.1 (left_lt_right e).le
      unfold sign
      split_ifs <;> constructor <;> linarith
  · push Not at he
    rw [weight_off_edges σ he]
    have h0 := primeLog_nonneg n
    unfold boundaryLoss partnerLoss
    split_ifs with hboundary hpartner hpartner
    · have := (deletedPartner_spec hpartner).1
      have := (deletedPartner_spec hpartner).2
      exfalso
      omega
    · constructor <;> linarith
    · constructor <;> linarith
    · constructor <;> linarith

lemma weight_boundary_zero {N n : ℕ} (σ : Fin N → Fin 6) (h : N ≤ n ∨ 2 * n = N) :
    weight N σ n = 0 := by
  have he : ∀ e : Edge N, n ≠ left e ∧ n ≠ right e := by
    intro e
    exact ⟨fun he => endpoint_not_boundary (Or.inl he) h,
      fun he => endpoint_not_boundary (Or.inr he) h⟩
  have hp : n ∉ deletedPartners N := by
    intro hm
    obtain ⟨_, _⟩ := deletedPartner_spec hm
    omega
  rw [weight_off_edges σ he, boundaryLoss, if_pos h, partnerLoss, if_neg hp, sub_self, sub_zero]

lemma weight_partner_zero {N n : ℕ} (σ : Fin N → Fin 6) (h : n ∈ deletedPartners N) :
    weight N σ n = 0 := by
  have he : ∀ e : Edge N, n ≠ left e ∧ n ≠ right e := by
    intro e
    exact ⟨fun he => endpoint_not_partner (Or.inl he) h,
      fun he => endpoint_not_partner (Or.inr he) h⟩
  obtain ⟨_, _⟩ := deletedPartner_spec h
  rw [weight_off_edges σ he, boundaryLoss, if_neg (by omega), partnerLoss, if_pos h, sub_zero, sub_self]

private lemma support {N n : ℕ} {σ : Fin N → Fin 6} (h : weight N σ n ≠ 0) :
    n.Prime ∧ n < N := by
  refine ⟨?_, lt_of_not_ge fun hn => h (weight_boundary_zero σ (Or.inl hn))⟩
  by_contra hp
  have h' := weight_majorant N σ n
  simp only [primeLog, if_neg hp, mul_zero] at h'
  exact h (le_antisymm h'.2 h'.1)

private lemma weight_mul_opposite {N : ℕ} (σ : Fin N → Fin 6) (i : Block N) (b c : Bool) :
    weight N σ (left (i, b)) * weight N σ (right (i, c)) = 0 := by
  rw [weight_left, weight_right]
  unfold sign
  dsimp only
  split_ifs <;> ring

private lemma no_pair_ordered {N a b : ℕ} (σ : Fin N → Fin 6) (hab : a + b = N) (hle : a ≤ b) :
    weight N σ a * weight N σ b = 0 := by
  by_contra hn
  obtain ⟨ha, hb⟩ := mul_ne_zero_iff.mp hn
  obtain ⟨hap, haN⟩ := support ha
  obtain ⟨hbp, _⟩ := support hb
  have hne : a ≠ b := fun h => ha (weight_boundary_zero σ (Or.inr (by omega)))
  have hNb : N - a = b := by omega
  have hlo : a ∈ barrier2LowerPartners N :=
    lower_mem.mpr ⟨haN, hap, by omega, hNb.symm ▸ hbp⟩
  by_cases h : ∃ i : Block N, a = first i ∨ a = second i
  · obtain ⟨i, h | h⟩ := h
    · apply hn
      have he : a = left (i, false) := h
      have he' : b = right (i, true) := hNb.symm.trans (congrArg (N - ·) h)
      rw [he, he']
      exact weight_mul_opposite σ i false true
    · apply hn
      have he : a = right (i, false) := h
      have he' : b = left (i, true) := hNb.symm.trans (congrArg (N - ·) h)
      rw [he, he', mul_comm]
      exact weight_mul_opposite σ i true false
  · exact hb (weight_partner_zero σ (mem_image.mpr ⟨a, unmatched_mem.mpr ⟨hlo, h⟩, hNb⟩))

theorem weight_basic (N : ℕ) (σ : Fin N → Fin 6) : IsBarrierWeight N (weight N σ) := by
  refine ⟨fun _ => support, fun n => ?_, fun a b hab => ?_⟩
  · have h := weight_majorant N σ n
    exact ⟨h.1, by linarith [h.2, primeLog_nonneg n]⟩
  · rcases le_total a b with h | h
    · exact no_pair_ordered σ hab h
    · rw [mul_comm]
      exact no_pair_ordered σ ((Nat.add_comm b a).trans hab) h

theorem weight_exact {N n : ℕ} (hN : 17 ≤ N) (σ : Fin N → Fin 6)
    (hn : n ≤ barrier2Cutoff N) : weight N σ n = primeLog n := by
  have hc := barrier2Cutoff_le N
  have he : ∀ e : Edge N, n ≠ left e ∧ n ≠ right e := by
    intro e
    have hl := (endpoints e).2.2.1
    have hr := left_lt_right e
    omega
  have hp : n ∉ deletedPartners N := by
    intro hm
    have := (deletedPartner_spec hm).1
    omega
  rw [weight_off_edges σ he, boundaryLoss, if_neg (by omega), partnerLoss, if_neg hp,
    sub_zero, sub_zero]

end
end Goldbach.Barrier2
