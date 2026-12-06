import Goldbach.LinnikWindowsAuxLift

/-! Averaging the split windows over all starting positions. -/

namespace Goldbach.Linnik.Windows

open Finset
open scoped Classical

noncomputable section

private lemma sum_rotate {E : Type*} [AddCommMonoid E] (f : ℕ → E) {l k : ℕ} (hk : k ≤ l) :
    (∑ s ∈ range l, f ((s + k) % l)) = ∑ s ∈ range l, f s := by
  let b := l - k
  have hb : b + k = l := Nat.sub_add_cancel hk
  calc
    _ = ∑ s ∈ range (b+k), f ((s+k) % l) := congrArg (fun a => ∑ s ∈ range a, f ((s+k) % l)) hb.symm
    _ = (∑ s ∈ range b, f ((s+k) % l)) + ∑ t ∈ range k, f ((b+t+k) % l) :=
      sum_range_add (fun s => f ((s+k) % l)) b k
    _ = (∑ s ∈ range b, f (k+s)) + ∑ t ∈ range k, f t := by
      congr 1
      · refine sum_congr rfl fun s hs => ?_
        have hs' := mem_range.mp hs
        rw [Nat.mod_eq_of_lt (by omega : s+k < l), Nat.add_comm]
      · refine sum_congr rfl fun t ht => ?_
        have ht' := (mem_range.mp ht).trans_le hk
        rw [show b+t+k = l+t by omega, Nat.add_mod_left, Nat.mod_eq_of_lt ht']
    _ = ∑ s ∈ range (k+b), f s := by rw [sum_range_add, add_comm]
    _ = _ := congrArg (fun a => ∑ s ∈ range a, f s) ((Nat.add_comm k b).trans hb)

private lemma split_sum {E : Type*} [AddCommMonoid E] (f : ℕ → E) {l m s : ℕ}
    (hm : m ≤ l) (hs : s < l) :
    let i := lowLen l m s
    let j := highLen l m s
    (∑ k ∈ range m, f ((s+k) % l)) = (∑ k ∈ range i, f k) + ∑ k ∈ range j, f (s+k) := by
  let i := lowLen l m s
  let j := highLen l m s
  obtain ⟨hsum, hi, hj⟩ := split_lengths hm hs
  have hij : j+i = m := by simpa only [Nat.add_comm] using hsum
  change _ = (∑ k ∈ range i, f k) + ∑ k ∈ range j, f (s+k)
  calc
    _ = ∑ k ∈ range (j+i), f ((s+k) % l) := congrArg (fun a => ∑ k ∈ range a, f ((s+k) % l)) hij.symm
    _ = (∑ k ∈ range j, f ((s+k) % l)) + ∑ k ∈ range i, f ((s+(j+k)) % l) :=
      sum_range_add (fun k => f ((s+k) % l)) j i
    _ = (∑ k ∈ range j, f (s+k)) + ∑ k ∈ range i, f k := by
      congr 1
      · refine sum_congr rfl fun k hk => ?_
        have hk' : k < j := mem_range.mp hk
        have hj' : s+j ≤ l := hj
        rw [Nat.mod_eq_of_lt (by omega : s+k < l)]
      · refine sum_congr rfl fun k hk => ?_
        have hk' : k < i := mem_range.mp hk
        have hi' : i ≤ s := hi
        have heq : s+j = l := by
          have hnot : ¬m ≤ l-s := by
            intro h
            have hz : i = 0 := by simp [i, lowLen, highLen, min_eq_left h]
            omega
          dsimp [j, highLen]
          rw [min_eq_right (by omega : l-s ≤ m)]
          omega
        rw [show s+(j+k) = l+k by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : k < l)]
    _ = _ := add_comm _ _

private def exponentPhase (α : ℝ) (k : ℕ) : ℂ := e ((2 : ℝ)^(k+1)*α)

private lemma G_eq_sum_range (l : ℕ) (α : ℝ) : G l α = ∑ k ∈ range l, exponentPhase α k := by
  have h : Icc 1 l = Ico 1 (l+1) := by ext k; simp only [mem_Icc, mem_Ico]; omega
  rw [G, h, sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel, exponentPhase, Nat.add_comm 1]

private lemma blocks_eq_cyclic (l m s : ℕ) (hm : m ≤ l) (hs : s < l) (α : ℝ) :
    blocks (lowLen l m s) (highLen l m s) (liftPoint s α) =
      (∑ k ∈ range m, exponentPhase α ((s+k) % l)) / (m : ℂ) := by
  let i := lowLen l m s
  let j := highLen l m s
  have h₁ : block i (2*α) = ∑ k ∈ range i, exponentPhase α k := by
    unfold block
    refine sum_congr rfl fun k _ => ?_
    unfold exponentPhase
    congr 1
    rw [pow_succ]
    ring
  have h₂ : block j ((2 : ℝ)^(s+1)*α) = ∑ k ∈ range j, exponentPhase α (s+k) := by
    unfold block
    refine sum_congr rfl fun k _ => ?_
    unfold exponentPhase
    congr 1
    rw [show s+k+1 = k+(s+1) by omega, pow_add]
    ring
  have hLen : i + j = m := (split_lengths hm hs).1
  change (block i (2*α) + block j ((2 : ℝ)^(s+1)*α)) / ((i+j : ℕ) : ℂ) = _
  rw [h₁, h₂, split_sum (exponentPhase α) hm hs, hLen]

private lemma sum_cyclic_blocks {l m : ℕ} (hm : 0 < m) (hml : m ≤ l) (α : ℝ) :
    (∑ s ∈ range l, blocks (lowLen l m s) (highLen l m s) (liftPoint s α)) = G l α := by
  calc
    _ = ∑ s ∈ range l, (∑ k ∈ range m, exponentPhase α ((s+k) % l)) / (m : ℂ) :=
      sum_congr rfl fun s hs => blocks_eq_cyclic l m s hml (mem_range.mp hs) α
    _ = (∑ k ∈ range m, ∑ s ∈ range l, exponentPhase α ((s+k) % l)) / (m : ℂ) := by
      rw [← sum_div, sum_comm]
    _ = (∑ _ ∈ range m, G l α) / (m : ℂ) := by
      congr 1
      refine sum_congr rfl fun k hk => ?_
      rw [sum_rotate (exponentPhase α) ((mem_range.mp hk).le.trans hml), ← G_eq_sum_range]
    _ = _ := by simp [nsmul_eq_mul, Nat.cast_ne_zero.mpr hm.ne']

theorem exists_bad_window {l m : ℕ} (hm : 0 < m) (hml : m ≤ l)
    (hc : Convex ℝ (region lam)) {α : ℝ} (hα : zMean l α ∉ region lam) :
    ∃ s < l, liftPoint s α ∈ productBad (lowLen l m s) (highLen l m s) lam := by
  by_contra h
  have hAll (s : ℕ) (hs : s ∈ range l) :
      blocks (lowLen l m s) (highLen l m s) (liftPoint s α) ∈ region lam := by
    by_contra hh
    exact h ⟨s, mem_range.mp hs, hh⟩
  have hl : (0 : ℝ) < l := Nat.cast_pos.mpr (hm.trans_le hml)
  have hWeight : (∑ _ ∈ range l, (1 : ℝ)) = l := by simp
  have hCenter := hc.centerMass_mem (w := fun _ => (1 : ℝ)) (fun _ _ => zero_le_one)
    (show 0 < ∑ _ ∈ range l, (1 : ℝ) by rwa [hWeight]) hAll
  apply hα
  simpa [centerMass, hWeight, sum_cyclic_blocks hm hml, zMean, Complex.real_smul,
    div_eq_mul_inv, mul_comm] using hCenter

end

end Goldbach.Linnik.Windows
