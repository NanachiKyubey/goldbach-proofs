import Goldbach.Linnik4Defs
import Goldbach.LinnikWindowsAuxCyclic

/-!
# Module 4W (auxiliary): cyclic windows of the two components `(u, v)`

Port of `LinnikWindowsAuxCyclic` to the pair `(Ge, Go)`. Position `k` of the cycle carries the
exponent `k + 1` and sends `e (2^(k+1) α)` to the first component (`Ge`, even exponents) or to the
second (`Go`, odd exponents). The window of `m` consecutive positions starting at `s` splits into
the low block (positions `0, …, i - 1`, `block2 1 i (2α)`) and the high block (positions
`s, …, s + j - 1`, `block2 (s+1) j (2^(s+1) α)`): its mean is
`blocks2 i j (s+1) (liftPoint s α)`. The mean of the `l` window means is `uv l α`, and `region2 F c`
is convex, so a point outside has a window mean outside.
-/

namespace Goldbach.Linnik4.Win

open Finset Goldbach.Linnik Goldbach.Linnik.Windows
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
    (∑ k ∈ range m, f ((s+k) % l)) =
      (∑ k ∈ range (lowLen l m s), f k) + ∑ k ∈ range (highLen l m s), f (s+k) := by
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

/-- The phase of the exponent `k + 1`. -/
private def ephase (α : ℝ) (k : ℕ) : ℂ := e ((2 : ℝ)^(k+1) * α)

/-- Position `k` of the cycle, as a pair `(even part, odd part)`. -/
private def pairAt (α : ℝ) (k : ℕ) : ℂ × ℂ :=
  (if Even (k+1) then ephase α k else 0, if Odd (k+1) then ephase α k else 0)

private lemma Ge_eq_range (l : ℕ) (α : ℝ) : Ge l α = ∑ k ∈ range l, (pairAt α k).1 := by
  have h : Icc 1 l = Ico 1 (l+1) := by ext k; simp only [mem_Icc, mem_Ico]; omega
  unfold Ge evens
  rw [Finset.sum_filter, h, sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel, pairAt, ephase]
  exact sum_congr rfl fun k _ => by rw [Nat.add_comm 1 k]

private lemma Go_eq_range (l : ℕ) (α : ℝ) : Go l α = ∑ k ∈ range l, (pairAt α k).2 := by
  have h : Icc 1 l = Ico 1 (l+1) := by ext k; simp only [mem_Icc, mem_Ico]; omega
  unfold Go odds
  rw [Finset.sum_filter, h, sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel, pairAt, ephase]
  exact sum_congr rfl fun k _ => by rw [Nat.add_comm 1 k]

private lemma block2_eq_sum (par n : ℕ) (y : ℝ) (f : ℕ → ℂ × ℂ)
    (hf : ∀ k < n, f k = (if Even (k + par) then e ((2 : ℝ)^k * y) else 0,
      if Odd (k + par) then e ((2 : ℝ)^k * y) else 0)) :
    block2 par n y = ∑ k ∈ range n, f k := by
  rw [sum_congr rfl (fun k hk => hf k (mem_range.mp hk))]
  refine Prod.ext ?_ ?_
  · simp [block2, Finset.sum_filter, Prod.fst_sum]
  · simp [block2, Finset.sum_filter, Prod.snd_sum]

private lemma low_block (i : ℕ) (α : ℝ) :
    block2 1 i (2 * α) = ∑ k ∈ range i, pairAt α k := by
  apply block2_eq_sum
  intro k _
  have h : (2 : ℝ)^(k+1) * α = (2 : ℝ)^k * (2 * α) := by rw [pow_succ]; ring
  simp only [pairAt, ephase, h]

private lemma high_block (s j : ℕ) (α : ℝ) :
    block2 (s+1) j ((2 : ℝ)^(s+1) * α) = ∑ k ∈ range j, pairAt α (s + k) := by
  apply block2_eq_sum
  intro k _
  have h : (2 : ℝ)^(k+(s+1)) * α = (2 : ℝ)^k * ((2 : ℝ)^(s+1) * α) := by
    rw [pow_add]
    ring
  have hp : s + k + 1 = k + (s+1) := by omega
  simp only [pairAt, ephase, hp, h]

private lemma blocks2_eq_cyclic (l m s : ℕ) (hm : m ≤ l) (hs : s < l) (α : ℝ) :
    blocks2 (lowLen l m s) (highLen l m s) (s+1) (liftPoint s α) =
      ((m : ℝ)⁻¹) • ∑ k ∈ range m, pairAt α ((s+k) % l) := by
  have hLen : lowLen l m s + highLen l m s = m := (split_lengths hm hs).1
  rw [split_sum (pairAt α) hm hs, ← low_block, ← high_block]
  have hl : liftPoint s α = (2 * α, (2 : ℝ)^(s+1) * α) := rfl
  unfold blocks2
  rw [hl, hLen]
  refine Prod.ext ?_ ?_
  · simp [Complex.real_smul, div_eq_inv_mul, mul_add]
  · simp [Complex.real_smul, div_eq_inv_mul, mul_add]

private lemma sum_cyclic_blocks2 {l m : ℕ} (hm : 0 < m) (hml : m ≤ l) (α : ℝ) :
    (∑ s ∈ range l, blocks2 (lowLen l m s) (highLen l m s) (s+1) (liftPoint s α)) =
      ∑ k ∈ range l, pairAt α k := by
  calc
    _ = ∑ s ∈ range l, ((m : ℝ)⁻¹) • ∑ k ∈ range m, pairAt α ((s+k) % l) :=
      sum_congr rfl fun s hs => blocks2_eq_cyclic l m s hml (mem_range.mp hs) α
    _ = ((m : ℝ)⁻¹) • ∑ k ∈ range m, ∑ s ∈ range l, pairAt α ((s+k) % l) := by
      rw [← smul_sum, sum_comm]
    _ = ((m : ℝ)⁻¹) • ∑ k ∈ range m, ∑ s ∈ range l, pairAt α s := by
      congr 1
      refine sum_congr rfl fun k hk => ?_
      exact sum_rotate (pairAt α) ((mem_range.mp hk).le.trans hml)
    _ = _ := by
      rw [sum_const, card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm.ne'), one_smul]

/-- `(u, v)(α)` is the average of the window means. -/
theorem uv_eq_cyclic {l m : ℕ} (hm : 0 < m) (hml : m ≤ l) (α : ℝ) :
    uv l α = ∑ s ∈ range l, (l : ℝ)⁻¹ •
      blocks2 (lowLen l m s) (highLen l m s) (s+1) (liftPoint s α) := by
  rw [← smul_sum, sum_cyclic_blocks2 hm hml α]
  refine Prod.ext ?_ ?_
  · simp [uv, Ge_eq_range, Complex.real_smul, div_eq_inv_mul, Prod.fst_sum]
  · simp [uv, Go_eq_range, Complex.real_smul, div_eq_inv_mul, Prod.snd_sum]

theorem region2_convex (F : List HalfSpace) (c : ℝ) : Convex ℝ (region2 F c) := by
  intro p hp q hq a b ha hb hab h hh
  have hp' := hp h hh
  have hq' := hq h hh
  have hev : h.eval (a • p + b • q) = a * h.eval p + b * h.eval q := by
    simp only [HalfSpace.eval, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  rw [hev]
  calc
    a * h.eval p + b * h.eval q ≤ a * (c * h.b) + b * (c * h.b) :=
      add_le_add (mul_le_mul_of_nonneg_left hp' ha) (mul_le_mul_of_nonneg_left hq' hb)
    _ = (a + b) * (c * h.b) := by ring
    _ = c * h.b := by rw [hab, one_mul]

/-- A point outside `region2 F c` has a bad window. -/
theorem exists_bad_window2 {l m : ℕ} (hm : 0 < m) (hml : m ≤ l) (F : List HalfSpace) (c : ℝ)
    {α : ℝ} (hα : uv l α ∉ region2 F c) :
    ∃ s < l, liftPoint s α ∈ productBad2 (region2 F c) (lowLen l m s) (highLen l m s) (s+1) := by
  by_contra h
  have hAll : ∀ s ∈ range l,
      blocks2 (lowLen l m s) (highLen l m s) (s+1) (liftPoint s α) ∈ region2 F c := by
    intro s hs
    by_contra hh
    exact h ⟨s, mem_range.mp hs, hh⟩
  have hl : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  apply hα
  rw [uv_eq_cyclic hm hml α]
  exact (region2_convex F c).sum_mem (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg l))
    (by simp [hl]) hAll

end

end Goldbach.Linnik4.Win
