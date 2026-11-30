import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring.RingNF

namespace Conjectures.Cuts
noncomputable section
open Finset

open scoped BigOperators

private def pack (s : ℕ) (A : Finset ℕ) : ℕ := ∑ i ∈ A, 2 ^ (s * i)

private theorem pack_bitIndices (s : ℕ) (hs : 0 < s) (A : Finset ℕ) :
    (pack s A).bitIndices = (A.sort).map (fun i => s * i) := by
  have hsorted : ((A.sort).map (fun i => s * i)).SortedLT := by
    rw [List.sortedLT_iff_pairwise, List.pairwise_map]
    exact (A.sortedLT_sort.pairwise).imp fun {a b} hab =>
      Nat.mul_lt_mul_of_pos_left hab hs
  have hsum :
      (((A.sort).map (fun i => s * i)).map (fun k => 2 ^ k)).sum = pack s A := by
    simpa only [List.map_map, Function.comp_def, Finset.sort_toFinset, pack] using
      (List.sum_toFinset (fun i : ℕ => 2 ^ (s * i))
        (A.sort_nodup (· ≤ ·))).symm
  rw [← hsum]
  exact Nat.bitIndices_sum_map_two_pow hsorted

private theorem pack_testBit (s : ℕ) (hs : 0 < s) (A : Finset ℕ) (k : ℕ) :
    (pack s A).testBit k = true ↔ ∃ i ∈ A, s * i = k := by
  rw [← Nat.mem_bitIndices, pack_bitIndices s hs]
  simp only [List.mem_map, Finset.mem_sort]

private def stamp (s first step count : ℕ) : ℕ :=
  ((((1 <<< (s * step * count)) - 1) / ((1 <<< (s * step)) - 1)) <<<
    (s * first))

private theorem stamp_eq (s first step count : ℕ) (hs : 0 < s)
    (hstep : 0 < step) :
    stamp s first step count =
      pack s ((Finset.range count).image (fun i => first + step * i)) := by
  have hbase : 1 < (2 : ℕ) ^ (s * step) :=
    Nat.one_lt_two_pow (Nat.ne_of_gt (Nat.mul_pos hs hstep))
  have hgeom :
      ((2 : ℕ) ^ (s * step * count) - 1) / (2 ^ (s * step) - 1) =
        ∑ i ∈ Finset.range count, (2 ^ (s * step)) ^ i := by
    rw [pow_mul,
      ← geom_sum_mul_of_one_le (Nat.le_of_lt hbase) count,
      Nat.mul_div_cancel _ (Nat.sub_pos_of_lt hbase)]
  have hinj : Function.Injective (fun i : ℕ => first + step * i) := by
    intro i j hij
    exact Nat.eq_of_mul_eq_mul_left hstep (Nat.add_left_cancel hij)
  simp only [stamp, Nat.shiftLeft_eq, one_mul]
  rw [hgeom, pack, Finset.sum_image hinj.injOn, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← pow_mul, ← pow_add]
  congr 1
  simp only [Nat.mul_add, Nat.mul_assoc, Nat.add_comm]

private theorem stamp_offset_dvd (a d j : ℕ) (hd : 0 < d) :
    d ∣ a + ((d - a % d) % d + d * j) := by
  have hfirst : d ∣ a + (d - a % d) % d := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod_mod, ← Nat.mod_add_mod a d (d - a % d),
      Nat.add_sub_of_le (Nat.le_of_lt (Nat.mod_lt a hd)), Nat.mod_self]
  simpa only [Nat.add_assoc] using dvd_add hfirst (dvd_mul_right d j)

private def cachedBad (a : ℕ) (ts : List (ℕ × ℕ)) : ℕ :=
  ts.foldr (fun e acc => (e.2 <<< ((e.1 - a % e.1) % e.1)) ||| acc) 0

private def cachedWord (w a : ℕ) (ts : List (ℕ × ℕ)) : ℕ :=
  let full := (1 <<< w) - 1
  full ^^^ (full &&& cachedBad a ts)

private theorem stamp_template_dvd (d k : ℕ) (hd : 0 < d) :
    ∀ j, (stamp 1 0 d k).testBit j = true → d ∣ j := by
  intro j hj
  rw [stamp_eq 1 0 d k (by decide) hd] at hj
  obtain ⟨i, hi, hij⟩ := (pack_testBit 1 (by decide) _ j).mp hj
  have hij' : i = j := by simpa only [Nat.one_mul] using hij
  obtain ⟨q, _, hq⟩ := Finset.mem_image.mp hi
  refine ⟨q, ?_⟩
  simpa only [Nat.zero_add] using hij'.symm.trans hq.symm

private theorem cachedBad_prime (a : ℕ) (ts : List (ℕ × ℕ))
    (ht : ∀ e ∈ ts, 2 ≤ e.1 ∧ e.1 < a ∧
      ∀ j, e.2.testBit j = true → e.1 ∣ j)
    (i : ℕ) (hp : (a + i).Prime) :
    (cachedBad a ts).testBit i = false := by
  revert ht
  induction ts with
  | nil =>
      intro _
      simp [cachedBad]
  | cons e ts ih =>
      intro ht
      have he : 2 ≤ e.1 ∧ e.1 < a ∧
          ∀ j, e.2.testBit j = true → e.1 ∣ j :=
        ht e List.mem_cons_self
      have hts : ∀ f ∈ ts, 2 ≤ f.1 ∧ f.1 < a ∧
          ∀ j, f.2.testBit j = true → f.1 ∣ j := by
        intro f hf
        exact ht f (List.mem_cons_of_mem e hf)
      have hd : 0 < e.1 := lt_of_lt_of_le (by decide : 0 < 2) he.1
      have hhead : (e.2 <<< ((e.1 - a % e.1) % e.1)).testBit i = false := by
        apply Bool.eq_false_iff.mpr
        intro hbit
        rw [Nat.testBit_shiftLeft] at hbit
        obtain ⟨hshift, htemplate⟩ := Bool.and_eq_true_iff.mp hbit
        have hle : (e.1 - a % e.1) % e.1 ≤ i := of_decide_eq_true hshift
        have hoff : e.1 ∣ a + (e.1 - a % e.1) % e.1 := by
          simpa only [Nat.mul_zero, Nat.add_zero] using stamp_offset_dvd a e.1 0 hd
        have hdiv : e.1 ∣ a + i := by
          have hsum := dvd_add hoff (he.2.2 _ htemplate)
          simpa only [Nat.add_assoc, Nat.add_sub_of_le hle] using hsum
        have hne : e.1 ≠ 1 := ne_of_gt (show 1 < e.1 from he.1)
        have heq : a + i = e.1 := (hp.dvd_iff_eq hne).mp hdiv
        exact (ne_of_gt (lt_of_lt_of_le he.2.1 (Nat.le_add_right a i))) heq
      change ((e.2 <<< ((e.1 - a % e.1) % e.1)) ||| cachedBad a ts).testBit i = false
      rw [Nat.testBit_lor, hhead, ih hts]
      rfl

private theorem cachedWord_sound (w a : ℕ) (ts : List (ℕ × ℕ))
    (ht : ∀ e ∈ ts, 2 ≤ e.1 ∧ e.1 < a ∧
      ∀ j, e.2.testBit j = true → e.1 ∣ j) :
    ∃ S : Finset ℕ, S ⊆ Finset.range w ∧
      (∀ i < w, (a + i).Prime → i ∈ S) ∧
      cachedWord w a ts = pack 1 S := by
  classical
  let S : Finset ℕ := (Finset.range w).filter
    (fun i => (cachedBad a ts).testBit i = false)
  refine ⟨S, ?_, ?_, ?_⟩
  · intro i hi
    exact (Finset.mem_filter.mp hi).1
  · intro i hi hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,
      cachedBad_prime a ts ht i hp⟩
  · apply Nat.eq_of_testBit_eq
    intro i
    have hclear : (cachedWord w a ts).testBit i = true ↔
        i < w ∧ (cachedBad a ts).testBit i = false := by
      simp only [cachedWord, Nat.shiftLeft_eq, Nat.one_mul,
        Nat.testBit_xor, Nat.testBit_land, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < w <;>
        cases (cachedBad a ts).testBit i <;> simp [hi]
    rw [Bool.eq_iff_iff, hclear, pack_testBit 1 (by decide)]
    simp only [Nat.one_mul, exists_eq_right, S, Finset.mem_filter, Finset.mem_range]

private def digitWeight (i : ℕ) : ℕ := 2 ^ (16 * (i / 16))
private def massWord (S : Finset ℕ) : ℕ := ∑ i ∈ S, digitWeight i
private def cellRead (m off : ℕ) : ℕ := (((m >>> off) % (1 <<< 1024)) % 65535)

private def foldDigits (w word : ℕ) : ℕ :=
  let stencil := stamp 1 0 16 (w / 16 + 1)
  ((List.range 16).map fun r => (word >>> r) &&& stencil).sum

private theorem foldDigits_correct (w : ℕ) (S : Finset ℕ)
    (hs : S ⊆ Finset.range w) :
    foldDigits w (pack 1 S) = massWord S := by
  classical
  have lane (r : ℕ) (hr : r < 16) :
      ((pack 1 S >>> r) &&& stamp 1 0 16 (w / 16 + 1)) =
        ∑ i ∈ S.filter (fun i => i % 16 = r), digitWeight i := by
    let T := S.filter (fun i => i % 16 = r)
    have hbits :
        ((pack 1 S >>> r) &&& stamp 1 0 16 (w / 16 + 1)) =
          pack 16 (T.image (fun i => i / 16)) := by
      rw [stamp_eq 1 0 16 (w / 16 + 1) (by decide) (by decide)]
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Bool.eq_iff_iff, Nat.testBit_land,
        Bool.and_eq_true_eq_eq_true_and_eq_true, Nat.testBit_shiftRight]
      simp only [pack_testBit 1 (by decide), pack_testBit 16 (by decide),
        Nat.one_mul, Nat.zero_add, exists_eq_right]
      constructor
      · rintro ⟨hkS, hkStencil⟩
        obtain ⟨q, _, hqk⟩ := Finset.mem_image.mp hkStencil
        have hrem : (r + k) % 16 = r := by omega
        have hdiv : (r + k) / 16 = q := by omega
        refine ⟨q, Finset.mem_image.mpr ⟨r + k, ?_, hdiv⟩, hqk⟩
        exact Finset.mem_filter.mpr ⟨hkS, hrem⟩
      · rintro ⟨q, hq, hqk⟩
        obtain ⟨i, hi, hiq⟩ := Finset.mem_image.mp hq
        obtain ⟨hiS, hir⟩ := Finset.mem_filter.mp hi
        have hindex : r + k = i := by omega
        constructor
        · simpa only [hindex] using hiS
        · have hiw : i < w := Finset.mem_range.mp (hs hiS)
          refine Finset.mem_image.mpr ⟨q, Finset.mem_range.mpr ?_, hqk⟩
          omega
    have hinj : Set.InjOn (fun i : ℕ => i / 16) (T : Set ℕ) := by
      intro i hi j hj hij
      have hri : i % 16 = r := (Finset.mem_filter.mp hi).2
      have hrj : j % 16 = r := (Finset.mem_filter.mp hj).2
      change i / 16 = j / 16 at hij
      omega
    calc
      _ = pack 16 (T.image (fun i => i / 16)) := hbits
      _ = ∑ i ∈ S.filter (fun i => i % 16 = r), digitWeight i := by
        rw [pack, Finset.sum_image hinj]
        rfl
  calc
    foldDigits w (pack 1 S) =
        ∑ r ∈ Finset.range 16,
          ((pack 1 S >>> r) &&& stamp 1 0 16 (w / 16 + 1)) := by
      rw [foldDigits, ← List.sum_toFinset
        (fun r => (pack 1 S >>> r) &&& stamp 1 0 16 (w / 16 + 1))
        (List.nodup_range (n := 16))]
      rfl
    _ = ∑ r ∈ Finset.range 16,
        ∑ i ∈ S.filter (fun i => i % 16 = r), digitWeight i :=
      Finset.sum_congr rfl (fun r hr => lane r (Finset.mem_range.mp hr))
    _ = massWord S :=
      Finset.sum_fiberwise_of_maps_to
        (s := S) (t := Finset.range 16) (g := fun i : ℕ => i % 16)
        (fun i _ => Finset.mem_range.mpr (Nat.mod_lt i (by decide))) digitWeight

private theorem cellRead_weight_le (i : ℕ) : digitWeight i ≤ 2 ^ i := by
  unfold digitWeight
  exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem cellRead_mass_lt (S : Finset ℕ) (b : ℕ)
    (hS : S ⊆ Finset.range b) : massWord S < 2 ^ b := by
  have hgeom : (∑ i ∈ Finset.range b, (2 : ℕ) ^ i) = 2 ^ b - 1 := by
    simpa using geom_sum_mul_of_one_le (show 1 ≤ (2 : ℕ) by decide) b
  have hpos : 0 < (2 : ℕ) ^ b := by positivity
  calc
    massWord S ≤ ∑ i ∈ S, (2 : ℕ) ^ i :=
      Finset.sum_le_sum fun i _ => cellRead_weight_le i
    _ ≤ ∑ i ∈ Finset.range b, (2 : ℕ) ^ i :=
      Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => Nat.zero_le _)
    _ = 2 ^ b - 1 := hgeom
    _ < 2 ^ b := by omega

private theorem cellRead_weight_shift (i b : ℕ) (hb : 16 ∣ b) (hi : b ≤ i) :
    digitWeight i = 2 ^ b * digitWeight (i - b) := by
  have hb0 : b % 16 = 0 := Nat.mod_eq_zero_of_dvd hb
  have hexp : 16 * (i / 16) = b + 16 * ((i - b) / 16) := by omega
  unfold digitWeight
  rw [hexp, pow_add]

private theorem cellRead_mass_cut (S : Finset ℕ) (b : ℕ) (hb : 16 ∣ b) :
    massWord S = massWord (S.filter (fun i => i < b)) +
      2 ^ b * massWord ((S.filter (fun i => b ≤ i)).image (fun i => i - b)) := by
  classical
  have hinj : Set.InjOn (fun i : ℕ => i - b)
      (↑(S.filter (fun i => b ≤ i)) : Set ℕ) := by
    intro i hi j hj hij
    have hi' : b ≤ i := (Finset.mem_filter.mp hi).2
    have hj' : b ≤ j := (Finset.mem_filter.mp hj).2
    change i - b = j - b at hij
    omega
  calc
    massWord S = massWord (S.filter (fun i => i < b)) +
        massWord (S.filter (fun i => b ≤ i)) := by
      simpa only [massWord, not_lt] using
        (Finset.sum_filter_add_sum_filter_not S (fun i => i < b) digitWeight).symm
    _ = massWord (S.filter (fun i => i < b)) +
        2 ^ b * massWord ((S.filter (fun i => b ≤ i)).image (fun i => i - b)) := by
      congr 1
      unfold massWord
      rw [Finset.sum_image hinj, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      exact cellRead_weight_shift i b hb (Finset.mem_filter.mp hi).2

private theorem cellRead_mass_div (S : Finset ℕ) (b : ℕ) (hb : 16 ∣ b) :
    massWord S / 2 ^ b =
      massWord ((S.filter (fun i => b ≤ i)).image (fun i => i - b)) := by
  have hlow : massWord (S.filter (fun i => i < b)) < 2 ^ b :=
    cellRead_mass_lt _ b (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
  rw [cellRead_mass_cut S b hb, Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt hlow, Nat.zero_add]

private theorem cellRead_mass_mod (S : Finset ℕ) (b : ℕ) (hb : 16 ∣ b) :
    massWord S % 2 ^ b = massWord (S.filter (fun i => i < b)) := by
  have hlow : massWord (S.filter (fun i => i < b)) < 2 ^ b :=
    cellRead_mass_lt _ b (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
  rw [cellRead_mass_cut S b hb, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlow]

private theorem cellRead_mass_count (S : Finset ℕ) (hsmall : S.card < 65535) :
    massWord S % 65535 = S.card := by
  have hbase : (2 : ℕ) ^ 16 % 65535 = 1 % 65535 := by decide
  have hweight (i : ℕ) : digitWeight i % 65535 = 1 % 65535 := by
    rw [digitWeight, pow_mul, Nat.pow_mod, hbase, ← Nat.pow_mod, one_pow]
  calc
    massWord S % 65535 = (∑ i ∈ S, digitWeight i % 65535) % 65535 :=
      Finset.sum_nat_mod S 65535 digitWeight
    _ = (∑ _i ∈ S, (1 : ℕ) % 65535) % 65535 := by simp only [hweight]
    _ = (∑ _i ∈ S, (1 : ℕ)) % 65535 :=
      (Finset.sum_nat_mod S 65535 (fun _ => 1)).symm
    _ = S.card % 65535 := by simp
    _ = S.card := Nat.mod_eq_of_lt hsmall

private theorem cellRead_correct (S : Finset ℕ) (off : ℕ) (ha : 16 ∣ off) :
    cellRead (massWord S) off =
      (S.filter (fun i => off ≤ i ∧ i < off + 1024)).card := by
  classical
  let T : Finset ℕ := (S.filter (fun i => off ≤ i)).image (fun i => i - off)
  let U : Finset ℕ := T.filter (fun i => i < 1024)
  let V : Finset ℕ := S.filter (fun i => off ≤ i ∧ i < off + 1024)
  have himage : U = V.image (fun i => i - off) := by
    ext j
    constructor
    · intro hj
      obtain ⟨hjT, hjbound⟩ := Finset.mem_filter.mp hj
      obtain ⟨i, hi, hij⟩ := Finset.mem_image.mp hjT
      obtain ⟨hiS, hioff⟩ := Finset.mem_filter.mp hi
      refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hiS, hioff, ?_⟩, hij⟩
      omega
    · intro hj
      obtain ⟨i, hi, hij⟩ := Finset.mem_image.mp hj
      obtain ⟨hiS, hioff, hibound⟩ := Finset.mem_filter.mp hi
      apply Finset.mem_filter.mpr
      constructor
      · exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hiS, hioff⟩, hij⟩
      · omega
  have hinj : Set.InjOn (fun i : ℕ => i - off) (↑V : Set ℕ) := by
    intro i hi j hj hij
    have hi' : off ≤ i := (Finset.mem_filter.mp hi).2.1
    have hj' : off ≤ j := (Finset.mem_filter.mp hj).2.1
    change i - off = j - off at hij
    omega
  have hcard : U.card = V.card := by
    rw [himage, Finset.card_image_of_injOn hinj]
  have hU : U ⊆ Finset.range 1024 := by
    intro i hi
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
  have hsmall : U.card < 65535 := by
    have hle := Finset.card_le_card hU
    rw [Finset.card_range] at hle
    omega
  change (((massWord S >>> off) % (1 <<< 1024)) % 65535) = V.card
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.one_mul,
    cellRead_mass_div S off ha]
  change (massWord T % 2 ^ 1024) % 65535 = V.card
  rw [cellRead_mass_mod T 1024 (by decide)]
  change massWord U % 65535 = V.card
  rw [cellRead_mass_count U hsmall, hcard]

private theorem wideCellBound (base off : ℕ) (S : Finset ℕ)
    (allP : ∀ j < 524288, (base + 1 + j).Prime → j ∈ S)
    (fits : off + 1024 ≤ 524288) (aligned : 16 ∣ off) :
    ((Finset.range 1024).filter (fun i => ((base+off)+1+i).Prime)).card ≤ cellRead (massWord S) off := by
  classical
  rw [cellRead_correct S off aligned]
  apply Finset.card_le_card_of_injOn (fun i : ℕ => off+i)
  · intro i hi
    obtain ⟨hir,hp⟩ := Finset.mem_filter.mp hi
    have ilt := Finset.mem_range.mp hir
    change off + i ∈ S.filter (fun j => off ≤ j ∧ j < off + 1024)
    refine Finset.mem_filter.mpr ⟨allP (off+i) (by omega) ?_, by omega, by omega⟩
    convert hp using 1 <;> omega
  · intro i _ j _ h
    exact Nat.add_left_cancel h

private theorem theta_step (a w b : ℕ) (ha : 1 ≤ a)
    (hb : ((Finset.range w).filter (fun i => Nat.Prime (a + 1 + i))).card ≤ b) :
    Chebyshev.theta (a + w : ℕ) - Chebyshev.theta (a : ℕ) ≤
      (b : ℝ) * Real.log (↑(a + w : ℕ)) := by
  classical
  have htheta (n : ℕ) :
      Chebyshev.theta (n : ℝ) =
        ∑ p ∈ range (n + 1), if Nat.Prime p then Real.log (p : ℝ) else 0 := by
    have hI : Icc 0 n = range (n + 1) := by
      ext p
      simp only [mem_Icc, mem_range, Nat.zero_le, true_and]
      omega
    rw [Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast, hI, sum_filter]
  have hwindow :
      Chebyshev.theta (a + w : ℕ) - Chebyshev.theta (a : ℕ) =
        ∑ i ∈ (range w).filter (fun i => Nat.Prime (a + 1 + i)),
          Real.log (↑(a + 1 + i : ℕ)) := by
    rw [htheta (a + w), htheta a,
      show a + w + 1 = (a + 1) + w by omega,
      sum_range_add, add_sub_cancel_left, sum_filter]
  have hlog_nonneg : 0 ≤ Real.log (↑(a + w : ℕ)) := by
    apply Real.log_nonneg
    exact_mod_cast (show 1 ≤ a + w by omega)
  rw [hwindow]
  calc
    (∑ i ∈ (range w).filter (fun i => Nat.Prime (a + 1 + i)),
        Real.log (↑(a + 1 + i : ℕ))) ≤
        ∑ _i ∈ (range w).filter (fun i => Nat.Prime (a + 1 + i)),
          Real.log (↑(a + w : ℕ)) := by
      apply sum_le_sum
      intro i hi
      have hiw : i < w := mem_range.mp (mem_filter.mp hi).1
      apply Real.log_le_log
      · exact_mod_cast (show 0 < a + 1 + i by omega)
      · exact_mod_cast (show a + 1 + i ≤ a + w by omega)
    _ = (((range w).filter (fun i => Nat.Prime (a + 1 + i))).card : ℝ) *
        Real.log (↑(a + w : ℕ)) := by
      simp only [sum_const, nsmul_eq_mul]
    _ ≤ (b : ℝ) * Real.log (↑(a + w : ℕ)) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb) hlog_nonneg

private theorem log_step (a w Q : ℕ) (ha : 0 < a) (hQ : 0 < Q) :
    Real.log (↑(a + w : ℕ)) ≤ Real.log (a : ℝ) +
      (↑((Q * w) / a + 1 : ℕ) : ℝ) / (Q : ℝ) := by
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hQR : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hawR : (0 : ℝ) < (↑(a + w : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < a + w by omega)
  have hquot : Q * w < ((Q * w) / a + 1) * a := by
    have hmod : (Q * w) % a < a := Nat.mod_lt (Q * w) ha
    have hdiv := Nat.mod_add_div (Q * w) a
    nlinarith only [hmod, hdiv]
  have hquotR : (Q : ℝ) * (w : ℝ) ≤
      (↑((Q * w) / a + 1 : ℕ) : ℝ) * (a : ℝ) := by
    exact_mod_cast hquot.le
  have hfrac : (w : ℝ) / (a : ℝ) ≤
      (↑((Q * w) / a + 1 : ℕ) : ℝ) / (Q : ℝ) := by
    apply (div_le_div_iff₀ haR hQR).2
    simpa only [mul_comm] using hquotR
  have hratio : (↑(a + w : ℕ) : ℝ) / (a : ℝ) - 1 ≤
      (↑((Q * w) / a + 1 : ℕ) : ℝ) / (Q : ℝ) := by
    calc
      (↑(a + w : ℕ) : ℝ) / (a : ℝ) - 1 = (w : ℝ) / (a : ℝ) := by
        rw [Nat.cast_add, add_div, div_self haR.ne', add_sub_cancel_left]
      _ ≤ _ := hfrac
  have hlog := Real.log_le_sub_one_of_pos (div_pos hawR haR)
  rw [Real.log_div hawR.ne' haR.ne'] at hlog
  linarith only [hlog, hratio]


private def trialDivisors : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621,2633,2647,2657,2659,2663,2671,2677,2683,2687,2689,2693,2699,2707,2711,2713,2719,2729,2731,2741,2749,2753,2767,2777,2789,2791,2797,2801,2803,2819,2833,2837,2843,2851,2857,2861,2879,2887,2897,2903,2909,2917,2927,2939,2953,2957,2963,2969,2971,2999,3001,3011,3019,3023,3037,3041,3049,3061,3067,3079,3083,3089,3109,3119,3121,3137,3163,3167,3169,3181,3187,3191,3203,3209,3217,3221,3229,3251,3253,3257,3259,3271,3299,3301,3307,3313,3319,3323,3329,3331,3343,3347,3359,3361,3371,3373,3389,3391,3407,3413,3433,3449,3457,3461,3463,3467,3469,3491,3499,3511,3517,3527,3529,3533,3539,3541,3547,3557,3559,3571,3581,3583,3593,3607,3613,3617,3623,3631,3637,3643,3659,3671,3673,3677,3691,3697,3701,3709,3719,3727,3733,3739,3761,3767,3769,3779,3793,3797,3803,3821,3823,3833,3847,3851,3853,3863,3877,3881,3889,3907,3911,3917,3919,3923,3929,3931,3943,3947,3967,3989,4001,4003,4007,4013,4019,4021,4027,4049,4051,4057,4073,4079,4091,4093,4099,4111,4127,4129,4133,4139,4153,4157,4159,4177,4201,4211,4217,4219,4229,4231,4241,4243,4253,4259,4261,4271,4273,4283,4289,4297,4327,4337,4339,4349,4357,4363,4373,4391,4397,4409,4421,4423,4441,4447,4451,4457,4463,4481,4483,4493,4507,4513,4517,4519,4523,4547,4549,4561,4567,4583,4591,4597,4603,4621,4637,4639,4643,4649,4651,4657,4663,4673,4679,4691,4703,4721,4723,4729,4733,4751,4759,4783,4787,4789,4793,4799,4801,4813,4817,4831,4861,4871,4877,4889,4903,4909,4919,4931,4933,4937,4943,4951,4957,4967,4969,4973,4987,4993,4999,5003,5009,5011,5021,5023,5039,5051,5059,5077,5081,5087,5099,5101,5107,5113,5119,5147,5153,5167,5171,5179,5189,5197,5209,5227,5231,5233,5237,5261,5273,5279,5281,5297,5303,5309,5323,5333,5347,5351,5381,5387,5393,5399,5407,5413,5417,5419,5431,5437,5441,5443,5449,5471,5477,5479,5483,5501,5503,5507,5519,5521,5527,5531,5557,5563,5569,5573,5581,5591,5623,5639,5641,5647,5651,5653,5657,5659,5669,5683,5689,5693,5701,5711,5717,5737,5741,5743,5749,5779,5783,5791,5801,5807,5813,5821,5827,5839,5843,5849,5851,5857,5861,5867,5869,5879,5881,5897,5903,5923,5927,5939,5953,5981,5987,6007,6011,6029,6037,6043,6047,6053,6067,6073,6079,6089,6091,6101,6113,6121,6131,6133,6143,6151,6163,6173,6197,6199,6203,6211,6217,6221,6229,6247,6257,6263,6269,6271,6277,6287,6299,6301,6311,6317,6323,6329,6337,6343,6353,6359,6361,6367,6373,6379,6389,6397,6421,6427,6449,6451,6469,6473,6481,6491,6521,6529,6547,6551,6553,6563,6569,6571,6577,6581,6599,6607,6619,6637,6653,6659,6661,6673,6679,6689,6691,6701,6703,6709,6719,6733,6737,6761,6763,6779,6781,6791,6793,6803,6823,6827,6829,6833,6841,6857,6863,6869,6871,6883,6899,6907,6911,6917,6947,6949,6959,6961,6967,6971,6977,6983,6991,6997,7001,7013,7019,7027,7039,7043,7057,7069,7079,7103,7109,7121,7127,7129,7151,7159,7177,7187,7193,7207,7211,7213,7219,7229,7237,7243,7247,7253,7283,7297,7307,7309,7321,7331,7333,7349,7351,7369,7393,7411,7417,7433,7451,7457,7459,7477,7481,7487,7489,7499,7507,7517,7523,7529,7537,7541,7547,7549,7559,7561,7573,7577,7583,7589,7591,7603,7607,7621,7639,7643,7649,7669,7673,7681,7687,7691,7699,7703,7717,7723,7727,7741,7753,7757,7759,7789,7793,7817,7823,7829,7841,7853,7867,7873,7877,7879,7883,7901,7907,7919,7927,7933,7937,7949,7951,7963,7993,8009,8011,8017,8039,8053,8059,8069,8081,8087,8089,8093,8101,8111,8117,8123,8147,8161,8167,8171,8179,8191,8209,8219,8221,8231,8233,8237,8243,8263,8269,8273,8287,8291,8293,8297,8311,8317,8329,8353,8363,8369,8377,8387,8389,8419,8423,8429,8431,8443,8447,8461,8467,8501,8513,8521,8527,8537,8539,8543,8563,8573,8581,8597,8599,8609,8623,8627,8629,8641,8647,8663,8669,8677,8681,8689,8693,8699,8707,8713,8719,8731,8737,8741,8747,8753,8761,8779,8783,8803,8807,8819,8821,8831,8837,8839,8849,8861,8863,8867,8887,8893,8923,8929,8933,8941,8951,8963,8969,8971,8999,9001,9007,9011,9013,9029,9041,9043,9049,9059,9067,9091,9103,9109,9127,9133,9137,9151,9157,9161,9173,9181,9187,9199,9203,9209,9221,9227,9239,9241,9257,9277,9281,9283,9293,9311,9319,9323,9337,9341,9343,9349,9371,9377,9391,9397,9403,9413,9419,9421,9431,9433,9437,9439,9461,9463,9467,9473,9479,9491,9497,9511,9521,9533,9539,9547,9551,9587,9601,9613,9619,9623,9629,9631,9643,9649,9661,9677,9679,9689,9697,9719,9721,9733,9739,9743,9749,9767,9769,9781,9787,9791,9803,9811,9817,9829,9833,9839,9851,9857,9859,9871,9883,9887,9901,9907,9923,9929,9931,9941,9949,9967,9973]

private theorem divisors_sound (d : ℕ) (hd : d ∈ trialDivisors) : 2 ≤ d ∧ d ≤ 10000 := by
  have h : trialDivisors.all (fun t => decide (2 ≤ t ∧ t ≤ 10000)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h d hd)

private def templates (w : ℕ) : List (ℕ × ℕ) := trialDivisors.map fun d => (d, stamp 1 0 d (w / d + 1))

private theorem templates_sound (w a : ℕ) (ha : 10000 < a) :
    ∀ e ∈ templates w, 2 ≤ e.1 ∧ e.1 < a ∧ ∀ j, e.2.testBit j = true → e.1 ∣ j := by
  intro e he
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he
  obtain ⟨lo,hi⟩ := divisors_sound d hd
  exact ⟨lo, lt_of_le_of_lt hi ha, stamp_template_dvd d _ (by omega)⟩

private def Span (a m : ℕ) : Prop :=
  Chebyshev.theta (a : ℝ) - Chebyshev.theta 67108864 ≤ (m : ℝ) / 1000000000 ∧
  ∀ x : ℝ, 67108864 ≤ x → x ≤ 100000000 → x ≤ (a : ℝ) →
    Chebyshev.theta x - Chebyshev.theta 67108864 ≤ x - 0.23 * √x - 67100616

private def Checkpoint (a ell m : ℕ) : Prop :=
  67108864 ≤ a ∧ Real.log (a : ℝ) ≤ (ell : ℝ) / 1000000000 ∧ Span a m

private theorem root_cap {x : ℝ} (h : x ≤ 100000000) : √x ≤ 10000 :=
  (Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 10000)).mpr (by linarith only [h])

private theorem initial_checkpoint : Checkpoint 67108864 18021826706 0 := by
  refine ⟨le_rfl, ?_, ?_, ?_⟩
  · change Real.log 67108864 ≤ (18021826706 : ℝ) / 1000000000
    rw [show (67108864 : ℝ) = 2 ^ 26 by norm_num, Real.log_pow]
    norm_num
    linarith only [Real.log_two_lt_d9]
  · norm_num
  · intro x hx hX hle
    have hroot := root_cap hX
    have eq : x = 67108864 := le_antisymm hle hx
    rw [eq, sub_self]; rw [eq] at hroot
    linarith only [hroot]

private theorem step_span (a m ell k : ℕ) (ha : 67108864 ≤ a)
    (hcount : ((Finset.range 1024).filter (fun i => (a+1+i).Prime)).card ≤ k)
    (hlog : Real.log (↑(a + 1024 : ℕ)) ≤ (ell : ℝ) / 1000000000) (old : Span a m)
    (budget : m + k*ell ≤ 1000000000 * (a - 67102916)) : Span (a+1024) (m + k*ell) := by
  have mass : Chebyshev.theta (↑(a + 1024 : ℕ)) - Chebyshev.theta 67108864 ≤
      (↑(m + k*ell : ℕ) : ℝ) / 1000000000 := calc
    _ = (Chebyshev.theta (↑(a + 1024 : ℕ)) - Chebyshev.theta (a : ℝ)) +
        (Chebyshev.theta (a : ℝ) - Chebyshev.theta 67108864) := by ring
    _ ≤ (k : ℝ) * ((ell : ℝ) / 1000000000) + (m : ℝ) / 1000000000 :=
      by exact add_le_add ((theta_step a 1024 k (by omega) hcount).trans (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg k))) old.1
    _ = _ := by push_cast; ring
  refine ⟨mass, ?_⟩
  intro x hx hX hr
  by_cases left : x ≤ (a : ℝ)
  · exact old.2 x hx hX left
  · have h₀ : 67102916 ≤ a := by omega
    have br : (↑(m + k*ell : ℕ) : ℝ) ≤ 1000000000 * ((a : ℝ) - 67102916) := by
      simpa only [Nat.cast_mul, Nat.cast_sub h₀, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr budget
    have hb := Chebyshev.theta_mono hr
    linarith only [hb, root_cap hX, lt_of_not_ge left, mass, br]

private def blockBudget (mword ell a finalMass : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
 | 0, _, _, m => decide (m ≤ finalMass)
 | n+1, org, off, m => let newmass := m + cellRead mword (org+off) * ell; decide (newmass ≤ 1000000000 * (a + off - 67102916)) && blockBudget mword ell a finalMass n org (off+1024) newmass

private theorem blockBudget_sound (word a ell out org : ℕ) (ha : 67108864 ≤ a)
    (hlog : Real.log (↑(a + 32768 : ℕ)) ≤ (ell : ℝ) / 1000000000)
    (counts : ∀ off : ℕ, 16 ∣ off → off + 1024 ≤ 32768 → ((Finset.range 1024).filter
      (fun i => ((a+off)+1+i).Prime)).card ≤ cellRead word (org+off)) (n : ℕ) :
    ∀ off m : ℕ, 16 ∣ off → off + n*1024 ≤ 32768 → Span (a+off) m →
      blockBudget word ell a out n org off m = true → Span (a+(off+n*1024)) out := by
  induction n with
  | zero =>
    intro off m _ _ old ok
    have hmo : m ≤ out := of_decide_eq_true ok
    have hspan : Span (a+off) out := ⟨old.1.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hmo) (by norm_num)), old.2⟩
    simpa only [Nat.zero_mul, Nat.add_zero] using hspan
  | succ n ih =>
    intro off m aligned room old ok
    let k := cellRead word (org+off)
    have hboth : decide (m + k*ell ≤ 1000000000*(a+off-67102916)) &&
        blockBudget word ell a out n org (off+1024) (m+k*ell) = true := ok
    obtain ⟨hg,hn⟩ := Bool.and_eq_true_iff.mp hboth
    have fit : off+1024 ≤ 32768 := by omega
    have hle : Real.log (↑(a+off+1024 : ℕ)) ≤ (ell : ℝ) / 1000000000 :=
      (Real.log_le_log (by exact_mod_cast (show 0 < a+off+1024 by omega))
        (by exact_mod_cast (show a+off+1024 ≤ a+32768 by omega))).trans hlog
    have nxt := step_span (a+off) m ell k (by omega) (counts off aligned fit) hle old (of_decide_eq_true hg)
    have hspan : Span (a+(off+1024)) (m+k*ell) := by simpa only [Nat.add_assoc] using nxt
    rw [show off + (n+1)*1024 = (off+1024)+n*1024 by omega]
    exact ih _ _ (by omega) (by omega) hspan hn


private theorem massCheckpointStep (a ell m ell' m' org word : ℕ) (old : Checkpoint a ell m)
    (hle : ell+(1000000000*32768/a+1) ≤ ell')
    (counts : ∀ off : ℕ, 16 ∣ off → off+1024 ≤ 32768 →
      ((Finset.range 1024).filter (fun i => ((a+off)+1+i).Prime)).card ≤ cellRead word (org+off))
    (hbudget : blockBudget word ell' a m' 32 org 0 m = true) : Checkpoint (a+32768) ell' m' := by
  obtain ⟨ha,hl,span⟩ := old
  have hi : Real.log (↑(a+32768 : ℕ)) ≤ (ell' : ℝ) / 1000000000 := calc
    _ ≤ Real.log (a : ℝ) + (↑(1000000000*32768/a+1 : ℕ) : ℝ) / 1000000000 := log_step a 32768 1000000000 (by omega) (by decide)
    _ ≤ (↑(ell+(1000000000*32768/a+1) : ℕ) : ℝ) / 1000000000 := by
      have aux (u : ℕ) : Real.log (a : ℝ) + (u : ℝ) / 1000000000 ≤ (↑(ell + u : ℕ) : ℝ) / 1000000000 := by
        rw [Nat.cast_add, add_div]; exact add_le_add hl le_rfl
      exact aux _
    _ ≤ _ := div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) (by norm_num)
  have hout := blockBudget_sound word a ell' m' org ha hi counts 32 0 m (by decide) (by decide) (by simpa only [Nat.add_zero] using span) hbudget
  exact ⟨by omega,hi,by simpa using hout⟩

private def groupBudget (mw base finalA finalEll finalM : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → ℕ → Bool
  | [], org, ell, m => decide (base+org=finalA ∧ ell=finalEll ∧ m=finalM)
  | (ell',m') :: tail, org, ell, m =>
      decide (ell+(1000000000*32768/(base+org)+1) ≤ ell') &&
        (blockBudget mw ell' (base+org) m' 32 org 0 m && groupBudget mw base finalA finalEll finalM tail (org+32768) ell' m')

private theorem groupBudget_sound (base finalA finalEll finalM mw : ℕ) (S : Finset ℕ)
    (hall : ∀ j < 524288, (base+1+j).Prime → j ∈ S) (hw : mw = massWord S) (rows : List (ℕ × ℕ)) :
    ∀ org ell m : ℕ, 16 ∣ org → org + rows.length * 32768 ≤ 524288 → Checkpoint (base+org) ell m →
      groupBudget mw base finalA finalEll finalM rows org ell m = true → Checkpoint finalA finalEll finalM := by
  induction rows with
  | nil =>
      intro org ell m _ _ old ok
      have hp : base+org=finalA ∧ ell=finalEll ∧ m=finalM := of_decide_eq_true ok
      simpa only [←hp.1,←hp.2.1,←hp.2.2] using old
  | cons next tail ih =>
      rcases next with ⟨ell',m'⟩
      intro org ell m aligned room old ok
      have hpair : decide (ell+(1000000000*32768/(base+org)+1) ≤ ell') &&
          (blockBudget mw ell' (base+org) m' 32 org 0 m && groupBudget mw base finalA finalEll finalM tail (org+32768) ell' m') = true := ok
      obtain ⟨hh,ht⟩ := Bool.and_eq_true_iff.mp hpair
      obtain ⟨hb,hrest⟩ := Bool.and_eq_true_iff.mp ht
      change org+(tail.length+1)*32768 ≤ 524288 at room
      have counts (off : ℕ) (ho : 16 ∣ off) (fit : off+1024 ≤ 32768) :
          ((Finset.range 1024).filter (fun i => (((base+org)+off)+1+i).Prime)).card ≤ cellRead mw (org+off) := by
        rw [hw]
        simpa only [Nat.add_assoc] using wideCellBound base (org+off) S hall (by omega) (dvd_add aligned ho)
      have next := massCheckpointStep (base+org) ell m ell' m' org mw old (of_decide_eq_true hh) counts hb
      exact ih (org+32768) ell' m' (by omega) (by omega) (by simpa only [Nat.add_assoc] using next) hrest

private def concreteMass (base : ℕ) : ℕ := foldDigits 524288 (cachedWord 524288 (base+1) (templates 524288))

private theorem wideStep (base ell m finalA finalEll finalM : ℕ) (rows : List (ℕ × ℕ))
    (old : Checkpoint base ell m) (size : rows.length ≤ 16)
    (ok : groupBudget (concreteMass base) base finalA finalEll finalM rows 0 ell m = true) : Checkpoint finalA finalEll finalM := by
  have lower := old.1
  obtain ⟨S,hS,hp,hw⟩ := cachedWord_sound 524288 (base+1) (templates 524288) (templates_sound _ _ (by omega))
  have eqm : concreteMass base = massWord S := by rw [concreteMass,hw,foldDigits_correct 524288 S hS]
  exact groupBudget_sound base finalA finalEll finalM (concreteMass base) S hp eqm rows 0 ell m (by decide) (by omega) (by simpa only [Nat.add_zero] using old) ok


private def batchOK (finalA finalE finalM : ℕ) : List (List (ℕ × ℕ) × (ℕ × ℕ × ℕ)) → ℕ → ℕ → ℕ → Bool
  | [], a, e, m => decide (a=finalA ∧ e=finalE ∧ m=finalM)
  | (rows, b, f, z)::xs, a, e, m => decide (rows.length ≤ 16) &&
      (groupBudget (concreteMass a) a b f z rows 0 e m && batchOK finalA finalE finalM xs b f z)

private theorem batchSound (finalA finalE finalM : ℕ) (xs : List (List (ℕ × ℕ) × (ℕ × ℕ × ℕ))) :
    ∀ a e m : ℕ, Checkpoint a e m → batchOK finalA finalE finalM xs a e m = true → Checkpoint finalA finalE finalM := by
  induction xs with
  | nil =>
    intro a e m h ok
    have hf : a=finalA ∧ e=finalE ∧ m=finalM := of_decide_eq_true ok
    simpa only [←hf.1,←hf.2.1,←hf.2.2] using h
  | cons x xs ih =>
    rcases x with ⟨rows,b,f,z⟩
    intro a e m h ok
    have both : decide (rows.length ≤ 16) && (groupBudget (concreteMass a) a b f z rows 0 e m && batchOK finalA finalE finalM xs b f z) = true := ok
    obtain ⟨len,hs⟩ := Bool.and_eq_true_iff.mp both
    obtain ⟨hc,ht⟩ := Bool.and_eq_true_iff.mp hs
    exact ih b f z (wideStep a e m b f z rows h (of_decide_eq_true len) hc) ht

theorem Task91daeb7ed5330ff4c7d9b952 :
    ∀ (x1 : ℝ), (67108864 : ℝ) ≤ x1 → x1 ≤ (100000000 : ℝ) → Chebyshev.theta x1 - Chebyshev.theta (67108864 : ℝ) ≤ x1 - 0.23 * √x1 - (67100616 : ℝ) := by
  intro x hx hX
  have section0 : Checkpoint 69206016 18052605796 2096572560811503 :=
    batchSound 69206016 18052605796 2096572560811503 [([(18022314988,32151809938592),(18022803031,64737037818640),(18023290836,98134195737748),(18023778404,130522925529736),(18024265734,163489307557222),(18024752827,196799050781518),(18025239682,230199819912264),(18025726301,262610075801462),(18026212683,295489887735254),(18026698828,328532826686978),(18027184737,361919172819902),(18027670410,394585311602822),(18028155847,427108104750810),(18028641049,459812059613696),(18029126016,493382292255488),(18029610747,525150466391702)],67633152,18029610747,525150466391702),
      ([(18030095244,558415992116882),(18030579506,591231646817802),(18031063534,624300617339158),(18031547327,657136065021625),(18032030886,689431432338451),(18032514212,722160445633231),(18032997304,755287061680679),(18033480163,787693225533590),(18033962789,821092124618818),(18034445182,853950883740422),(18034927343,886684276867967),(18035409271,919256226011393),(18035890967,952027439898432),(18036372431,984979892329869),(18036853663,1017374081508617),(18037334664,1049949507911801)],68157440,18037334664,1049949507911801),
      ([(18037815434,1082237197538661),(18038295973,1115662159976630),(18038776281,1148528810360612),(18039256358,1181161825112234),(18039736205,1213597270808824),(18040215822,1246628905978906),(18040695209,1278506814413209),(18041174366,1311955151687773),(18041653294,1343708461485213),(18042131992,1377375079782285),(18042610461,1410140460379461),(18043088702,1442491718422147),(18043566714,1475529489075481),(18044044498,1507954637038387),(18044522053,1540470865777893),(18044999380,1573475169643913)],68681728,18044999380,1573475169643913),
      ([(18045476480,1606552528031753),(18045953352,1638908922391889),(18046429997,1671771471416426),(18046906415,1703714495770976),(18047382606,1736650969026926),(18047858570,1769660502351456),(18048334308,1802183600774472),(18048809820,1834581214401372),(18049285106,1867557258290034),(18049760166,1901129812198794),(18050235000,1933187029558794),(18050709609,1966075422466392),(18051183993,1998441195365841),(18051658152,2031854814605193),(18052132086,2064077870378703),(18052605796,2096572560811503)],69206016,18052605796,2096572560811503)]
      67108864 18021826706 0 initial_checkpoint (by decide +kernel)
  have section1 : Checkpoint 71303168 18082465755 4194392047979111 :=
    batchSound 71303168 18082465755 4194392047979111 [([(18053079281,2128941731962336),(18053552542,2160932627066760),(18054025579,2194314520362331),(18054498393,2227137598440805),(18054970983,2260412909962474),(18055443350,2293941868263424),(18055915494,2326298068828672),(18056387415,2359846836645742),(18056859114,2392547808501196),(18057330590,2425357978183226),(18057801844,2458764911594626),(18058272876,2491305919317178),(18058743686,2523793599208292),(18059214275,2557148967974217),(18059684642,2590053713391941),(18060154788,2623085736499193)],69730304,18060154788,2623085736499193),
      ([(18060624713,2656154740348696),(18061094418,2688917565622948),(18061563902,2721518688466058),(18062033166,2753813603766866),(18062502210,2786470607762546),(18062971034,2819074270478916),(18063439638,2851624588706592),(18063908023,2883525450275210),(18064376188,2916691644956378),(18064844134,2949389012838918),(18065311861,2981762051693830),(18065779370,3014786296382190),(18066246660,3047106811656930),(18066713732,3080638632343522),(18067180586,3112635609161328),(18067647222,3146151094758138)],70254592,18067647222,3146151094758138),
      ([(18068113640,3178872448560178),(18068579841,3211956018249049),(18069045825,3244697129283949),(18069511592,3277222250149549),(18069977142,3310687847816533),(18070442475,3343648334890933),(18070907592,3376537386708373),(18071372493,3409409213273140),(18071837178,3442408387960168),(18072301647,3475426483069237),(18072765900,3508300844241337),(18073229938,3539549458804139),(18073693760,3572750834241259),(18074157367,3605175872557657),(18074620760,3638071682340857),(18075083938,3670046505827179)],70778880,18075083938,3670046505827179),
      ([(18075546901,3702817472358692),(18076009650,3735227757661142),(18076472185,3768361931176247),(18076934506,3800864259418035),(18077396614,3833873585635199),(18077858508,3867010300280363),(18078320189,3899207788536972),(18078781657,3932056934807741),(18079242912,3964418779620221),(18079703954,3997830072527213),(18080164784,4030862533587581),(18080625402,4063498062438191),(18081085808,4095808962777087),(18081546002,4129079007420767),(18082005984,4161554290168031),(18082465755,4194392047979111)],71303168,18082465755,4194392047979111)]
      69206016 18052605796 2096572560811503 section0 (by decide +kernel)
  have section2 : Checkpoint 73400320 18111459893 6293455682835198 :=
    batchSound 73400320 18111459893 6293455682835198 [([(18082925314,4226525406262089),(18083384662,4259599916808887),(18083843799,4292078500271891),(18084302726,4326149326607675),(18084761442,4359334863853745),(18085219948,4391924430200041),(18085678244,4425111649777781),(18086136330,4457865642671411),(18086594206,4490946023474185),(18087051872,4523936806088713),(18087509329,4556458147862255),(18087966577,4589197367366625),(18088423616,4621123435048865),(18088880446,4653990930819247),(18089337068,4685357841295159),(18089793481,4718860138821971)],71827456,18089793481,4718860138821971),
      ([(18090249686,4751585400503945),(18090705683,4784420031318590),(18091161472,4817345945197630),(18091617053,4849947039127136),(18092072427,4882205204264477),(18092527594,4914898401626835),(18092982554,4948370419351735),(18093437307,4981210008063940),(18093891853,5014303736263077),(18094346192,5047307823717285),(18094800325,5080547971914310),(18095254252,5114168954314526),(18095707973,5146705037249980),(18096161488,5179694339642604),(18096614798,5213263560092894),(18097067902,5245747796976984)],72351744,18097067902,5245747796976984),
      ([(18097520801,5278323334418784),(18097973495,5311442625914634),(18098425984,5344037891111818),(18098878269,5376163400039293),(18099330349,5408760293997842),(18099782225,5442027693727392),(18100233897,5474933918952138),(18100685365,5506863527935998),(18101136629,5539590382961230),(18101587689,5572173240801430),(18102038546,5605336175417702),(18102489200,5638137885848102),(18102939651,5670198191970023),(18103389899,5703363602264991),(18103839945,5736421214004561),(18104289788,5769171874231053)],72876032,18104289788,5769171874231053),
      ([(18104739429,5802321652125552),(18105188868,5835164464732104),(18105638105,5867899458425944),(18106087140,5901087916153564),(18106535974,5933969385482348),(18106984606,5966543850788542),(18107433037,5999390734317660),(18107881267,6031803841785590),(18108329296,6063891801298102),(18108777125,6096415165014602),(18109224753,6129283407941297),(18109672181,6162243011310717),(18110119409,6194949886963371),(18110566437,6227874896745837),(18111013265,6260728274808547),(18111459893,6293455682835198)],73400320,18111459893,6293455682835198)]
      71303168 18082465755 4194392047979111 section1 (by decide +kernel)
  have section3 : Checkpoint 75497472 18139637003 8390235102305486 :=
    batchSound 75497472 18139637003 8390235102305486 [([(18111906322,6325549980837782),(18112352552,6357735631322686),(18112798583,6390628473549414),(18113244415,6423793824073279),(18113690048,6457141127451647),(18114135483,6490362451927469),(18114580719,6522461488961537),(18115025757,6555720676251389),(18115470597,6588835756502705),(18115915240,6621770490409025),(18116359685,6654216890604860),(18116803933,6686917721703925),(18117247983,6719782409545087),(18117691836,6752339901774379),(18118135492,6785369262776295),(18118578951,6818290720730262)],73924608,18118578951,6818290720730262),
      ([(18119022214,6851013674848746),(18119465281,6883900504333761),(18119908151,6916208300566994),(18120350825,6948516886087969),(18120793303,6980028945641886),(18121235586,7013372019120126),(18121677673,7045864187187815),(18122119565,7078484002404815),(18122561262,7111557676707965),(18123002764,7143744129616829),(18123444071,7176311958612416),(18123885183,7208862456401084),(18124326101,7241830605578803),(18124766824,7274872055498955),(18125207353,7307751181637297),(18125647688,7340812363020209)],74448896,18125647688,7340812363020209),
      ([(18126087829,7373421195024580),(18126527777,7405505149189870),(18126967531,7438169944680732),(18127407092,7470618003375412),(18127846460,7504281414251632),(18128285635,7536368479825582),(18128724617,7568728253266927),(18129163406,7601705201502441),(18129602003,7634592299535883),(18130040408,7667806533563339),(18130478621,7700930918003906),(18130916642,7733602829792790),(18131354471,7765550276370692),(18131792108,7799275409691572),(18132229554,7832167274102528),(18132666809,7864679145691065)],74973184,18132666809,7864679145691065),
      ([(18133103872,7897518196803257),(18133540744,7929088691238561),(18133977426,7962128798108733),(18134413917,7995169700265507),(18134850218,8027975644309869),(18135286328,8061018135999485),(18135722248,8094097693379837),(18136157978,8127250590163621),(18136593519,8160186643994125),(18137028870,8192851432988995),(18137464032,8226042992167555),(18137899004,8258673072475751),(18138333787,8291739254969452),(18138768381,8324951339875063),(18139202786,8358000967351155),(18139637003,8390235102305486)],75497472,18139637003,8390235102305486)]
      73400320 18111459893 6293455682835198 section2 (by decide +kernel)
  have section4 : Checkpoint 77594624 18167041875 10486214670417180 :=
    batchSound 77594624 18167041875 10486214670417180 [([(18140071031,8423467712434278),(18140504871,8455812232619271),(18140938523,8488284512575441),(18141371987,8520811992548132),(18141805263,8554192914232052),(18142238351,8586576809688587),(18142671252,8619451329997211),(18143103966,8652272205071705),(18143536492,8685529307461541),(18143968831,8718170307388510),(18144400984,8751193117179390),(18144832950,8784325582146090),(18145264729,8817549561864889),(18145696322,8849939629799659),(18146127729,8883255920310103),(18146558950,8916464123188603)],76021760,18146558950,8916464123188603),
      ([(18146989985,8948838353321843),(18147420834,8981431121139707),(18147851498,9013970218875621),(18148281976,9046854905816133),(18148712269,9079685926310754),(18149142377,9112445128301239),(18149572300,9144515422555339),(18150002038,9177058376209473),(18150431592,9209674701780297),(18150860961,9241874329125111),(18151290146,9275653880086817),(18151719147,9307927636730183),(18152147964,9340728568101131),(18152576597,9372985696714000),(18153005047,9405062056632049),(18153433313,9438428067061343)],76546048,18153433313,9438428067061343),
      ([(18153861396,9471341017772291),(18154289296,9503437801247619),(18154717012,9536098137152207),(18155144546,9568178277564989),(18155571897,9601203262845632),(18155999065,9633248601195357),(18156426051,9665675978122443),(18156852855,9698666979759978),(18157279477,9732149003115566),(18157705917,9764524192765577),(18158132175,9797717258381477),(18158558251,9829876065043998),(18158984146,9863324913840930),(18159409860,9896465836835430),(18159835392,9929353298730342),(18160260743,9961805684678083)],77070336,18160260743,9961805684678083),
      ([(18160685914,9994876293727477),(18161110904,10027511810021965),(18161535713,10060783743448181),(18161960342,10093566081865491),(18162384791,10126421835952410),(18162809060,10158352054279890),(18163233149,10190955057782345),(18163657058,10223758622429093),(18164080787,10257198695157960),(18164504337,10289985625486245),(18164927708,10322301031878777),(18165350899,10354417372268209),(18165773911,10387406417690585),(18166196744,10420287233797225),(18166619399,10452896315618430),(18167041875,10486214670417180)],77594624,18167041875,10486214670417180)]
      75497472 18139637003 8390235102305486 section3 (by decide +kernel)
  have section5 : Checkpoint 79691776 18193715715 12580843666338846 :=
    batchSound 79691776 18193715715 12580843666338846 [([(18167464173,10518425584395909),(18167886293,10550382896385296),(18168308234,10583322039213538),(18168729997,10616407296538075),(18169151583,10648984585326394),(18169572991,10681798834148140),(18169994221,10714632013705487),(18170415274,10747102545800125),(18170836150,10780209809265425),(18171256849,10813463209299095),(18171677371,10846372117017976),(18172097716,10878881999831900),(18172517885,10911719739650095),(18172937877,10944630930145342),(18173357693,10977143067058119),(18173777333,11010092125362848)],78118912,18173777333,11010092125362848),
      ([(18174196797,11042714808613463),(18174616085,11076047054513353),(18175035197,11108362267093619),(18175454133,11140950856354088),(18175872894,11173049447884892),(18176291480,11205766772548892),(18176709891,11237866842216398),(18177128127,11271058278176300),(18177546188,11303650618491384),(18177964074,11335861970830512),(18178381785,11368201312026027),(18178799322,11401141296397491),(18179216685,11434227470764191),(18179633874,11467641637824603),(18180050889,11499929408203467),(18180467730,11532254279827407)],78643200,18180467730,11532254279827407),
      ([(18180884397,11565579840927108),(18181300891,11597869831309524),(18181717211,11631233282391709),(18182133358,11663870211769319),(18182549332,11697289737441535),(18182965133,11729673598343408),(18183380761,11761476331294397),(18183796216,11794516289018869),(18184211499,11826938738121586),(18184626610,11860307527950936),(18185041548,11892295016033868),(18185456314,11925447102894290),(18185870908,11958399900979586),(18186285330,11991826293416126),(18186699581,12024234992069468),(18187113660,12056899048202828)],79167488,18187113660,12056899048202828),
      ([(18187527568,12089745722990636),(18187941305,12122593144987466),(18188354870,12155168488559636),(18188768264,12186944266716844),(18189181488,12219648415032268),(18189594541,12252553391556937),(18190007423,12285586445037105),(18190420135,12319293293547260),(18190832677,12351563830716258),(18191245049,12384180733089115),(18191657251,12416871141169162),(18192069283,12449525905532147),(18192481145,12482490681366887),(18192892838,12515219695582449),(18193304361,12548913695259021),(18193715715,12580843666338846)],79691776,18193715715,12580843666338846)]
      77594624 18167041875 10486214670417180 section4 (by decide +kernel)
  have section6 : Checkpoint 81788928 18219696508 14680398217936134 :=
    batchSound 81788928 18219696508 14680398217936134 [([(18194126900,12614229889200346),(18194537916,12646215886856674),(18194948763,12678966794630074),(18195359441,12711718441623874),(18195769951,12744161499446507),(18196180292,12777715255904955),(18196590465,12810050597161260),(18197000470,12843114547015250),(18197410307,12875578727002938),(18197819976,12907006362101490),(18198229477,12939926959225383),(18198638810,12972757303638623),(18199047976,13005988765242799),(18199456974,13038547593769285),(18199865805,13070870555438965),(18200274469,13103212443170378)],80216064,18200274469,13103212443170378),
      ([(18200682966,13136738101193750),(18201091296,13169955092808950),(18201499460,13203027217327770),(18201907457,13235645035490714),(18202315288,13267917740496338),(18202722953,13301756602465965),(18203130451,13334030752755588),(18203537783,13367306819822912),(18203944950,13400401591742012),(18204351951,13432423046823821),(18204758786,13465555707814341),(18205165456,13497724235175093),(18205571961,13530567086992737),(18205978300,13563228612062937),(18206384474,13595945484962715),(18206790483,13628699501041632)],80740352,18206790483,13628699501041632),
      ([(18207196328,13662109706303512),(18207602008,13694846974713896),(18208007524,13727457516189380),(18208412875,13761215913659630),(18208818062,13793773280354486),(18209223085,13826586300353656),(18209627944,13859400049908744),(18210032639,13892505889246446),(18210437170,13926577617191516),(18210841538,13959320710276840),(18211245742,13992610867493216),(18211649783,14025847128347191),(18212053661,14059084126278516),(18212457376,14091447663035668),(18212860928,14123975832653076),(18213264317,14157105760445699)],81264640,18213264317,14157105760445699),
      ([(18213667543,14189289310994180),(18214070607,14221582858180391),(18214473508,14254696771017935),(18214876247,14287374259005053),(18215278824,14320562497022381),(18215681239,14353988272095946),(18216083492,14387050463633926),(18216485583,14418874663947427),(18216887513,14451628627695801),(18217289281,14484492617558725),(18217690888,14517229808084461),(18218092334,14549694448623649),(18218493619,14583034291946419),(18218894743,14615081327799356),(18219295706,14647894279365862),(18219696508,14680398217936134)],81788928,18219696508,14680398217936134)]
      79691776 18193715715 12580843666338846 section5 (by decide +kernel)
  have section7 : Checkpoint 83886080 18245019358 16777184364250800 :=
    batchSound 83886080 18245019358 16777184364250800 [([(18220097150,14713066852126084),(18220497631,14746301039805028),(18220897952,14778661354567780),(18221298113,14811423248574954),(18221698114,14844295191972610),(18222097955,14877277189271160),(18222497636,14910788362423764),(18222897157,14943626023100678),(18223296519,14976974655730448),(18223695721,15008975465416524),(18224094764,15042216214266060),(18224493648,15074655812959500),(18224892373,15106476475042758),(18225290939,15138881042332300),(18225689346,15171286317989488),(18226087594,15203783432169590)],82313216,18226087594,15203783432169590),
      ([(18226485684,15236973862600154),(18226883615,15269764026223539),(18227281388,15302317950782507),(18227679003,15335601692641985),(18228076460,15368521598728745),(18228473759,15400312056964441),(18228870900,15433543288615141),(18229267883,15466428887876073),(18229664709,15499151136028728),(18230061377,15531691795586673),(18230457888,15564488389327185),(18230854242,15598160777112159),(18231250439,15630794715397969),(18231646479,15662827718261572),(18232042362,15696848709309064),(18232438089,15729758260059709)],82837504,18232438089,15729758260059709),
      ([(18232833659,15763106112822020),(18233229073,15795743592862690),(18233624330,15828400014037720),(18234019431,15861494759304985),(18234414376,15894024954551769),(18234809165,15927339950896224),(18235203798,15959306263154118),(18235598276,15991565036504362),(18235992598,16024061575313998),(18236386765,16056850598717468),(18236780777,16088983806446542),(18237174633,16121373028594750),(18237568334,16153890612934272),(18237961880,16187247845212792),(18238355272,16219766832662768),(18238748509,16252250043757297)],83361792,18238748509,16252250043757297),
      ([(18239141591,16284825150638823),(18239534519,16317783989514656),(18239927292,16350451699294628),(18240319911,16383667321852559),(18240712376,16416372919142727),(18241104687,16449006255427770),(18241496844,16481585568791154),(18241888848,16514731080827970),(18242280698,16546381437839000),(18242672395,16579090549443235),(18243063938,16611763876956193),(18243455328,16645350078215041),(18243846565,16678043051259521),(18244237649,16710900923265370),(18244628580,16744252104309610),(18245019358,16777184364250800)],83886080,18245019358,16777184364250800)]
      81788928 18219696508 14680398217936134 section6 (by decide +kernel)
  have section8 : Checkpoint 85983232 18269716767 18872391722562519 :=
    batchSound 85983232 18269716767 18872391722562519 [([(18245409984,16810245047141808),(18245800457,16844109252790000),(18246190778,16876988888571956),(18246580946,16909613775303404),(18246970962,16942129877557688),(18247360826,16973971522199058),(18247750538,17006361279404008),(18248140098,17039280924140800),(18248529507,17071635566956711),(18248918764,17103881406412699),(18249307870,17136657163347219),(18249696824,17169269371571707),(18250085627,17202356776813458),(18250474279,17235262381938495),(18250862780,17267967928040255),(18251251130,17300236140038095)],84410368,18251251130,17300236140038095),
      ([(18251639329,17333089090830295),(18252027378,17366508552959413),(18252415276,17399965230160321),(18252803024,17432309197118849),(18253190621,17465037167902302),(18253578068,17497437268973002),(18253965365,17529472978188577),(18254352512,17562166523537569),(18254739509,17595189347309350),(18255126357,17627847768362023),(18255513055,17660506881217418),(18255899604,17693477035902242),(18256286003,17726009737559588),(18256672253,17758908260959494),(18257058354,17791131968954304),(18257444306,17823155526267028)],84934656,18257444306,17823155526267028),
      ([(18257830109,17856804707157915),(18258215763,17889450396942159),(18258601269,17921001259934991),(18258986626,17953903953835043),(18259371835,17987227307433918),(18259756895,18019254921027748),(18260141807,18052305777698418),(18260526571,18084718212361943),(18260911187,18117131329718868),(18261295655,18150713852428413),(18261679975,18182836147504438),(18262064148,18216200938702834),(18262448173,18248708096450774),(18262832051,18281873399455390),(18263215781,18315276821118839),(18263599364,18348114772775311)],85458944,18263599364,18348114772775311),
      ([(18263982800,18380734246056111),(18264366089,18414267622195515),(18264749231,18447052847065160),(18265132227,18479181214652453),(18265515076,18511803424578189),(18265897778,18544791635965257),(18266280334,18577543076604119),(18266662744,18609528003068863),(18267045007,18642664422711561),(18267427124,18675180442992281),(18267809095,18708080767172376),(18268190921,18741383679221359),(18268572601,18774066155604548),(18268954135,18807023348864088),(18269335524,18839268726063948),(18269716767,18872391722562519)],85983232,18269716767,18872391722562519)]
      83886080 18245019358 16777184364250800 section7 (by decide +kernel)
  have section9 : Checkpoint 88080384 18293818887 20969593901698540 :=
    batchSound 88080384 18293818887 20969593901698540 [([(18270097865,18904784606077164),(18270478818,18938036877525924),(18270859626,18971271571185618),(18271240289,19003958820062639),(18271620807,19036135144303766),(18272001180,19068604490400626),(18272381409,19101640955988098),(18272761493,19133764470692792),(18273141433,19166564759565027),(18273521228,19199804294678759),(18273900879,19232076003631073),(18274280386,19264768691241627),(18274659749,19297626529470329),(18275038968,19331124675898673),(18275418044,19363764572525257),(18275796976,19396441697518345)],86507520,18275796976,19396441697518345),
      ([(18276175764,19429941927693757),(18276554409,19462602130422640),(18276932911,19494842640077644),(18277311269,19528582556680218),(18277689484,19560367458692894),(18278067556,19593066921550578),(18278445485,19626059515651003),(18278823272,19658778609307883),(18279200916,19691845683764927),(18279578417,19724163978406183),(18279955776,19757031338891431),(18280332993,19790392946603656),(18280710067,19822841206972581),(18281086999,19854942795742825),(18281463789,19887885993490603),(18281840437,19921360043330750)],87031808,18281840437,19921360043330750),
      ([(18282216944,19953774413972462),(18282593309,19986939038234988),(18282969532,20018733122251136),(18283345614,20051606577665108),(18283721554,20084334439246768),(18284097353,20117776053305405),(18284473011,20150578397887139),(18284848528,20183527694934595),(18285223904,20216203390051043),(18285599139,20248751756518463),(18285974233,20280916785194310),(18286349187,20312625314684568),(18286724000,20345413410816568),(18287098673,20378220465835930),(18287473205,20411521954542235),(18287847597,20444476655912029)],87556096,18287847597,20444476655912029),
      ([(18288221849,20476883385028457),(18288595961,20510205206869399),(18288969933,20542814440259938),(18289343765,20575150000036458),(18289717458,20607486220502202),(18290091011,20640207193320881),(18290464424,20672691058137905),(18290837698,20705742601858191),(18291210833,20738447286827595),(18291583829,20771335554552137),(18291956686,20804352536370367),(18292329404,20837187267650547),(18292701983,20870095838517964),(18293074423,20903261182446863),(18293446724,20936097919316443),(18293818887,20969593901698540)],88080384,18293818887,20969593901698540)]
      85983232 18269716767 18872391722562519 section8 (by decide +kernel)
  have section10 : Checkpoint 90177536 18317353746 23064840447188028 :=
    batchSound 90177536 18317353746 23064840447188028 [([(18294190911,21002596622101984),(18294562797,21034173037489606),(18294934545,21067451523426961),(18295306155,21100437960424426),(18295677627,21134248372679122),(18296048961,21167236148955805),(18296420157,21200206298078719),(18296791215,21232847773606279),(18297162135,21265489910855119),(18297532918,21297968031784569),(18297903563,21331471493208422),(18298274071,21363383683188246),(18298644442,21395808881139470),(18299014676,21427594269631682),(18299384773,21459746288677843),(18299754733,21492521149404646)],88604672,18299754733,21492521149404646),
      ([(18300124556,21526101877964906),(18300494242,21558566954750214),(18300863792,21590758174160342),(18301233205,21624084719826647),(18301602482,21656698175449571),(18301971622,21689660026340793),(18302340626,21722842169895731),(18302709494,21755713836146955),(18303078226,21789098650831179),(18303446822,21822319406813109),(18303815282,21854863590384505),(18304183607,21887682991591856),(18304551796,21919532911716896),(18304919849,21952408547765700),(18305287767,21985266539307465),(18305655550,22018308247575215)],89128960,18305655550,22018308247575215),
      ([(18306023198,22051350619447605),(18306390710,22084100752427795),(18306758087,22117034610226308),(18307125330,22150353578326908),(18307492438,22183325372207746),(18307859411,22215693667646394),(18308226249,22248447084405855),(18308592953,22280395579108840),(18308959522,22313388324167484),(18309325957,22345704284481589),(18309692258,22378332156085345),(18310058425,22410997300315545),(18310424458,22443113784814877),(18310790357,22476054896667120),(18311156122,22509161466935696),(18311521753,22540968580220657)],89653248,18311521753,22540968580220657),
      ([(18311887251,22573600363301939),(18312252615,22605536931862499),(18312617846,22638133391628379),(18312982943,22670107859846857),(18313347907,22702595739033875),(18313712738,22735853441366083),(18314077436,22768635639976523),(18314442001,22801491748926317),(18314806433,22833744123054830),(18315170732,22866546593835842),(18315534899,22899514556654042),(18315898933,22932354963440911),(18316262835,22965763826851951),(18316626604,22998202572567635),(18316990241,23031374641894086),(18317353746,23064840447188028)],90177536,18317353746,23064840447188028)]
      88080384 18293818887 20969593901698540 section9 (by decide +kernel)
  have section11 : Checkpoint 92274688 18340347426 25162785301875725 :=
    batchSound 92274688 18340347426 25162785301875725 [([(18317717119,23097519254528324),(18318080360,23130436844935244),(18318443469,23163135266527409),(18318806446,23196365581420453),(18319169291,23229706469530073),(18319532005,23262571709947043),(18319894587,23295419280941534),(18320257038,23327278207930616),(18320619357,23360896544450711),(18320981545,23393581175526991),(18321343602,23426174845794949),(18321705528,23459062307217709),(18322067323,23491474044312096),(18322428987,23524344481914774),(18322790520,23556244460210094),(18323151923,23589446011494570)],90701824,18323151923,23589446011494570),
      ([(18323513195,23622080188494865),(18323874337,23655283048793509),(18324235348,23688046781595733),(18324596229,23720811159653185),(18324956980,23753301308378725),(18325317601,23786140277519717),(18325678092,23819621291393801),(18326038453,23852901377224449),(18326398684,23884990901320133),(18326758785,23917539224922293),(18327118757,23950161496309753),(18327478599,23982729425780176),(18327838312,24015352977975536),(18328197895,24048142124009691),(18328557349,24081170184352589),(18328916674,24114767088616031)],91226112,18328916674,24114767088616031),
      ([(18329275870,24147723126630291),(18329634937,24180973084406009),(18329993875,24213893753405509),(18330352684,24246393468714241),(18330711365,24279040465655306),(18331069917,24311431466198645),(18331428340,24344061408643845),(18331786635,24376801979573955),(18332144802,24409268208018297),(18332502840,24442303378135977),(18332860750,24474532547334477),(18333218532,24507935671499781),(18333576186,24540734439296535),(18333933712,24574230536188359),(18334291111,24607488940263713),(18334648382,24639886263954707)],91750400,18334648382,24639886263954707),
      ([(18335005525,24672559243800257),(18335362541,24704719469697171),(18335719429,24736806978697921),(18336076190,24769371850011361),(18336432824,24802047373303729),(18336789331,24834778542259564),(18337145711,24868390530347827),(18337501964,24900957933835891),(18337858090,24933580983378001),(18338214089,24966443063025489),(18338569961,24999030701846186),(18338925707,25032334190930098),(18339281326,25064519629657228),(18339636819,25097769391210075),(18339992186,25129827697551203),(18340347426,25162785301875725)],92274688,18340347426,25162785301875725)]
      90177536 18317353746 23064840447188028 section10 (by decide +kernel)
  have section12 : Checkpoint 94371840 18362824264 27258249285771617 :=
    batchSound 94371840 18362824264 27258249285771617 [([(18340702540,25195688522232485),(18341057528,25227877078194125),(18341412390,25260249671062475),(18341767126,25293228168355023),(18342121736,25325803776558159),(18342476221,25359022000994390),(18342830580,25391672239426790),(18343184814,25423937901514616),(18343538922,25457543264819720),(18343892905,25489388262902800),(18344246763,25522609693790593),(18344600495,25555116325867733),(18344954102,25588632557012087),(18345307584,25621635765355703),(18345660941,25654254350508801),(18346014174,25687148753922783)],92798976,18346014174,25687148753922783),
      ([(18346367282,25720484103274177),(18346720265,25752811024381107),(18347073124,25786037573808671),(18347425858,25818842771242775),(18347778468,25851171556903391),(18348130954,25882693645882363),(18348483315,25915097067416653),(18348835552,25947501111001485),(18349187665,25980070919106860),(18349539654,26013173488642676),(18349891519,26045781245871939),(18350243261,26079160338363698),(18350594879,26111475735945617),(18350946373,26144158771435930),(18351297744,26176493758060858),(18351648991,26209398264701721)],93323264,18351648991,26209398264701721),
      ([(18352000115,26243037480912516),(18352351116,26275943246463504),(18352701994,26308611056012824),(18353052749,26341004194114809),(18353403381,26374425741671610),(18353753890,26407242253626930),(18354104276,26439692309986898),(18354454539,26472142985611850),(18354804680,26504649344700130),(18355154698,26537725333465926),(18355504594,26570012666046772),(18355854367,26601896785082251),(18356204018,26635176582966885),(18356553547,26667575899977340),(18356902954,26700710109809310),(18357252238,26733294232531760)],93847552,18357252238,26733294232531760),
      ([(18357601401,26766135981438149),(18357950442,26799529093292147),(18358299361,26832335374250254),(18358648158,26864830181489914),(18358996834,26897564272844936),(18359345388,26931198593595752),(18359693821,26964356200636478),(18360042132,26997753117274586),(18360390322,27029626754873578),(18360738391,27062621001762205),(18361086339,27095046680236879),(18361434166,27127950370262351),(18361781872,27160267106357071),(18362129457,27192841524013789),(18362476921,27225526732933169),(18362824264,27258249285771617)],94371840,18362824264,27258249285771617)]
      92274688 18340347426 25162785301875725 section11 (by decide +kernel)
  have section13 : Checkpoint 96468992 18384806976 29357462088299999 :=
    batchSound 96468992 18384806976 29357462088299999 [([(18363171487,27290990820532938),(18363518589,27323843155288659),(18363865571,27356714474660749),(18364212432,27389678235976189),(18364559173,27422679348810070),(18364905794,27454928123384334),(18365252295,27488059038524514),(18365598676,27520841632161174),(18365944937,27553312622809790),(18366291078,27586518877078814),(18366637099,27618678858639163),(18366983001,27651831262955968),(18367328783,27684433271545793),(18367674445,27718266527873483),(18368019988,27751659588211667),(18368365412,27784557330664559)],94896128,18368365412,27784557330664559),
      ([(18368710716,27817951646746247),(18369055901,27851089423591651),(18369400967,27884264561738053),(18369745914,27916852490989489),(18370090742,27948945039515763),(18370435451,27981442339828582),(18370780041,28014252552981808),(18371124513,28046640845498227),(18371468866,28079929947083419),(18371813101,28112815492534209),(18372157217,28145223977864997),(18372501215,28178165872543492),(18372845094,28210979773881376),(18373188855,28243537064532436),(18373532498,28276076590586394),(18373876023,28309370053940070)],95420416,18373876023,28309370053940070),
      ([(18374219430,28342406900475210),(18374562719,28375995601125542),(18374905890,28408739683421522),(18375248944,28441778381022834),(18375591880,28474413432201714),(18375934698,28506424310445630),(18376277399,28538858440054865),(18376619983,28571532070384639),(18376962449,28604261440506308),(18377304798,28636293082769222),(18377647030,28669152315658862),(18377989145,28702012160250122),(18378331143,28735166669632094),(18378673024,28768082873018078),(18379014788,28801367268799146),(18379356435,28834027385184141)],95944704,18379356435,28834027385184141),
      ([(18379697966,28867423296388363),(18380039380,28900268426760423),(18380380677,28932636277132620),(18380721858,28964471687390676),(18381062923,28997723030218383),(18381403871,29030111063839085),(18381744703,29063841565369090),(18382085419,29095495516460608),(18382426019,29127499320159687),(18382766503,29160661830931099),(18383106871,29193236696306511),(18383447123,29226253367339419),(18383787260,29258737519427839),(18384127281,29292123094570135),(18384467186,29325141597636191),(18384806976,29357462088299999)],96468992,18384806976,29357462088299999)]
      94371840 18362824264 27258249285771617 section12 (by decide +kernel)
  have section14 : Checkpoint 98566144 18406316829 31456860789196796 :=
    batchSound 98566144 18406316829 31456860789196796 [([(18385146650,29390040568163799),(18385486209,29421921001250205),(18385825653,29455272888984747),(18386164982,29488165738137545),(18386504196,29521813040816225),(18386843294,29554780650842367),(18387182278,29587969514854157),(18387521147,29620515427284347),(18387859901,29653025163589315),(18388198540,29685976815372995),(18388537065,29719039405015865),(18388875475,29751367048100915),(18389213770,29783676896694805),(18389551951,29815932170816859),(18389890018,29849659229109871),(18390227971,29882485786038106)],96993280,18390227971,29882485786038106),
      ([(18390565809,29915754319586587),(18390903533,29948747600524789),(18391241143,29981226532383327),(18391578639,30013540536052050),(18391916021,30046057443577178),(18392253290,30078280671341258),(18392590445,30110044675039773),(18392927486,30143611767701723),(18393264414,30176204632243331),(18393601228,30209165965643907),(18393937929,30241576084274805),(18394274517,30274078767346344),(18394610991,30307354618629063),(18394947352,30339729725968583),(18395283600,30373944953464583),(18395619735,30407130651466523)],97517568,18395619735,30407130651466523),
      ([(18395955757,30440574499032749),(18396291666,30473890183239875),(18396627462,30506415420592691),(18396963146,30538904457508527),(18397298717,30571430881640183),(18397634175,30604197068105858),(18397969521,30637589382786473),(18398304754,30669841611020235),(18398639875,30702940764155360),(18398974884,30736261307670284),(18399309781,30768386502547910),(18399644566,30801671459567804),(18399979239,30834901822073438),(18400313800,30867415176558038),(18400648249,30899689913586784),(18400982586,30931762826234182)],98041856,18400982586,30931762826234182),
      ([(18401316811,30964461966207329),(18401650924,30997051289993733),(18401984926,31029457185448419),(18402318816,31061771657289315),(18402652595,31094620392171390),(18402986263,31128132230156313),(18403319819,31160540476357572),(18403653264,31193575033966452),(18403986598,31226407746057284),(18404319821,31259038605099917),(18404652933,31291872505932389),(18404985934,31324578165937107),(18405318824,31357965414283843),(18405651603,31389991248073063),(18405984271,31423637387320451),(18406316829,31456860789196796)],98566144,18406316829,31456860789196796)]
      96468992 18384806976 29357462088299999 section13 (by decide +kernel)
  have section15 : Checkpoint 100007936 18420840956 32895915784918780 :=
    batchSound 100007936 18420840956 32895915784918780 [([(18406649276,31489624624908076),(18406981613,31522370645197603),(18407313839,31555338144283252),(18407645955,31587477894120682),(18407977961,31619802303420198),(18408309857,31652200928768518),(18408641643,31684176739302409),(18408973318,31716944711808449),(18409304883,31749750093109955),(18409636339,31782574474702392),(18409967685,31814570998538922),(18410298921,31846365584775489),(18410630047,31879154916889196),(18410961064,31912533989298228),(18411291971,31946153008437274),(18411622769,31979183459684860)],99090432,18411622769,31979183459684860),
      ([(18411953457,32011017727212013),(18412284036,32044270312181029),(18412614506,32076602863253565),(18412944867,32108475670818342),(18413275118,32141324953628854),(18413605260,32173419867597034),(18413935294,32205533770749770),(18414265219,32239379190222292),(18414595035,32272378144525012),(18414924742,32304438528500834),(18415254340,32336573147324134),(18415583830,32370494652738994),(18415913211,32402906659990354),(18416242484,32435374495489646),(18416571648,32468874239317358),(18416900704,32502614001407086)],99614720,18416900704,32502614001407086),
      ([(18417229652,32535949187077206),(18417558492,32568216749555190),(18417887224,32600558559520534),(18418215848,32632956201197166),(18418544364,32665833302886906),(18418872772,32698287356711170),(18419201072,32731110373021474),(18419529264,32763805037465074),(18419857348,32796923940976778),(18420185325,32829638190113978),(18420513194,32862850375402760),(18420840956,32895915784918780)],100007936,18420840956,32895915784918780)]
      98566144 18406316829 31456860789196796 section14 (by decide +kernel)
  exact section15.2.2.2 x hx hX (hX.trans (by norm_num))

end
end Conjectures.Cuts
