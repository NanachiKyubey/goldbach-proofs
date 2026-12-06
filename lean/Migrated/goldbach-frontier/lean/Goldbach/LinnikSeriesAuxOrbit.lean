import Goldbach.LinnikDefs

/-!
# Module G, part 1: the cyclic orbit law of exponent tuples

Counts of exponent tuples in a residue class of `ZMod d`, their recursion in the number of
coordinates, the one-coordinate periodic averaging estimate and the hybrid induction which
proves `lk_orbit`.
-/

namespace Goldbach.LkG

open Finset Goldbach.Linnik
open scoped Classical

noncomputable section

/-- Number of exponent tuples whose power sum lies in a residue class of `ZMod d`. -/
def cnt (l k d : ℕ) (c : ZMod d) : ℕ :=
  ((univ : Finset (Fin k → Fin l)).filter (fun t => ((powSum t : ℕ) : ZMod d) = c)).card

/-- The corresponding probability for uniform exponents in `[1, l]`. -/
def prob (l k d : ℕ) (c : ZMod d) : ℝ := (cnt l k d c : ℝ) / (l : ℝ) ^ k

lemma powSum_cons {k l : ℕ} (a : Fin l) (t : Fin k → Fin l) :
    powSum (Fin.cons a t : Fin (k + 1) → Fin l) = 2 ^ (a.val + 1) + powSum t := by
  simp [powSum, Fin.sum_univ_succ]

lemma powSum_fin_zero {l : ℕ} (t : Fin 0 → Fin l) : powSum t = 0 := by
  simp [powSum]

lemma powSum_le {k l : ℕ} (t : Fin k → Fin l) : powSum t ≤ k * 2 ^ l := by
  unfold powSum
  calc ∑ i, 2 ^ ((t i).val + 1) ≤ ∑ _i : Fin k, 2 ^ l := by
        gcongr with i
        · norm_num
        · exact (t i).isLt
    _ = k * 2 ^ l := by simp

lemma cnt_zero (l d : ℕ) (c : ZMod d) : cnt l 0 d c = if c = 0 then 1 else 0 := by
  unfold cnt
  simp only [powSum_fin_zero, Nat.cast_zero]
  split_ifs with h
  · subst h
    simp
  · simp [Ne.symm h]

lemma cnt_succ (l k d : ℕ) (c : ZMod d) :
    cnt l (k + 1) d c = ∑ a : Fin l, cnt l k d (c - 2 ^ (a.val + 1)) := by
  unfold cnt
  rw [card_filter]
  rw [← Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (k + 1) => Fin l)
    (fun p => if ((powSum (Fin.cons p.1 p.2 : Fin (k + 1) → Fin l) : ℕ) : ZMod d) = c
      then 1 else 0) _ (fun p => rfl)]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [card_filter]
  refine sum_congr rfl fun t _ => ?_
  simp only [powSum_cons]
  push_cast
  by_cases h : (2 : ZMod d) ^ (a.val + 1) + (powSum t : ZMod d) = c
  · rw [if_pos h, if_pos]
    rw [← h]
    ring
  · rw [if_neg h, if_neg]
    intro h'
    apply h
    rw [h']
    ring

lemma cnt_le (l k d : ℕ) (c : ZMod d) : cnt l k d c ≤ l ^ k := by
  unfold cnt
  calc _ ≤ (univ : Finset (Fin k → Fin l)).card := card_filter_le _ _
    _ = l ^ k := by simp

lemma prob_zero (l d : ℕ) (c : ZMod d) : prob l 0 d c = if c = 0 then 1 else 0 := by
  unfold prob
  rw [cnt_zero]
  split_ifs <;> simp

lemma prob_succ {l : ℕ} (hl : 0 < l) (k d : ℕ) (c : ZMod d) :
    prob l (k + 1) d c = (1 / (l : ℝ)) * ∑ a ∈ range l, prob l k d (c - 2 ^ (a + 1)) := by
  unfold prob
  rw [cnt_succ]
  push_cast
  rw [← Fin.sum_univ_eq_sum_range (fun a => (cnt l k d (c - 2 ^ (a + 1)) : ℝ) / (l : ℝ) ^ k) l]
  rw [mul_sum, sum_div]
  refine sum_congr rfl fun a _ => ?_
  have : (l : ℝ) ≠ 0 := by exact_mod_cast hl.ne'
  field_simp
  ring

lemma prob_nonneg (l k d : ℕ) (c : ZMod d) : 0 ≤ prob l k d c := by
  unfold prob
  positivity

lemma prob_le_one {l : ℕ} (hl : 0 < l) (k d : ℕ) (c : ZMod d) : prob l k d c ≤ 1 := by
  unfold prob
  have hl' : (0 : ℝ) < (l : ℝ) ^ k := by
    have : (0 : ℝ) < l := by exact_mod_cast hl
    positivity
  rw [div_le_one hl']
  exact_mod_cast cnt_le l k d c

lemma sum_range_periodic (g : ℕ → ℝ) (o : ℕ) (hper : ∀ a, g (a + o) = g a) (q r : ℕ) :
    ∑ a ∈ range (q * o + r), g a = q * ∑ b ∈ range o, g b + ∑ b ∈ range r, g b := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show (q + 1) * o + r = o + (q * o + r) by ring, sum_range_add]
    have : ∀ x, g (o + x) = g x := fun x => by rw [add_comm]; exact hper x
    simp only [this, ih]
    push_cast
    ring

/-- One coordinate: averaging a periodic function over `[0, l)` instead of a full period. -/
lemma periodic_avg (g : ℕ → ℝ) {o l : ℕ} (ho : 0 < o) (hl : 0 < l)
    (hper : ∀ a, g (a + o) = g a) (h0 : ∀ a, 0 ≤ g a) (h1 : ∀ a, g a ≤ 1) :
    |(1 / (l : ℝ)) * ∑ a ∈ range l, g a - (1 / (o : ℝ)) * ∑ b ∈ range o, g b| ≤ o / l := by
  have hl' : l = l / o * o + l % o := (Nat.div_add_mod' l o).symm
  have hr : l % o < o := Nat.mod_lt _ ho
  set q := l / o
  set r := l % o
  set S := ∑ b ∈ range o, g b with hSdef
  set R := ∑ b ∈ range r, g b with hRdef
  have hsum : ∑ a ∈ range l, g a = q * S + R := by
    rw [hl']
    exact sum_range_periodic g o hper q r
  have hS0 : 0 ≤ S := sum_nonneg fun a _ => h0 a
  have hS1 : S ≤ o := by
    calc S ≤ ∑ _b ∈ range o, (1 : ℝ) := sum_le_sum fun a _ => h1 a
      _ = o := by simp
  have hR0 : 0 ≤ R := sum_nonneg fun a _ => h0 a
  have hR1 : R ≤ r := by
    calc R ≤ ∑ _b ∈ range r, (1 : ℝ) := sum_le_sum fun a _ => h1 a
      _ = r := by simp
  have hoR : (0 : ℝ) < o := by exact_mod_cast ho
  have hlR : (0 : ℝ) < l := by exact_mod_cast hl
  have hlq : (l : ℝ) = q * o + r := by exact_mod_cast hl'
  have hrR : (r : ℝ) ≤ o := by exact_mod_cast hr.le
  rw [hsum]
  have hkey : (1 / (l : ℝ)) * (q * S + R) - (1 / (o : ℝ)) * S = (o * R - r * S) / (l * o) := by
    field_simp
    rw [hlq]
    ring
  rw [hkey, abs_div, abs_of_pos (by positivity : (0 : ℝ) < l * o)]
  rw [div_le_div_iff₀ (by positivity) hlR]
  have habs : |(o : ℝ) * R - r * S| ≤ o * r := by
    rw [abs_le]
    constructor <;> nlinarith
  calc |(o : ℝ) * R - r * S| * l ≤ (o * r) * l := by gcongr
    _ = (o * l) * r := by ring
    _ ≤ (o * l) * o := by gcongr
    _ = o * (l * o) := by ring

/-- The hybrid induction over the coordinates. -/
lemma prob_orbit {d o l : ℕ} (ho : 0 < o) (hl : 0 < l) (h2 : (2 : ZMod d) ^ o = 1) :
    ∀ (k : ℕ) (c : ZMod d), |prob l k d c - prob o k d c| ≤ k * o / l := by
  intro k
  induction k with
  | zero => intro c; simp [prob_zero]
  | succ k ih =>
    intro c
    rw [prob_succ hl, prob_succ ho]
    set g : ℕ → ℝ := fun a => prob o k d (c - 2 ^ (a + 1)) with hg
    have hper : ∀ a, g (a + o) = g a := by
      intro a
      simp only [hg]
      rw [show a + o + 1 = (a + 1) + o by ring, pow_add, h2, mul_one]
    have hlR : (0 : ℝ) < l := by exact_mod_cast hl
    have key : (1 / (l : ℝ)) * ∑ a ∈ range l, prob l k d (c - 2 ^ (a + 1)) -
        (1 / (o : ℝ)) * ∑ b ∈ range o, prob o k d (c - 2 ^ (b + 1)) =
        (1 / (l : ℝ)) * ∑ a ∈ range l, (prob l k d (c - 2 ^ (a + 1)) - g a) +
        ((1 / (l : ℝ)) * ∑ a ∈ range l, g a - (1 / (o : ℝ)) * ∑ b ∈ range o, g b) := by
      simp only [hg, sum_sub_distrib]
      ring
    rw [key]
    have hfirst : |(1 / (l : ℝ)) * ∑ a ∈ range l, (prob l k d (c - 2 ^ (a + 1)) - g a)| ≤
        k * o / l := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / l)]
      calc (1 / (l : ℝ)) * |∑ a ∈ range l, (prob l k d (c - 2 ^ (a + 1)) - g a)|
          ≤ (1 / (l : ℝ)) * ∑ a ∈ range l, |prob l k d (c - 2 ^ (a + 1)) - g a| := by
            gcongr
            exact abs_sum_le_sum_abs _ _
        _ ≤ (1 / (l : ℝ)) * ∑ _a ∈ range l, ((k : ℝ) * o / l) := by
            gcongr with a ha
            exact ih _
        _ = k * o / l := by
            rw [sum_const, card_range, nsmul_eq_mul]
            field_simp
    have hsecond := periodic_avg g ho hl hper (fun a => prob_nonneg _ _ _ _)
      (fun a => prob_le_one ho _ _ _)
    calc _ ≤ |(1 / (l : ℝ)) * ∑ a ∈ range l, (prob l k d (c - 2 ^ (a + 1)) - g a)| +
          |(1 / (l : ℝ)) * ∑ a ∈ range l, g a - (1 / (o : ℝ)) * ∑ b ∈ range o, g b| :=
          abs_add_le _ _
      _ ≤ k * o / l + o / l := add_le_add hfirst hsecond
      _ = ((k + 1 : ℕ) : ℝ) * o / l := by push_cast; ring

/-- Two has finite order modulo an odd modulus. -/
lemma isOfFinOrder_two {d : ℕ} (hodd : Odd d) : IsOfFinOrder (2 : ZMod d) := by
  have hcop : Nat.Coprime 2 d := Nat.coprime_two_left.mpr hodd
  have hφ := Nat.ModEq.pow_totient hcop
  have hφ' : (2 : ZMod d) ^ Nat.totient d = 1 := by
    have := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hφ
    push_cast at this
    exact this
  have hpos : 0 < Nat.totient d := Nat.totient_pos.mpr hodd.pos
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨_, hpos, hφ'⟩

/-- For an eligible modulus the order of two is positive and kills two. -/
lemma ord_pos_and_pow {d : ℕ} (hd : eligible d) : 0 < ord d ∧ (2 : ZMod d) ^ ord d = 1 := by
  unfold ord
  split_ifs with h1
  · subst h1
    exact ⟨one_pos, Subsingleton.elim _ _⟩
  · have hfin := isOfFinOrder_two hd.1
    exact ⟨hfin.orderOf_pos, pow_orderOf_eq_one _⟩

/-- Equal powers of two have exponents congruent modulo the order. -/
lemma pow_two_modEq {d : ℕ} (hd : eligible d) {x y : ℕ} (h : (2 : ZMod d) ^ x = 2 ^ y) :
    x ≡ y [MOD ord d] := by
  unfold ord
  split_ifs with h1
  · exact Nat.modEq_one
  · exact (isOfFinOrder_two hd.1).pow_eq_pow_iff_modEq.mp h

lemma residueProb_eq (l k d n : ℕ) : residueProb l k d n = prob l k d (n : ZMod d) := by
  unfold residueProb prob cnt
  congr 3
  apply Finset.filter_congr
  intro t _
  rw [ZMod.natCast_eq_natCast_iff]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

/-- The actual exponent law is within `k o_d / l` of the joint uniform cyclic law. -/
theorem orbit_main : lk_orbit := by
  intro l k d n hl hd
  obtain ⟨ho, h2⟩ := ord_pos_and_pow hd
  unfold orbitProb
  rw [residueProb_eq, residueProb_eq]
  exact prob_orbit ho hl h2 k _

end

end Goldbach.LkG
