import GBLinnikAngularMomentConvolution
import Mathlib.Data.Nat.Digits.Lemmas
open Finset
namespace GBLinnikAngularMomentHistogram

def pack (b n : ℕ) (h : ℕ→ℕ) : ℕ :=
  ∑ i ∈ range n, h i*b^i

def digit (b x i : ℕ) : ℕ := x / b^i % b

theorem pack_eq_digits (b n : ℕ) (h : ℕ→ℕ) :
    pack b n h = Nat.ofDigits b ((List.range n).map h) := by
  induction n with
  | zero => simp [pack,Nat.ofDigits]
  | succ n ih =>
    unfold pack at ⊢
    rw [sum_range_succ,List.range_succ,List.map_append,Nat.ofDigits_append]
    rw [show (∑ i ∈ range n, h i*b^i) = _ from ih]
    simp [Nat.ofDigits_singleton,mul_comm]

theorem digit_ofDigits (b : ℕ) (hb : 2≤b) (l : List ℕ) (i : ℕ)
    (h : ∀ a∈l, a<b) :
    digit b (Nat.ofDigits b l) i = l[i]! := by
  induction i generalizing l with
  | zero =>
    cases l with
    | nil => simp [digit,Nat.ofDigits]
    | cons a l =>
      unfold digit
      rw [pow_zero,Nat.div_one]
      rw [Nat.ofDigits_mod_eq_head!]
      simpa using Nat.mod_eq_of_lt (h a (by simp))
  | succ i ih =>
    cases l with
    | nil => simp [digit,Nat.ofDigits]
    | cons a l =>
      have ha := h a (by simp)
      have hb' : 0<b := by omega
      have hdiv : Nat.ofDigits b (a::l)/b = Nat.ofDigits b l := by
        change (a+b*Nat.ofDigits b l)/b = _
        rw [Nat.add_mul_div_left _ _ hb',Nat.div_eq_of_lt ha,zero_add]
      unfold digit at ⊢
      rw [pow_succ,mul_comm,←Nat.div_div_eq_div_mul,hdiv]
      exact ih l (fun x hx => h x (by simp [hx]))

theorem digit_pack (b n i : ℕ) (h : ℕ→ℕ) (hb : 2≤b) (hi : i<n)
    (hh : ∀ a<n, h a < b) :
    digit b (pack b n h) i = h i := by
  rw [pack_eq_digits,digit_ofDigits b hb]
  · have hi' : i<((List.range n).map h).length := by simpa using hi
    rw [getElem!_pos ((List.range n).map h) i hi']
    simp
  · intro c hc
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
    exact hh a (List.mem_range.mp ha)

def linearCoeff (d : ℕ) (h : ℕ→ℕ) (r : ℕ) : ℕ :=
  ∑ i ∈ range d, ∑ j ∈ range d, if i+j=r then h i*h j else 0

theorem coeff_le_square (d : ℕ) (h : ℕ→ℕ) (r : ℕ) :
    linearCoeff d h r ≤ (∑ i ∈ range d, h i)^2 := by
  unfold linearCoeff
  rw [pow_two,sum_mul]
  apply sum_le_sum
  intro i hi
  rw [mul_sum]
  apply sum_le_sum
  intro j hj
  split <;> simp

theorem pack_square (b d : ℕ) (h : ℕ→ℕ) :
    (pack b d h)^2 = pack b (2*d) (linearCoeff d h) := by
  unfold pack linearCoeff
  simp_rw [sum_mul,ite_mul,zero_mul]
  have hs (i j : ℕ) (hi : i∈range d) (hj : j∈range d) :
      i+j∈range (2*d) := mem_range.mpr (by have := mem_range.mp hi; have := mem_range.mp hj; omega)
  have hh : (∑ r ∈ range (2*d), ∑ i ∈ range d, ∑ j ∈ range d,
      if i+j=r then h i*h j*b^r else 0) =
      ∑ i ∈ range d, ∑ j ∈ range d, ∑ r ∈ range (2*d),
      if i+j=r then h i*h j*b^r else 0 := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    rw [sum_comm]
  rw [hh,pow_two,sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [sum_ite_eq,if_pos (hs i j hi hj),pow_add]
  ring

theorem cyc_coeff (d r : ℕ) (h : ℕ→ℕ) (hr : r<d) :
    conv d h h r = linearCoeff d h r + linearCoeff d h (r+d) := by
  unfold conv linearCoeff
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  have hil := mem_range.mp hi
  have hjl := mem_range.mp hj
  by_cases h0 : i+j<d
  · rw [Nat.mod_eq_of_lt h0]
    have h1 : i+j≠r+d := by omega
    simp [h1]
  · have hx : i+j-d<d := by omega
    have he : (i+j)%d = i+j-d := by
      have hc : d ≤ i+j := by omega
      calc
        (i+j)%d = (i+j-d+d)%d := congrArg (fun a : ℕ => a%d) (Nat.sub_add_cancel hc).symm
        _ = i+j-d := by rw [Nat.add_mod_right,Nat.mod_eq_of_lt hx]
    rw [he]
    have he' : i+j-d=r ↔ i+j=r+d := by omega
    have h1 : i+j≠r := by omega
    simp [he',h1]

def base (d : ℕ) (h : ℕ→ℕ) : ℕ := (∑ i ∈ range d, h i)^2+2
def convPacked (d : ℕ) (h : ℕ→ℕ) (r : ℕ) : ℕ :=
  let b := base d h
  let P := (pack b d h)^2
  digit b P r + digit b P (r+d)

theorem convPacked_sound (d r : ℕ) (h : ℕ→ℕ) (hr : r<d) :
    convPacked d h r = conv d h h r := by
  unfold convPacked
  dsimp only
  rw [pack_square,cyc_coeff _ _ _ hr]
  have hb : 2≤base d h := by unfold base; omega
  have hh (a : ℕ) (_ : a<2*d) : linearCoeff d h a < base d h := by
    unfold base
    have hh := coeff_le_square d h a
    omega
  rw [digit_pack _ _ _ _ hb (by omega : r<2*d) hh,
    digit_pack _ _ _ _ hb (by omega : r+d<2*d) hh]

end GBLinnikAngularMomentHistogram
#print axioms GBLinnikAngularMomentHistogram.convPacked_sound
