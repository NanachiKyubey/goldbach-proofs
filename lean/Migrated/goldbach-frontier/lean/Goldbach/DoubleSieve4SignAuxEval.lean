import Goldbach.DoubleSieve4Defs
import Goldbach.DoubleSieve4SignAuxCompute

/-!
# Double sieve 4 sign certificate: the evaluator equals the frozen `ds4Poly`

The table of the storage format (`ds4TableOf T1 T2 T3 T4`, clamped, so `ds4TableOK` holds for every
data) and the soundness of `ds4AccN`: for a label list with sorted cells, all `≥ 83`, at most seven
entries, and well-formed data (`ds4TabWF`),
`ds4Poly (ds4TableOf T1 T2 T3 T4) plus v = acc mod 2^38 - 5·10^8 ⌊acc / 2^38⌋`
with `acc = ds4AccN T1 T2 T3 T4 plus s nf cells` (`ds4AccN_spec`, `ds4PolyFast_eq`).

Proof: `ds4Poly = 10^8 + Σ_{S ⊆ cells} mvC S` (sublists of cells); every mark of one to four
positions with cell sum `< 362` gets the field `2^38 + 5·10^8 + mvC S`, every other mark has
`mvC S = 0` (`ds4AF`); the four loops sum these fields over the sublists (`go4_eq`, `go3_eq`, `go2_eq`,
`go1_eq`, pruned at the first cell sum `≥ 362`); then decoding.
-/

namespace Goldbach.DS4Sign

open Goldbach

/-! ## The table -/

/-- Value of a field: `min (f - 2^38) (10^9) - 5·10^8`. -/
def ds4FieldVal (f : ℕ) : ℤ := ((min (f - 274877906944) 1000000000 : ℕ) : ℤ) - 500000000

/-- The table stored as `T1 T2 T3 T4` (see `DoubleSieve4SignAuxCompute`). -/
noncomputable def ds4TableOf (T1 : ℕ) (T2 T3 T4 : List ℕ) : DSTable := fun b =>
  match b with
  | [a] => ds4FieldVal (ds4F1 T1 a)
  | [a, b] => ds4FieldVal (ds4F2 (ds4Nth T2 (Nat.sub a 83)) b)
  | [a, b, c] => ds4FieldVal (ds4F3 (ds4Nth T3 (Nat.sub a 83)) (Nat.mul 113 (Nat.sub b 83)) c)
  | [a, b, c, d] => ds4FieldVal (ds4F4 (ds4Nth T4 (Nat.sub a 83))
      (Nat.add (Nat.mul 450 (Nat.sub b 83)) (Nat.mul 30 (Nat.sub c 83))) d)
  | _ => 0

theorem ds4FieldVal_abs (f : ℕ) : |ds4FieldVal f| ≤ 500000000 := by
  unfold ds4FieldVal
  have h : min (f - 274877906944) 1000000000 ≤ 1000000000 := min_le_right _ _
  rw [abs_le]; constructor <;> omega

theorem ds4TableOK_ds4TableOf (T1 : ℕ) (T2 T3 T4 : List ℕ) : ds4TableOK (ds4TableOf T1 T2 T3 T4) := by
  intro b
  have h : ∀ x : ℤ, |x| ≤ 500000000 → |x| ≤ (ds4TabBound : ℤ) := fun x hx => by
    simpa [ds4TabBound] using hx
  apply h
  match b with
  | [] => simp [ds4TableOf]
  | [_] => exact ds4FieldVal_abs _
  | [_, _] => exact ds4FieldVal_abs _
  | [_, _, _] => exact ds4FieldVal_abs _
  | [_, _, _, _] => exact ds4FieldVal_abs _
  | _ :: _ :: _ :: _ :: _ :: _ => simp [ds4TableOf]

/-! ## Elementary facts on the kernel functions -/

theorem brec_eq {α : Sort*} (x y : α) (b : Bool) : @Bool.rec (fun _ => α) x y b = if b then y else x := by
  cases b <;> rfl

theorem ds4Loop_succ (f : ℕ → Bool) (lo k : ℕ) :
    ds4Loop f lo (k + 1) = if k < lo then true else (f k && ds4Loop f lo k) := by
  show @Bool.rec (fun _ => Bool) (@Bool.rec (fun _ => Bool) false (ds4Loop f lo k) (f k)) true
    (Nat.blt k lo) = _
  rw [brec_eq, brec_eq]
  by_cases h : k < lo
  · simp [h, Nat.blt_eq]
  · cases f k <;> simp [h, Nat.blt_eq]

theorem ds4Loop_iff (f : ℕ → Bool) (lo hi : ℕ) :
    ds4Loop f lo hi = true ↔ ∀ k, lo ≤ k → k < hi → f k = true := by
  induction hi with
  | zero => simp [ds4Loop]
  | succ k ih =>
    rw [ds4Loop_succ]
    by_cases h : k < lo
    · simp only [h, if_true, true_iff]
      intro j hj hjk; omega
    · simp only [h, if_false, Bool.and_eq_true, ih]
      constructor
      · rintro ⟨hk, hrest⟩ j hj hjk
        rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with hlt | heq
        · exact hrest j hj hlt
        · subst heq; exact hk
      · intro hall
        exact ⟨hall k (by omega) (by omega), fun j hj hjk => hall j hj (by omega)⟩

theorem ds4Nth_eq (l : List ℕ) (i : ℕ) : ds4Nth l i = l.getD i 0 := by
  induction l generalizing i with
  | nil => rfl
  | cons x l ih =>
    cases i with
    | zero => rfl
    | succ j => exact (ih j)

theorem ds4Snoc_eq (l : List ℕ) (c : ℕ) : ds4Snoc l c = l ++ [c] := by
  induction l with
  | nil => rfl
  | cons x l ih => exact congrArg (x :: ·) ih

theorem ds4MinN_eq (a b : ℕ) : ds4MinN a b = min a b := by
  unfold ds4MinN; rw [brec_eq]
  by_cases h : a ≤ b
  · rw [if_pos (by simpa [Nat.ble_eq] using h)]; exact (min_eq_left h).symm
  · rw [if_neg (by simpa [Nat.ble_eq] using h)]; exact (min_eq_right (by omega)).symm

theorem ds4MaxN_eq (a b : ℕ) : ds4MaxN a b = max a b := by
  unfold ds4MaxN; rw [brec_eq]
  by_cases h : a ≤ b
  · rw [if_pos (by simpa [Nat.ble_eq] using h)]; exact (max_eq_right h).symm
  · rw [if_neg (by simpa [Nat.ble_eq] using h)]; exact (max_eq_left (by omega)).symm

/-! ## Well-formed data -/

/-- A well-formed field. -/
def FieldWF (f : ℕ) : Prop := 274877906944 ≤ f ∧ f ≤ 275877906944

theorem ds4WordWF_spec {T n : ℕ} (h : ds4WordWF T n = true) {i : ℕ} (hi : i < n) :
    FieldWF (ds4Dig T i) := by
  unfold ds4WordWF at h
  rw [ds4Loop_iff] at h
  have := h i (Nat.zero_le _) hi
  rw [brec_eq] at this
  unfold FieldWF
  split_ifs at this with h1
  simp only [Nat.ble_eq] at h1 this; exact ⟨h1, this⟩

structure TabWF (T1 : ℕ) (T2 T3 T4 : List ℕ) : Prop where
  w1 : ∀ i < 279, FieldWF (ds4Dig T1 i)
  w2 : ∀ r < 98, ∀ i < 196, FieldWF (ds4Dig (ds4Nth T2 r) i)
  w3 : ∀ r < 38, ∀ i < 6441, FieldWF (ds4Dig (ds4Nth T3 r) i)
  w4 : ∀ r < 8, ∀ i < 4500, FieldWF (ds4Dig (ds4Nth T4 r) i)

theorem tabWF_of {T1 : ℕ} {T2 T3 T4 : List ℕ} (h : ds4TabWF T1 T2 T3 T4 = true) :
    TabWF T1 T2 T3 T4 := by
  unfold ds4TabWF at h
  rw [brec_eq] at h
  split_ifs at h with h1
  · rw [brec_eq] at h
    split_ifs at h with h2
    · rw [brec_eq] at h
      split_ifs at h with h3
      · rw [ds4Loop_iff] at h h2 h3
        exact ⟨fun i hi => ds4WordWF_spec h1 hi,
          fun r hr i hi => ds4WordWF_spec (h2 r (Nat.zero_le _) hr) hi,
          fun r hr i hi => ds4WordWF_spec (h3 r (Nat.zero_le _) hr) hi,
          fun r hr i hi => ds4WordWF_spec (h r (Nat.zero_le _) hr) hi⟩

theorem ds4FieldVal_wf {f : ℕ} (h : FieldWF f) : ds4FieldVal f = (f : ℤ) - 275377906944 := by
  unfold ds4FieldVal FieldWF at *
  have : min (f - 274877906944) 1000000000 = f - 274877906944 := by omega
  rw [this]; push_cast [show 274877906944 ≤ f from h.1]; ring

/-! ## The mark values as a function of the cell sublist -/

section Marks

variable (τ : DSTable) (plus : Bool) (s nf : ℕ)

/-- `ds4MarkValue` with global weighted sum `s` and `nf`, as a function of the cells of the mark. -/
def mvC (S : List ℕ) : ℤ :=
  let s' : ℤ := (s : ℤ)
  let nf' : ℤ := (nf : ℤ)
  let bs : ℤ := (S.sum : ℕ)
  let j : ℤ := (S.length : ℕ)
  let hi := min (bs + j) (ds4H - s' + bs)
  let lo := max bs (ds4H - s' + bs - (nf' - j))
  let a := ds4Num τ S
  if hi ≤ ds4U then a else if (ds4U : ℤ) ≤ lo then 0 else (if plus then min a 0 else max a 0)

/-- The field of a mark in the accumulator (marks of one to four positions with cell sum `< 362`). -/
def ds4AF (S : List ℕ) : ℕ :=
  if 1 ≤ S.length ∧ S.length ≤ 4 ∧ S.sum < 362 then (275377906944 + mvC τ plus s nf S).toNat else 0

/-- Sum of `g (p ++ S)` over the sublists `S` of `l`. -/
def ds4Phi (g : List ℕ → ℕ) (p l : List ℕ) : ℕ := ((l.sublists').map fun S => g (p ++ S)).sum

end Marks

theorem phi_nil (g : List ℕ → ℕ) (p : List ℕ) : ds4Phi g p [] = g p := by
  simp [ds4Phi]

theorem phi_cons (g : List ℕ → ℕ) (p : List ℕ) (c : ℕ) (l : List ℕ) :
    ds4Phi g p (c :: l) = ds4Phi g p l + ds4Phi g (p ++ [c]) l := by
  simp [ds4Phi, List.sublists'_cons, List.map_append, List.sum_append, Function.comp_def,
    List.append_assoc]

theorem phi_zero (g : List ℕ → ℕ) (p l : List ℕ) (h : ∀ S, g (p ++ S) = 0) : ds4Phi g p l = 0 := by
  unfold ds4Phi
  apply List.sum_eq_zero
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨S, -, rfl⟩ := hx
  exact h S

theorem sum_le_sum_append (p S : List ℕ) : p.sum ≤ (p ++ S).sum := by
  rw [List.sum_append]; omega

section Fields

variable (τ : DSTable) (plus : Bool) (s nf : ℕ)

theorem ds4AF_big {S : List ℕ} (h : 362 ≤ S.sum) : ds4AF τ plus s nf S = 0 := by
  unfold ds4AF; rw [if_neg]; omega

theorem ds4AF_long {S : List ℕ} (h : 5 ≤ S.length) : ds4AF τ plus s nf S = 0 := by
  unfold ds4AF; rw [if_neg]; omega

theorem ds4AF_nil : ds4AF τ plus s nf [] = 0 := by
  unfold ds4AF; rw [if_neg]; simp

/-- Pruning: all further cells are `≥ c` and `p.sum + c ≥ 362`. -/
theorem phi_prune (p l : List ℕ) (c : ℕ) (hl : ∀ x ∈ l, c ≤ x) (hc : 362 ≤ p.sum + c) :
    ds4Phi (ds4AF τ plus s nf) p l = ds4AF τ plus s nf p := by
  induction l generalizing p with
  | nil => exact phi_nil _ _
  | cons x l ih =>
    rw [phi_cons, ih p (fun y hy => hl y (by simp [hy])) hc]
    rw [phi_zero]
    · simp
    intro S
    apply ds4AF_big
    have := hl x (by simp)
    have h2 := sum_le_sum_append (p ++ [x]) S
    simp only [List.sum_append, List.sum_cons, List.sum_nil] at h2 ⊢
    omega

/-- A list of length four: only `S = []` counts. -/
theorem phi_four (p l : List ℕ) (hp : p.length = 4) :
    ds4Phi (ds4AF τ plus s nf) p l = ds4AF τ plus s nf p := by
  induction l with
  | nil => exact phi_nil _ _
  | cons x l ih =>
    rw [phi_cons, ih, phi_zero]
    · simp
    intro S
    apply ds4AF_long
    simp only [List.length_append, List.length_singleton, hp]; omega

end Fields

/-! ## Unfolding the loops -/

theorem ds4Go4_nil (R : ℕ) (plus : Bool) (s nf k4 bs acc : ℕ) : ds4Go4 R plus s nf k4 bs [] acc = acc := rfl

theorem ds4Go4_cons (R : ℕ) (plus : Bool) (s nf k4 bs d : ℕ) (l : List ℕ) (acc : ℕ) :
    ds4Go4 R plus s nf k4 bs (d :: l) acc =
      if bs + d ≤ 358 then ds4Go4 R plus s nf k4 bs l (acc + ds4F4 R k4 d)
      else if bs + d < 362 then
        ds4Go4 R plus s nf k4 bs l (ds4Bnd plus s nf (bs + d) 4 (ds4F4 R k4 d) acc)
      else acc := by
  show @Bool.rec (fun _ => ℕ)
    (@Bool.rec (fun _ => ℕ) acc (ds4Go4 R plus s nf k4 bs l (ds4Bnd plus s nf (bs + d) 4 (ds4F4 R k4 d) acc))
      (Nat.blt (bs + d) 362))
    (ds4Go4 R plus s nf k4 bs l (acc + ds4F4 R k4 d)) (Nat.ble (bs + d) 358) = _
  rw [brec_eq, brec_eq]
  simp only [Nat.ble_eq, Nat.blt_eq]

theorem ds4Go3_nil (R3 R4 : ℕ) (plus : Bool) (s nf k3 k4b bs acc : ℕ) :
    ds4Go3 R3 R4 plus s nf k3 k4b bs [] acc = acc := rfl

theorem ds4Go3_cons (R3 R4 : ℕ) (plus : Bool) (s nf k3 k4b bs c : ℕ) (l : List ℕ) (acc : ℕ) :
    ds4Go3 R3 R4 plus s nf k3 k4b bs (c :: l) acc =
      if bs + c ≤ 359 then
        ds4Go3 R3 R4 plus s nf k3 k4b bs l
          (ds4Go4 R4 plus s nf (k4b + 30 * (c - 83)) (bs + c) l (acc + ds4F3 R3 k3 c))
      else if bs + c < 362 then
        ds4Go3 R3 R4 plus s nf k3 k4b bs l (ds4Bnd plus s nf (bs + c) 3 (ds4F3 R3 k3 c) acc)
      else acc := by
  show @Bool.rec (fun _ => ℕ)
    (@Bool.rec (fun _ => ℕ) acc
      (ds4Go3 R3 R4 plus s nf k3 k4b bs l (ds4Bnd plus s nf (bs + c) 3 (ds4F3 R3 k3 c) acc))
      (Nat.blt (bs + c) 362))
    (ds4Go3 R3 R4 plus s nf k3 k4b bs l
      (ds4Go4 R4 plus s nf (k4b + 30 * (c - 83)) (bs + c) l (acc + ds4F3 R3 k3 c)))
    (Nat.ble (bs + c) 359) = _
  rw [brec_eq, brec_eq]
  simp only [Nat.ble_eq, Nat.blt_eq]

theorem ds4Go2_nil (R2 : ℕ) (T3 T4 : List ℕ) (plus : Bool) (s nf a acc : ℕ) :
    ds4Go2 R2 T3 T4 plus s nf a [] acc = acc := rfl

theorem ds4Go2_cons (R2 : ℕ) (T3 T4 : List ℕ) (plus : Bool) (s nf a b : ℕ) (l : List ℕ) (acc : ℕ) :
    ds4Go2 R2 T3 T4 plus s nf a (b :: l) acc =
      if a + b ≤ 360 then
        ds4Go2 R2 T3 T4 plus s nf a l
          (ds4Go3 (ds4Nth T3 (a - 83)) (ds4Nth T4 (a - 83)) plus s nf (113 * (b - 83)) (450 * (b - 83))
            (a + b) l (acc + ds4F2 R2 b))
      else if a + b < 362 then
        ds4Go2 R2 T3 T4 plus s nf a l (ds4Bnd plus s nf (a + b) 2 (ds4F2 R2 b) acc)
      else acc := by
  show @Bool.rec (fun _ => ℕ)
    (@Bool.rec (fun _ => ℕ) acc (ds4Go2 R2 T3 T4 plus s nf a l (ds4Bnd plus s nf (a + b) 2 (ds4F2 R2 b) acc))
      (Nat.blt (a + b) 362))
    (ds4Go2 R2 T3 T4 plus s nf a l
      (ds4Go3 (ds4Nth T3 (a - 83)) (ds4Nth T4 (a - 83)) plus s nf (113 * (b - 83)) (450 * (b - 83))
        (a + b) l (acc + ds4F2 R2 b)))
    (Nat.ble (a + b) 360) = _
  rw [brec_eq, brec_eq]
  simp only [Nat.ble_eq, Nat.blt_eq]

theorem ds4Go1_nil (T1 : ℕ) (T2 T3 T4 : List ℕ) (plus : Bool) (s nf acc : ℕ) :
    ds4Go1 T1 T2 T3 T4 plus s nf [] acc = acc := rfl

theorem ds4Go1_cons (T1 : ℕ) (T2 T3 T4 : List ℕ) (plus : Bool) (s nf a : ℕ) (l : List ℕ) (acc : ℕ) :
    ds4Go1 T1 T2 T3 T4 plus s nf (a :: l) acc =
      if a < 362 then
        ds4Go1 T1 T2 T3 T4 plus s nf l
          (ds4Go2 (ds4Nth T2 (a - 83)) T3 T4 plus s nf a l (acc + ds4F1 T1 a))
      else acc := by
  show @Bool.rec (fun _ => ℕ) acc
    (ds4Go1 T1 T2 T3 T4 plus s nf l
      (ds4Go2 (ds4Nth T2 (a - 83)) T3 T4 plus s nf a l (acc + ds4F1 T1 a))) (Nat.blt a 362) = _
  rw [brec_eq]
  simp only [Nat.blt_eq]

theorem ds4Bnd_eq (plus : Bool) (s nf bs j dd acc : ℕ) :
    ds4Bnd plus s nf bs j dd acc =
      if 641 + bs ≤ 362 + s then acc + dd
      else if 362 + nf + s ≤ 641 + bs + j then acc + 275377906944
      else acc + (if plus then min dd 275377906944 else max dd 275377906944) := by
  unfold ds4Bnd
  simp only [brec_eq, Nat.ble_eq, Nat.add_eq]
  cases plus <;> simp only [Bool.false_eq_true, if_true, if_false] <;> split_ifs <;> omega

/-! ## Marks of sorted lists -/

section Values

variable (τ : DSTable) (hτ : ds4TableOK τ) (plus : Bool) (s nf : ℕ)

theorem ds4Num_sorted (S : List ℕ) (h : S.Pairwise (· ≤ ·)) (h44 : ∀ x ∈ S, 83 ≤ x) :
    ds4Num τ S = if 1 ≤ S.length ∧ S.length ≤ 4 ∧ S.sum < 362 then τ S else 0 := by
  unfold ds4Num
  simp only [List.Pairwise.insertionSort_eq h, ds4Eligible, ds4L0, ds4U]
  by_cases hv : 1 ≤ S.length ∧ S.length ≤ 4 ∧ S.sum < 362
  · rw [if_pos hv, if_pos]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    exact ⟨⟨⟨hv.1, hv.2.1⟩, fun x hx => decide_eq_true (h44 x hx)⟩, hv.2.2⟩
  · rw [if_neg hv, if_neg]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    intro h; exact hv ⟨h.1.1.1, h.1.1.2, h.2⟩

include hτ in
theorem ds4Num_abs (S : List ℕ) : |ds4Num τ S| ≤ 500000000 := by
  unfold ds4Num
  by_cases h : ds4Eligible (S.insertionSort (· ≤ ·)) = true
  · simp only [h, if_true]; simpa [ds4TabBound] using hτ _
  · simp only [h]; simp

/-- A visited mark with `bs + j ≤ 362` is sure. -/
theorem mvC_sure (S : List ℕ) (h : S.sum + S.length ≤ 362) :
    mvC τ plus s nf S = ds4Num τ S := by
  unfold mvC
  have hc : min ((S.sum : ℤ) + S.length) ((ds4H : ℤ) - s + S.sum) ≤ (ds4U : ℤ) := by
    simp only [ds4H, ds4U, Nat.cast_ofNat]; rw [min_le_iff]; omega
  rw [if_pos hc]

/-- A visited mark with `bs + j ≥ 363`: the three statuses. -/
theorem mvC_bnd (S : List ℕ) (h : 363 ≤ S.sum + S.length) (h2 : S.sum < 362) :
    mvC τ plus s nf S =
      if 641 + S.sum ≤ 362 + s then ds4Num τ S
      else if 362 + nf + s ≤ 641 + S.sum + S.length then 0
      else (if plus then min (ds4Num τ S) 0 else max (ds4Num τ S) 0) := by
  unfold mvC
  by_cases h1 : 641 + S.sum ≤ 362 + s
  · have hc : min ((S.sum : ℤ) + S.length) ((ds4H : ℤ) - s + S.sum) ≤ (ds4U : ℤ) := by
      simp only [ds4H, ds4U, Nat.cast_ofNat]; rw [min_le_iff]; omega
    rw [if_pos h1, if_pos hc]
  · have hc : ¬ min ((S.sum : ℤ) + S.length) ((ds4H : ℤ) - s + S.sum) ≤ (ds4U : ℤ) := by
      simp only [ds4H, ds4U, Nat.cast_ofNat]; rw [min_le_iff]; omega
    rw [if_neg h1, if_neg hc]
    by_cases h3 : 362 + nf + s ≤ 641 + S.sum + S.length
    · have hd : (ds4U : ℤ) ≤ max (S.sum : ℤ) ((ds4H : ℤ) - s + S.sum - (nf - S.length)) := by
        simp only [ds4H, ds4U, Nat.cast_ofNat]; rw [le_max_iff]; omega
      rw [if_pos h3, if_pos hd]
    · have hd : ¬ (ds4U : ℤ) ≤ max (S.sum : ℤ) ((ds4H : ℤ) - s + S.sum - (nf - S.length)) := by
        simp only [ds4H, ds4U, Nat.cast_ofNat]; rw [le_max_iff]; omega
      rw [if_neg h3, if_neg hd]

end Values

theorem mvC_abs (τ : DSTable) (plus : Bool) (s nf : ℕ) (S : List ℕ) (hb : |ds4Num τ S| ≤ 500000000) :
    -500000000 ≤ mvC τ plus s nf S ∧ mvC τ plus s nf S ≤ 500000000 := by
  obtain ⟨h1, h2⟩ := abs_le.mp hb
  unfold mvC
  simp only [min_def, max_def]
  split_ifs <;> omega

/-! ## Fields of the data -/

section Data

variable {T1 : ℕ} {T2 T3 T4 : List ℕ} (hw : TabWF T1 T2 T3 T4) (plus : Bool) (s nf : ℕ)

include hw in
theorem field1 (a : ℕ) (ha : 83 ≤ a) (ha2 : a < 362) :
    (ds4F1 T1 a : ℤ) = 275377906944 + ds4Num (ds4TableOf T1 T2 T3 T4) [a] := by
  rw [ds4Num_sorted _ [a] (by simp) (by simpa using ha), if_pos (by simp; omega)]
  have hf : FieldWF (ds4F1 T1 a) := hw.w1 (a - 83) (by omega)
  show _ = 275377906944 + ds4FieldVal (ds4F1 T1 a)
  rw [ds4FieldVal_wf hf]; ring

include hw in
theorem field2 (a b : ℕ) (ha : 83 ≤ a) (hab : a ≤ b) (hs : a + b < 362) :
    (ds4F2 (ds4Nth T2 (a - 83)) b : ℤ) = 275377906944 + ds4Num (ds4TableOf T1 T2 T3 T4) [a, b] := by
  rw [ds4Num_sorted _ [a, b] (by simpa using hab) (by simp; omega), if_pos (by simp; omega)]
  have hf : FieldWF (ds4F2 (ds4Nth T2 (a - 83)) b) := hw.w2 (a - 83) (by omega) (b - 83) (by omega)
  show _ = 275377906944 + ds4FieldVal (ds4F2 (ds4Nth T2 (a - 83)) b)
  rw [ds4FieldVal_wf hf]; ring

include hw in
theorem field3 (a b c : ℕ) (ha : 83 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hs : a + b + c < 362) :
    (ds4F3 (ds4Nth T3 (a - 83)) (113 * (b - 83)) c : ℤ) =
      275377906944 + ds4Num (ds4TableOf T1 T2 T3 T4) [a, b, c] := by
  rw [ds4Num_sorted _ [a, b, c] (by simp; omega) (by simp; omega), if_pos (by simp; omega)]
  have hf : FieldWF (ds4F3 (ds4Nth T3 (a - 83)) (113 * (b - 83)) c) :=
    hw.w3 (a - 83) (by omega) (113 * (b - 83) + c - 83) (by omega)
  show _ = 275377906944 + ds4FieldVal (ds4F3 (ds4Nth T3 (a - 83)) (113 * (b - 83)) c)
  rw [ds4FieldVal_wf hf]; ring

include hw in
theorem field4 (a b c d : ℕ) (ha : 83 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hs : a + b + c + d < 362) :
    (ds4F4 (ds4Nth T4 (a - 83)) (450 * (b - 83) + 30 * (c - 83)) d : ℤ) =
      275377906944 + ds4Num (ds4TableOf T1 T2 T3 T4) [a, b, c, d] := by
  rw [ds4Num_sorted _ [a, b, c, d] (by simp; omega) (by simp; omega), if_pos (by simp; omega)]
  have hf : FieldWF (ds4F4 (ds4Nth T4 (a - 83)) (450 * (b - 83) + 30 * (c - 83)) d) :=
    hw.w4 (a - 83) (by omega) (450 * (b - 83) + 30 * (c - 83) + d - 83) (by omega)
  show _ = 275377906944 + ds4FieldVal (ds4F4 (ds4Nth T4 (a - 83)) (450 * (b - 83) + 30 * (c - 83)) d)
  rw [ds4FieldVal_wf hf]; ring

omit hw in
theorem ds4_num_abs (S : List ℕ) : |ds4Num (ds4TableOf T1 T2 T3 T4) S| ≤ 500000000 :=
  ds4Num_abs _ (ds4TableOK_ds4TableOf T1 T2 T3 T4) S

/-- The field of a visited mark, as an integer. -/
theorem ds4AF_cast (τ : DSTable) (hτ : ds4TableOK τ) (S : List ℕ)
    (hv : 1 ≤ S.length ∧ S.length ≤ 4 ∧ S.sum < 362) :
    (ds4AF τ plus s nf S : ℤ) = 275377906944 + mvC τ plus s nf S := by
  unfold ds4AF
  rw [if_pos hv]
  have := mvC_abs τ plus s nf S (ds4Num_abs τ hτ S)
  rw [Int.toNat_of_nonneg (by omega)]

omit hw in
/-- A sure mark: its stored field. -/
theorem sure_field (S : List ℕ) (hv : 1 ≤ S.length ∧ S.length ≤ 4 ∧ S.sum < 362)
    (hsure : S.sum + S.length ≤ 362) (f : ℕ)
    (hf : (f : ℤ) = 275377906944 + ds4Num (ds4TableOf T1 T2 T3 T4) S) :
    f = ds4AF (ds4TableOf T1 T2 T3 T4) plus s nf S := by
  have h := ds4AF_cast plus s nf _ (ds4TableOK_ds4TableOf T1 T2 T3 T4) S hv
  rw [mvC_sure] at h
  · omega
  · exact hsure

omit hw in
/-- A boundary mark: `ds4Bnd` adds its field. -/
theorem bnd_field (S : List ℕ) (hv : 1 ≤ S.length ∧ S.length ≤ 4 ∧ S.sum < 362)
    (hb : 363 ≤ S.sum + S.length) (f : ℕ)
    (hf : (f : ℤ) = 275377906944 + ds4Num (ds4TableOf T1 T2 T3 T4) S)
    (bs j acc : ℕ) (hbs : bs = S.sum) (hj : j = S.length) :
    ds4Bnd plus s nf bs j f acc = acc + ds4AF (ds4TableOf T1 T2 T3 T4) plus s nf S := by
  have h := ds4AF_cast plus s nf _ (ds4TableOK_ds4TableOf T1 T2 T3 T4) S hv
  have hab := abs_le.mp (ds4_num_abs (T1 := T1) (T2 := T2) (T3 := T3) (T4 := T4) S)
  rw [mvC_bnd _ _ _ _ S hb hv.2.2] at h
  rw [ds4Bnd_eq]
  subst hbs hj
  split_ifs at h ⊢ <;> cases plus <;> simp_all [min_def, max_def] <;> (try split_ifs at *) <;> omega

end Data

/-! ## The four loops sum the fields over the sublists -/

section Loops

variable {T1 : ℕ} {T2 T3 T4 : List ℕ} (hw : TabWF T1 T2 T3 T4) (plus : Bool) (s nf : ℕ)

local notation "FF" => ds4AF (ds4TableOf T1 T2 T3 T4) plus s nf

include hw in
theorem go4_eq (a b c : ℕ) (ha : 83 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    ∀ (l : List ℕ), (∀ x ∈ l, c ≤ x) → l.Pairwise (· ≤ ·) → ∀ acc,
      ds4Go4 (ds4Nth T4 (a - 83)) plus s nf (450 * (b - 83) + 30 * (c - 83)) (a + b + c) l
        (acc + FF [a, b, c]) = acc + ds4Phi FF [a, b, c] l := by
  intro l
  induction l with
  | nil => intro _ _ acc; rw [ds4Go4_nil, phi_nil]
  | cons d l ih =>
    intro hl hp acc
    have hd : c ≤ d := hl d (by simp)
    have hl' : ∀ x ∈ l, d ≤ x := fun x hx => List.rel_of_pairwise_cons hp hx
    have hlc : ∀ x ∈ l, c ≤ x := fun x hx => le_trans hd (hl' x hx)
    have hp' := hp.of_cons
    rw [ds4Go4_cons]
    split_ifs with h1 h2
    · have hF := sure_field plus s nf [a, b, c, d] (by simp; omega) (by simp; omega) _
        (field4 hw a b c d ha hab hbc hd (by omega))
      rw [hF, show acc + FF [a, b, c] + FF [a, b, c, d] = (acc + FF [a, b, c, d]) + FF [a, b, c] by ring,
        ih hlc hp', phi_cons, show [a, b, c] ++ [d] = [a, b, c, d] from rfl,
        phi_four _ _ _ _ [a, b, c, d] l (by simp)]
      ring
    · rw [bnd_field plus s nf [a, b, c, d] (by simp; omega) (by simp; omega) _
        (field4 hw a b c d ha hab hbc hd (by omega)) _ _ _ (by simp; omega) (by simp)]
      rw [show acc + FF [a, b, c] + FF [a, b, c, d] = (acc + FF [a, b, c, d]) + FF [a, b, c] by ring,
        ih hlc hp', phi_cons, show [a, b, c] ++ [d] = [a, b, c, d] from rfl,
        phi_four _ _ _ _ [a, b, c, d] l (by simp)]
      ring
    · rw [phi_prune _ _ _ _ _ _ d (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact le_refl _
          · exact hl' x hx) (by simp; omega)]

include hw in
theorem go3_eq (a b : ℕ) (ha : 83 ≤ a) (hab : a ≤ b) :
    ∀ (l : List ℕ), (∀ x ∈ l, b ≤ x) → l.Pairwise (· ≤ ·) → ∀ acc,
      ds4Go3 (ds4Nth T3 (a - 83)) (ds4Nth T4 (a - 83)) plus s nf (113 * (b - 83)) (450 * (b - 83)) (a + b) l
        (acc + FF [a, b]) = acc + ds4Phi FF [a, b] l := by
  intro l
  induction l with
  | nil => intro _ _ acc; rw [ds4Go3_nil, phi_nil]
  | cons c l ih =>
    intro hl hp acc
    have hc : b ≤ c := hl c (by simp)
    have hl' : ∀ x ∈ l, c ≤ x := fun x hx => List.rel_of_pairwise_cons hp hx
    have hlb : ∀ x ∈ l, b ≤ x := fun x hx => le_trans hc (hl' x hx)
    have hp' := hp.of_cons
    rw [ds4Go3_cons]
    split_ifs with h1 h2
    · have hF := sure_field plus s nf [a, b, c] (by simp; omega) (by simp; omega) _
        (field3 hw a b c ha hab hc (by omega))
      rw [hF, go4_eq hw plus s nf a b c ha hab hc l hl' hp' (acc + FF [a, b]),
        show acc + FF [a, b] + ds4Phi FF [a, b, c] l = (acc + ds4Phi FF [a, b, c] l) + FF [a, b] by ring,
        ih hlb hp', phi_cons, show [a, b] ++ [c] = [a, b, c] from rfl]
      ring
    · rw [bnd_field plus s nf [a, b, c] (by simp; omega) (by simp; omega) _
        (field3 hw a b c ha hab hc (by omega)) _ _ _ (by simp; omega) (by simp)]
      rw [show acc + FF [a, b] + FF [a, b, c] = (acc + FF [a, b, c]) + FF [a, b] by ring,
        ih hlb hp', phi_cons, show [a, b] ++ [c] = [a, b, c] from rfl,
        phi_prune _ _ _ _ [a, b, c] l c hl' (by simp; omega)]
      ring
    · rw [phi_prune _ _ _ _ _ _ c (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact le_refl _
          · exact hl' x hx) (by simp; omega)]

include hw in
theorem go2_eq (a : ℕ) (ha : 83 ≤ a) (ha2 : a < 362) :
    ∀ (l : List ℕ), (∀ x ∈ l, a ≤ x) → l.Pairwise (· ≤ ·) → ∀ acc,
      ds4Go2 (ds4Nth T2 (a - 83)) T3 T4 plus s nf a l (acc + FF [a]) = acc + ds4Phi FF [a] l := by
  intro l
  induction l with
  | nil => intro _ _ acc; rw [ds4Go2_nil, phi_nil]
  | cons b l ih =>
    intro hl hp acc
    have hb : a ≤ b := hl b (by simp)
    have hl' : ∀ x ∈ l, b ≤ x := fun x hx => List.rel_of_pairwise_cons hp hx
    have hla : ∀ x ∈ l, a ≤ x := fun x hx => le_trans hb (hl' x hx)
    have hp' := hp.of_cons
    rw [ds4Go2_cons]
    split_ifs with h1 h2
    · have hF := sure_field plus s nf [a, b] (by simp; omega) (by simp; omega) _
        (field2 hw a b ha hb (by omega))
      rw [hF, show acc + FF [a] + FF [a, b] = (acc + FF [a]) + FF [a, b] by ring,
        go3_eq hw plus s nf a b ha hb l hl' hp' (acc + FF [a]),
        show acc + FF [a] + ds4Phi FF [a, b] l = (acc + ds4Phi FF [a, b] l) + FF [a] by ring,
        ih hla hp', phi_cons, show [a] ++ [b] = [a, b] from rfl]
      ring
    · rw [bnd_field plus s nf [a, b] (by simp; omega) (by simp; omega) _
        (field2 hw a b ha hb (by omega)) _ _ _ (by simp) (by simp)]
      rw [show acc + FF [a] + FF [a, b] = (acc + FF [a, b]) + FF [a] by ring,
        ih hla hp', phi_cons, show [a] ++ [b] = [a, b] from rfl,
        phi_prune _ _ _ _ [a, b] l b hl' (by simp; omega)]
      ring
    · rw [phi_prune _ _ _ _ _ _ b (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact le_refl _
          · exact hl' x hx) (by simp; omega)]

include hw in
theorem go1_eq : ∀ (l : List ℕ), (∀ x ∈ l, 83 ≤ x) → l.Pairwise (· ≤ ·) → ∀ acc,
    ds4Go1 T1 T2 T3 T4 plus s nf l acc = acc + ds4Phi FF [] l := by
  intro l
  induction l with
  | nil => intro _ _ acc; rw [ds4Go1_nil, phi_nil, ds4AF_nil]; rfl
  | cons a l ih =>
    intro hl hp acc
    have ha : 83 ≤ a := hl a (by simp)
    have hl' : ∀ x ∈ l, a ≤ x := fun x hx => List.rel_of_pairwise_cons hp hx
    have hl44 : ∀ x ∈ l, 83 ≤ x := fun x hx => le_trans ha (hl' x hx)
    have hp' := hp.of_cons
    rw [ds4Go1_cons]
    split_ifs with h1
    · have hF := sure_field plus s nf [a] (by simp; omega) (by simp; omega) _ (field1 hw a ha h1)
      rw [hF, go2_eq hw plus s nf a ha h1 l hl' hp' acc, ih hl44 hp', phi_cons,
        show ([] : List ℕ) ++ [a] = [a] from rfl]
      ring
    · rw [phi_prune _ _ _ _ _ _ a (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact le_refl _
          · exact hl' x hx) (by simp; omega), ds4AF_nil]
      ring

end Loops

/-! ## Decoding the accumulator -/

section Decode

variable (τ : DSTable) (plus : Bool) (s nf : ℕ)

/-- `1` on the visited marks. -/
def ds4V (S : List ℕ) : ℕ := if 1 ≤ S.length ∧ S.length ≤ 4 ∧ S.sum < 362 then 1 else 0

/-- The biased value `5·10^8 + mvC` on the visited marks. -/
def ds4G (S : List ℕ) : ℕ :=
  if 1 ≤ S.length ∧ S.length ≤ 4 ∧ S.sum < 362 then (500000000 + mvC τ plus s nf S).toNat else 0

theorem mvC_zero (S : List ℕ) (h : ds4Num τ S = 0) : mvC τ plus s nf S = 0 := by
  unfold mvC
  simp only [h]
  split_ifs <;> simp

theorem ds4AF_split (hτ : ds4TableOK τ) (S : List ℕ) :
    ds4AF τ plus s nf S = 274877906944 * ds4V S + ds4G τ plus s nf S ∧
      ds4G τ plus s nf S ≤ 1000000000 * ds4V S ∧ ds4V S ≤ 1 := by
  unfold ds4AF ds4V ds4G
  split_ifs with hv
  · have := mvC_abs τ plus s nf S (ds4Num_abs τ hτ S)
    have e1 : (((275377906944 + mvC τ plus s nf S).toNat : ℕ) : ℤ) = 275377906944 + mvC τ plus s nf S :=
      Int.toNat_of_nonneg (by omega)
    have e2 : (((500000000 + mvC τ plus s nf S).toNat : ℕ) : ℤ) = 500000000 + mvC τ plus s nf S :=
      Int.toNat_of_nonneg (by omega)
    omega
  · omega

theorem ds4G_val (hτ : ds4TableOK τ) (S : List ℕ) (hS : S.Pairwise (· ≤ ·)) (h44 : ∀ x ∈ S, 83 ≤ x) :
    (ds4G τ plus s nf S : ℤ) - 500000000 * ds4V S = mvC τ plus s nf S := by
  unfold ds4G ds4V
  split_ifs with hv
  · have := mvC_abs τ plus s nf S (ds4Num_abs τ hτ S)
    have e2 : (((500000000 + mvC τ plus s nf S).toNat : ℕ) : ℤ) = 500000000 + mvC τ plus s nf S :=
      Int.toNat_of_nonneg (by omega)
    omega
  · have h0 : ds4Num τ S = 0 := by rw [ds4Num_sorted τ S hS h44, if_neg hv]
    rw [mvC_zero τ plus s nf S h0]; simp

theorem sums_split (hτ : ds4TableOK τ) (L : List (List ℕ))
    (hL : ∀ S ∈ L, S.Pairwise (· ≤ ·) ∧ ∀ x ∈ S, 83 ≤ x) :
    (L.map (ds4AF τ plus s nf)).sum = 274877906944 * (L.map ds4V).sum + (L.map (ds4G τ plus s nf)).sum ∧
    (L.map (ds4G τ plus s nf)).sum ≤ 1000000000 * (L.map ds4V).sum ∧ (L.map ds4V).sum ≤ L.length ∧
    ((L.map (ds4G τ plus s nf)).sum : ℤ) - 500000000 * (L.map ds4V).sum =
      (L.map (mvC τ plus s nf)).sum := by
  induction L with
  | nil => simp
  | cons S L ih =>
    obtain ⟨i1, i2, i3, i4⟩ := ih (fun T hT => hL T (by simp [hT]))
    obtain ⟨f1, f2, f3⟩ := ds4AF_split τ plus s nf hτ S
    have g := ds4G_val τ plus s nf hτ S (hL S (by simp)).1 (hL S (by simp)).2
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    refine ⟨by rw [f1, i1]; ring, by omega, by omega, ?_⟩
    simp only [Nat.cast_add]
    linarith

end Decode

/-- `ds4Poly` as a sum over the sublists of the cells. -/
theorem ds4Poly_eq_mvC (τ : DSTable) (plus : Bool) (v : List (ℕ × ℕ)) :
    ds4Poly τ plus v = 100000000 + (((v.map Prod.fst).sublists').map
      (mvC τ plus (v.map fun e => e.1 * e.2).sum (v.map Prod.snd).sum)).sum := by
  unfold ds4Poly
  have h1 : v.sublists.map (ds4MarkValue τ plus v) =
      (v.sublists.map (List.map Prod.fst)).map
        (mvC τ plus (v.map fun e => e.1 * e.2).sum (v.map Prod.snd).sum) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro S _
    simp only [Function.comp, ds4MarkValue, mvC, List.length_map]
  rw [h1, ← List.sublists_map, ((List.sublists_perm_sublists' _).map _).sum_eq]
  simp [ds4Q]

/-- **The evaluator.** For a label list with sorted cells, all `≥ 83`, at most seven entries and
well-formed data, the accumulator decodes to `ds4Poly` of the stored table. -/
theorem ds4AccN_spec {T1 : ℕ} {T2 T3 T4 : List ℕ} (hw : TabWF T1 T2 T3 T4) (plus : Bool)
    (v : List (ℕ × ℕ)) (hsort : (v.map Prod.fst).Pairwise (· ≤ ·)) (h44 : ∀ e ∈ v, 83 ≤ e.1)
    (hlen : v.length ≤ 7) :
    ((ds4AccN T1 T2 T3 T4 plus (v.map fun e => e.1 * e.2).sum (v.map Prod.snd).sum (v.map Prod.fst)
        % 274877906944 : ℕ) : ℤ) -
      500000000 * ((ds4AccN T1 T2 T3 T4 plus (v.map fun e => e.1 * e.2).sum (v.map Prod.snd).sum
        (v.map Prod.fst) / 274877906944 : ℕ) : ℤ) = ds4Poly (ds4TableOf T1 T2 T3 T4) plus v := by
  set s := (v.map fun e => e.1 * e.2).sum
  set nf := (v.map Prod.snd).sum
  set cells := v.map Prod.fst
  have hc44 : ∀ x ∈ cells, 83 ≤ x := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact h44 e he
  have hacc : ds4AccN T1 T2 T3 T4 plus s nf cells =
      100000000 + (cells.sublists'.map (ds4AF (ds4TableOf T1 T2 T3 T4) plus s nf)).sum := by
    show ds4Go1 T1 T2 T3 T4 plus s nf cells 100000000 = _
    rw [go1_eq hw plus s nf cells hc44 hsort 100000000]
    simp [ds4Phi]
  have hL : ∀ S ∈ cells.sublists', S.Pairwise (· ≤ ·) ∧ ∀ x ∈ S, 83 ≤ x := by
    intro S hS
    have hsub := List.mem_sublists'.mp hS
    exact ⟨hsort.sublist hsub, fun x hx => hc44 x (hsub.subset hx)⟩
  obtain ⟨e1, e2, e3, e4⟩ := sums_split (ds4TableOf T1 T2 T3 T4) plus s nf
    (ds4TableOK_ds4TableOf T1 T2 T3 T4) _ hL
  have hlen' : cells.sublists'.length ≤ 128 := by
    rw [List.length_sublists']
    have : cells.length ≤ 7 := by simpa [cells] using hlen
    calc 2 ^ cells.length ≤ 2 ^ 7 := Nat.pow_le_pow_right (by norm_num) this
      _ = 128 := by norm_num
  rw [hacc, ds4Poly_eq_mvC]
  set V := (cells.sublists'.map ds4V).sum
  set G := (cells.sublists'.map (ds4G (ds4TableOf T1 T2 T3 T4) plus s nf)).sum
  have hmod : (100000000 + (cells.sublists'.map (ds4AF (ds4TableOf T1 T2 T3 T4) plus s nf)).sum) %
      274877906944 = 100000000 + G := by rw [e1]; omega
  have hdiv : (100000000 + (cells.sublists'.map (ds4AF (ds4TableOf T1 T2 T3 T4) plus s nf)).sum) /
      274877906944 = V := by rw [e1]; omega
  rw [hmod, hdiv, ← e4]
  push_cast
  ring

/-! ## The fast evaluator and the test of one list -/

/-- The fast evaluator of `ds4Poly` (equal to it on the lists of `ds4PolyFast_eq`). -/
noncomputable def ds4PolyFast (T1 : ℕ) (T2 T3 T4 : List ℕ) (plus : Bool) (v : List (ℕ × ℕ)) : ℤ :=
  ((ds4AccN T1 T2 T3 T4 plus (v.map fun e => e.1 * e.2).sum (v.map Prod.snd).sum (v.map Prod.fst)
      % 274877906944 : ℕ) : ℤ) -
    500000000 * ((ds4AccN T1 T2 T3 T4 plus (v.map fun e => e.1 * e.2).sum (v.map Prod.snd).sum
      (v.map Prod.fst) / 274877906944 : ℕ) : ℤ)

theorem ds4PolyFast_eq {T1 : ℕ} {T2 T3 T4 : List ℕ} (hwf : ds4TabWF T1 T2 T3 T4 = true) (plus : Bool)
    (v : List (ℕ × ℕ)) (hsort : (v.map Prod.fst).Pairwise (· ≤ ·)) (h44 : ∀ e ∈ v, 83 ≤ e.1)
    (hlen : v.length ≤ 7) :
    ds4PolyFast T1 T2 T3 T4 plus v = ds4Poly (ds4TableOf T1 T2 T3 T4) plus v :=
  ds4AccN_spec (tabWF_of hwf) plus v hsort h44 hlen

theorem length_le_msum (v : List (ℕ × ℕ)) (h : ∀ e ∈ v, 1 ≤ e.2) : v.length ≤ (v.map Prod.snd).sum := by
  induction v with
  | nil => simp
  | cons e v ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have := h e (by simp)
    have := ih (fun x hx => h x (by simp [hx]))
    omega

theorem ones_of_msum (v : List (ℕ × ℕ)) (h : ∀ e ∈ v, 1 ≤ e.2) (hs : (v.map Prod.snd).sum = v.length) :
    ∀ e ∈ v, e.2 = 1 := by
  induction v with
  | nil => simp
  | cons e v ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons] at hs
    have h1 := h e (by simp)
    have h2 := length_le_msum v (fun x hx => h x (by simp [hx]))
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · exact ih (fun y hy => h y (by simp [hy])) (by omega) x hx

theorem ds4Valid_props {v : List (ℕ × ℕ)} (h : ds4Valid v) :
    (v.map Prod.fst).Pairwise (· ≤ ·) ∧ (∀ e ∈ v, 83 ≤ e.1) ∧ v.length ≤ 7 ∧ (∀ e ∈ v, 1 ≤ e.2) := by
  obtain ⟨h1, -, h3, h4, -, -⟩ := h
  have hm : ∀ e ∈ v, 1 ≤ e.2 := fun e he => (h4 e he).2.1
  exact ⟨h1, fun e he => (h4 e he).1, le_trans (length_le_msum v hm) h3, hm⟩

theorem shr_eq (a n : ℕ) : Nat.shiftRight a n = a / 2 ^ n := Nat.shiftRight_eq_div_pow a n

theorem over_iff (nf len : ℕ) :
    (@Bool.rec (fun _ => Bool) false (@Bool.rec (fun _ => Bool) (Nat.beq len 5) true (Nat.beq len 2))
      (Nat.beq nf len)) = true ↔ (nf = len ∧ (len = 2 ∨ len = 5)) := by
  constructor
  · intro hl
    rw [brec_eq] at hl
    by_cases hb : Nat.beq nf len = true
    · refine ⟨Nat.eq_of_beq_eq_true hb, ?_⟩
      rw [if_pos hb, brec_eq] at hl
      by_cases h2 : Nat.beq len 2 = true
      · exact Or.inl (Nat.eq_of_beq_eq_true h2)
      · rw [if_neg h2] at hl
        exact Or.inr (Nat.eq_of_beq_eq_true hl)
    · rw [if_neg hb] at hl
      exact absurd hl (by simp)
  · rintro ⟨h1, h2⟩
    subst h1
    rw [brec_eq, if_pos (Nat.beq_refl _), brec_eq]
    rcases h2 with h | h
    · subst h; rfl
    · subst h; rfl

/-- The test of one valid list implies its sign condition. -/
theorem ds4TestN_sound {T1 : ℕ} {T2 T3 T4 : List ℕ} (hwf : ds4TabWF T1 T2 T3 T4 = true) (plus : Bool)
    (v : List (ℕ × ℕ)) (hv : ds4Valid v)
    (ht : ds4TestN T1 T2 T3 T4 plus (v.map fun e => e.1 * e.2).sum (v.map Prod.snd).sum v.length
      (v.map Prod.fst) = true) :
    (plus = true → 0 ≤ ds4Poly (ds4TableOf T1 T2 T3 T4) true v) ∧
      (plus = false → ¬ ds4Over v → ds4Poly (ds4TableOf T1 T2 T3 T4) false v ≤ 0) := by
  obtain ⟨hsort, h44, hlen, hm⟩ := ds4Valid_props hv
  have key := fun b => ds4AccN_spec (tabWF_of hwf) b v hsort h44 hlen
  unfold ds4TestN at ht
  rw [brec_eq] at ht
  constructor
  · intro hp
    subst hp
    simp only [if_true, Nat.ble_eq] at ht
    have k := key true
    rw [shr_eq] at ht
    have ht' : 500000000 * (ds4AccN T1 T2 T3 T4 true (v.map fun e => e.1 * e.2).sum (v.map Prod.snd).sum
        (v.map Prod.fst) / 274877906944) ≤ ds4AccN T1 T2 T3 T4 true (v.map fun e => e.1 * e.2).sum
        (v.map Prod.snd).sum (v.map Prod.fst) % 274877906944 := ht
    rw [← k]
    have : (500000000 : ℤ) * ((ds4AccN T1 T2 T3 T4 true (v.map fun e => e.1 * e.2).sum (v.map Prod.snd).sum
        (v.map Prod.fst) / 274877906944 : ℕ) : ℤ) ≤
        ((ds4AccN T1 T2 T3 T4 true (v.map fun e => e.1 * e.2).sum (v.map Prod.snd).sum
        (v.map Prod.fst) % 274877906944 : ℕ) : ℤ) := by exact_mod_cast ht'
    linarith
  · intro hp hnot
    subst hp
    simp only [Bool.false_eq_true, if_false] at ht
    rw [brec_eq] at ht
    by_cases h5 : (v.map Prod.snd).sum = v.length ∧ (v.length = 2 ∨ v.length = 5)
    · exact absurd (show ds4Over v from ⟨h5.2, ones_of_msum v hm h5.1⟩) hnot
    · rw [if_neg (fun hc => h5 ((over_iff _ _).mp hc))] at ht
      simp only [Nat.ble_eq] at ht
      have k := key false
      rw [shr_eq] at ht
      have ht' : ds4AccN T1 T2 T3 T4 false (v.map fun e => e.1 * e.2).sum (v.map Prod.snd).sum
          (v.map Prod.fst) % 274877906944 ≤ 500000000 * (ds4AccN T1 T2 T3 T4 false
          (v.map fun e => e.1 * e.2).sum (v.map Prod.snd).sum (v.map Prod.fst) / 274877906944) := ht
      rw [← k]
      have : ((ds4AccN T1 T2 T3 T4 false (v.map fun e => e.1 * e.2).sum (v.map Prod.snd).sum
          (v.map Prod.fst) % 274877906944 : ℕ) : ℤ) ≤
          (500000000 : ℤ) * ((ds4AccN T1 T2 T3 T4 false (v.map fun e => e.1 * e.2).sum
          (v.map Prod.snd).sum (v.map Prod.fst) / 274877906944 : ℕ) : ℤ) := by exact_mod_cast ht'
      linarith

end Goldbach.DS4Sign
