import Goldbach.DoubleSieveDefs
import Goldbach.DoubleSieveSignAuxCompute

/-!
# Double sieve sign certificate: the evaluator equals the frozen `dsPoly`

The table of the storage format (`dsTableOf T1 T2 T3`, clamped, so `dsTableOK` holds for every
data) and the soundness of `dsAccN`: for a label list with sorted cells, all `≥ 40`, at most seven
entries, and well-formed data (`dsTabWF`),
`dsPoly (dsTableOf T1 T2 T3) plus v = acc mod 2^24 - 40000 ⌊acc / 2^24⌋`
with `acc = dsAccN T1 T2 T3 plus s nf cells` (`dsAccN_spec`, `dsPolyFast_eq`).

Proof: `dsPoly = 10000 + Σ_{S ⊆ cells} mvC S` (sublists of cells); every mark of one to three
positions with cell sum `< 170` gets the field `2^24 + 40000 + mvC S`, every other mark has
`mvC S = 0` (`dsF`); the three loops sum these fields over the sublists (`go3_eq`, `go2_eq`,
`go1_eq`, pruned at the first cell sum `≥ 170`); then decoding.
-/

namespace Goldbach.DSSign

open Goldbach

/-! ## The table -/

/-- Value of a field: `min (f - 2^24) 80000 - 40000`. -/
def dsFieldVal (f : ℕ) : ℤ := ((min (f - 16777216) 80000 : ℕ) : ℤ) - 40000

/-- The table stored as `T1 T2 T3` (see `DoubleSieveSignAuxCompute`). -/
noncomputable def dsTableOf (T1 T2 : ℕ) (T3 : List ℕ) : DSTable := fun b =>
  match b with
  | [a] => dsFieldVal (dsF1 T1 a)
  | [a, b] => dsFieldVal (dsF2 T2 a b)
  | [a, b, c] => dsFieldVal (dsF3 (dsNth T3 (Nat.sub a 40)) (Nat.mul 50 (Nat.sub b 40)) c)
  | _ => 0

theorem dsFieldVal_abs (f : ℕ) : |dsFieldVal f| ≤ 40000 := by
  unfold dsFieldVal
  have h : min (f - 16777216) 80000 ≤ 80000 := min_le_right _ _
  rw [abs_le]; constructor <;> omega

theorem dsTableOK_dsTableOf (T1 T2 : ℕ) (T3 : List ℕ) : dsTableOK (dsTableOf T1 T2 T3) := by
  intro b
  have h : ∀ x : ℤ, |x| ≤ 40000 → |x| ≤ (dsTabBound : ℤ) := fun x hx => by
    simpa [dsTabBound] using hx
  apply h
  match b with
  | [] => simp [dsTableOf]
  | [_] => exact dsFieldVal_abs _
  | [_, _] => exact dsFieldVal_abs _
  | [_, _, _] => exact dsFieldVal_abs _
  | _ :: _ :: _ :: _ :: _ => simp [dsTableOf]

/-! ## Elementary facts on the kernel functions -/

theorem brec_eq {α : Sort*} (x y : α) (b : Bool) : @Bool.rec (fun _ => α) x y b = if b then y else x := by
  cases b <;> rfl

theorem dsLoop_succ (f : ℕ → Bool) (lo k : ℕ) :
    dsLoop f lo (k + 1) = if k < lo then true else (f k && dsLoop f lo k) := by
  show @Bool.rec (fun _ => Bool) (@Bool.rec (fun _ => Bool) false (dsLoop f lo k) (f k)) true
    (Nat.blt k lo) = _
  rw [brec_eq, brec_eq]
  by_cases h : k < lo
  · simp [h, Nat.blt_eq]
  · cases f k <;> simp [h, Nat.blt_eq]

theorem dsLoop_iff (f : ℕ → Bool) (lo hi : ℕ) :
    dsLoop f lo hi = true ↔ ∀ k, lo ≤ k → k < hi → f k = true := by
  induction hi with
  | zero => simp [dsLoop]
  | succ k ih =>
    rw [dsLoop_succ]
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

theorem dsNth_eq (l : List ℕ) (i : ℕ) : dsNth l i = l.getD i 0 := by
  induction l generalizing i with
  | nil => rfl
  | cons x l ih =>
    cases i with
    | zero => rfl
    | succ j => exact (ih j)

theorem dsSnoc_eq (l : List ℕ) (c : ℕ) : dsSnoc l c = l ++ [c] := by
  induction l with
  | nil => rfl
  | cons x l ih => exact congrArg (x :: ·) ih

theorem dsMinN_eq (a b : ℕ) : dsMinN a b = min a b := by
  unfold dsMinN; rw [brec_eq]
  by_cases h : a ≤ b
  · rw [if_pos (by simpa [Nat.ble_eq] using h)]; exact (min_eq_left h).symm
  · rw [if_neg (by simpa [Nat.ble_eq] using h)]; exact (min_eq_right (by omega)).symm

theorem dsMaxN_eq (a b : ℕ) : dsMaxN a b = max a b := by
  unfold dsMaxN; rw [brec_eq]
  by_cases h : a ≤ b
  · rw [if_pos (by simpa [Nat.ble_eq] using h)]; exact (max_eq_right h).symm
  · rw [if_neg (by simpa [Nat.ble_eq] using h)]; exact (max_eq_left (by omega)).symm

/-! ## Well-formed data -/

/-- A well-formed field. -/
def FieldWF (f : ℕ) : Prop := 16777216 ≤ f ∧ f ≤ 16857216

theorem dsWordWF_spec {T n : ℕ} (h : dsWordWF T n = true) {i : ℕ} (hi : i < n) :
    FieldWF (dsDig T i) := by
  unfold dsWordWF at h
  rw [dsLoop_iff] at h
  have := h i (Nat.zero_le _) hi
  rw [brec_eq] at this
  unfold FieldWF
  split_ifs at this with h1
  simp only [Nat.ble_eq] at h1 this; exact ⟨h1, this⟩

structure TabWF (T1 T2 : ℕ) (T3 : List ℕ) : Prop where
  w1 : ∀ i < 130, FieldWF (dsDig T1 i)
  w2 : ∀ i < 4050, FieldWF (dsDig T2 i)
  w3 : ∀ r < 17, ∀ i < 1250, FieldWF (dsDig (dsNth T3 r) i)

theorem tabWF_of {T1 T2 : ℕ} {T3 : List ℕ} (h : dsTabWF T1 T2 T3 = true) : TabWF T1 T2 T3 := by
  unfold dsTabWF at h
  rw [brec_eq] at h
  split_ifs at h with h1
  · rw [brec_eq] at h
    split_ifs at h with h2
    · rw [dsLoop_iff] at h
      exact ⟨fun i hi => dsWordWF_spec h1 hi, fun i hi => dsWordWF_spec h2 hi,
        fun r hr i hi => dsWordWF_spec (h r (Nat.zero_le _) hr) hi⟩

theorem dsFieldVal_wf {f : ℕ} (h : FieldWF f) : dsFieldVal f = (f : ℤ) - 16817216 := by
  unfold dsFieldVal FieldWF at *
  have : min (f - 16777216) 80000 = f - 16777216 := by omega
  rw [this]; push_cast [show 16777216 ≤ f from h.1]; ring

/-! ## The mark values as a function of the cell sublist -/

section Marks

variable (τ : DSTable) (plus : Bool) (s nf : ℕ)

/-- `dsMarkValue` with global weighted sum `s` and `nf`, as a function of the cells of the mark. -/
def mvC (S : List ℕ) : ℤ :=
  let s' : ℤ := (s : ℤ)
  let nf' : ℤ := (nf : ℤ)
  let bs : ℤ := (S.sum : ℕ)
  let j : ℤ := (S.length : ℕ)
  let hi := min (bs + j) (dsH - s' + bs)
  let lo := max bs (dsH - s' + bs - (nf' - j))
  let a := dsNum τ S
  if hi ≤ dsU then a else if (dsU : ℤ) ≤ lo then 0 else (if plus then min a 0 else max a 0)

/-- The field of a mark in the accumulator (marks of one to three positions with cell sum `< 170`). -/
def dsF (S : List ℕ) : ℕ :=
  if 1 ≤ S.length ∧ S.length ≤ 3 ∧ S.sum < 170 then (16817216 + mvC τ plus s nf S).toNat else 0

/-- Sum of `g (p ++ S)` over the sublists `S` of `l`. -/
def Phi (g : List ℕ → ℕ) (p l : List ℕ) : ℕ := ((l.sublists').map fun S => g (p ++ S)).sum

end Marks

theorem phi_nil (g : List ℕ → ℕ) (p : List ℕ) : Phi g p [] = g p := by
  simp [Phi]

theorem phi_cons (g : List ℕ → ℕ) (p : List ℕ) (c : ℕ) (l : List ℕ) :
    Phi g p (c :: l) = Phi g p l + Phi g (p ++ [c]) l := by
  simp [Phi, List.sublists'_cons, List.map_append, List.sum_append, Function.comp_def,
    List.append_assoc]

theorem phi_zero (g : List ℕ → ℕ) (p l : List ℕ) (h : ∀ S, g (p ++ S) = 0) : Phi g p l = 0 := by
  unfold Phi
  apply List.sum_eq_zero
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨S, -, rfl⟩ := hx
  exact h S

theorem sum_append_ge (p S : List ℕ) (c : ℕ) (h : ∀ x ∈ S, c ≤ x) (hS : S ≠ []) :
    p.sum + c ≤ (p ++ S).sum := by
  rw [List.sum_append]
  obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hS
  simp only [List.sum_cons]
  have := h x (by simp)
  omega

theorem sum_le_sum_append (p S : List ℕ) : p.sum ≤ (p ++ S).sum := by
  rw [List.sum_append]; omega

section Fields

variable (τ : DSTable) (plus : Bool) (s nf : ℕ)

theorem dsF_big {S : List ℕ} (h : 170 ≤ S.sum) : dsF τ plus s nf S = 0 := by
  unfold dsF; rw [if_neg]; omega

theorem dsF_long {S : List ℕ} (h : 4 ≤ S.length) : dsF τ plus s nf S = 0 := by
  unfold dsF; rw [if_neg]; omega

theorem dsF_nil : dsF τ plus s nf [] = 0 := by
  unfold dsF; rw [if_neg]; simp

/-- Pruning: all further cells are `≥ c` and `p.sum + c ≥ 170`. -/
theorem phi_prune (p l : List ℕ) (c : ℕ) (hl : ∀ x ∈ l, c ≤ x) (hc : 170 ≤ p.sum + c) :
    Phi (dsF τ plus s nf) p l = dsF τ plus s nf p := by
  induction l generalizing p with
  | nil => exact phi_nil _ _
  | cons x l ih =>
    rw [phi_cons, ih p (fun y hy => hl y (by simp [hy])) hc]
    rw [phi_zero]
    · simp
    intro S
    apply dsF_big
    have := hl x (by simp)
    have h2 := sum_le_sum_append (p ++ [x]) S
    simp only [List.sum_append, List.sum_cons, List.sum_nil] at h2 ⊢
    omega

/-- A list of length three: only `S = []` counts. -/
theorem phi_three (p l : List ℕ) (hp : p.length = 3) :
    Phi (dsF τ plus s nf) p l = dsF τ plus s nf p := by
  induction l with
  | nil => exact phi_nil _ _
  | cons x l ih =>
    rw [phi_cons, ih, phi_zero]
    · simp
    intro S
    apply dsF_long
    simp [hp]; omega

end Fields

/-! ## Unfolding the loops -/

theorem dsGo3_nil (R : ℕ) (plus : Bool) (s nf k3 bs acc : ℕ) : dsGo3 R plus s nf k3 bs [] acc = acc := rfl

theorem dsGo3_cons (R : ℕ) (plus : Bool) (s nf k3 bs c : ℕ) (l : List ℕ) (acc : ℕ) :
    dsGo3 R plus s nf k3 bs (c :: l) acc =
      if bs + c ≤ 167 then dsGo3 R plus s nf k3 bs l (acc + dsF3 R k3 c)
      else if bs + c < 170 then dsGo3 R plus s nf k3 bs l (dsBnd plus s nf (bs + c) 3 (dsF3 R k3 c) acc)
      else acc := by
  show @Bool.rec (fun _ => ℕ)
    (@Bool.rec (fun _ => ℕ) acc (dsGo3 R plus s nf k3 bs l (dsBnd plus s nf (bs + c) 3 (dsF3 R k3 c) acc))
      (Nat.blt (bs + c) 170))
    (dsGo3 R plus s nf k3 bs l (acc + dsF3 R k3 c)) (Nat.ble (bs + c) 167) = _
  rw [brec_eq, brec_eq]
  simp only [Nat.ble_eq, Nat.blt_eq]

theorem dsGo2_nil (T2 : ℕ) (T3 : List ℕ) (plus : Bool) (s nf a acc : ℕ) :
    dsGo2 T2 T3 plus s nf a [] acc = acc := rfl

theorem dsGo2_cons (T2 : ℕ) (T3 : List ℕ) (plus : Bool) (s nf a b : ℕ) (l : List ℕ) (acc : ℕ) :
    dsGo2 T2 T3 plus s nf a (b :: l) acc =
      if a + b ≤ 168 then
        dsGo2 T2 T3 plus s nf a l
          (dsGo3 (dsNth T3 (a - 40)) plus s nf (50 * (b - 40)) (a + b) l (acc + dsF2 T2 a b))
      else if a + b < 170 then dsGo2 T2 T3 plus s nf a l (dsBnd plus s nf (a + b) 2 (dsF2 T2 a b) acc)
      else acc := by
  show @Bool.rec (fun _ => ℕ)
    (@Bool.rec (fun _ => ℕ) acc (dsGo2 T2 T3 plus s nf a l (dsBnd plus s nf (a + b) 2 (dsF2 T2 a b) acc))
      (Nat.blt (a + b) 170))
    (dsGo2 T2 T3 plus s nf a l
      (dsGo3 (dsNth T3 (a - 40)) plus s nf (50 * (b - 40)) (a + b) l (acc + dsF2 T2 a b)))
    (Nat.ble (a + b) 168) = _
  rw [brec_eq, brec_eq]
  simp only [Nat.ble_eq, Nat.blt_eq]

theorem dsGo1_nil (T1 T2 : ℕ) (T3 : List ℕ) (plus : Bool) (s nf acc : ℕ) :
    dsGo1 T1 T2 T3 plus s nf [] acc = acc := rfl

theorem dsGo1_cons (T1 T2 : ℕ) (T3 : List ℕ) (plus : Bool) (s nf a : ℕ) (l : List ℕ) (acc : ℕ) :
    dsGo1 T1 T2 T3 plus s nf (a :: l) acc =
      if a < 170 then dsGo1 T1 T2 T3 plus s nf l (dsGo2 T2 T3 plus s nf a l (acc + dsF1 T1 a))
      else acc := by
  show @Bool.rec (fun _ => ℕ) acc
    (dsGo1 T1 T2 T3 plus s nf l (dsGo2 T2 T3 plus s nf a l (acc + dsF1 T1 a))) (Nat.blt a 170) = _
  rw [brec_eq]
  simp only [Nat.blt_eq]

theorem dsBnd_eq (plus : Bool) (s nf bs j dd acc : ℕ) :
    dsBnd plus s nf bs j dd acc =
      if 300 + bs ≤ 170 + s then acc + dd
      else if 170 + nf + s ≤ 300 + bs + j then acc + 16817216
      else acc + (if plus then min dd 16817216 else max dd 16817216) := by
  unfold dsBnd
  simp only [brec_eq, Nat.ble_eq, Nat.add_eq]
  cases plus <;> simp only [Bool.false_eq_true, if_true, if_false] <;> split_ifs <;> omega

/-! ## Marks of sorted lists -/

theorem sr3Sort_sorted (S : List ℕ) (h : S.Pairwise (· ≤ ·)) : sr3Sort S = S := by
  match S, h with
  | [], _ => rfl
  | [_], _ => rfl
  | [a, b], h =>
    have hab : a ≤ b := List.rel_of_pairwise_cons h (by simp)
    simp only [sr3Sort, min_eq_left hab, max_eq_right hab]
  | [a, b, c], h =>
    have hab : a ≤ b := List.rel_of_pairwise_cons h (by simp)
    have hac : a ≤ c := List.rel_of_pairwise_cons h (by simp)
    have hbc : b ≤ c := List.rel_of_pairwise_cons h.of_cons (by simp)
    simp only [sr3Sort, min_eq_left hab, max_eq_right hab, min_eq_left hac, min_eq_left hbc,
      max_eq_right hbc]
  | _ :: _ :: _ :: _ :: _, _ => rfl

section Values

variable (τ : DSTable) (hτ : dsTableOK τ) (plus : Bool) (s nf : ℕ)

theorem dsNum_sorted (S : List ℕ) (h : S.Pairwise (· ≤ ·)) (h40 : ∀ x ∈ S, 40 ≤ x) :
    dsNum τ S = if 1 ≤ S.length ∧ S.length ≤ 3 ∧ S.sum < 170 then τ S else 0 := by
  unfold dsNum
  simp only [sr3Sort_sorted S h, dsEligible, dsL0, dsU]
  by_cases hv : 1 ≤ S.length ∧ S.length ≤ 3 ∧ S.sum < 170
  · rw [if_pos hv, if_pos]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    exact ⟨⟨⟨hv.1, hv.2.1⟩, fun x hx => decide_eq_true (h40 x hx)⟩, hv.2.2⟩
  · rw [if_neg hv, if_neg]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    intro h; exact hv ⟨h.1.1.1, h.1.1.2, h.2⟩

include hτ in
theorem dsNum_abs (S : List ℕ) : |dsNum τ S| ≤ 40000 := by
  show |(if dsEligible (sr3Sort S) then τ (sr3Sort S) else 0)| ≤ 40000
  split
  · simpa [dsTabBound] using hτ (sr3Sort S)
  · simp

/-- A visited mark with `bs + j ≤ 170` is sure. -/
theorem mvC_sure (S : List ℕ) (h : S.sum + S.length ≤ 170) :
    mvC τ plus s nf S = dsNum τ S := by
  unfold mvC
  have hc : min ((S.sum : ℤ) + S.length) ((dsH : ℤ) - s + S.sum) ≤ (dsU : ℤ) := by
    simp only [dsH, dsU, Nat.cast_ofNat]; rw [min_le_iff]; omega
  rw [if_pos hc]

/-- A visited mark with `bs + j ≥ 171`: the three statuses. -/
theorem mvC_bnd (S : List ℕ) (h : 171 ≤ S.sum + S.length) (h2 : S.sum < 170) :
    mvC τ plus s nf S =
      if 300 + S.sum ≤ 170 + s then dsNum τ S
      else if 170 + nf + s ≤ 300 + S.sum + S.length then 0
      else (if plus then min (dsNum τ S) 0 else max (dsNum τ S) 0) := by
  unfold mvC
  by_cases h1 : 300 + S.sum ≤ 170 + s
  · have hc : min ((S.sum : ℤ) + S.length) ((dsH : ℤ) - s + S.sum) ≤ (dsU : ℤ) := by
      simp only [dsH, dsU, Nat.cast_ofNat]; rw [min_le_iff]; omega
    rw [if_pos h1, if_pos hc]
  · have hc : ¬ min ((S.sum : ℤ) + S.length) ((dsH : ℤ) - s + S.sum) ≤ (dsU : ℤ) := by
      simp only [dsH, dsU, Nat.cast_ofNat]; rw [min_le_iff]; omega
    rw [if_neg h1, if_neg hc]
    by_cases h3 : 170 + nf + s ≤ 300 + S.sum + S.length
    · have hd : (dsU : ℤ) ≤ max (S.sum : ℤ) ((dsH : ℤ) - s + S.sum - (nf - S.length)) := by
        simp only [dsH, dsU, Nat.cast_ofNat]; rw [le_max_iff]; omega
      rw [if_pos h3, if_pos hd]
    · have hd : ¬ (dsU : ℤ) ≤ max (S.sum : ℤ) ((dsH : ℤ) - s + S.sum - (nf - S.length)) := by
        simp only [dsH, dsU, Nat.cast_ofNat]; rw [le_max_iff]; omega
      rw [if_neg h3, if_neg hd]

end Values

theorem mvC_abs (τ : DSTable) (plus : Bool) (s nf : ℕ) (S : List ℕ) (hb : |dsNum τ S| ≤ 40000) :
    -40000 ≤ mvC τ plus s nf S ∧ mvC τ plus s nf S ≤ 40000 := by
  obtain ⟨h1, h2⟩ := abs_le.mp hb
  unfold mvC
  simp only [min_def, max_def]
  split_ifs <;> omega

/-! ## Fields of the data -/

section Data

variable {T1 T2 : ℕ} {T3 : List ℕ} (hw : TabWF T1 T2 T3) (plus : Bool) (s nf : ℕ)

include hw in
theorem field1 (a : ℕ) (ha : 40 ≤ a) (ha2 : a < 170) :
    (dsF1 T1 a : ℤ) = 16817216 + dsNum (dsTableOf T1 T2 T3) [a] := by
  rw [dsNum_sorted _ [a] (by simp) (by simpa using ha), if_pos (by simp; omega)]
  have hf : FieldWF (dsF1 T1 a) := hw.w1 (a - 40) (by omega)
  show _ = 16817216 + dsFieldVal (dsF1 T1 a)
  rw [dsFieldVal_wf hf]; ring

include hw in
theorem field2 (a b : ℕ) (ha : 40 ≤ a) (hab : a ≤ b) (hs : a + b < 170) :
    (dsF2 T2 a b : ℤ) = 16817216 + dsNum (dsTableOf T1 T2 T3) [a, b] := by
  rw [dsNum_sorted _ [a, b] (by simpa using hab) (by simp; omega), if_pos (by simp; omega)]
  have hf : FieldWF (dsF2 T2 a b) := hw.w2 (90 * (a - 40) + b - 40) (by omega)
  show _ = 16817216 + dsFieldVal (dsF2 T2 a b)
  rw [dsFieldVal_wf hf]; ring

include hw in
theorem field3 (a b c : ℕ) (ha : 40 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hs : a + b + c < 170) :
    (dsF3 (dsNth T3 (a - 40)) (50 * (b - 40)) c : ℤ) = 16817216 + dsNum (dsTableOf T1 T2 T3) [a, b, c] := by
  rw [dsNum_sorted _ [a, b, c] (by simp; omega) (by simp; omega), if_pos (by simp; omega)]
  have hf : FieldWF (dsF3 (dsNth T3 (a - 40)) (50 * (b - 40)) c) :=
    hw.w3 (a - 40) (by omega) (50 * (b - 40) + c - 40) (by omega)
  show _ = 16817216 + dsFieldVal (dsF3 (dsNth T3 (a - 40)) (50 * (b - 40)) c)
  rw [dsFieldVal_wf hf]; ring

omit hw in
theorem num_abs (S : List ℕ) : |dsNum (dsTableOf T1 T2 T3) S| ≤ 40000 :=
  dsNum_abs _ (dsTableOK_dsTableOf T1 T2 T3) S

/-- The field of a visited mark, as an integer. -/
theorem dsF_cast (τ : DSTable) (hτ : dsTableOK τ) (S : List ℕ)
    (hv : 1 ≤ S.length ∧ S.length ≤ 3 ∧ S.sum < 170) :
    (dsF τ plus s nf S : ℤ) = 16817216 + mvC τ plus s nf S := by
  unfold dsF
  rw [if_pos hv]
  have := mvC_abs τ plus s nf S (dsNum_abs τ hτ S)
  rw [Int.toNat_of_nonneg (by omega)]

omit hw in
/-- A sure mark: its stored field. -/
theorem sure_field (S : List ℕ) (hv : 1 ≤ S.length ∧ S.length ≤ 3 ∧ S.sum < 170)
    (hsure : S.sum + S.length ≤ 170) (f : ℕ) (hf : (f : ℤ) = 16817216 + dsNum (dsTableOf T1 T2 T3) S) :
    f = dsF (dsTableOf T1 T2 T3) plus s nf S := by
  have h := dsF_cast plus s nf _ (dsTableOK_dsTableOf T1 T2 T3) S hv
  rw [mvC_sure] at h
  · omega
  · exact hsure

omit hw in
/-- A boundary mark: `dsBnd` adds its field. -/
theorem bnd_field (S : List ℕ) (hv : 1 ≤ S.length ∧ S.length ≤ 3 ∧ S.sum < 170)
    (hb : 171 ≤ S.sum + S.length) (f : ℕ) (hf : (f : ℤ) = 16817216 + dsNum (dsTableOf T1 T2 T3) S)
    (bs j acc : ℕ) (hbs : bs = S.sum) (hj : j = S.length) :
    dsBnd plus s nf bs j f acc = acc + dsF (dsTableOf T1 T2 T3) plus s nf S := by
  have h := dsF_cast plus s nf _ (dsTableOK_dsTableOf T1 T2 T3) S hv
  have hab := abs_le.mp (num_abs (T1 := T1) (T2 := T2) (T3 := T3) S)
  rw [mvC_bnd _ _ _ _ S hb hv.2.2] at h
  rw [dsBnd_eq]
  subst hbs hj
  split_ifs at h ⊢ <;> cases plus <;> simp_all [min_def, max_def] <;> (try split_ifs at *) <;> omega

end Data

/-! ## The three loops sum the fields over the sublists -/

section Loops

variable {T1 T2 : ℕ} {T3 : List ℕ} (hw : TabWF T1 T2 T3) (plus : Bool) (s nf : ℕ)

local notation "FF" => dsF (dsTableOf T1 T2 T3) plus s nf

include hw in
theorem go3_eq (a b : ℕ) (ha : 40 ≤ a) (hab : a ≤ b) (_hs2 : a + b ≤ 168) :
    ∀ (l : List ℕ), (∀ x ∈ l, b ≤ x) → l.Pairwise (· ≤ ·) → ∀ acc,
      dsGo3 (dsNth T3 (a - 40)) plus s nf (50 * (b - 40)) (a + b) l (acc + FF [a, b]) =
        acc + Phi FF [a, b] l := by
  intro l
  induction l with
  | nil => intro _ _ acc; rw [dsGo3_nil, phi_nil]
  | cons c l ih =>
    intro hl hp acc
    have hc : b ≤ c := hl c (by simp)
    have hl' : ∀ x ∈ l, c ≤ x := fun x hx => List.rel_of_pairwise_cons hp hx
    have hlb : ∀ x ∈ l, b ≤ x := fun x hx => le_trans hc (hl' x hx)
    have hp' := hp.of_cons
    rw [dsGo3_cons]
    split_ifs with h1 h2
    · have hF := sure_field plus s nf [a, b, c] (by simp; omega) (by simp; omega) _
        (field3 hw a b c ha hab hc (by omega))
      rw [hF, show acc + FF [a, b] + FF [a, b, c] = (acc + FF [a, b, c]) + FF [a, b] by ring,
        ih hlb hp', phi_cons, show [a, b] ++ [c] = [a, b, c] from rfl,
        phi_three _ _ _ _ [a, b, c] l (by simp)]
      ring
    · rw [bnd_field plus s nf [a, b, c] (by simp; omega) (by simp; omega) _
        (field3 hw a b c ha hab hc (by omega)) _ _ _ (by simp; omega) (by simp)]
      rw [show acc + FF [a, b] + FF [a, b, c] = (acc + FF [a, b, c]) + FF [a, b] by ring,
        ih hlb hp', phi_cons, show [a, b] ++ [c] = [a, b, c] from rfl,
        phi_three _ _ _ _ [a, b, c] l (by simp)]
      ring
    · rw [phi_prune _ _ _ _ _ _ c (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact le_refl _
          · exact hl' x hx) (by simp; omega)]

include hw in
theorem go2_eq (a : ℕ) (ha : 40 ≤ a) (ha2 : a < 170) :
    ∀ (l : List ℕ), (∀ x ∈ l, a ≤ x) → l.Pairwise (· ≤ ·) → ∀ acc,
      dsGo2 T2 T3 plus s nf a l (acc + FF [a]) = acc + Phi FF [a] l := by
  intro l
  induction l with
  | nil => intro _ _ acc; rw [dsGo2_nil, phi_nil]
  | cons b l ih =>
    intro hl hp acc
    have hb : a ≤ b := hl b (by simp)
    have hl' : ∀ x ∈ l, b ≤ x := fun x hx => List.rel_of_pairwise_cons hp hx
    have hla : ∀ x ∈ l, a ≤ x := fun x hx => le_trans hb (hl' x hx)
    have hp' := hp.of_cons
    rw [dsGo2_cons]
    split_ifs with h1 h2
    · have hF := sure_field plus s nf [a, b] (by simp; omega) (by simp; omega) _
        (field2 hw a b ha hb (by omega))
      rw [hF, show acc + FF [a] + FF [a, b] = (acc + FF [a]) + FF [a, b] by ring,
        go3_eq hw plus s nf a b ha hb h1 l hl' hp' (acc + FF [a]),
        show acc + FF [a] + Phi FF [a, b] l = (acc + Phi FF [a, b] l) + FF [a] by ring,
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
theorem go1_eq : ∀ (l : List ℕ), (∀ x ∈ l, 40 ≤ x) → l.Pairwise (· ≤ ·) → ∀ acc,
    dsGo1 T1 T2 T3 plus s nf l acc = acc + Phi FF [] l := by
  intro l
  induction l with
  | nil => intro _ _ acc; rw [dsGo1_nil, phi_nil, dsF_nil]; rfl
  | cons a l ih =>
    intro hl hp acc
    have ha : 40 ≤ a := hl a (by simp)
    have hl' : ∀ x ∈ l, a ≤ x := fun x hx => List.rel_of_pairwise_cons hp hx
    have hl40 : ∀ x ∈ l, 40 ≤ x := fun x hx => le_trans ha (hl' x hx)
    have hp' := hp.of_cons
    rw [dsGo1_cons]
    split_ifs with h1
    · have hF := sure_field plus s nf [a] (by simp; omega) (by simp; omega) _ (field1 hw a ha h1)
      rw [hF, go2_eq hw plus s nf a ha h1 l hl' hp' acc, ih hl40 hp', phi_cons,
        show ([] : List ℕ) ++ [a] = [a] from rfl]
      ring
    · rw [phi_prune _ _ _ _ _ _ a (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact le_refl _
          · exact hl' x hx) (by simp; omega), dsF_nil]
      ring

end Loops

/-! ## Decoding the accumulator -/

section Decode

variable (τ : DSTable) (plus : Bool) (s nf : ℕ)

/-- `1` on the visited marks. -/
def dsV (S : List ℕ) : ℕ := if 1 ≤ S.length ∧ S.length ≤ 3 ∧ S.sum < 170 then 1 else 0

/-- The biased value `40000 + mvC` on the visited marks. -/
def dsG (S : List ℕ) : ℕ :=
  if 1 ≤ S.length ∧ S.length ≤ 3 ∧ S.sum < 170 then (40000 + mvC τ plus s nf S).toNat else 0

theorem mvC_zero (S : List ℕ) (h : dsNum τ S = 0) : mvC τ plus s nf S = 0 := by
  unfold mvC
  simp only [h]
  split_ifs <;> simp

theorem dsF_split (hτ : dsTableOK τ) (S : List ℕ) :
    dsF τ plus s nf S = 16777216 * dsV S + dsG τ plus s nf S ∧ dsG τ plus s nf S ≤ 80000 * dsV S ∧
      dsV S ≤ 1 := by
  unfold dsF dsV dsG
  split_ifs with hv
  · have := mvC_abs τ plus s nf S (dsNum_abs τ hτ S)
    have e1 : (((16817216 + mvC τ plus s nf S).toNat : ℕ) : ℤ) = 16817216 + mvC τ plus s nf S :=
      Int.toNat_of_nonneg (by omega)
    have e2 : (((40000 + mvC τ plus s nf S).toNat : ℕ) : ℤ) = 40000 + mvC τ plus s nf S :=
      Int.toNat_of_nonneg (by omega)
    omega
  · omega

theorem dsG_val (hτ : dsTableOK τ) (S : List ℕ) (hS : S.Pairwise (· ≤ ·)) (h40 : ∀ x ∈ S, 40 ≤ x) :
    (dsG τ plus s nf S : ℤ) - 40000 * dsV S = mvC τ plus s nf S := by
  unfold dsG dsV
  split_ifs with hv
  · have := mvC_abs τ plus s nf S (dsNum_abs τ hτ S)
    have e2 : (((40000 + mvC τ plus s nf S).toNat : ℕ) : ℤ) = 40000 + mvC τ plus s nf S :=
      Int.toNat_of_nonneg (by omega)
    omega
  · have h0 : dsNum τ S = 0 := by rw [dsNum_sorted τ S hS h40, if_neg hv]
    rw [mvC_zero τ plus s nf S h0]; simp

theorem sums_split (hτ : dsTableOK τ) (L : List (List ℕ))
    (hL : ∀ S ∈ L, S.Pairwise (· ≤ ·) ∧ ∀ x ∈ S, 40 ≤ x) :
    (L.map (dsF τ plus s nf)).sum = 16777216 * (L.map dsV).sum + (L.map (dsG τ plus s nf)).sum ∧
    (L.map (dsG τ plus s nf)).sum ≤ 80000 * (L.map dsV).sum ∧ (L.map dsV).sum ≤ L.length ∧
    ((L.map (dsG τ plus s nf)).sum : ℤ) - 40000 * (L.map dsV).sum = (L.map (mvC τ plus s nf)).sum := by
  induction L with
  | nil => simp
  | cons S L ih =>
    obtain ⟨i1, i2, i3, i4⟩ := ih (fun T hT => hL T (by simp [hT]))
    obtain ⟨f1, f2, f3⟩ := dsF_split τ plus s nf hτ S
    have g := dsG_val τ plus s nf hτ S (hL S (by simp)).1 (hL S (by simp)).2
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    refine ⟨by rw [f1, i1]; ring, by omega, by omega, ?_⟩
    simp only [Nat.cast_add]
    linarith

end Decode

/-- `dsPoly` as a sum over the sublists of the cells. -/
theorem dsPoly_eq_mvC (τ : DSTable) (plus : Bool) (v : List (ℕ × ℕ)) :
    dsPoly τ plus v = 10000 + (((v.map Prod.fst).sublists').map
      (mvC τ plus (v.map fun e => e.1 * e.2).sum (v.map Prod.snd).sum)).sum := by
  unfold dsPoly
  have h1 : v.sublists.map (dsMarkValue τ plus v) =
      (v.sublists.map (List.map Prod.fst)).map
        (mvC τ plus (v.map fun e => e.1 * e.2).sum (v.map Prod.snd).sum) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro S _
    simp only [Function.comp, dsMarkValue, mvC, List.length_map]
  rw [h1, ← List.sublists_map, ((List.sublists_perm_sublists' _).map _).sum_eq]
  simp [dsQ]

/-- **The evaluator.** For a label list with sorted cells, all `≥ 40`, at most seven entries and
well-formed data, the accumulator decodes to `dsPoly` of the stored table. -/
theorem dsAccN_spec {T1 T2 : ℕ} {T3 : List ℕ} (hw : TabWF T1 T2 T3) (plus : Bool)
    (v : List (ℕ × ℕ)) (hsort : (v.map Prod.fst).Pairwise (· ≤ ·)) (h40 : ∀ e ∈ v, 40 ≤ e.1)
    (hlen : v.length ≤ 7) :
    ((dsAccN T1 T2 T3 plus (v.map fun e => e.1 * e.2).sum (v.map Prod.snd).sum (v.map Prod.fst)
        % 16777216 : ℕ) : ℤ) -
      40000 * ((dsAccN T1 T2 T3 plus (v.map fun e => e.1 * e.2).sum (v.map Prod.snd).sum
        (v.map Prod.fst) / 16777216 : ℕ) : ℤ) = dsPoly (dsTableOf T1 T2 T3) plus v := by
  set s := (v.map fun e => e.1 * e.2).sum
  set nf := (v.map Prod.snd).sum
  set cells := v.map Prod.fst
  have hc40 : ∀ x ∈ cells, 40 ≤ x := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact h40 e he
  have hacc : dsAccN T1 T2 T3 plus s nf cells =
      10000 + (cells.sublists'.map (dsF (dsTableOf T1 T2 T3) plus s nf)).sum := by
    show dsGo1 T1 T2 T3 plus s nf cells 10000 = _
    rw [go1_eq hw plus s nf cells hc40 hsort 10000]
    simp [Phi]
  have hL : ∀ S ∈ cells.sublists', S.Pairwise (· ≤ ·) ∧ ∀ x ∈ S, 40 ≤ x := by
    intro S hS
    have hsub := List.mem_sublists'.mp hS
    exact ⟨hsort.sublist hsub, fun x hx => hc40 x (hsub.subset hx)⟩
  obtain ⟨e1, e2, e3, e4⟩ := sums_split (dsTableOf T1 T2 T3) plus s nf
    (dsTableOK_dsTableOf T1 T2 T3) _ hL
  have hlen' : cells.sublists'.length ≤ 128 := by
    rw [List.length_sublists']
    have : cells.length ≤ 7 := by simpa [cells] using hlen
    calc 2 ^ cells.length ≤ 2 ^ 7 := Nat.pow_le_pow_right (by norm_num) this
      _ = 128 := by norm_num
  rw [hacc, dsPoly_eq_mvC]
  set V := (cells.sublists'.map dsV).sum
  set G := (cells.sublists'.map (dsG (dsTableOf T1 T2 T3) plus s nf)).sum
  have hmod : (10000 + (cells.sublists'.map (dsF (dsTableOf T1 T2 T3) plus s nf)).sum) % 16777216 =
      10000 + G := by rw [e1]; omega
  have hdiv : (10000 + (cells.sublists'.map (dsF (dsTableOf T1 T2 T3) plus s nf)).sum) / 16777216 =
      V := by rw [e1]; omega
  rw [hmod, hdiv, ← e4]
  push_cast
  ring

/-! ## The fast evaluator and the test of one list -/

/-- The fast evaluator of `dsPoly` (equal to it on the lists of `dsPolyFast_eq`). -/
noncomputable def dsPolyFast (T1 T2 : ℕ) (T3 : List ℕ) (plus : Bool) (v : List (ℕ × ℕ)) : ℤ :=
  ((dsAccN T1 T2 T3 plus (v.map fun e => e.1 * e.2).sum (v.map Prod.snd).sum (v.map Prod.fst)
      % 16777216 : ℕ) : ℤ) -
    40000 * ((dsAccN T1 T2 T3 plus (v.map fun e => e.1 * e.2).sum (v.map Prod.snd).sum
      (v.map Prod.fst) / 16777216 : ℕ) : ℤ)

theorem dsPolyFast_eq {T1 T2 : ℕ} {T3 : List ℕ} (hwf : dsTabWF T1 T2 T3 = true) (plus : Bool)
    (v : List (ℕ × ℕ)) (hsort : (v.map Prod.fst).Pairwise (· ≤ ·)) (h40 : ∀ e ∈ v, 40 ≤ e.1)
    (hlen : v.length ≤ 7) :
    dsPolyFast T1 T2 T3 plus v = dsPoly (dsTableOf T1 T2 T3) plus v :=
  dsAccN_spec (tabWF_of hwf) plus v hsort h40 hlen

theorem length_le_msum (v : List (ℕ × ℕ)) (h : ∀ e ∈ v, 1 ≤ e.2) :
    v.length ≤ (v.map Prod.snd).sum := by
  induction v with
  | nil => simp
  | cons e v ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have := h e (by simp)
    have := ih (fun x hx => h x (by simp [hx]))
    omega

theorem five_of_msum (v : List (ℕ × ℕ)) (h : ∀ e ∈ v, 1 ≤ e.2) (hs : (v.map Prod.snd).sum = v.length) :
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

theorem dsValid_props {v : List (ℕ × ℕ)} (h : dsValid v) :
    (v.map Prod.fst).Pairwise (· ≤ ·) ∧ (∀ e ∈ v, 40 ≤ e.1) ∧ v.length ≤ 7 ∧ (∀ e ∈ v, 1 ≤ e.2) := by
  obtain ⟨h1, -, h3, h4, -, -⟩ := h
  have hm : ∀ e ∈ v, 1 ≤ e.2 := fun e he => (h4 e he).2.1
  exact ⟨h1, fun e he => (h4 e he).1, le_trans (length_le_msum v hm) h3, hm⟩

theorem shr_eq (a n : ℕ) : Nat.shiftRight a n = a / 2 ^ n := Nat.shiftRight_eq_div_pow a n

/-- The test of one valid list implies its sign condition. -/
theorem dsTestN_sound {T1 T2 : ℕ} {T3 : List ℕ} (hwf : dsTabWF T1 T2 T3 = true) (plus : Bool)
    (v : List (ℕ × ℕ)) (hv : dsValid v)
    (ht : dsTestN T1 T2 T3 plus (v.map fun e => e.1 * e.2).sum (v.map Prod.snd).sum v.length
      (v.map Prod.fst) = true) :
    (plus = true → 0 ≤ dsPoly (dsTableOf T1 T2 T3) true v) ∧
      (plus = false → ¬ dsFive v → dsPoly (dsTableOf T1 T2 T3) false v ≤ 0) := by
  obtain ⟨hsort, h40, hlen, hm⟩ := dsValid_props hv
  have key := fun b => dsAccN_spec (tabWF_of hwf) b v hsort h40 hlen
  unfold dsTestN at ht
  rw [brec_eq] at ht
  constructor
  · intro hp
    subst hp
    simp only [if_true, Nat.ble_eq] at ht
    have k := key true
    rw [shr_eq] at ht
    have ht' : 40000 * (dsAccN T1 T2 T3 true (v.map fun e => e.1 * e.2).sum (v.map Prod.snd).sum
        (v.map Prod.fst) / 16777216) ≤ dsAccN T1 T2 T3 true (v.map fun e => e.1 * e.2).sum
        (v.map Prod.snd).sum (v.map Prod.fst) % 16777216 := ht
    rw [← k]
    have : (40000 : ℤ) * ((dsAccN T1 T2 T3 true (v.map fun e => e.1 * e.2).sum (v.map Prod.snd).sum
        (v.map Prod.fst) / 16777216 : ℕ) : ℤ) ≤
        ((dsAccN T1 T2 T3 true (v.map fun e => e.1 * e.2).sum (v.map Prod.snd).sum
        (v.map Prod.fst) % 16777216 : ℕ) : ℤ) := by exact_mod_cast ht'
    linarith
  · intro hp hnot
    subst hp
    simp only [Bool.false_eq_true, if_false] at ht
    rw [brec_eq, brec_eq] at ht
    by_cases h5 : v.length = 5 ∧ (v.map Prod.snd).sum = 5
    · exact absurd ⟨h5.1, five_of_msum v hm (by omega)⟩ hnot
    · have hb : ¬ (Nat.beq v.length 5 = true ∧ Nat.beq (v.map Prod.snd).sum 5 = true) := by
        simpa [Nat.beq_eq] using h5
      rw [if_neg (by
        intro hc
        apply hb
        cases h1 : Nat.beq v.length 5 <;> simp_all)] at ht
      simp only [Nat.ble_eq] at ht
      have k := key false
      rw [shr_eq] at ht
      have ht' : dsAccN T1 T2 T3 false (v.map fun e => e.1 * e.2).sum (v.map Prod.snd).sum
          (v.map Prod.fst) % 16777216 ≤ 40000 * (dsAccN T1 T2 T3 false (v.map fun e => e.1 * e.2).sum
          (v.map Prod.snd).sum (v.map Prod.fst) / 16777216) := ht
      rw [← k]
      have : ((dsAccN T1 T2 T3 false (v.map fun e => e.1 * e.2).sum (v.map Prod.snd).sum
          (v.map Prod.fst) % 16777216 : ℕ) : ℤ) ≤
          (40000 : ℤ) * ((dsAccN T1 T2 T3 false (v.map fun e => e.1 * e.2).sum (v.map Prod.snd).sum
          (v.map Prod.fst) / 16777216 : ℕ) : ℤ) := by exact_mod_cast ht'
      linarith

end Goldbach.DSSign
