import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Finset.Card

open Finset

private theorem residue_support (b k : ℕ) (D : Finset ℕ) (hb : 1 < b) (r q : ℕ) (hr : r < b^k) :
    ((b.digits (r+b^k*q)).all (fun d => decide (d ∈ D)) = true) ↔
      ((b.digits r).all (fun d => decide (d ∈ D)) = true) ∧
      (q = 0 ∨ (b.digits r).length = k ∨ 0 ∈ D) ∧
      ((b.digits q).all (fun d => decide (d ∈ D)) = true) := by
  by_cases hq : q = 0
  · simp [hq]
  have hl := (Nat.digits_length_le_iff hb r).mpr hr
  have hk : (b.digits r).length + (k-(b.digits r).length) = k := by omega
  have he := Nat.digits_append_zeroes_append_digits (k:=k-(b.digits r).length) (n:=r) hb (Nat.pos_of_ne_zero hq)
  rw [hk] at he
  rw [← he]
  simp only [List.all_eq_true, List.mem_append, List.mem_replicate] at *
  constructor
  · intro h
    refine ⟨fun d hd => h d (Or.inl (Or.inl hd)), ?_, fun d hd => h d (Or.inr hd)⟩
    by_cases hlen : (b.digits r).length = k
    · exact Or.inr (Or.inl hlen)
    · exact Or.inr (Or.inr (of_decide_eq_true (h 0 (Or.inl (Or.inr ⟨by omega,rfl⟩)))))
  · rintro ⟨hLow,hPad,hHigh⟩ d ((hd|hd)|hd)
    · exact hLow d hd
    · obtain ⟨hne,rfl⟩ := hd
      rcases hPad with hz|heq|hD
      · exact (hq hz).elim
      · omega
      · exact decide_eq_true hD
    · exact hHigh d hd

theorem Conjectures.Cuts.Task4f2d28a1694c0c37c5a70d3e : (∀ (x1 : ℕ),   (2 : ℕ) ≤ x1 →     ∀ (x3 : Finset ℕ) (x4 x5 : ℕ),       have x6 : ℕ → Bool := fun (x6 : ℕ) => (x1.digits x6).all fun (x7 : ℕ) => Decidable.decide (x7 ∈ x3);       have x7 : ℕ := x1 ^ x4;       have x8 : Finset ℕ := {x8 ∈ Finset.Icc (1 : ℕ) x5 | x6 x8 = Bool.true};       have x9 : ℕ → ℕ := fun (x9 : ℕ) => if x6 x9 = Bool.true then (if (0 : ℕ) < x9 ∧ x9 ≤ x5 then (1 : ℕ) else (0 : ℕ)) + if (x1.digits x9).length = x4 ∨ (0 : ℕ) ∈ x3 then {x10 ∈ Finset.Icc (1 : ℕ) ((x5 - x9) / x7) | x6 x10 = Bool.true}.card else (0 : ℕ) else (0 : ℕ);       ∀ x10 ∈ Finset.range x7, {x12 ∈ x8 | x12 % x7 = x10}.card = x9 x10) := by
  intro b hb D k X ok P A W r hr
  have hrP := mem_range.mp hr
  have hP : 0 < P := by dsimp [P]; positivity
  let Q := (Icc 1 ((X-r)/P)).filter (fun q => ok q = true)
  let pad := (b.digits r).length = k ∨ 0 ∈ D
  let Z : Finset ℕ := if ok r = true ∧ 0 < r ∧ r ≤ X then {0} else ∅
  let U : Finset ℕ := if ok r = true ∧ pad then Q else ∅
  have low (q : ℕ) : ok (r+P*q) = true ↔ ok r = true ∧ (q=0 ∨ pad) ∧ ok q = true :=
    residue_support b k D (by omega) r q hrP
  have uz (q : ℕ) : q ∈ Z ↔ q=0 ∧ ok r = true ∧ 0 < r ∧ r ≤ X := by
    by_cases h : ok r = true ∧ 0 < r ∧ r ≤ X <;> simp [Z,h]
  have ut (q : ℕ) : q ∈ U ↔ ok r = true ∧ pad ∧ 0 < q ∧ q ≤ (X-r)/P ∧ ok q = true := by
    by_cases h : ok r = true ∧ pad
    · rw [show U = Q from ite_eq_left h]
      simp [Q,h.1,h.2,and_assoc]
      omega
    · simp only [U,ite_eq_right h,notMem_empty, false_iff]
      tauto
  have window {q : ℕ} (hq : 0 < q) : q ≤ (X-r)/P ↔ r+P*q ≤ X := by
    rw [Nat.le_div_iff_mul_le hP, Nat.mul_comm P q]
    have hpos := Nat.mul_pos hq hP
    omega
  have sets : A.filter (fun n => n % P = r) = (Z ∪ U).image (fun q => r+P*q) := by
    ext n
    constructor
    · intro hn
      obtain ⟨hnA, hmod⟩ := mem_filter.mp hn
      obtain ⟨hnI,hnD⟩ := mem_filter.mp hnA
      obtain ⟨hn1,hnX⟩ := mem_Icc.mp hnI
      have hx : r+P*(n/P) = n := hmod ▸ Nat.mod_add_div n P
      have hres := (low (n/P)).mp (by rw [hx]; exact hnD)
      refine mem_image.mpr ⟨n/P,?_,hx⟩
      by_cases hq : n/P = 0
      · have hnr : n = r := by simpa only [hq,mul_zero,add_zero] using hx.symm
        exact mem_union_left _ ((uz _).mpr ⟨hq,hres.1,hnr ▸ hn1,hnr ▸ hnX⟩)
      · refine mem_union_right _ ((ut _).mpr ⟨hres.1,hres.2.1.resolve_left hq,Nat.pos_of_ne_zero hq,?_,hres.2.2⟩)
        exact (window (Nat.pos_of_ne_zero hq)).mpr (by rw [hx]; exact hnX)
    · intro hn
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hn
      refine mem_filter.mpr ⟨?_,by simp [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hrP]⟩
      apply mem_filter.mpr
      rcases mem_union.mp hq with hz|ht
      · obtain ⟨rfl,hor,hpos,hX⟩ := (uz _).mp hz
        simpa using (show r ∈ Icc 1 X ∧ ok r = true from ⟨mem_Icc.mpr ⟨hpos,hX⟩,hor⟩)
      · obtain ⟨hor,hpad,hpos,hX,hvalid⟩ := (ut _).mp ht
        exact ⟨mem_Icc.mpr ⟨by have := Nat.mul_pos hP hpos; omega, (window hpos).mp hX⟩,
          (low q).mpr ⟨hor,Or.inr hpad,hvalid⟩⟩
  have disj : Disjoint Z U := by
    apply Finset.disjoint_left.mpr
    intro q hz hu
    have z := ((uz _).mp hz).1
    have pos := ((ut _).mp hu).2.2.1
    omega
  rw [sets,card_image_of_injective _ (fun x y h => Nat.eq_of_mul_eq_mul_left hP (Nat.add_left_cancel h)),
    card_union_of_disjoint disj]
  change Z.card + U.card = (if ok r = true then (if 0 < r ∧ r ≤ X then 1 else 0) +
    (if pad then Q.card else 0) else 0)
  by_cases ho : ok r = true
  · by_cases hp : pad <;> by_cases hx : 0 < r ∧ r ≤ X <;> simp [Z,U,ho,hp,hx]
  · simp [Z,U,ho]
