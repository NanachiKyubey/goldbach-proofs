import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset

private def levels (b : ℕ) (D : Finset ℕ) (j : ℕ) : Finset ℕ :=
  (range (b^j)).filter (fun n => (b.digits n).all (fun d => decide (d ∈ D)) = true)

private theorem growth {b : ℕ} (hb : 2 ≤ b) {D : Finset ℕ} (hDb : D ⊆ range b)
    (hD : 2 ≤ D.card) (j : ℕ) :
    2*(levels b D j).card ≤ (levels b D (j+1)).card := by
  have bpos : 0 < b := by omega
  let S := levels b D j
  let T := levels b D (j+1)
  have low : (D ×ˢ S).card ≤ T.card := by
    apply card_le_card_of_injOn (fun z : ℕ × ℕ => z.1+b*z.2)
    · rintro ⟨d,q⟩ hz
      obtain ⟨hd,hq⟩ := mem_product.mp hz
      have hd' := mem_range.mp (hDb hd)
      obtain ⟨hq',hqok⟩ := mem_filter.mp hq
      have hlt : q < b^j := mem_range.mp hq'
      have hmul := Nat.mul_le_mul_left b (show q+1 ≤ b^j from hlt)
      rw [Nat.mul_succ] at hmul
      apply mem_filter.mpr
      refine ⟨mem_range.mpr (by change d+b*q < b^(j+1); rw [pow_succ']; omega),?_⟩
      change (b.digits (d+b*q)).all _ = true
      by_cases zero : d=0 ∧ q=0
      · simp [zero.1,zero.2]
      · rw [Nat.digits_add b (by omega) d q hd' (by tauto)]
        simpa [hd] using hqok
    · rintro ⟨d,q⟩ hm ⟨e,v⟩ hn heq
      have hd := mem_range.mp (hDb (mem_product.mp hm).1)
      have he := mem_range.mp (hDb (mem_product.mp hn).1)
      change d+b*q = e+b*v at heq
      have hdEq : d=e := by
        simpa [Nat.mod_eq_of_lt hd,Nat.mod_eq_of_lt he] using congrArg (fun x => x % b) heq
      subst e
      have hv := Nat.eq_of_mul_eq_mul_left bpos (Nat.add_left_cancel heq)
      simp [hv]
  rw [card_product] at low
  exact (Nat.mul_le_mul_right _ hD).trans low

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

theorem Conjectures.Cuts.Task49ab5dd54573037013ced32c : (∀ (x1 : ℕ),   (2 : ℕ) ≤ x1 →     ∀ x3 ⊆ Finset.range x1,       (2 : ℕ) ≤ x3.card →         ∀ (x6 : ℕ),           x1 ^ (2 : ℕ) ≤ x6 →             have x8 : ℕ → Bool := fun (x8 : ℕ) => (x1.digits x8).all fun (x9 : ℕ) => Decidable.decide (x9 ∈ x3);             have x9 : Finset ℕ := {x9 ∈ Finset.Icc (1 : ℕ) x6 | x8 x9 = Bool.true};             have x10 : ℕ := x1 ^ (Nat.log x1 x6 / (2 : ℕ));             ↑(Finset.image (fun (x11 : ℕ) => x11 % x10) x9).card ≤ (2 : ℝ) * √↑x9.card) := by
  intro b hb D hDb hD X hX ok A P
  let k := Nat.log b X / 2
  let S := levels b D
  let R := S k \ S (k-1)
  have hp : 0 < P := by dsimp only [P]; positivity
  have hx : 0 < X := (pow_pos (by omega : 0 < b) 2).trans_le hX
  have hlog := (Nat.le_log_iff_pow_le (by omega : 1 < b) hx.ne').mpr hX
  have hk : 1 ≤ k := by dsimp only [k]; omega
  have pp : P^2 ≤ X := by
    dsimp only [P]
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by omega) (by omega)).trans (Nat.pow_log_le_self b hx.ne')
  have sub : S (k-1) ⊆ S k := by
    intro n hn
    obtain ⟨hr,hd⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hr).trans_le
      (Nat.pow_le_pow_right (by omega) (by omega))),hd⟩
  have twice : 2*(S (k-1)).card ≤ (S k).card := by
    simpa only [show k-1+1=k by omega] using growth hb hDb hD (k-1)
  have hR : (S k).card ≤ 2*R.card := by
    have h := card_sdiff_of_subset sub
    change R.card = (S k).card-(S (k-1)).card at h
    omega
  have splitDigits (r q : ℕ) (hr : r < P) :
      ok (r+P*q) = true ↔ ok r = true ∧ (q=0 ∨ (b.digits r).length=k ∨ 0∈D) ∧ ok q = true :=
    residue_support b k D (by omega) r q hr
  have imageSub : A.image (fun n => n % P) ⊆ S k := by
    intro r hr
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hr
    have hlt := Nat.mod_lt n hp
    have hnok := (mem_filter.mp hn).2
    have hd := (splitDigits (n % P) (n/P) hlt).mp (by rw [Nat.mod_add_div]; exact hnok)
    exact mem_filter.mpr ⟨mem_range.mpr hlt,hd.1⟩
  have low : (R ×ˢ S k).card ≤ A.card := by
    apply card_le_card_of_injOn (fun z : ℕ × ℕ => z.1+P*z.2)
    · rintro ⟨r,q⟩ h
      obtain ⟨hr,hq⟩ := mem_product.mp h
      obtain ⟨hrk,hr0⟩ := mem_sdiff.mp hr
      obtain ⟨hrlt,hrD⟩ := mem_filter.mp hrk
      obtain ⟨hqlt,hqD⟩ := mem_filter.mp hq
      have hrP : r < P := mem_range.mp hrlt
      have hqP : q < P := mem_range.mp hqlt
      have hlarge : b^(k-1) ≤ r := by
        by_contra! hc
        exact hr0 (mem_filter.mpr ⟨mem_range.mpr hc,hrD⟩)
      have hrpos : 0 < r := (pow_pos (by omega : 0 < b) _).trans_le hlarge
      have hlen : (b.digits r).length = k := by
        have hle := (Nat.digits_length_le_iff (by omega : 1 < b) r).mpr hrP
        have hge := (Nat.lt_digits_length_iff (by omega : 1 < b) r).mpr hlarge
        omega
      have hm := Nat.mul_le_mul_left P (show q+1 ≤ P from hqP)
      rw [Nat.mul_succ, ← sq] at hm
      apply mem_filter.mpr
      refine ⟨mem_Icc.mpr ⟨?_,?_⟩,(splitDigits r q hrP).mpr ⟨hrD,Or.inr (Or.inl hlen),hqD⟩⟩
      · change 1 ≤ r+P*q
        omega
      · change r+P*q ≤ X
        omega
    · rintro ⟨r,q⟩ hr ⟨s,v⟩ hs he
      have hrP : r < P := mem_range.mp (mem_filter.mp (mem_sdiff.mp (mem_product.mp hr).1).1).1
      have hsP : s < P := mem_range.mp (mem_filter.mp (mem_sdiff.mp (mem_product.mp hs).1).1).1
      change r+P*q=s+P*v at he
      have eq : r=s := by simpa [Nat.mod_eq_of_lt hrP,Nat.mod_eq_of_lt hsP] using congrArg (fun n => n % P) he
      subst s
      have qv := Nat.eq_of_mul_eq_mul_left hp (Nat.add_left_cancel he)
      simp [qv]
  rw [card_product] at low
  have sqBound : (S k).card^2 ≤ 2*A.card := calc
    _ ≤ (2*R.card)*(S k).card := by simpa [sq] using Nat.mul_le_mul_right (S k).card hR
    _ ≤ _ := by simpa [Nat.mul_assoc] using Nat.mul_le_mul_left 2 low
  have hc : ((S k).card:ℝ)^2 ≤ 2*(A.card:ℝ) := by exact_mod_cast sqBound
  have upper : ((S k).card:ℝ) ≤ 2*Real.sqrt A.card := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg A.card),Real.sqrt_nonneg (A.card:ℝ),
      (Nat.cast_nonneg A.card : (0:ℝ) ≤ A.card)]
  exact (show ((A.image (fun n => n % P)).card:ℝ) ≤ ((S k).card:ℝ) by exact_mod_cast card_le_card imageSub).trans upper
