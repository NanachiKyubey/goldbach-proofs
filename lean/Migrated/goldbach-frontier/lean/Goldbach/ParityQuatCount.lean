import Goldbach.ParityQuatExist

/-!
# Jacobi's four-square count, part 3: the Hecke recursion for `|S(m)|`

For an odd prime `p` and every `n`:
`|S(p n)| + p · [p ∣ n] |S(n/p)| = (p + 1) |S(n)|`, where `S(m)` is the set of Lipschitz quaternions of
norm `m`.  Proof: `Y_o = {z ∈ S(p n) : phi z (vec o) = 0}`; `x ↦ x * y_o` is a bijection `S(n) → Y_o`;
`W = {z : phi z = 0} = p S(n/p) ⊆ Y_o`; every `z ∉ W` lies in exactly one `Y_o`.
-/

open scoped Quaternion
open Finset

namespace Goldbach.Parity

noncomputable section

open scoped Classical

/-- Data for the matrix model mod an odd prime `p`. -/
structure PSetup (p : ℕ) [Fact p.Prime] where
  a : ZMod p
  b : ZMod p
  hab : a ^ 2 + b ^ 2 = -1
  hp2 : p ≠ 2

namespace PSetup

variable {p : ℕ} [hp : Fact p.Prime] (S : PSetup p)

/-- The matrix representation. -/
def ph : ℍ[ℤ] →ₐ[ℤ] Matrix (Fin 2) (Fin 2) (ZMod p) := phi S.a S.b S.hab

/-- A norm-`p` quaternion in the kernel line `o`. -/
def y (o : Option (ZMod p)) : ℍ[ℤ] := Classical.choose (exists_norm_p S.a S.b S.hab S.hp2 o)

lemma y_norm (o : Option (ZMod p)) : Quaternion.normSq (S.y o) = p :=
  (Classical.choose_spec (exists_norm_p S.a S.b S.hab S.hp2 o)).1

lemma y_kernel (o : Option (ZMod p)) : (S.ph (S.y o)).mulVec (vec o) = 0 :=
  (Classical.choose_spec (exists_norm_p S.a S.b S.hab S.hp2 o)).2

/-- Elements of norm `p n` killing the line `o`. -/
def Yk (o : Option (ZMod p)) (n : ℕ) : Finset ℍ[ℤ] :=
  (Sq (p * n)).filter (fun z => (S.ph z).mulVec (vec o) = 0)

/-- Elements of norm `p n` with `phi z = 0`. -/
def Wk (n : ℕ) : Finset ℍ[ℤ] := (Sq (p * n)).filter (fun z => S.ph z = 0)

lemma mem_Yk {o : Option (ZMod p)} {n : ℕ} {z : ℍ[ℤ]} :
    z ∈ S.Yk o n ↔ Quaternion.normSq z = ((p * n : ℕ) : ℤ) ∧ (S.ph z).mulVec (vec o) = 0 := by
  rw [Yk, mem_filter, mem_Sq]

lemma mem_Wk {n : ℕ} {z : ℍ[ℤ]} :
    z ∈ S.Wk n ↔ Quaternion.normSq z = ((p * n : ℕ) : ℤ) ∧ S.ph z = 0 := by
  rw [Wk, mem_filter, mem_Sq]

lemma Wk_subset_Yk (o : Option (ZMod p)) (n : ℕ) : S.Wk n ⊆ S.Yk o n := by
  intro z hz
  rw [mem_Wk] at hz
  rw [mem_Yk]
  exact ⟨hz.1, by rw [hz.2, Matrix.zero_mulVec]⟩

lemma Yk_subset (o : Option (ZMod p)) (n : ℕ) : S.Yk o n ⊆ Sq (p * n) := by
  intro z hz
  rw [mem_Yk] at hz
  rw [mem_Sq]
  exact hz.1

lemma mul_cancel_right {x₁ x₂ y : ℍ[ℤ]} (hy : Quaternion.normSq y ≠ 0) (h : x₁ * y = x₂ * y) :
    x₁ = x₂ := by
  have h1 : (x₁ - x₂) * y = 0 := by rw [sub_mul, h, sub_self]
  have h2 := congrArg Quaternion.normSq h1
  rw [map_mul, map_zero] at h2
  have h3 : Quaternion.normSq (x₁ - x₂) = 0 := (mul_eq_zero.1 h2).resolve_right hy
  exact sub_eq_zero.1 (Quaternion.normSq_eq_zero.1 h3)

lemma mul_qmk_scalar (z : ℍ[ℤ]) (c : ℤ) : z * qmk c 0 0 0 = c • z := by
  apply Quaternion.ext <;>
    simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, mul_comm]

lemma smul_cancel {m : ℤ} (hm : m ≠ 0) {x w : ℍ[ℤ]} (h : m • x = m • w) : x = w := by
  apply Quaternion.ext
  · have := congrArg (fun q : ℍ[ℤ] => q.re) h
    simpa [hm] using this
  · have := congrArg (fun q : ℍ[ℤ] => q.imI) h
    simpa [hm] using this
  · have := congrArg (fun q : ℍ[ℤ] => q.imJ) h
    simpa [hm] using this
  · have := congrArg (fun q : ℍ[ℤ] => q.imK) h
    simpa [hm] using this

/-- `x ↦ x * y_o` is a bijection `S(n) → Y_o(n)`. -/
lemma card_Yk (o : Option (ZMod p)) (n : ℕ) : (S.Yk o n).card = (Sq n).card := by
  have hy0 : Quaternion.normSq (S.y o) ≠ 0 := by
    rw [S.y_norm]; exact_mod_cast hp.out.ne_zero
  symm
  refine card_bij (fun x _ => x * S.y o) ?_ ?_ ?_
  · intro x hx
    rw [mem_Sq] at hx
    rw [mem_Yk]
    refine ⟨?_, ?_⟩
    · rw [map_mul, hx, S.y_norm o]; push_cast; ring
    · rw [map_mul, ← Matrix.mulVec_mulVec, S.y_kernel o, Matrix.mulVec_zero]
  · intro x₁ _ x₂ _ h
    exact mul_cancel_right hy0 h
  · intro z hz
    rw [mem_Yk] at hz
    obtain ⟨hzN, hzk⟩ := hz
    have hmul : S.ph (z * star (S.y o)) = 0 := by
      rw [map_mul, ph, phi_star]
      exact mul_adjugate_eq_zero _ _ o hzk (S.y_kernel o)
    obtain ⟨⟨k₀, hk₀⟩, ⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩, ⟨k₃, hk₃⟩⟩ :=
      (phi_eq_zero_iff S.a S.b S.hab S.hp2 _).1 hmul
    set x' : ℍ[ℤ] := qmk k₀ k₁ k₂ k₃ with hx'
    have hzx : z * star (S.y o) = (p : ℤ) • x' := by
      rw [hx', qmk_smul]
      apply Quaternion.ext
      · exact hk₀
      · exact hk₁
      · exact hk₂
      · exact hk₃
    have hpne : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    have hyy : star (S.y o) * S.y o = qmk p 0 0 0 := by
      rw [Quaternion.star_mul_self, S.y_norm]; rfl
    have e1 : (p : ℤ) • z = (p : ℤ) • (x' * S.y o) := by
      calc (p : ℤ) • z = z * qmk p 0 0 0 := (mul_qmk_scalar z p).symm
        _ = z * (star (S.y o) * S.y o) := by rw [hyy]
        _ = (z * star (S.y o)) * S.y o := by rw [mul_assoc]
        _ = (p : ℤ) • (x' * S.y o) := by rw [hzx, smul_mul_assoc]
    have hz' : z = x' * S.y o := smul_cancel hpne e1
    refine ⟨x', ?_, hz'.symm⟩
    rw [mem_Sq]
    have e2 := congrArg Quaternion.normSq hz'
    rw [map_mul, S.y_norm, hzN] at e2
    have hp0 : (p : ℤ) ≠ 0 := hpne
    have : (p : ℤ) * n = Quaternion.normSq x' * p := by push_cast at e2; linarith
    have := mul_right_cancel₀ hp0 (by linarith : (n : ℤ) * p = Quaternion.normSq x' * p)
    exact this.symm

lemma ph_eq_zero_iff (z : ℍ[ℤ]) :
    S.ph z = 0 ↔ (p : ℤ) ∣ z.re ∧ (p : ℤ) ∣ z.imI ∧ (p : ℤ) ∣ z.imJ ∧ (p : ℤ) ∣ z.imK :=
  phi_eq_zero_iff S.a S.b S.hab S.hp2 z

/-- `W(n) = p · S(n/p)` (and is empty if `p ∤ n`). -/
lemma card_Wk (n : ℕ) : (S.Wk n).card = if p ∣ n then (Sq (n / p)).card else 0 := by
  have hpne : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hpn : p ≠ 0 := hp.out.ne_zero
  split_ifs with hdvd
  · obtain ⟨k, rfl⟩ := hdvd
    have hk : p * k / p = k := Nat.mul_div_cancel_left k hp.out.pos
    rw [hk]
    symm
    refine card_bij (fun w _ => (p : ℤ) • w) ?_ ?_ ?_
    · intro w hw
      rw [mem_Sq] at hw
      rw [mem_Wk]
      refine ⟨?_, ?_⟩
      · rw [Quaternion.normSq_smul, hw]; push_cast; ring
      · rw [ph_eq_zero_iff]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp
    · intro w₁ _ w₂ _ h
      exact smul_cancel hpne h
    · intro z hz
      rw [mem_Wk] at hz
      obtain ⟨hzN, hz0⟩ := hz
      obtain ⟨⟨c₀, h₀⟩, ⟨c₁, h₁⟩, ⟨c₂, h₂⟩, ⟨c₃, h₃⟩⟩ := (S.ph_eq_zero_iff z).1 hz0
      have hz' : z = (p : ℤ) • qmk c₀ c₁ c₂ c₃ := by
        rw [qmk_smul]
        apply Quaternion.ext
        · exact h₀
        · exact h₁
        · exact h₂
        · exact h₃
      refine ⟨qmk c₀ c₁ c₂ c₃, ?_, hz'.symm⟩
      rw [mem_Sq]
      have e := hzN
      rw [hz', Quaternion.normSq_smul] at e
      push_cast at e
      have : ((p : ℤ) * p) * Quaternion.normSq (qmk c₀ c₁ c₂ c₃) = ((p : ℤ) * p) * k := by
        nlinarith [e]
      exact mul_left_cancel₀ (mul_ne_zero hpne hpne) this
  · rw [card_eq_zero]
    apply eq_empty_of_forall_notMem
    intro z hz
    rw [mem_Wk] at hz
    obtain ⟨hzN, hz0⟩ := hz
    obtain ⟨⟨c₀, h₀⟩, ⟨c₁, h₁⟩, ⟨c₂, h₂⟩, ⟨c₃, h₃⟩⟩ := (S.ph_eq_zero_iff z).1 hz0
    have hz' : z = (p : ℤ) • qmk c₀ c₁ c₂ c₃ := by
      rw [qmk_smul]
      apply Quaternion.ext
      · exact h₀
      · exact h₁
      · exact h₂
      · exact h₃
    rw [hz', Quaternion.normSq_smul] at hzN
    push_cast at hzN
    have : (p : ℤ) * Quaternion.normSq (qmk c₀ c₁ c₂ c₃) = n := by
      have : (p : ℤ) * ((p : ℤ) * Quaternion.normSq (qmk c₀ c₁ c₂ c₃)) = (p : ℤ) * n := by
        nlinarith [hzN]
      exact mul_left_cancel₀ hpne (by linarith)
    exact hdvd ⟨(Quaternion.normSq (qmk c₀ c₁ c₂ c₃)).toNat, by
      have h0 : 0 ≤ Quaternion.normSq (qmk c₀ c₁ c₂ c₃) := Quaternion.normSq_nonneg
      zify
      rw [Int.toNat_of_nonneg h0]
      exact this.symm⟩

/-- The Hecke recursion, with `|W(n)|` as a parameter. -/
theorem main_count (n : ℕ) :
    (Sq (p * n)).card + p * (S.Wk n).card = (p + 1) * (Sq n).card := by
  have hcover : Sq (p * n) = S.Wk n ∪
      (univ : Finset (Option (ZMod p))).biUnion (fun o => S.Yk o n \ S.Wk n) := by
    ext z
    constructor
    · intro hz
      by_cases h0 : S.ph z = 0
      · apply mem_union_left
        rw [mem_Wk]
        exact ⟨mem_Sq.1 hz, h0⟩
      · apply mem_union_right
        have hdet : (S.ph z).det = 0 := by
          rw [ph, det_phi, mem_Sq.1 hz]
          simp
        obtain ⟨o, ho⟩ := line_exists hdet
        rw [mem_biUnion]
        refine ⟨o, mem_univ _, ?_⟩
        rw [mem_sdiff, mem_Yk, mem_Wk]
        exact ⟨⟨mem_Sq.1 hz, ho⟩, fun h => h0 h.2⟩
    · intro hz
      rw [mem_union] at hz
      rcases hz with hz | hz
      · exact mem_Sq.2 (S.mem_Wk.1 hz).1
      · rw [mem_biUnion] at hz
        obtain ⟨o, _, hz⟩ := hz
        exact S.Yk_subset o n (mem_sdiff.1 hz).1
  have hdisj : Disjoint (S.Wk n)
      ((univ : Finset (Option (ZMod p))).biUnion (fun o => S.Yk o n \ S.Wk n)) := by
    rw [disjoint_left]
    intro z hzW hzU
    rw [mem_biUnion] at hzU
    obtain ⟨o, _, hzo⟩ := hzU
    exact (mem_sdiff.1 hzo).2 hzW
  have hpair : ((univ : Finset (Option (ZMod p))) : Set (Option (ZMod p))).PairwiseDisjoint
      (fun o => S.Yk o n \ S.Wk n) := by
    intro o₁ _ o₂ _ hne
    rw [Function.onFun, disjoint_left]
    intro z h1 h2
    apply hne
    obtain ⟨hz1, hW1⟩ := mem_sdiff.1 h1
    obtain ⟨hz2, _⟩ := mem_sdiff.1 h2
    have hph : S.ph z ≠ 0 := fun h => hW1 (S.mem_Wk.2 ⟨(S.mem_Yk.1 hz1).1, h⟩)
    exact line_unique hph (S.mem_Yk.1 hz1).2 (S.mem_Yk.1 hz2).2
  rw [hcover, card_union_of_disjoint hdisj, card_biUnion hpair]
  have hW_le : (S.Wk n).card ≤ (Sq n).card := by
    rw [← S.card_Yk none n]
    exact card_le_card (S.Wk_subset_Yk none n)
  have hterm : ∀ o ∈ (univ : Finset (Option (ZMod p))),
      (S.Yk o n \ S.Wk n).card = (Sq n).card - (S.Wk n).card := by
    intro o _
    rw [card_sdiff_of_subset (S.Wk_subset_Yk o n), S.card_Yk]
  rw [sum_congr rfl hterm, sum_const, card_univ, Fintype.card_option, ZMod.card, smul_eq_mul]
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hW_le
  rw [hd, Nat.add_sub_cancel_left]
  ring

end PSetup

/-- **Hecke recursion** for the Lipschitz quaternions of norm `m`, at an odd prime `p`. -/
theorem card_Sq_mul_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (n : ℕ) :
    (Sq (p * n)).card + p * (if p ∣ n then (Sq (n / p)).card else 0) = (p + 1) * (Sq n).card := by
  have := Fact.mk hp
  obtain ⟨a, b, hab⟩ := ZMod.sq_add_sq p (-1)
  let S : PSetup p := ⟨a, b, hab, hp2⟩
  rw [← S.card_Wk n]
  exact S.main_count n

end

end Goldbach.Parity
