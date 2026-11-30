import Conjectures.Cuts.Taskc9ebf93330751d91991b362a
import Mathlib

namespace NearDifferenceCount
open Finset
variable {α : Type*} [Fintype α] [DecidableEq α]

abbrev Quad (α : Type*) := Fin 4 → α
abbrev Rows (α : Type*) := Quad α × Quad α
abbrev Middle (α : Type*) := (α × α) × (α × α)

def pairs (p : α → ℤ) (d : ℤ) : Finset (α × α) :=
  univ.filter fun w => w.1 ≠ w.2 ∧ p w.1 - p w.2 = d

def fixed (p : α → ℤ) (T : ℕ) (i j : Fin 4) : Finset (Rows α) := by
  classical
  exact univ.filter fun w => (∑ k, p (w.1 k)) = ∑ k, p (w.2 k)
    ∧ (∀ k l, w.1 k ≠ w.2 l) ∧ |p (w.1 i) - p (w.2 j)| ≤ (T : ℤ)

def residual (p : α → ℤ) (m : Middle α) (d : ℤ) : ℤ :=
  p m.2.1 + p m.2.2 - p m.1.1 - p m.1.2 - d

abbrev NearDiffs (T : ℕ) := ↥(Icc (-(T:ℤ)) (T:ℤ))
abbrev Code (p : α → ℤ) (T : ℕ) :=
  (d : NearDiffs T) × (m : Middle α) × (↥(pairs p d.val) × ↥(pairs p (residual p m d.val)))

def encode (p : α → ℤ) (T : ℕ) (w : ↥(fixed p T 0 0)) : Code p T := by
  classical
  obtain ⟨hs,hn,ht⟩ := (mem_filter.mp w.property).2
  let u := w.val.1
  let v := w.val.2
  let d := p (u 0) - p (v 0)
  let m : Middle α := ((u 1,u 2),(v 1,v 2))
  have hd : d ∈ Icc (-(T:ℤ)) (T:ℤ) := mem_Icc.mpr (abs_le.mp ht)
  refine ⟨⟨d,hd⟩,m,⟨(u 0,v 0),mem_filter.mpr ⟨mem_univ _,hn 0 0,rfl⟩⟩,⟨(u 3,v 3),?_⟩⟩
  refine mem_filter.mpr ⟨mem_univ _,hn 3 3,?_⟩
  change p (u 3) - p (v 3) = p (v 1) + p (v 2) - p (u 1) - p (u 2) - (p (u 0) - p (v 0))
  change (∑ k, p (u k)) = ∑ k, p (v k) at hs
  simp [Fin.sum_univ_succ] at hs
  linarith

def decode (p : α → ℤ) (T : ℕ) (c : Code p T) : Rows α :=
  (![c.2.2.1.val.1, c.2.1.1.1, c.2.1.1.2, c.2.2.2.val.1],
   ![c.2.2.1.val.2, c.2.1.2.1, c.2.1.2.2, c.2.2.2.val.2])

theorem decode_encode (p : α → ℤ) (T : ℕ) (w : ↥(fixed p T 0 0)) :
    decode p T (encode p T w) = w.val := by
  apply Prod.ext <;> funext k <;> fin_cases k <;> rfl

theorem card_fixed_zero (p : α → ℤ) (T K : ℕ) (hK : ∀ d, (pairs p d).card ≤ K) :
    (fixed p T 0 0).card ≤ (2*T+1)*K^2*(Fintype.card α)^4 := by
  classical
  have hi : Function.Injective (encode p T) := by
    intro u v huv
    apply Subtype.ext
    simpa only [decode_encode] using congrArg (decode p T) huv
  have hdiff : Fintype.card (NearDiffs T) = 2*T+1 := by
    rw [Fintype.card_coe, Int.card_Icc]
    omega
  have hmid : Fintype.card (Middle α) = (Fintype.card α)^4 := by
    simp [Fintype.card_prod]; ring
  calc
    (fixed p T 0 0).card = Fintype.card ↥(fixed p T 0 0) := by simp
    _ ≤ Fintype.card (Code p T) := Fintype.card_le_of_injective _ hi
    _ = ∑ d : NearDiffs T, ∑ m : Middle α,
            (pairs p d.val).card * (pairs p (residual p m d.val)).card := by
      simp [Code, Fintype.card_sigma, Fintype.card_prod]
    _ ≤ ∑ _d : NearDiffs T, ∑ _m : Middle α, K*K := by
      gcongr <;> apply hK
    _ = (2*T+1)*K^2*(Fintype.card α)^4 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hdiff, hmid, Nat.cast_id]
      ring

def reindex (i j : Fin 4) (w : Rows α) : Rows α :=
  (w.1 ∘ Equiv.swap 0 i, w.2 ∘ Equiv.swap 0 j)

omit [Fintype α] [DecidableEq α] in
theorem reindex_twice (i j : Fin 4) (w : Rows α) : reindex i j (reindex i j w) = w := by
  apply Prod.ext <;> funext k <;> simp [reindex]

theorem reindex_mem (p : α → ℤ) (T : ℕ) {i j : Fin 4} {w : Rows α}
    (hw : w ∈ fixed p T i j) : reindex i j w ∈ fixed p T 0 0 := by
  classical
  obtain ⟨hs,hn,ht⟩ := (mem_filter.mp hw).2
  refine mem_filter.mpr ⟨mem_univ _, ?_, fun a b => hn _ _, ?_⟩
  · exact (Equiv.sum_comp (Equiv.swap 0 i) (fun a => p (w.1 a))).trans
      (hs.trans (Equiv.sum_comp (Equiv.swap 0 j) (fun a => p (w.2 a))).symm)
  · simpa [reindex] using ht

theorem card_fixed (p : α → ℤ) (T K : ℕ) (hK : ∀ d, (pairs p d).card ≤ K) (i j : Fin 4) :
    (fixed p T i j).card ≤ (2*T+1)*K^2*(Fintype.card α)^4 := by
  classical
  refine le_trans (Finset.card_le_card_of_injOn (reindex i j)
    (fun _ h => reindex_mem p T h) ?_) (card_fixed_zero p T K hK)
  intro u _ v _ he
  simpa only [reindex_twice] using congrArg (reindex i j) he

def near (p : α → ℤ) (T : ℕ) : Finset (Rows α) := by
  classical
  exact univ.filter fun w => (∑ k, p (w.1 k)) = ∑ k, p (w.2 k)
    ∧ (∀ k l, w.1 k ≠ w.2 l) ∧ ∃ i j, |p (w.1 i) - p (w.2 j)| ≤ (T : ℤ)

theorem card_near (p : α → ℤ) (T K : ℕ) (hK : ∀ d, (pairs p d).card ≤ K) :
    (near p T).card ≤ 16*(2*T+1)*K^2*(Fintype.card α)^4 := by
  classical
  let f : Fin 4 × Fin 4 → Finset (Rows α) := fun ij => fixed p T ij.1 ij.2
  have hh : near p T ⊆ univ.biUnion f := by
    intro w hw
    obtain ⟨hs,hn,i,j,ht⟩ := (mem_filter.mp hw).2
    exact mem_biUnion.mpr ⟨(i,j),mem_univ _,mem_filter.mpr ⟨mem_univ _,hs,hn,ht⟩⟩
  calc
    (near p T).card ≤ (univ.biUnion f).card := card_le_card hh
    _ ≤ ∑ ij : Fin 4 × Fin 4, (f ij).card := card_biUnion_le
    _ ≤ ∑ _ij : Fin 4 × Fin 4, (2*T+1)*K^2*(Fintype.card α)^4 :=
      sum_le_sum (fun ij _ => card_fixed p T K hK ij.1 ij.2)
    _ = 16*(2*T+1)*K^2*(Fintype.card α)^4 := by simp; ring

section OnFinset
variable {β : Type*} [DecidableEq β]

def pairsOn (A : Finset β) (p : β → ℤ) (d : ℤ) : Finset (β × β) :=
  ((A.product A).filter fun u => u.1 ≠ u.2).filter fun u => p u.1 - p u.2 = d

theorem card_pairs_subtype_le (A : Finset β) (p : β → ℤ) (d : ℤ) :
    (pairs (fun a : ↥A => p a.val) d).card ≤ (pairsOn A p d).card := by
  classical
  let forget (u : ↥A × ↥A) : β × β := (u.1.val, u.2.val)
  apply Finset.card_le_card_of_injOn forget
  · intro u hu
    obtain ⟨hn,hd⟩ := (mem_filter.mp hu).2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨u.1.property,u.2.property⟩,
      fun he => hn (Subtype.ext he)⟩,hd⟩
  · intro u _ v _ huv
    exact Prod.ext (Subtype.ext (congrArg Prod.fst huv)) (Subtype.ext (congrArg Prod.snd huv))

theorem card_near_on (A : Finset β) (p : β → ℤ) (T K : ℕ)
    (hK : ∀ d, (pairsOn A p d).card ≤ K) (W : Finset (Rows β))
    (hA : ∀ w ∈ W, (∀ k, w.1 k ∈ A) ∧ ∀ k, w.2 k ∈ A)
    (hs : ∀ w ∈ W, (∑ k, p (w.1 k)) = ∑ k, p (w.2 k))
    (hne : ∀ w ∈ W, ∀ k l, w.1 k ≠ w.2 l)
    (ht : ∀ w ∈ W, ∃ i j, |p (w.1 i) - p (w.2 j)| ≤ (T:ℤ)) :
    W.card ≤ 16*(2*T+1)*K^2*A.card^4 := by
  classical
  let pA : ↥A → ℤ := fun a => p a.val
  let lift (w : ↥W) : Rows ↥A :=
    (fun k => ⟨w.val.1 k,(hA w.val w.property).1 k⟩,
     fun k => ⟨w.val.2 k,(hA w.val w.property).2 k⟩)
  have hm (w : ↥W) : lift w ∈ near pA T := by
    refine mem_filter.mpr ⟨mem_univ _,hs w.val w.property,?_,ht w.val w.property⟩
    intro k l h
    exact hne w.val w.property k l (congrArg Subtype.val h)
  have inj : Function.Injective lift := by
    intro u v had
    apply Subtype.ext
    apply Prod.ext
    · funext k
      exact congrArg (fun x : Rows ↥A => (x.1 k).val) had
    · funext k
      exact congrArg (fun x : Rows ↥A => (x.2 k).val) had
  have hkA (d : ℤ) : (pairs pA d).card ≤ K := (card_pairs_subtype_le A p d).trans (hK d)
  calc
    W.card = Fintype.card ↥W := by simp
    _ ≤ Fintype.card ↥(near pA T) := Fintype.card_le_of_injective
      (fun w : ↥W => (⟨lift w,hm w⟩ : ↥(near pA T)))
      (fun _ _ he => inj (congrArg Subtype.val he))
    _ = (near pA T).card := by simp
    _ ≤ _ := by simpa using card_near pA T K hkA

end OnFinset

end NearDifferenceCount

namespace SixthNearScale

abbrev fiber (P : Polynomial ℤ) (A : Finset ℕ) (d : ℤ) : Finset (ℕ × ℕ) :=
  ((A.product A).filter fun u => u.1 ≠ u.2).filter
    fun u => P.eval (u.1 : ℤ) - P.eval (u.2 : ℤ) = d

theorem extend_fibers {P : Polynomial ℤ} {s C : ℝ} (hs : 0 ≤ s)
    (hf : ∀ M : ℕ, 3 ≤ M → ∀ A ⊆ Finset.Icc 1 M, ∀ d : ℤ,
      ((fiber P A d).card : ℝ) ≤ C * (M : ℝ)^s) :
    ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M, ∀ d : ℤ,
      (fiber P A d).card ≤ ⌊max C 4 * (M : ℝ)^s⌋₊ := by
  intro M hM A hA d
  apply Nat.le_floor
  have hpow : 1 ≤ (M : ℝ)^s := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ M by omega)) hs
  by_cases h3 : 3 ≤ M
  · exact (hf M h3 A hA d).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
  · have h2 : M = 2 := by omega
    subst M
    have hle : A.card ≤ 2 := (Finset.card_le_card hA).trans (by decide)
    have hsmall : (fiber P A d).card ≤ 4 := by
      calc (fiber P A d).card ≤ (A.product A).card :=
             Finset.card_le_card (fun u hu => (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1)
           _ = A.card * A.card := Finset.card_product _ _
           _ ≤ 2 * 2 := Nat.mul_le_mul hle hle
           _ = 4 := rfl
    calc ((fiber P A d).card : ℝ) ≤ 4 := by exact_mod_cast hsmall
         _ = (4:ℝ) * 1 := by ring
         _ ≤ max C 4 * (2 : ℝ)^s := mul_le_mul (le_max_right _ _) (by simpa using hpow) (by norm_num)
             ((by norm_num : (0:ℝ) ≤ 4).trans (le_max_right _ _))

theorem absorb {M K A : ℕ} {ε C : ℝ} (hM : 2 ≤ M) (hε : 0 ≤ ε)
    (_hC : 0 ≤ C) (hK : (K : ℝ) ≤ C * (M : ℝ) ^ (ε/4)) :
    ((16 * (2 * ⌊(M : ℝ) ^ (ε/4)⌋₊ + 1) * K^2 * A^4 : ℕ) : ℝ)
      ≤ 48 * C^2 * (M : ℝ)^ε * (A : ℝ)^4 := by
  let X := (M : ℝ) ^ (ε/4)
  have hM' : 1 ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
  have hX : 1 ≤ X := Real.one_le_rpow hM' (by linarith)
  have hX0 : 0 ≤ X := by linarith
  have hfloor : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le hX0
  have hT : 2 * (⌊X⌋₊ : ℝ) + 1 ≤ 3*X := by linarith
  have hK2 : (K:ℝ)^2 ≤ (C*X)^2 :=
    pow_le_pow_left₀ (by positivity) hK _
  have hXpower : X^4 = (M : ℝ)^ε := by
    dsimp [X]
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ (M : ℝ))]
    congr 1
    norm_num
  push_cast
  change 16 * (2 * (⌊X⌋₊ : ℝ) + 1) * (K:ℝ)^2 * (A:ℝ)^4 ≤ _
  calc 16 * (2 * (⌊X⌋₊ : ℝ) + 1) * (K:ℝ)^2 * (A:ℝ)^4
         ≤ 16 * (3*X) * (C*X)^2 * (A:ℝ)^4 := by gcongr
       _ = 48 * C^2 * X^3 * (A:ℝ)^4 := by ring
       _ ≤ 48 * C^2 * X^4 * (A:ℝ)^4 := by
         have ht : X^3 ≤ X^4 := by simpa [pow_succ] using (mul_le_mul_of_nonneg_left hX (show 0 ≤ X^3 by positivity))
         gcongr
       _ = 48 * C^2 * (M:ℝ)^ε * (A:ℝ)^4 := by rw [hXpower]

theorem count {N M K A : ℕ} {ε C : ℝ} (hM : 2 ≤ M) (hε : 0 ≤ ε)
    (hC : 0 ≤ C) (hK : (K : ℝ) ≤ C * (M : ℝ) ^ (ε/4))
    (h : N ≤ 16 * (2 * ⌊(M : ℝ) ^ (ε/4)⌋₊ + 1) * K^2 * A^4) :
    (N : ℝ) ≤ 48 * C^2 * (M:ℝ)^ε * (A:ℝ)^4 :=
  (Nat.cast_le.mpr h).trans (absorb hM hε hC hK)

end SixthNearScale

namespace SixthNearScale

open Finset

theorem public_fibers (P : Polynomial ℤ) (hP : 4 ≤ P.natDegree) (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M, ∀ d : ℤ,
      (fiber P A d).card ≤ ⌊B * (M : ℝ)^(ε/4)⌋₊ := by
  obtain ⟨C, _, h⟩ := Conjectures.Cuts.Taskc9ebf93330751d91991b362a P hP (ε/4) (by linarith)
  exact ⟨max C 4, lt_of_lt_of_le (by norm_num : (0:ℝ) < 4) (le_max_right _ _),
    extend_fibers (P := P) (C := C) (s := ε/4) (by linarith) h⟩

end SixthNearScale

namespace SixthNearScale

theorem near_bound_on (P : Polynomial ℤ) (hP : 4 ≤ P.natDegree) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
      ∀ W : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ)),
        (∀ w ∈ W, (∀ k, w.1 k ∈ A) ∧ ∀ k, w.2 k ∈ A) →
        (∀ w ∈ W, (∑ k, P.eval (w.1 k : ℤ)) = ∑ k, P.eval (w.2 k : ℤ)) →
        (∀ w ∈ W, ∀ k l, w.1 k ≠ w.2 l) →
        (∀ w ∈ W, ∃ i j, |P.eval (w.1 i : ℤ) - P.eval (w.2 j : ℤ)|
          ≤ (⌊(M:ℝ)^(ε/4)⌋₊ : ℤ)) →
        (W.card:ℝ) ≤ C*(M:ℝ)^ε*(A.card:ℝ)^4 := by
  classical
  obtain ⟨B, hB, hf⟩ := public_fibers P hP ε hε
  refine ⟨48 * B^2, by positivity, ?_⟩
  intro M hM A hA W ha hs hn ht
  let K := ⌊B * (M:ℝ)^(ε/4)⌋₊
  have hk : ∀ d, (NearDifferenceCount.pairsOn A (fun i : ℕ => P.eval (i:ℤ)) d).card ≤ K :=
    fun d => hf M hM A hA d
  have h := NearDifferenceCount.card_near_on A (fun i : ℕ => P.eval (i:ℤ))
    ⌊(M:ℝ)^(ε/4)⌋₊ K hk W ha hs hn ht
  exact count hM hε.le hB.le (Nat.floor_le (by positivity)) h

end SixthNearScale

theorem Conjectures.Cuts.Task5d4d272298b2d473c803e4cd : (∀ (x1 : Polynomial ℤ),   (4 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   have x10 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (x10 : Fin (4 : ℕ)) => x8;                   let x11 : ℕ → ℤ := fun (x11 : ℕ) => Polynomial.eval (↑x11 : ℤ) x1;                   let x12 : (Fin (4 : ℕ) → ℕ) → ℤ := fun (x12 : Fin (4 : ℕ) → ℕ) => ∑ x13 : Fin (4 : ℕ), x11 (x12 x13);                   have x13 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x13 ∈ x10.product x10 | x12 x13.1 = x12 x13.2 ∧ ∀ (x14 : Fin (4 : ℕ) × Fin (4 : ℕ)), x13.1 x14.1 ≠ x13.2 x14.2};                   let x14 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ) → Prop := fun (x14 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) => ∃ (x15 : Fin (4 : ℕ) × Fin (4 : ℕ)), (↑(x11 (x14.1 x15.1) - x11 (x14.2 x15.2)).natAbs : ℝ) ≤ (↑x6 : ℝ) ^ (x3 / (4 : ℝ));                   (↑(Finset.filter x14 x13).card : ℝ) ≤ x5 * (↑x6 : ℝ) ^ x3 * (↑x8.card : ℝ) ^ (4 : ℕ)) := by
  classical
  intro P hP ε hε
  obtain ⟨C, hC, h⟩ := SixthNearScale.near_bound_on P hP ε hε
  refine ⟨C, hC, ?_⟩
  intro M hM A hA
  dsimp only
  apply h M hM A hA
  · intro w hw
    have he := Finset.mem_filter.mp (Finset.mem_filter.mp hw).1
    have ha := Finset.mem_product.mp he.1
    exact ⟨Fintype.mem_piFinset.mp ha.1, Fintype.mem_piFinset.mp ha.2⟩
  · intro w hw
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2.1
  · intro w hw i j
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2.2 (i,j)
  · intro w hw
    obtain ⟨t, ht⟩ := (Finset.mem_filter.mp hw).2
    refine ⟨t.1, t.2, ?_⟩
    have hn := Nat.le_floor ht
    simpa only [Int.natCast_natAbs] using (Int.ofNat_le.mpr hn)
