import Conjectures.Cuts.Taskc9ebf93330751d91991b362a
import Conjectures.Cuts.Taskdd1e07a92b1a1a415a071a72

/- Polynomial difference and two-term energy estimates (verified public declarations):
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c3d56a80c94a86b47b3fb0da79b72d9ef71e96d9/lean/Conjectures/Cuts/Taskc9ebf93330751d91991b362a.lean
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/bd36771181ad03bd734d6d0e2b07c374ec4ce1dd/lean/Conjectures/Cuts/Task7f8e9af21a4b2d0d31b4f289.lean
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/ef7663a6cd2dfeefde054497cd03ede3746002cb/lean/Conjectures/Cuts/Taskdd1e07a92b1a1a415a071a72.lean
-/


namespace SixthFiber
open Finset Polynomial

theorem offdiag_bound (P : Polynomial ℤ) (hd : 4 ≤ P.natDegree) {s : ℝ} (hs : 0<s) :
    ∃ C : ℝ, 0<C ∧ ∀ M : ℕ, 2≤M → ∀ A ⊆ Finset.Icc 1 M, ∀ t : ℤ,
      ((((A ×ˢ A).filter (fun p => p.1 ≠ p.2)).filter
        (fun p => P.eval (p.1 : ℤ)-P.eval (p.2 : ℤ)=t)).card : ℝ) ≤ C*(M : ℝ)^s := by
  obtain ⟨C,hC,h⟩ := Conjectures.Cuts.Taskc9ebf93330751d91991b362a P hd s hs
  refine ⟨max C 4,hC.trans_le (le_max_left _ _),?_⟩
  intro M hM A hA t
  by_cases hm : 3 ≤ M
  · exact (h M hm A hA t).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have hm' : M=2 := by omega
    subst M
    have hA2 : A.card ≤ 2 := (Finset.card_le_card hA).trans (by decide)
    have h0 : (((A ×ˢ A).filter (fun p => p.1 ≠ p.2)).filter
        (fun p => P.eval (p.1 : ℤ)-P.eval (p.2 : ℤ)=t)).card ≤ 4 := by
      exact (Finset.card_filter_le _ _).trans ((Finset.card_filter_le _ _).trans
        (by rw [Finset.card_product]; exact Nat.mul_le_mul hA2 hA2))
    calc
      _ ≤ (4 : ℝ) := by exact_mod_cast h0
      _ ≤ max C 4 := le_max_right _ _
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (by norm_num) hs.le)

end SixthFiber

namespace SixthFiber
open Finset Polynomial

/-- Every target has at most the additive energy of two-term sums many four-term
representations. A pair of ordered two-tuples represents an ordered four-tuple. -/
theorem four_term_target (P : Polynomial ℤ) (hd : 2 ≤ P.natDegree) {s : ℝ} (hs : 0<s) :
    ∃ C : ℝ, 0<C ∧ ∀ M : ℕ, 2≤M → ∀ A ⊆ Icc 1 M, ∀ T : ℤ,
      let E (u : Fin 2 → ↥A) : ℤ := ∑ i, P.eval (u i : ℤ)
      (((univ : Finset ((Fin 2 → ↥A) × (Fin 2 → ↥A))).filter
        (fun z => E z.1 + E z.2 = T)).card : ℝ) ≤ C*(M:ℝ)^s*(A.card:ℝ)^2 := by
  classical
  obtain ⟨C,hC,h⟩ := Conjectures.Cuts.Taskf7c18a375028fb1ff2783f5b P hd s hs
  refine ⟨C,hC,?_⟩
  intro M hM A hA T E
  let negShift (x : ℤ) := T-x
  have hshift : Function.Injective negShift := by
    intro x y e
    change T-x=T-y at e
    omega
  have v := Conjectures.Goldbach.TripleEnergy.shifted_le_diagonal E negShift hshift
  have w : ((univ.filter (fun z : (Fin 2 → ↥A) × (Fin 2 → ↥A) =>
      E z.1 + E z.2 = T)).card) ≤
      (univ.filter (fun z : (Fin 2 → ↥A) × (Fin 2 → ↥A) => E z.1 = E z.2)).card := by
    convert v using 2 <;> congr 1 <;> ext z <;> simp [negShift,eq_sub_iff_add_eq]
  exact le_trans (by exact_mod_cast w) (h M hM A hA)

end SixthFiber

namespace SixthFiber
open Finset Polynomial

/-- The fourth coordinate in each row is a singleton. In the first three slots of each
row, the first two coordinates agree. Relabeling the slots on either side is unrestricted. -/
theorem repeated_value_slice (P : Polynomial ℤ) (hd : 4 ≤ P.natDegree) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ), 2 ≤ M → ∀ A ⊆ Icc 1 M,
    ∀ {ω : Type} (W : Finset ω) (U V : ω → Fin 4 → ℕ),
    (∀ w ∈ W, ∀ i, U w i ∈ A ∧ V w i ∈ A) →
    (∀ w ∈ W, U w 0 = U w 1 ∧ V w 0 = V w 1) →
    (∀ w ∈ W, U w 3 ≠ V w 3) →
    (∀ w ∈ W, ∑ i, P.eval (U w i : ℤ) = ∑ i, P.eval (V w i : ℤ)) →
    (∀ x ∈ W, ∀ y ∈ W, U x = U y → V x = V y → x = y) →
    (W.card : ℝ) ≤ C * (M:ℝ)^s * (A.card : ℝ)^4 := by
  classical
  obtain ⟨C,hC,hbound⟩ := offdiag_bound P hd hs
  refine ⟨C,hC,?_⟩
  intro M hM A hA ω W U V ha hr hn he hi
  let f (n : ℕ) := P.eval (n:ℤ)
  let off := (A ×ˢ A).filter (fun p => p.1 ≠ p.2)
  let F := (A ×ˢ A) ×ˢ (A ×ˢ A)
  let code (w : ω) := ((U w 0,V w 0),(U w 2,V w 2))
  let residual (z : (ℕ×ℕ)×(ℕ×ℕ)) := 2*(f z.1.2-f z.1.1) + f z.2.2-f z.2.1
  let fiber (z : (ℕ×ℕ)×(ℕ×ℕ)) := off.filter (fun p => f p.1 - f p.2 = residual z)
  let enc (w : ω) : Σ _ : (ℕ×ℕ)×(ℕ×ℕ), ℕ×ℕ := ⟨code w,U w 3,V w 3⟩
  have hcard : W.card ≤ (F.sigma fiber).card := by
    apply Finset.card_le_card_of_injOn enc
    · intro w hw
      apply mem_sigma.mpr
      refine ⟨mem_product.mpr ⟨mem_product.mpr (ha w hw 0),mem_product.mpr (ha w hw 2)⟩,
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr (ha w hw 3),hn w hw⟩,?_⟩⟩
      have r := hr w hw
      have e := he w hw
      simp only [Fin.sum_univ_four,← r.1,← r.2] at e
      change f (U w 3) - f (V w 3) = 2*(f (V w 0)-f (U w 0))+f (V w 2)-f (U w 2)
      unfold f
      omega
    · intro x hx y hy eq
      have c : code x = code y := congrArg (fun z => z.1) eq
      have v₀ : (U x 0,V x 0) = (U y 0,V y 0) := Prod.mk.inj c |>.1
      have v₂ : (U x 2,V x 2) = (U y 2,V y 2) := Prod.mk.inj c |>.2
      have v₃ : (U x 3,V x 3) = (U y 3,V y 3) := congrArg (fun z => z.2) eq
      have v₁ : (U x 1,V x 1) = (U y 1,V y 1) := by
        simpa only [← (hr x hx).1,← (hr x hx).2,← (hr y hy).1,← (hr y hy).2] using v₀
      have hv (j : Fin 4) : (U x j,V x j) = (U y j,V y j) := by
        fin_cases j <;> assumption
      exact hi x hx y hy (funext fun j => congrArg Prod.fst (hv j))
        (funext fun j => congrArg Prod.snd (hv j))
  calc
    (W.card : ℝ) ≤ ((F.sigma fiber).card : ℝ) := by exact_mod_cast hcard
    _ = ∑ z ∈ F, ((fiber z).card : ℝ) := by simp [Finset.card_sigma]
    _ ≤ ∑ _z ∈ F, C*(M:ℝ)^s := Finset.sum_le_sum (fun z _ => hbound M hM A hA (residual z))
    _ = C * (M:ℝ)^s * (A.card:ℝ)^4 := by simp [F]; ring

end SixthFiber

namespace SixthFiber
open Finset Polynomial

abbrev QuadRow := Fin 4 → ℕ
abbrev QuadPoint := QuadRow × QuadRow

def rowSupport (u : QuadRow) : Finset ℕ := univ.image u

theorem six_sizes {u v : QuadRow} (hsep : ∀ i j, u i ≠ v j)
    (hsize : (rowSupport u ∪ rowSupport v).card = 6) :
    ( (rowSupport u).card = 2 ∧ (rowSupport v).card = 4) ∨
    ( (rowSupport u).card = 3 ∧ (rowSupport v).card = 3) ∨
    ( (rowSupport u).card = 4 ∧ (rowSupport v).card = 2) := by
  have hcard (f : QuadRow) : (rowSupport f).card ≤ 4 := by
    simpa [rowSupport] using (Finset.card_image_le (s:=univ) (f:=f))
  have disj : Disjoint (rowSupport u) (rowSupport v) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hy
    exact hsep i j hj.symm
  rw [Finset.card_union_of_disjoint disj] at hsize
  have hu := hcard u
  have hv := hcard v
  omega

private abbrev PairPos := {p : Fin 4 × Fin 4 // p.1 < p.2}

private theorem duplicate {u : QuadRow} (hu : (rowSupport u).card ≤ 3) :
    ∃ p : PairPos, u p.val.1 = u p.val.2 := by
  have h : (univ.image u).card < (univ : Finset (Fin 4)).card := by
    simpa [rowSupport] using (show (rowSupport u).card < 4 by omega)
  obtain ⟨i,_,j,_,hij,h⟩ := Finset.exists_ne_map_eq_of_card_image_lt h
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact ⟨⟨(i,j),hlt⟩,h⟩
  · exact ⟨⟨(j,i),hlt⟩,h.symm⟩

private def arrangement (p : PairPos) : Equiv.Perm (Fin 4) :=
  let s := Equiv.swap (0 : Fin 4) p.val.1
  s.trans (Equiv.swap (s 1) p.val.2)

private theorem arrangement_pos (p : PairPos) :
    arrangement p 0 = p.val.1 ∧ arrangement p 1 = p.val.2 := by
  let s := Equiv.swap (0 : Fin 4) p.val.1
  have hs : s 0 = p.val.1 := Equiv.swap_apply_left _ _
  have hn : s 1 ≠ p.val.1 := by
    rw [← hs]
    exact fun e => (by decide : (1 : Fin 4) ≠ 0) (s.injective e)
  refine ⟨?_, Equiv.swap_apply_left _ _⟩
  change Equiv.swap (s 1) p.val.2 (s 0) = _
  rw [hs,Equiv.swap_apply_of_ne_of_ne hn.symm p.property.ne]

private abbrev Choice := PairPos × PairPos

theorem repeated_positions_bound (P : Polynomial ℤ) (hd : 4 ≤ P.natDegree)
    {s : ℝ} (hs : 0<s) :
    ∃ C : ℝ, 0<C ∧ ∀ M : ℕ, 2≤M → ∀ A ⊆ Icc 1 M, ∀ W : Finset QuadPoint,
       (∀ w ∈ W, ∀ i, w.1 i ∈ A ∧ w.2 i ∈ A) →
       (∀ w ∈ W, (rowSupport w.1).card ≤ 3 ∧ (rowSupport w.2).card ≤ 3) →
       (∀ w ∈ W, ∀ i j, w.1 i ≠ w.2 j) →
       (∀ w ∈ W, ∑ i, P.eval (w.1 i : ℤ) = ∑ i, P.eval (w.2 i : ℤ)) →
       (W.card : ℝ) ≤ C*(M:ℝ)^s*(A.card:ℝ)^4 := by
  classical
  obtain ⟨K,hK,known⟩ := repeated_value_slice P hd hs
  refine ⟨36*K, by positivity, ?_⟩
  intro M hM A hA W ha hr hdj he
  let part (c : Choice) := W.filter fun w =>
    w.1 c.1.val.1 = w.1 c.1.val.2 ∧ w.2 c.2.val.1 = w.2 c.2.val.2
  have hpart (c : Choice) : ((part c).card : ℝ) ≤ K*(M:ℝ)^s*(A.card:ℝ)^4 := by
    let l := arrangement c.1
    let r := arrangement c.2
    have hw {w : QuadPoint} (hm : w ∈ part c) : w ∈ W := (mem_filter.mp hm).1
    apply known M hM A hA (part c) (fun w i => w.1 (l i)) (fun w i => w.2 (r i))
    · exact fun w hm i => ⟨(ha w (hw hm) (l i)).1,(ha w (hw hm) (r i)).2⟩
    · intro w hm
      obtain ⟨hl0,hl1⟩ := arrangement_pos c.1
      obtain ⟨hr0,hr1⟩ := arrangement_pos c.2
      simpa only [l,r,hl0,hl1,hr0,hr1] using (mem_filter.mp hm).2
    · exact fun w hm => hdj w (hw hm) (l 3) (r 3)
    · intro w hm
      exact (Equiv.sum_comp l (fun i => P.eval (w.1 i : ℤ))).trans
        ((he w (hw hm)).trans (Equiv.sum_comp r (fun i => P.eval (w.2 i : ℤ))).symm)
    · intro x _ y _ h₁ h₂
      apply Prod.ext
      · funext i
        simpa using congrFun h₁ (l.symm i)
      · funext i
        simpa using congrFun h₂ (r.symm i)
  have cover : W ⊆ univ.biUnion part := by
    intro w hm
    obtain ⟨p,hp⟩ := duplicate (hr w hm).1
    obtain ⟨q,hq⟩ := duplicate (hr w hm).2
    exact mem_biUnion.mpr ⟨(p,q),mem_univ _,mem_filter.mpr ⟨hm,hp,hq⟩⟩
  have hcount : Fintype.card Choice = 36 := by decide
  calc
    (W.card : ℝ) ≤ (∑ c : Choice, (part c).card : ℕ) := by
      exact_mod_cast ((card_le_card cover).trans card_biUnion_le)
    _ = ∑ c : Choice, ((part c).card : ℝ) := by push_cast; rfl
    _ ≤ ∑ _c : Choice, K*(M:ℝ)^s*(A.card:ℝ)^4 := sum_le_sum (fun c _ => hpart c)
    _ = (36*K)*(M:ℝ)^s*(A.card:ℝ)^4 := by simp [hcount]; ring

end SixthFiber

namespace SixthFiber
open Finset Polynomial

private theorem two_labels (f : Fin 4 → ℕ) (h : (univ.image f).card ≤ 2) :
    ∃ k, ∀ i, f i = f 0 ∨ f i = f k := by
  classical
  by_cases hall : ∀ i, f i = f 0
  · exact ⟨0, fun i => Or.inl (hall i)⟩
  push_neg at hall
  obtain ⟨k,hk⟩ := hall
  refine ⟨k,fun i => ?_⟩
  by_contra! hi
  have hm (j : Fin 4) : f j ∈ univ.image f := mem_image_of_mem f (mem_univ _)
  have h3 := two_lt_card_iff.mpr ⟨f 0,f k,f i,hm 0,hm k,hm i,hk.symm,hi.1.symm,hi.2.symm⟩
  omega

/-- Quadruple collisions with at most two distinct coordinates in the first row. -/
theorem small_side_bound (P : Polynomial ℤ) (hd : 4 ≤ P.natDegree) {s : ℝ} (hs : 0<s) :
    ∃ C : ℝ, 0<C ∧ ∀ (M : ℕ), 2≤M → ∀ A ⊆ Icc 1 M,
      ∀ {ω : Type} (W : Finset ω) (U V : ω → Fin 4 → ℕ),
      (∀ w ∈ W, ∀ i, U w i ∈ A ∧ V w i ∈ A) →
      (∀ w ∈ W, (univ.image (U w)).card ≤ 2) →
      (∀ w ∈ W, ∑ i, P.eval (U w i : ℤ) = ∑ i, P.eval (V w i : ℤ)) →
      (∀ x ∈ W, ∀ y ∈ W, U x=U y → V x=V y → x=y) →
      (W.card : ℝ) ≤ C*(M:ℝ)^s*(A.card:ℝ)^4 := by
  classical
  obtain ⟨C,hC,hfour⟩ := four_term_target P (by omega) hs
  refine ⟨16*C,by positivity,?_⟩
  intro M hM A hA ω W U V ha hu heq hinj
  let decode (c : (ℕ×ℕ) × (Fin 4 → Bool)) (i : Fin 4) := if c.2 i then c.1.1 else c.1.2
  let palette := (A ×ˢ A) ×ˢ (univ : Finset (Fin 4 → Bool))
  let keys := palette.image decode
  have keysSize : keys.card ≤ A.card^2*16 := by
    calc
      keys.card ≤ palette.card := card_image_le
      _ = _ := by simp [palette,card_product,pow_two]
  have keymem (w : ↥W) : U w ∈ keys := by
    obtain ⟨k,hk⟩ := two_labels (U w) (hu w w.property)
    let b (i : Fin 4) := decide (U w i = U w 0)
    refine mem_image.mpr ⟨((U w 0,U w k), b),?_,?_⟩
    · exact mem_product.mpr ⟨mem_product.mpr ⟨(ha w w.property 0).1,(ha w w.property k).1⟩,mem_univ _⟩
    · funext i
      by_cases et : U w i = U w 0
      · simp [decode,b,et]
      · simpa [decode,b,et] using ((hk i).resolve_left et).symm
  let rep (w : ↥W) (j : Fin 4) : ↥A := ⟨V w j,(ha w w.property j).2⟩
  let pair (w : ↥W) : (Fin 2 → ↥A) × (Fin 2 → ↥A) :=
    (![rep w 0,rep w 1], ![rep w 2,rep w 3])
  let total (u : Fin 4 → ℕ) := ∑ i, P.eval (u i : ℤ)
  let E (v : Fin 2 → ↥A) : ℤ := ∑ i, P.eval (v i : ℤ)
  let fiber (u : Fin 4 → ℕ) := (univ : Finset ((Fin 2 → ↥A) × (Fin 2 → ↥A))).filter
    (fun p => E p.1 + E p.2 = total u)
  let enc (w : ↥W) : Σ _ : Fin 4 → ℕ, (Fin 2 → ↥A) × (Fin 2 → ↥A) := ⟨U w,pair w⟩
  have inj : Function.Injective enc := by
    intro x y e
    apply Subtype.ext
    apply hinj x x.property y y.property (congrArg Sigma.fst e)
    funext i
    fin_cases i
    · exact congrArg (fun z => ((z.2.1 0 : ↥A) : ℕ)) e
    · exact congrArg (fun z => ((z.2.1 1 : ↥A) : ℕ)) e
    · exact congrArg (fun z => ((z.2.2 0 : ↥A) : ℕ)) e
    · exact congrArg (fun z => ((z.2.2 1 : ↥A) : ℕ)) e
  have count : W.card ≤ ∑ u ∈ keys, (fiber u).card := by
    rw [←card_sigma]
    have h := card_le_card_of_injOn (s:=univ) (t:=keys.sigma fiber) enc (by
      intro x _
      refine mem_sigma.mpr ⟨keymem x,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
      change E (pair x).1 + E (pair x).2 = total (U x)
      simpa [E,total,pair,rep,Fin.sum_univ_two,Fin.sum_univ_four,add_assoc] using (heq x x.property).symm)
      inj.injOn
    simpa using h
  have hf (u) : ((fiber u).card : ℝ) ≤ C*(M:ℝ)^s*(A.card:ℝ)^2 := hfour M hM A hA (total u)
  calc
    (W.card : ℝ) ≤ ∑ u ∈ keys, ((fiber u).card:ℝ) := by exact_mod_cast count
    _ ≤ ∑ _u ∈ keys, C*(M:ℝ)^s*(A.card:ℝ)^2 := sum_le_sum fun u _ => hf u
    _ = (keys.card : ℝ)*(C*(M:ℝ)^s*(A.card:ℝ)^2) := by simp
    _ ≤ ((A.card:ℝ)^2*16)*(C*(M:ℝ)^s*(A.card:ℝ)^2) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast keysSize) (by positivity)
    _ = (16*C)*(M:ℝ)^s*(A.card:ℝ)^4 := by ring

end SixthFiber

namespace SixthFiber
open Finset Polynomial

theorem six_support_bound (P : Polynomial ℤ) (hd : 4 ≤ P.natDegree) {s : ℝ} (hs : 0<s) :
    ∃ C : ℝ, 0<C ∧ ∀ M : ℕ, 2≤M → ∀ A ⊆ Icc 1 M, ∀ W : Finset QuadPoint,
      (∀ w ∈ W, ∀ i, w.1 i ∈ A ∧ w.2 i ∈ A) →
      (∀ w ∈ W, ∀ i j, w.1 i ≠ w.2 j) →
      (∀ w ∈ W, (rowSupport w.1 ∪ rowSupport w.2).card = 6) →
      (∀ w ∈ W, ∑ i, P.eval (w.1 i : ℤ) = ∑ i, P.eval (w.2 i : ℤ)) →
      (W.card : ℝ) ≤ C*(M:ℝ)^s*(A.card:ℝ)^4 := by
  classical
  obtain ⟨K,hK,small⟩ := small_side_bound P hd hs
  obtain ⟨J,hJ,both⟩ := repeated_positions_bound P hd hs
  refine ⟨K+K+J,by positivity,?_⟩
  intro M hM A hA W ha hdj hn he
  let L := W.filter (fun w => (rowSupport w.1).card ≤ 2)
  let R := W.filter (fun w => (rowSupport w.2).card ≤ 2)
  let B := W.filter (fun w => (rowSupport w.1).card ≤ 3 ∧ (rowSupport w.2).card ≤ 3)
  have l (w : QuadPoint) (h : w ∈ L) := (mem_filter.mp h).1
  have r (w : QuadPoint) (h : w ∈ R) := (mem_filter.mp h).1
  have b (w : QuadPoint) (h : w ∈ B) := (mem_filter.mp h).1
  have eL := small M hM A hA L Prod.fst Prod.snd (fun w hw => ha w (l w hw))
    (fun _ hw => (mem_filter.mp hw).2) (fun w hw => he w (l w hw))
    (fun _ _ _ _ h₁ h₂ => Prod.ext h₁ h₂)
  have eR := small M hM A hA R Prod.snd Prod.fst
    (fun w hw i => ⟨(ha w (r w hw) i).2,(ha w (r w hw) i).1⟩)
    (fun _ hw => (mem_filter.mp hw).2) (fun w hw => (he w (r w hw)).symm)
    (fun _ _ _ _ h₁ h₂ => Prod.ext h₂ h₁)
  have eB := both M hM A hA B (fun w hw => ha w (b w hw))
    (fun _ hw => (mem_filter.mp hw).2) (fun w hw => hdj w (b w hw)) (fun w hw => he w (b w hw))
  have cover : W ⊆ (L ∪ R) ∪ B := by
    intro w hw
    rcases six_sizes (hdj w hw) (hn w hw) with hl | hb | hr
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hw,hl.1.le⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨hw,hb.1.le,hb.2.le⟩)
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hw,hr.2.le⟩))
  have htotal : W.card ≤ L.card+R.card+B.card :=
    (card_le_card cover).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
  calc
    (W.card : ℝ) ≤ (L.card:ℝ)+(R.card:ℝ)+(B.card:ℝ) := by exact_mod_cast htotal
    _ ≤ K*(M:ℝ)^s*(A.card:ℝ)^4 + K*(M:ℝ)^s*(A.card:ℝ)^4
        + J*(M:ℝ)^s*(A.card:ℝ)^4 := add_le_add (add_le_add eL eR) eB
    _ = (K+K+J)*(M:ℝ)^s*(A.card:ℝ)^4 := by ring

def sixSupportFamily (P : Polynomial ℤ) (A : Finset ℕ) : Finset QuadPoint :=
  let rows := Fintype.piFinset (fun _ : Fin 4 => A)
  (rows ×ˢ rows).filter fun w =>
    (∑ i, P.eval (w.1 i : ℤ) = ∑ i, P.eval (w.2 i : ℤ)) ∧
    (∀ i j, w.1 i ≠ w.2 j) ∧ (rowSupport w.1 ∪ rowSupport w.2).card = 6

/-- Uniform bound for exactly six distinct inputs. Any further exclusions can be imposed
by monotonicity of cardinality. -/
theorem six_support_energy (P : Polynomial ℤ) (hd : 4 ≤ P.natDegree) {s : ℝ} (hs : 0<s) :
    ∃ C : ℝ, 0<C ∧ ∀ M : ℕ, 2≤M → ∀ A ⊆ Icc 1 M,
      ((sixSupportFamily P A).card:ℝ) ≤ C*(M:ℝ)^s*(A.card:ℝ)^4 := by
  obtain ⟨C,hC,h⟩ := six_support_bound P hd hs
  refine ⟨C,hC,?_⟩
  intro M hM A hA
  apply h M hM A hA
  · intro w hw i
    obtain ⟨hl,hr⟩ := mem_product.mp (mem_filter.mp hw).1
    exact ⟨Fintype.mem_piFinset.mp hl i,Fintype.mem_piFinset.mp hr i⟩
  · exact fun _ hw => (mem_filter.mp hw).2.2.1
  · exact fun _ hw => (mem_filter.mp hw).2.2.2
  · exact fun _ hw => (mem_filter.mp hw).2.1

end SixthFiber

namespace SixthFiber
open Finset Polynomial

theorem exactly_six :
∀ (P : Polynomial ℤ), 4 ≤ P.natDegree → ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
        let Q : Finset (Fin 4 → ℕ) := Fintype.piFinset fun _ => A
        let s (u : Fin 4 → ℕ) : ℤ := ∑ i : Fin 4, P.eval (u i : ℤ)
        let E := (Q.product Q).filter fun w =>
          s w.1 = s w.2 ∧ ∀ ij : Fin 4 × Fin 4, w.1 ij.1 ≠ w.2 ij.2
        let supportSize (w : (Fin 4 → ℕ) × (Fin 4 → ℕ)) :=
          (Finset.image w.1 Finset.univ ∪ Finset.image w.2 Finset.univ).card
        (((E.filter fun w => supportSize w = 6).card : ℕ) : ℝ) ≤
          C * (M : ℝ)^ε * (A.card : ℝ)^4 := by
  intro P hd ε hε
  obtain ⟨C,hC,h⟩ := six_support_bound P hd hε
  refine ⟨C,hC,?_⟩
  intro M hM A hA Q s E size
  apply h M hM A hA
  · intro w hw i
    obtain ⟨hu,hv⟩ := mem_product.mp (mem_filter.mp (mem_filter.mp hw).1).1
    exact ⟨Fintype.mem_piFinset.mp hu i, Fintype.mem_piFinset.mp hv i⟩
  · exact fun _ hw i j => (mem_filter.mp (mem_filter.mp hw).1).2.2 (i,j)
  · exact fun _ hw => (mem_filter.mp hw).2
  · exact fun _ hw => (mem_filter.mp (mem_filter.mp hw).1).2.1

end SixthFiber

theorem Conjectures.Cuts.Task7ba5aafb2505ff0c18ff047d : (∀ (x1 : Polynomial ℤ),   (4 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   have x10 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (x10 : Fin (4 : ℕ)) => x8;                   let x11 : (Fin (4 : ℕ) → ℕ) → ℤ := fun (x11 : Fin (4 : ℕ) → ℕ) => ∑ x12 : Fin (4 : ℕ), Polynomial.eval (↑(x11 x12) : ℤ) x1;                   have x12 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x12 ∈ x10.product x10 | x11 x12.1 = x11 x12.2 ∧ ∀ (x13 : Fin (4 : ℕ) × Fin (4 : ℕ)), x12.1 x13.1 ≠ x12.2 x13.2};                   have x13 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ) → ℕ := fun (x13 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) => (Finset.image x13.1 Finset.univ ∪ Finset.image x13.2 Finset.univ).card;                   (↑{x14 ∈ x12 | x13 x14 = (6 : ℕ)}.card : ℝ) ≤ x5 * (↑x6 : ℝ) ^ x3 * (↑x8.card : ℝ) ^ (4 : ℕ)) :=
  SixthFiber.exactly_six
