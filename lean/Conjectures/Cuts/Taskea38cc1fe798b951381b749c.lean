import Mathlib
import Conjectures.Cuts.Taskf7c18a375028fb1ff2783f5b

-- The pair count, difference fibers, and divisor estimate use 七日's proof
-- in commit 3327891e2958805a1d8787c18328d807f74fc61d, PR 4392.

noncomputable section

open Finset

private abbrev Heads (A : Finset ℕ) := (Fin 2 → ↥A) × (Fin 2 → ↥A)

private abbrev elementaryMatch (a b c d : ℕ) : Prop :=
  a + b = c + d ∨ a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2 ∨ a * b = c * d ∨
    ((a : ℤ) - b) ^ 2 = ((c : ℤ) - d) ^ 2

private abbrev fullMatch (P : Polynomial ℤ) (a b c d : ℕ) : Prop :=
  a + b = c + d ∨ a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2 ∨ a * b = c * d ∨
    ((a : ℤ) - b) ^ 2 = ((c : ℤ) - d) ^ 2 ∨
    P.eval (a : ℤ) + P.eval (b : ℤ) = P.eval (c : ℤ) + P.eval (d : ℤ)

private def tripleValue (P : Polynomial ℤ) (u : Fin 3 → ℕ) : ℤ :=
  ∑ i, P.eval (u i : ℤ)

private def headGap (P : Polynomial ℤ) {A : Finset ℕ} (z : Heads A) : ℤ :=
  P.eval ((z.1 0).val : ℤ) + P.eval ((z.1 1).val : ℤ) -
    (P.eval ((z.2 0).val : ℤ) + P.eval ((z.2 1).val : ℤ))

private abbrev matchesHead {A : Finset ℕ} (z : Heads A) : Prop :=
  elementaryMatch (z.1 0).val (z.1 1).val (z.2 0).val (z.2 1).val

private def matchingHeads (P : Polynomial ℤ) (A : Finset ℕ) : Finset (Heads A) :=
  univ.filter fun z => matchesHead z ∨ headGap P z = 0

private def tailPairs (P : Polynomial ℤ) (A : Finset ℕ) (D : ℤ) : Finset (↥A × ↥A) :=
  univ.filter fun z => P.eval (z.2.val : ℤ) - P.eval (z.1.val : ℤ) = D


private abbrev TriplePair := (Fin 3 → ℕ) × (Fin 3 → ℕ)

private def tripleSupport (A : Finset ℕ) : Finset TriplePair :=
  let W := Fintype.piFinset (fun _ : Fin 3 => A)
  W.product W

private def fixedHeadCollisions (P : Polynomial ℤ) (A : Finset ℕ) : Finset TriplePair :=
  (tripleSupport A).filter fun z =>
    tripleValue P z.1 = tripleValue P z.2 ∧
      fullMatch P (z.1 0) (z.1 1) (z.2 0) (z.2 1)

private abbrev hasMatchingPositions (P : Polynomial ℤ) (z : TriplePair) : Prop :=
  tripleValue P z.1 = tripleValue P z.2 ∧ ∃ (ij kl : Fin 3 × Fin 3),
    ij.1 ≠ ij.2 ∧ kl.1 ≠ kl.2 ∧ fullMatch P (z.1 ij.1) (z.1 ij.2) (z.2 kl.1) (z.2 kl.2)

private def permutedHeadCollisions (P : Polynomial ℤ) (A : Finset ℕ) : Finset TriplePair :=
  (tripleSupport A).filter (hasMatchingPositions P)

private theorem mem_permutedHeadCollisions (P : Polynomial ℤ) (A : Finset ℕ) (z : TriplePair) :
    z ∈ permutedHeadCollisions P A ↔ z ∈ tripleSupport A ∧ hasMatchingPositions P z :=
  mem_filter (p := hasMatchingPositions P) (s := tripleSupport A) (a := z)

-- After fixing the head pairs, their polynomial gap determines the tail fiber.
private theorem fixed_card_le_sigma (P : Polynomial ℤ) (A : Finset ℕ) :
    (fixedHeadCollisions P A).card ≤
      ((matchingHeads P A).sigma fun h => tailPairs P A (headGap P h)).card := by
  classical
  let F := fixedHeadCollisions P A
  change F.card ≤ _
  have memA (z : ↥F) : (∀ i, z.val.1 i ∈ A) ∧ (∀ i, z.val.2 i ∈ A) := by
    have hh := mem_product.mp (mem_filter.mp z.property).1
    exact ⟨Fintype.mem_piFinset.mp hh.1, Fintype.mem_piFinset.mp hh.2⟩
  let left (z : ↥F) (i : Fin 3) : ↥A := ⟨z.val.1 i, (memA z).1 i⟩
  let right (z : ↥F) (i : Fin 3) : ↥A := ⟨z.val.2 i, (memA z).2 i⟩
  let pack (z : ↥F) : Σ _ : Heads A, ↥A × ↥A :=
    ⟨(fun i => left z i.castSucc, fun i => right z i.castSucc), (left z 2, right z 2)⟩
  rw [← card_attach (s := F)]
  refine card_le_card_of_injOn pack (fun z _ => ?_) (fun z _ z' _ h => ?_)
  · have hz := (mem_filter.mp z.property).2
    apply mem_sigma.mpr
    constructor
    · apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      have hr := hz.2
      change fullMatch P (z.val.1 0) (z.val.1 1) (z.val.2 0) (z.val.2 1) at hr
      change elementaryMatch (z.val.1 0) (z.val.1 1) (z.val.2 0) (z.val.2 1) ∨
        P.eval (z.val.1 0 : ℤ) + P.eval (z.val.1 1 : ℤ) -
          (P.eval (z.val.2 0 : ℤ) + P.eval (z.val.2 1 : ℤ)) = 0
      simp only [sub_eq_zero, elementaryMatch, fullMatch] at hr ⊢
      tauto
    · refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      have he := hz.1
      simp only [tripleValue, Fin.sum_univ_three] at he
      change P.eval (z.val.2 2 : ℤ) - P.eval (z.val.1 2 : ℤ) =
        P.eval (z.val.1 0 : ℤ) + P.eval (z.val.1 1 : ℤ) -
          (P.eval (z.val.2 0 : ℤ) + P.eval (z.val.2 1 : ℤ))
      linarith only [he]
  · apply Subtype.ext
    apply Prod.ext
    · funext i
      fin_cases i
      · exact congrArg (fun x : Σ _ : Heads A, ↥A × ↥A => (x.1.1 0).val) h
      · exact congrArg (fun x : Σ _ : Heads A, ↥A × ↥A => (x.1.1 1).val) h
      · exact congrArg (fun x : Σ _ : Heads A, ↥A × ↥A => x.2.1.val) h
    · funext i
      fin_cases i
      · exact congrArg (fun x : Σ _ : Heads A, ↥A × ↥A => (x.1.2 0).val) h
      · exact congrArg (fun x : Σ _ : Heads A, ↥A × ↥A => (x.1.2 1).val) h
      · exact congrArg (fun x : Σ _ : Heads A, ↥A × ↥A => x.2.2.val) h

private theorem sigmaBudget (P : Polynomial ℤ) (A : Finset ℕ) (C K R : ℝ)
    (hKR : 0 ≤ K * R)
    (hPair : (((univ : Finset (Heads A)).filter (fun h =>
      (∑ i, P.eval ((h.1 i).val : ℤ)) = ∑ i, P.eval ((h.2 i).val : ℤ))).card : ℝ) ≤
      C * R * (A.card : ℝ) ^ 2)
    (hElementary : (((univ : Finset (Heads A)).filter matchesHead).card : ℝ) ≤
      5 * (A.card : ℝ) ^ 3)
    (hZero : ((tailPairs P A 0).card : ℝ) ≤ (P.natDegree : ℝ) * A.card)
    (hNonzero : ∀ h : Heads A, headGap P h ≠ 0 →
      ((tailPairs P A (headGap P h)).card : ℝ) ≤ K * R) :
    (((matchingHeads P A).sigma fun h => tailPairs P A (headGap P h)).card : ℝ) ≤
      (C * (P.natDegree : ℝ) + 5 * K) * R * (A.card : ℝ) ^ 3 := by
  classical
  let H := matchingHeads P A
  let g (h : Heads A) : ℝ := (tailPairs P A (headGap P h)).card
  let Z := H.filter fun h => headGap P h = 0
  let U := H.filter fun h => headGap P h ≠ 0
  have hZsub : Z ⊆ ((univ : Finset (Heads A)).filter fun h =>
      (∑ i, P.eval ((h.1 i).val : ℤ)) = ∑ i, P.eval ((h.2 i).val : ℤ)) := by
    intro h hh
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have hGap : headGap P h = 0 := (mem_filter.mp hh).2
    simpa only [Fin.sum_univ_two] using sub_eq_zero.mp hGap
  have hUsub : U ⊆ (univ : Finset (Heads A)).filter matchesHead := by
    intro h hh
    obtain ⟨hh, hne⟩ := mem_filter.mp hh
    have hm : matchesHead h ∨ headGap P h = 0 := (mem_filter.mp hh).2
    exact mem_filter.mpr ⟨mem_univ _, hm.resolve_right hne⟩
  have hZcard : (Z.card : ℝ) ≤ C * R * (A.card : ℝ) ^ 2 :=
    (Nat.cast_le.mpr (card_le_card hZsub)).trans hPair
  have hUcard : (U.card : ℝ) ≤ 5 * (A.card : ℝ) ^ 3 :=
    (Nat.cast_le.mpr (card_le_card hUsub)).trans hElementary
  have hZcost : (∑ h ∈ Z, g h) ≤ (Z.card : ℝ) * ((P.natDegree : ℝ) * A.card) := by
    calc
      _ ≤ ∑ _h ∈ Z, (P.natDegree : ℝ) * A.card := by
        apply sum_le_sum
        intro h hh
        have hGap : headGap P h = 0 := (mem_filter.mp hh).2
        simpa only [g, hGap] using hZero
      _ = _ := by simp
  have hUcost : (∑ h ∈ U, g h) ≤ (U.card : ℝ) * (K * R) := by
    calc
      _ ≤ ∑ _h ∈ U, K * R := sum_le_sum fun h hh => hNonzero h (mem_filter.mp hh).2
      _ = _ := by simp
  calc
    _ = ∑ h ∈ H, g h := by simp [H, g, card_sigma]
    _ = (∑ h ∈ Z, g h) + (∑ h ∈ U, g h) :=
      (sum_filter_add_sum_filter_not H (fun h => headGap P h = 0) g).symm
    _ ≤ (Z.card : ℝ) * ((P.natDegree : ℝ) * A.card) + (U.card : ℝ) * (K * R) := by
      exact add_le_add hZcost hUcost
    _ ≤ (C * R * (A.card : ℝ) ^ 2) * ((P.natDegree : ℝ) * A.card) +
        (5 * (A.card : ℝ) ^ 3) * (K * R) := by
      exact add_le_add (mul_le_mul_of_nonneg_right hZcard (by positivity))
        (mul_le_mul_of_nonneg_right hUcard hKR)
    _ = _ := by ring


-- Split the distance equality by sign. Each case fixes the fourth head value.
private theorem elementaryHeadCount (A : Finset ℕ) (hpos : ∀ c ∈ A, 0 < c) :
    (((univ : Finset (Heads A)).filter matchesHead).card) ≤ 5 * A.card ^ 3 := by
  classical
  let U := (univ : Finset (Heads A))
  let H (r : ℕ → ℕ → ℕ → ℕ → Prop) :=
    U.filter (fun z => r (z.1 0) (z.1 1) (z.2 0) (z.2 1))
  have count (r : ℕ → ℕ → ℕ → ℕ → Prop)
      (unique : ∀ a b c d e, c ∈ A → r a b c d → r a b c e → d = e) :
      (H r).card ≤ A.card ^ 3 := by
    let f : Heads A → (↥A × ↥A × ↥A) := fun z => (z.1 0, z.1 1, z.2 0)
    have hf : Set.InjOn f ↑(H r) := by
      intro x hx y hy hxy
      have ha : x.1 0 = y.1 0 := congrArg Prod.fst hxy
      have hb : x.1 1 = y.1 1 := congrArg (fun p => p.2.1) hxy
      have hc : x.2 0 = y.2 0 := congrArg (fun p => p.2.2) hxy
      have hx' := (mem_filter.mp hx).2
      have hy' := (mem_filter.mp hy).2
      rw [← ha, ← hb, ← hc] at hy'
      have hd : x.2 1 = y.2 1 := Subtype.ext (unique _ _ _ _ _ (x.2 0).property hx' hy')
      exact Prod.ext (funext (Fin.forall_fin_two.mpr ⟨ha, hb⟩))
        (funext (Fin.forall_fin_two.mpr ⟨hc, hd⟩))
    calc
      (H r).card ≤ (univ : Finset (↥A × ↥A × ↥A)).card :=
        card_le_card_of_injOn f (by simp) hf
      _ = A.card ^ 3 := by simp [pow_succ, Nat.mul_assoc]
  have union (r s : ℕ → ℕ → ℕ → ℕ → Prop) :
      (H (fun a b c d => r a b c d ∨ s a b c d)).card ≤ (H r).card + (H s).card := by
    simp only [H, filter_or]
    exact card_union_le _ _
  let r₁ (a b c d : ℕ) := a + b = c + d
  let r₂ (a b c d : ℕ) := a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2
  let r₃ (a b c d : ℕ) := a * b = c * d
  let r₄ (a b c d : ℕ) := (a : ℤ) - b = (c : ℤ) - d
  let r₅ (a b c d : ℕ) := (a : ℤ) - b = -((c : ℤ) - d)
  have h₁ := count r₁ (fun _ _ _ _ _ _ hd he => by dsimp [r₁] at hd he; omega)
  have h₂ := count r₂ (fun _ _ _ d e _ hd he => by
    dsimp [r₂] at hd he
    exact (Nat.pow_left_inj (by decide : (2 : ℕ) ≠ 0)).mp (show d ^ 2 = e ^ 2 by omega))
  have h₃ := count r₃ (fun _ _ c _ _ hc hd he => by
    dsimp [r₃] at hd he
    exact Nat.eq_of_mul_eq_mul_left (hpos c hc) (hd.symm.trans he))
  have h₄ := count r₄ (fun _ _ _ _ _ _ hd he => by dsimp [r₄] at hd he; omega)
  have h₅ := count r₅ (fun _ _ _ _ _ _ hd he => by dsimp [r₅] at hd he; omega)
  have hcases : elementaryMatch = (fun a b c d =>
      r₁ a b c d ∨ r₂ a b c d ∨ r₃ a b c d ∨ r₄ a b c d ∨ r₅ a b c d) := by
    funext a b c d
    exact propext (by simp only [elementaryMatch, r₁, r₂, r₃, r₄, r₅, sq_eq_sq_iff_eq_or_eq_neg])
  have heq : ((univ : Finset (Heads A)).filter matchesHead) = H elementaryMatch := by
    ext z
    simp only [H, U, mem_filter, mem_univ, true_and, matchesHead]
  rw [heq, hcases]
  have u₄ := union r₄ r₅
  have u₃ := union r₃ (fun a b c d => r₄ a b c d ∨ r₅ a b c d)
  have u₂ := union r₂ (fun a b c d => r₃ a b c d ∨ r₄ a b c d ∨ r₅ a b c d)
  have u₁ := union r₁ (fun a b c d => r₂ a b c d ∨ r₃ a b c d ∨ r₄ a b c d ∨ r₅ a b c d)
  omega


open GoldbachPolynomialDifference GoldbachPolynomialMagnitude GoldbachPolyCollision

private theorem tailPairs_le (P : Polynomial ℤ) (A : Finset ℕ) (D : ℤ) :
    (tailPairs P A D).card ≤ (differencePairs P (liftSupport A) D).card := by
  let f : ↥A × ↥A → ℤ × ℤ := fun z => (z.1.val, z.2.val)
  have hinj : Function.Injective (fun z : ↥A => (z.val : ℤ)) := fun _ _ h =>
    Subtype.ext (Int.ofNat.inj h)
  apply card_le_card_of_injOn f
  · intro z hz
    exact mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_liftSupport.mpr ⟨_, z.1.property, rfl⟩,
       mem_liftSupport.mpr ⟨_, z.2.property, rfl⟩⟩, (mem_filter.mp hz).2⟩
  · intro u _ v _ h
    exact Prod.ext (hinj (congrArg Prod.fst h)) (hinj (congrArg Prod.snd h))

private theorem tailPairs_zero_bound (P : Polynomial ℤ) (hP : 0 < P.natDegree)
    (A : Finset ℕ) :
    (tailPairs P A 0).card ≤ P.natDegree * A.card := by
  have h := (tailPairs_le P A 0).trans (differencePairs_zero_le P (liftSupport A) hP)
  simpa only [liftSupport_card, Nat.mul_comm] using h

private theorem tailPairs_nonzero_bound (P : Polynomial ℤ) (hP : 4 ≤ P.natDegree)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ M : ℕ, 3 ≤ M → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 M →
      ∀ h : Heads A, headGap P h ≠ 0 →
        ((tailPairs P A (headGap P h)).card : ℝ) ≤ K * (M : ℝ) ^ ε := by
  have hDegree : 0 < (P.natDegree : ℝ) := by exact_mod_cast (show 0 < P.natDegree by omega)
  have hCoeff := coefficientBound_pos P
  let δ := ε / (P.natDegree : ℝ)
  have hδ : 0 < δ := div_pos hε hDegree
  obtain ⟨C, hC, hdiv⟩ := GoldbachPolynomialDivisors.divisor_bound hδ
  refine ⟨2 * (P.natDegree : ℝ) * C * (2 * coefficientBound P) ^ δ, by positivity, ?_⟩
  intro M hM A hA h hD
  let a := h.1 0
  let b := h.1 1
  let c := h.2 0
  let d := h.2 1
  let D := headGap P h
  change D ≠ 0 at hD
  change ((tailPairs P A D).card : ℝ) ≤ _
  have hmax (j : ↥A) : j.val ≤ M := (mem_Icc.mp (hA j.property)).2
  have hmA (j k : ↥A) :
      ((P.eval (j.val : ℤ) - P.eval (k.val : ℤ)).natAbs : ℝ) ≤
        coefficientBound P * (M : ℝ) ^ P.natDegree :=
    natAbs_eval_sub_le P M j.val k.val (by omega) (hmax j) (hmax k)
  have hSplit : D = (P.eval (a.val : ℤ) - P.eval (c.val : ℤ)) +
      (P.eval (b.val : ℤ) - P.eval (d.val : ℤ)) := by
    dsimp only [D, headGap, a, b, c, d]
    ring
  have hMag : (D.natAbs : ℝ) ≤ (2 * coefficientBound P) * (M : ℝ) ^ P.natDegree := by
    calc
      _ ≤ ((P.eval (a.val : ℤ) - P.eval (c.val : ℤ)).natAbs : ℝ) +
          ((P.eval (b.val : ℤ) - P.eval (d.val : ℤ)).natAbs : ℝ) := by
        exact_mod_cast (hSplit ▸ Int.natAbs_add_le
          (P.eval (a.val : ℤ) - P.eval (c.val : ℤ))
          (P.eval (b.val : ℤ) - P.eval (d.val : ℤ)))
      _ ≤ _ := by
        rw [two_mul, add_mul]
        exact add_le_add (hmA a c) (hmA b d)
  have hPower : (D.natAbs : ℝ) ^ δ ≤ (2 * coefficientBound P) ^ δ * (M : ℝ) ^ ε := by
    calc
      _ ≤ ((2 * coefficientBound P) * (M : ℝ) ^ P.natDegree) ^ δ :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hMag hδ.le
      _ = _ := by
        rw [Real.mul_rpow (by positivity) (by positivity)]
        congr 1
        rw [← Real.rpow_natCast_mul (by positivity)]
        congr 1
        dsimp [δ]
        field_simp
  have hPairs : ((tailPairs P A D).card : ℝ) ≤
      2 * (P.natDegree : ℝ) * (D.natAbs.divisors.card : ℝ) := by
    exact_mod_cast (tailPairs_le P A D).trans
      (differencePairs_card_le P (liftSupport A) D (by omega) hD)
  calc
    _ ≤ 2 * (P.natDegree : ℝ) * (D.natAbs.divisors.card : ℝ) := hPairs
    _ ≤ 2 * (P.natDegree : ℝ) * (C * (D.natAbs : ℝ) ^ δ) :=
      mul_le_mul_of_nonneg_left (hdiv D.natAbs (Int.natAbs_pos.mpr hD)) (by positivity)
    _ ≤ 2 * (P.natDegree : ℝ) * (C * ((2 * coefficientBound P) ^ δ * (M : ℝ) ^ ε)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPower hC.le) (by positivity)
    _ = _ := by ring


private theorem collision_head_perm (i j : Fin 3) (hij : i ≠ j) :
    ∃ σ : Equiv.Perm (Fin 3), σ 0 = i ∧ σ 1 = j := by
  let s := Equiv.swap (0 : Fin 3) i
  let k := s.symm j
  have hs : s 0 = i := Equiv.swap_apply_left _ _
  have hk : (0 : Fin 3) ≠ k := by
    intro h
    exact hij (hs.symm.trans ((congrArg s h).trans (s.apply_symm_apply j)))
  have h0 : Equiv.swap (1 : Fin 3) k 0 = 0 :=
    Equiv.swap_apply_of_ne_of_ne (by decide) hk
  refine ⟨(Equiv.swap (1 : Fin 3) k).trans s, ?_, ?_⟩
  · simpa only [Equiv.trans_apply, h0] using hs
  · simpa only [Equiv.trans_apply, Equiv.swap_apply_left] using s.apply_symm_apply j

-- Ordered slot choices are covered by the six permutations on each side.
private theorem collision_card_le_36_mul (P : Polynomial ℤ) (A : Finset ℕ) :
    (permutedHeadCollisions P A).card ≤ 36 * (fixedHeadCollisions P A).card := by
  classical
  let base := fixedHeadCollisions P A
  have hS (u : Fin 3 → ℕ) (σ : Equiv.Perm (Fin 3)) :
      tripleValue P (u ∘ σ) = tripleValue P u :=
    Equiv.sum_comp σ (fun i => P.eval (u i : ℤ))
  let blocks (στ : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)) :=
    (tripleSupport A).filter (fun uv => tripleValue P uv.1 = tripleValue P uv.2 ∧
      fullMatch P (uv.1 (στ.1 0)) (uv.1 (στ.1 1)) (uv.2 (στ.2 0)) (uv.2 (στ.2 1)))
  have block_le (στ : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)) :
      (blocks στ).card ≤ base.card := by
    refine card_le_card_of_injOn (fun uv => (uv.1 ∘ στ.1, uv.2 ∘ στ.2)) ?_ ?_
    · intro uv huv
      obtain ⟨hmem, hSuv, hR⟩ := mem_filter.mp huv
      obtain ⟨hu, hv⟩ := mem_product.mp hmem
      refine mem_filter.mpr ⟨mem_product.mpr ⟨?_, ?_⟩, ?_, hR⟩
      · exact Fintype.mem_piFinset.mpr (fun i => Fintype.mem_piFinset.mp hu (στ.1 i))
      · exact Fintype.mem_piFinset.mpr (fun i => Fintype.mem_piFinset.mp hv (στ.2 i))
      · simpa only [hS] using hSuv
    · intro uv _ uv' _ h
      apply Prod.ext
      · funext i
        obtain ⟨j, rfl⟩ := στ.1.surjective i
        exact congrFun (congrArg Prod.fst h) j
      · funext i
        obtain ⟨j, rfl⟩ := στ.2.surjective i
        exact congrFun (congrArg Prod.snd h) j
  have hcover : permutedHeadCollisions P A ⊆ univ.biUnion blocks := by
    intro uv huv
    obtain ⟨hmem, hSuv, ij, kl, hij, hkl, hR⟩ := mem_filter.mp huv
    obtain ⟨σ, hσ₀, hσ₁⟩ := collision_head_perm ij.1 ij.2 hij
    obtain ⟨τ, hτ₀, hτ₁⟩ := collision_head_perm kl.1 kl.2 hkl
    refine mem_biUnion.mpr ⟨(σ, τ), mem_univ _, ?_⟩
    apply mem_filter.mpr
    exact ⟨hmem, hSuv, by simpa only [hσ₀, hσ₁, hτ₀, hτ₁] using hR⟩
  have hn : (univ : Finset (Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3))).card = 36 := by
    norm_num [Fintype.card_perm]
  exact (card_le_card hcover).trans
    ((card_biUnion_le_card_mul _ _ _ (fun στ _ => block_le στ)).trans_eq
      (congrArg (fun n => n * base.card) hn))


set_option maxHeartbeats 500000 in
theorem Conjectures.Cuts.Taskea38cc1fe798b951381b749c : (∀ (x1 : Polynomial ℤ),   (4 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (3 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   have x10 : Finset (Fin (3 : ℕ) → ℕ) := Fintype.piFinset fun (x10 : Fin (3 : ℕ)) => x8;                   let x11 : (Fin (3 : ℕ) → ℕ) → ℤ := fun (x11 : Fin (3 : ℕ) → ℕ) => ∑ x12 : Fin (3 : ℕ), Polynomial.eval (↑(x11 x12) : ℤ) x1;                   (↑{x12 ∈ x10.product x10 | x11 x12.1 = x11 x12.2 ∧ ∃ (x13 : Fin (3 : ℕ) × Fin (3 : ℕ)) (x14 : Fin (3 : ℕ) × Fin (3 : ℕ)), x13.1 ≠ x13.2 ∧ x14.1 ≠ x14.2 ∧ (x12.1 x13.1 + x12.1 x13.2 = x12.2 x14.1 + x12.2 x14.2 ∨ x12.1 x13.1 ^ (2 : ℕ) + x12.1 x13.2 ^ (2 : ℕ) = x12.2 x14.1 ^ (2 : ℕ) + x12.2 x14.2 ^ (2 : ℕ) ∨ x12.1 x13.1 * x12.1 x13.2 = x12.2 x14.1 * x12.2 x14.2 ∨ ((↑(x12.1 x13.1) : ℤ) - (↑(x12.1 x13.2) : ℤ)) ^ (2 : ℕ) = ((↑(x12.2 x14.1) : ℤ) - (↑(x12.2 x14.2) : ℤ)) ^ (2 : ℕ) ∨ Polynomial.eval (↑(x12.1 x13.1) : ℤ) x1 + Polynomial.eval (↑(x12.1 x13.2) : ℤ) x1 = Polynomial.eval (↑(x12.2 x14.1) : ℤ) x1 + Polynomial.eval (↑(x12.2 x14.2) : ℤ) x1)}.card : ℝ) ≤ x5 * (↑x6 : ℝ) ^ x3 * (↑x8.card : ℝ) ^ (3 : ℕ)) := by
  classical
  intro P hP ε hε
  have hDegree : 0 < P.natDegree := by omega
  obtain ⟨C, hC, hPair⟩ := Conjectures.Cuts.Taskf7c18a375028fb1ff2783f5b P (by omega) ε hε
  obtain ⟨K, hK, hTail⟩ := tailPairs_nonzero_bound P hP ε hε
  refine ⟨36 * (C * (P.natDegree : ℝ) + 5 * K), by positivity, ?_⟩
  intro M hM A hA
  have hCover := collision_card_le_36_mul P A
  have hFixed : ((fixedHeadCollisions P A).card : ℝ) ≤
      (C * (P.natDegree : ℝ) + 5 * K) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by
    have hPack := fixed_card_le_sigma P A
    refine (Nat.cast_le.mpr hPack).trans ?_
    apply sigmaBudget P A C K ((M : ℝ) ^ ε) (by positivity)
    · exact hPair M (by omega) A hA
    · exact_mod_cast elementaryHeadCount A (fun c hc => (mem_Icc.mp (hA hc)).1)
    · exact_mod_cast tailPairs_zero_bound P hDegree A
    · exact hTail M hM A hA
  dsimp only
  calc
    _ = ((permutedHeadCollisions P A).card : ℝ) := by
      apply congrArg (fun U : Finset TriplePair => (U.card : ℝ))
      ext z
      simp only [mem_permutedHeadCollisions, tripleSupport, mem_filter, hasMatchingPositions,
        tripleValue, fullMatch]
    _ ≤ 36 * ((fixedHeadCollisions P A).card : ℝ) := by exact_mod_cast hCover
    _ ≤ 36 * ((C * (P.natDegree : ℝ) + 5 * K) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3) :=
      mul_le_mul_of_nonneg_left hFixed (by norm_num)
    _ = _ := by ring
