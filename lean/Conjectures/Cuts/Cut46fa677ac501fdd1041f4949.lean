import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.Additive.Energy

open Finset
open scoped Pointwise

-- child 1 zh: 原短窗内余一奇素数的自能量，用原全集基数作归一化。
-- child 1 en: Bound the self-energy of the primes in class one using the full window count.
-- child 2 zh: 原短窗内余二奇素数的自能量，用原全集基数作归一化。
-- child 2 en: Bound the self-energy of the primes in class two using the full window count.
set_option maxHeartbeats 1500000 in
theorem Conjectures.Cuts.Cut46fa677ac501fdd1041f4949
    (oneClass : ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, 2 ≤ x →
      let H := Real.log x ^ 2
      let A := {p ∈ Finset.Ioc ⌊x / (2 : ℝ)⌋₊ ⌊(x + (123 : ℝ) * H) / (2 : ℝ)⌋₊ | Nat.Prime p ∧ Odd p}
      let s₂ : ℝ := (A.card : ℝ)^2
      let R : Finset ℕ := Finset.filter (α := ℕ) (fun p : ℕ => Nat.mod p (3 : ℕ) = (1 : ℕ)) A
      (R.addEnergy R : ℝ) * H ≤ c * (s₂ * H + s₂^2))
    (twoClass : ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, 2 ≤ x →
      let H := Real.log x ^ 2
      let A := {p ∈ Finset.Ioc ⌊x / (2 : ℝ)⌋₊ ⌊(x + (123 : ℝ) * H) / (2 : ℝ)⌋₊ | Nat.Prime p ∧ Odd p}
      let s₂ : ℝ := (A.card : ℝ)^2
      let R : Finset ℕ := Finset.filter (α := ℕ) (fun p : ℕ => Nat.mod p (3 : ℕ) = (2 : ℕ)) A
      (R.addEnergy R : ℝ) * H ≤ c * (s₂ * H + s₂^2)) :
    ∃ (x1 : ℝ),   (0 : ℝ) < x1 ∧     ∀ (x2 : ℝ),       (2 : ℝ) ≤ x2 →         have x4 : ℝ := Real.log x2 ^ (2 : ℕ);         have x5 : Finset ℕ := {x5 ∈ Finset.Ioc ⌊x2 / (2 : ℝ)⌋₊ ⌊(x2 + (123 : ℝ) * x4) / (2 : ℝ)⌋₊ | Nat.Prime x5 ∧ Odd x5};         have x6 : ℝ := ↑x5.card ^ (2 : ℕ);         ↑(x5.addEnergy x5) * x4 ≤ x1 * (x6 * x4 + x6 ^ (2 : ℕ)) := by
  classical
  have mixBound (a b : Finset ℕ) :
      2 * a.addEnergy b ≤ a.addEnergy a + b.addEnergy b := by
    let δ : ℕ × ℕ → ℤ := fun p => (p.1 : ℤ) - (p.2 : ℤ)
    let D : Finset ℤ := ((a ∪ b) ×ˢ (a ∪ b)).image δ
    let r (s : Finset ℕ) (d : ℤ) : ℕ :=
      ((s ×ˢ s).filter fun p => δ p = d).card
    have hdiff (p q : ℕ × ℕ) :
        δ p = δ q ↔ p.1 + q.2 = p.2 + q.1 := by
      simp only [δ, sub_eq_sub_iff_add_eq_add, ← Int.natCast_add,
        Int.natCast_inj, Nat.add_comm q.1 p.2]
    have henergy (s t : Finset ℕ) (hs : s ⊆ a ∪ b) :
        s.addEnergy t = ∑ d ∈ D, r s d * r t d := by
      let C : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
        ((s ×ˢ s) ×ˢ (t ×ˢ t)).filter fun q => δ q.1 = δ q.2
      have hswap : s.addEnergy t = C.card := by
        unfold Finset.addEnergy
        refine Finset.card_bij'
          (fun q _ => (q.1, (q.2.2, q.2.1)))
          (fun q _ => (q.1, (q.2.2, q.2.1)))
          ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
        · intro q hq
          rcases Finset.mem_filter.mp hq with ⟨hq, heq⟩
          rcases Finset.mem_product.mp hq with ⟨hp, hq⟩
          rcases Finset.mem_product.mp hq with ⟨ht₁, ht₂⟩
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr
              ⟨hp, Finset.mem_product.mpr ⟨ht₂, ht₁⟩⟩,
              (hdiff q.1 (q.2.2, q.2.1)).2 heq⟩
        · intro q hq
          rcases Finset.mem_filter.mp hq with ⟨hq, heq⟩
          rcases Finset.mem_product.mp hq with ⟨hp, hq⟩
          rcases Finset.mem_product.mp hq with ⟨ht₁, ht₂⟩
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr
              ⟨hp, Finset.mem_product.mpr ⟨ht₂, ht₁⟩⟩,
              (hdiff q.1 q.2).1 heq⟩
      calc
        s.addEnergy t = C.card := hswap
        _ = ∑ d ∈ D, (C.filter fun q => δ q.1 = d).card := by
          apply Finset.card_eq_sum_card_fiberwise
          intro q hq
          rcases Finset.mem_filter.mp hq with ⟨hq, _⟩
          have hp := (Finset.mem_product.mp hq).1
          apply Finset.mem_image.mpr
          refine ⟨q.1, ?_, rfl⟩
          exact Finset.mem_product.mpr
            ⟨hs (Finset.mem_product.mp hp).1,
              hs (Finset.mem_product.mp hp).2⟩
        _ = ∑ d ∈ D, r s d * r t d := by
          apply Finset.sum_congr rfl
          intro d hd
          have hfiber : (C.filter fun q => δ q.1 = d) =
              ((s ×ˢ s).filter fun p => δ p = d) ×ˢ
                ((t ×ˢ t).filter fun q => δ q = d) := by
            ext q
            constructor
            · intro hq
              rcases Finset.mem_filter.mp hq with ⟨hC, hp⟩
              rcases Finset.mem_filter.mp hC with ⟨hst, hpq⟩
              rcases Finset.mem_product.mp hst with ⟨hsp, htq⟩
              exact Finset.mem_product.mpr
                ⟨Finset.mem_filter.mpr ⟨hsp, hp⟩,
                  Finset.mem_filter.mpr ⟨htq, hpq.symm.trans hp⟩⟩
            · intro hq
              rcases Finset.mem_product.mp hq with ⟨hsp, htq⟩
              rcases Finset.mem_filter.mp hsp with ⟨hsp, hp⟩
              rcases Finset.mem_filter.mp htq with ⟨htq, hq⟩
              exact Finset.mem_filter.mpr
                ⟨Finset.mem_filter.mpr
                  ⟨Finset.mem_product.mpr ⟨hsp, htq⟩, hp.trans hq.symm⟩, hp⟩
          simpa only [r, Finset.card_product] using congrArg Finset.card hfiber
    rw [henergy a b Finset.subset_union_left,
      henergy a a Finset.subset_union_left,
      henergy b b Finset.subset_union_right,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro d hd
    simpa only [pow_two, mul_assoc] using two_mul_le_add_sq (r a d) (r b d)
  have modSplit (a b : Finset ℕ)
      (ha : ∀ x ∈ a, Nat.mod x 3 = 1)
      (hb : ∀ x ∈ b, Nat.mod x 3 = 2) :
      (a ∪ b).addEnergy (a ∪ b) =
        a.addEnergy a + b.addEnergy b + 4 * a.addEnergy b := by
    let r (s t : Finset ℕ) (n : ℕ) : ℕ :=
      ((s ×ˢ t).filter fun z => z.1 + z.2 = n).card
    have hab : Disjoint a b := by
      apply Finset.disjoint_left.mpr
      intro x hxa hxb
      exact (by decide : (1 : ℕ) ≠ 2)
        ((ha x hxa).symm.trans (hb x hxb))
    have hRep (s t : Finset ℕ) (n : ℕ) :
        r s t n = ∑ x ∈ s, ∑ y ∈ t, if x + y = n then 1 else 0 := by
      simp only [r, Finset.card_eq_sum_ones, Finset.sum_filter,
        Finset.sum_product]
    have hSwap (n : ℕ) : r b a n = r a b n := by
      simp only [hRep]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro y hy
      rw [Nat.add_comm]
    -- Keep both mixed orientations separate before squaring.
    have hCount (n : ℕ) :
        r (a ∪ b) (a ∪ b) n =
          r a a n + r a b n + r b a n + r b b n := by
      simp only [hRep, Finset.sum_union hab, Finset.sum_add_distrib,
        Nat.add_assoc]
    have hZero (s t : Finset ℕ) (u v n : ℕ)
        (hs : ∀ x ∈ s, Nat.mod x 3 = u)
        (ht : ∀ y ∈ t, Nat.mod y 3 = v)
        (hn : Nat.mod n 3 ≠ Nat.mod (u + v) 3) : r s t n = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.filter_eq_empty_iff.mpr
      intro z hz hsum
      apply hn
      calc
        Nat.mod n 3 = Nat.mod (z.1 + z.2) 3 := congrArg (fun k => Nat.mod k 3) hsum.symm
        _ = Nat.mod (Nat.mod z.1 3 + Nat.mod z.2 3) 3 := Nat.add_mod _ _ _
        _ = Nat.mod (u + v) 3 := by
          rw [hs z.1 (Finset.mem_product.mp hz).1, ht z.2 (Finset.mem_product.mp hz).2]
    have hSquare (n : ℕ) :
        r (a ∪ b) (a ∪ b) n ^ 2 =
          r a a n ^ 2 + r b b n ^ 2 + 4 * r a b n ^ 2 := by
      rw [hCount n, hSwap n]
      by_cases h2 : Nat.mod n 3 = 2
      · have hbb : r b b n = 0 :=
          hZero b b 2 2 n hb hb (by simp [h2])
        have hab' : r a b n = 0 :=
          hZero a b 1 2 n ha hb (by simp [h2])
        simp [hbb, hab']
      · by_cases h1 : Nat.mod n 3 = 1
        · have haa : r a a n = 0 :=
            hZero a a 1 1 n ha ha (by simpa using h2)
          have hab' : r a b n = 0 :=
            hZero a b 1 2 n ha hb (by simp [h1])
          simp [haa, hab']
        · have haa : r a a n = 0 :=
            hZero a a 1 1 n ha ha (by simpa using h2)
          have hbb : r b b n = 0 :=
            hZero b b 2 2 n hb hb (by simpa using h1)
          -- Each side has the AB and BA orientations, giving four terms.
          simp only [haa, hbb]
          ring
    have hEnergy (s t : Finset ℕ)
        (hs : s ⊆ a ∪ b) (ht : t ⊆ a ∪ b) :
        s.addEnergy t =
          ∑ n ∈ (a ∪ b) + (a ∪ b), r s t n ^ 2 := by
      rw [Finset.addEnergy_eq_sum_sq']
      change (∑ n ∈ s + t, r s t n ^ 2) = _
      apply Finset.sum_subset (Finset.add_subset_add hs ht)
      intro n hn hn'
      have hz : r s t n = 0 := by
        apply Finset.card_eq_zero.mpr
        apply Finset.filter_eq_empty_iff.mpr
        intro z hz hsum
        apply hn'
        rw [← hsum]
        exact Finset.add_mem_add
          (Finset.mem_product.mp hz).1 (Finset.mem_product.mp hz).2
      simp [hz]
    calc
      (a ∪ b).addEnergy (a ∪ b) =
          ∑ n ∈ (a ∪ b) + (a ∪ b), r (a ∪ b) (a ∪ b) n ^ 2 :=
        hEnergy (a ∪ b) (a ∪ b) Subset.rfl Subset.rfl
      _ = ∑ n ∈ (a ∪ b) + (a ∪ b),
          (r a a n ^ 2 + r b b n ^ 2 + 4 * r a b n ^ 2) :=
        Finset.sum_congr rfl fun n _ => hSquare n
      _ = a.addEnergy a + b.addEnergy b + 4 * a.addEnergy b := by
        rw [hEnergy a a Finset.subset_union_left Finset.subset_union_left,
          hEnergy b b Finset.subset_union_right Finset.subset_union_right,
          hEnergy a b Finset.subset_union_left Finset.subset_union_right]
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
  have removeThree (s : Finset ℕ) :
      s.addEnergy s ≤ (s.erase 3).addEnergy (s.erase 3) + 4 * s.card ^ 2 := by
    let q : Finset ((ℕ × ℕ) × ℕ × ℕ) :=
      ((s ×ˢ s) ×ˢ s ×ˢ s).filter
        (fun x => x.1.1 + x.1.2 = x.2.1 + x.2.2)
    let q₀ : Finset ((ℕ × ℕ) × ℕ × ℕ) :=
      (((s.erase 3) ×ˢ (s.erase 3)) ×ˢ (s.erase 3) ×ˢ (s.erase 3)).filter
        (fun x => x.1.1 + x.1.2 = x.2.1 + x.2.2)
    let b₁ := q.filter (fun x => x.1.1 = 3)
    let b₂ := q.filter (fun x => x.1.2 = 3)
    let b₃ := q.filter (fun x => x.2.1 = 3)
    let b₄ := q.filter (fun x => x.2.2 = 3)
    have hb₁ : b₁.card ≤ s.card ^ 2 := by
      calc
        _ ≤ (s ×ˢ s).card := by
          refine Finset.card_le_card_of_injOn
            (fun x : (ℕ × ℕ) × ℕ × ℕ => x.2) ?_ ?_
          · intro x hx
            exact (Finset.mem_product.mp
              (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).2
          · rintro ⟨⟨a, b⟩, cd⟩ hx ⟨⟨a', b'⟩, cd'⟩ hy h
            change cd = cd' at h
            cases h
            rcases Finset.mem_filter.mp hx with ⟨hx, ha⟩
            rcases Finset.mem_filter.mp hy with ⟨hy, ha'⟩
            change a = 3 at ha
            change a' = 3 at ha'
            subst a
            subst a'
            have hxE := (Finset.mem_filter.mp hx).2
            have hyE := (Finset.mem_filter.mp hy).2
            have hb : b = b' := Nat.add_left_cancel (hxE.trans hyE.symm)
            cases hb
            rfl
        _ = s.card ^ 2 := by simp [pow_two]
    have hb₂ : b₂.card ≤ s.card ^ 2 := by
      calc
        _ ≤ (s ×ˢ s).card := by
          refine Finset.card_le_card_of_injOn
            (fun x : (ℕ × ℕ) × ℕ × ℕ => x.2) ?_ ?_
          · intro x hx
            exact (Finset.mem_product.mp
              (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).2
          · rintro ⟨⟨a, b⟩, cd⟩ hx ⟨⟨a', b'⟩, cd'⟩ hy h
            change cd = cd' at h
            cases h
            rcases Finset.mem_filter.mp hx with ⟨hx, hb⟩
            rcases Finset.mem_filter.mp hy with ⟨hy, hb'⟩
            change b = 3 at hb
            change b' = 3 at hb'
            subst b
            subst b'
            have hxE := (Finset.mem_filter.mp hx).2
            have hyE := (Finset.mem_filter.mp hy).2
            have ha : a = a' := Nat.add_right_cancel (hxE.trans hyE.symm)
            cases ha
            rfl
        _ = s.card ^ 2 := by simp [pow_two]
    have hb₃ : b₃.card ≤ s.card ^ 2 := by
      calc
        _ ≤ (s ×ˢ s).card := by
          refine Finset.card_le_card_of_injOn
            (fun x : (ℕ × ℕ) × ℕ × ℕ => x.1) ?_ ?_
          · intro x hx
            exact (Finset.mem_product.mp
              (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1
          · rintro ⟨ab, ⟨c, d⟩⟩ hx ⟨ab', ⟨c', d'⟩⟩ hy h
            change ab = ab' at h
            cases h
            rcases Finset.mem_filter.mp hx with ⟨hx, hc⟩
            rcases Finset.mem_filter.mp hy with ⟨hy, hc'⟩
            change c = 3 at hc
            change c' = 3 at hc'
            subst c
            subst c'
            have hxE := (Finset.mem_filter.mp hx).2
            have hyE := (Finset.mem_filter.mp hy).2
            have hd : d = d' := Nat.add_left_cancel (hxE.symm.trans hyE)
            cases hd
            rfl
        _ = s.card ^ 2 := by simp [pow_two]
    have hb₄ : b₄.card ≤ s.card ^ 2 := by
      calc
        _ ≤ (s ×ˢ s).card := by
          refine Finset.card_le_card_of_injOn
            (fun x : (ℕ × ℕ) × ℕ × ℕ => x.1) ?_ ?_
          · intro x hx
            exact (Finset.mem_product.mp
              (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1
          · rintro ⟨ab, ⟨c, d⟩⟩ hx ⟨ab', ⟨c', d'⟩⟩ hy h
            change ab = ab' at h
            cases h
            rcases Finset.mem_filter.mp hx with ⟨hx, hd⟩
            rcases Finset.mem_filter.mp hy with ⟨hy, hd'⟩
            change d = 3 at hd
            change d' = 3 at hd'
            subst d
            subst d'
            have hxE := (Finset.mem_filter.mp hx).2
            have hyE := (Finset.mem_filter.mp hy).2
            have hc : c = c' := Nat.add_right_cancel (hxE.symm.trans hyE)
            cases hc
            rfl
        _ = s.card ^ 2 := by simp [pow_two]
    have hcover : q ⊆ q₀ ∪ b₁ ∪ b₂ ∪ b₃ ∪ b₄ := by
      intro x hx
      by_cases h₁ : x.1.1 = 3
      · simp [b₁, Finset.mem_union, Finset.mem_filter, hx, h₁]
      by_cases h₂ : x.1.2 = 3
      · simp [b₂, Finset.mem_union, Finset.mem_filter, hx, h₂]
      by_cases h₃ : x.2.1 = 3
      · simp [b₃, Finset.mem_union, Finset.mem_filter, hx, h₃]
      by_cases h₄ : x.2.2 = 3
      · simp [b₄, Finset.mem_union, Finset.mem_filter, hx, h₄]
      have hx₀ : x ∈ q₀ := by
        simpa [q₀, q, Finset.mem_erase, h₁, h₂, h₃, h₄] using hx
      simp [Finset.mem_union, hx₀]
    have unionBound (u v : Finset ((ℕ × ℕ) × ℕ × ℕ)) {m n : ℕ}
        (hu : u.card ≤ m) (hv : v.card ≤ n) : (u ∪ v).card ≤ m + n :=
      (Finset.card_union_le u v).trans (Nat.add_le_add hu hv)
    have hbound : (q₀ ∪ b₁ ∪ b₂ ∪ b₃ ∪ b₄).card ≤
        q₀.card + s.card ^ 2 + s.card ^ 2 + s.card ^ 2 + s.card ^ 2 :=
      unionBound _ _
        (unionBound _ _
          (unionBound _ _ (unionBound _ _ (le_refl q₀.card) hb₁) hb₂) hb₃) hb₄
    calc
      s.addEnergy s = q.card := Finset.addEnergy_eq_card_filter s s
      _ ≤ q₀.card + s.card ^ 2 + s.card ^ 2 + s.card ^ 2 + s.card ^ 2 :=
        (Finset.card_le_card hcover).trans hbound
      _ = q₀.card + 4 * s.card ^ 2 := by ring
      _ = (s.erase 3).addEnergy (s.erase 3) + 4 * s.card ^ 2 := by
        rw [Finset.addEnergy_eq_card_filter]
  have combine (e f g m s : ℕ) (H W c d : ℝ)
      (he : e ≤ f + g + 4*m + 4*s^2) (hm : 2*m ≤ f+g) (hH : 0 ≤ H)
      (hf : (f : ℝ)*H ≤ c*W) (hg : (g : ℝ)*H ≤ d*W) (hs : (s : ℝ)^2*H ≤ W) :
      (e : ℝ)*H ≤ (4 + 3*(c+d))*W := by
    have hn : e ≤ 3*(f+g) + 4*s^2 := by omega
    have hr : (e : ℝ) ≤ 3*((f : ℝ) + (g : ℝ)) + 4*(s : ℝ)^2 := by exact_mod_cast hn
    calc
      _ ≤ (3*((f : ℝ) + (g : ℝ)) + 4*(s : ℝ)^2)*H := mul_le_mul_of_nonneg_right hr hH
      _ = 3*((f : ℝ)*H + (g : ℝ)*H) + 4*((s : ℝ)^2*H) := by ring
      _ ≤ 3*(c*W + d*W) + 4*W := add_le_add
        (mul_le_mul_of_nonneg_left (add_le_add hf hg) (by norm_num))
        (mul_le_mul_of_nonneg_left hs (by norm_num))
      _ = _ := by ring
  obtain ⟨c₁, hc₁, h₁⟩ := oneClass
  obtain ⟨c₂, hc₂, h₂⟩ := twoClass
  refine ⟨4 + 3 * (c₁ + c₂), by positivity, ?_⟩
  intro x hx
  let H := Real.log x ^ 2
  let A := {p ∈ Finset.Ioc ⌊x / (2 : ℝ)⌋₊ ⌊(x + (123 : ℝ) * H) / (2 : ℝ)⌋₊ | Nat.Prime p ∧ Odd p}
  let s₂ : ℝ := (A.card : ℝ)^2
  let W := s₂ * H + s₂^2
  let a := A.filter fun p => Nat.mod p 3 = 1
  let b := A.filter fun p => Nat.mod p 3 = 2
  have ha (p : ℕ) (hp : p ∈ a) : Nat.mod p 3 = 1 := (mem_filter.mp hp).2
  have hb (p : ℕ) (hp : p ∈ b) : Nat.mod p 3 = 2 := (mem_filter.mp hp).2
  have part : A.erase 3 = a ∪ b := by
    ext p
    constructor
    · intro hp₀
      obtain ⟨hne, hp⟩ := mem_erase.mp hp₀
      have pp : Nat.Prime p := (mem_filter.mp hp).2.1
      have hz : Nat.mod p 3 ≠ 0 := by
        intro h
        exact hne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp
          (Nat.dvd_of_mod_eq_zero h)).symm
      have hlt : Nat.mod p 3 < 3 := Nat.mod_lt p (by decide)
      rcases (show Nat.mod p 3 = 1 ∨ Nat.mod p 3 = 2 by omega) with h | h
      · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hp, h⟩))
      · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hp, h⟩))
    · intro hp₀
      rcases mem_union.mp hp₀ with ht | ht <;> obtain ⟨hp, h⟩ := mem_filter.mp ht
      all_goals exact mem_erase.mpr ⟨by rintro rfl; norm_num at h, hp⟩
  have expand := (congrArg (fun T : Finset ℕ => T.addEnergy T) part).trans (modSplit a b ha hb)
  have removed : A.addEnergy A ≤ a.addEnergy a + b.addEnergy b + 4*a.addEnergy b + 4*A.card^2 := calc
    _ ≤ (A.erase 3).addEnergy (A.erase 3) + 4*A.card^2 := removeThree A
    _ = _ := congrArg (fun v => v + 4*A.card^2) expand
  exact combine _ _ _ _ A.card H W c₁ c₂ removed (mixBound a b) (sq_nonneg _)
    (h₁ x hx) (h₂ x hx) (le_add_of_nonneg_right (sq_nonneg s₂))
