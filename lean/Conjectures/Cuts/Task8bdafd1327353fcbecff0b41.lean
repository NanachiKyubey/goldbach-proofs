import Mathlib

/-!
Proof of L-goldbach-cut-8bdafd1327353fcbecff0b41.

Statement: let F(Y) be the pairs of primes (p, q) with p^4 <= q <= p^5,
p q <= Y + 2 and p q - 2 prime, and F'(Y) the same with p q - 2 a prime power.
The coefficient of z^(m + 4) in (sum of z^(p q))^2 is the number of ordered
pairs of elements whose products add up to m + 4. For X >= 2^22 and every m,
the coefficient for F'(2X) exceeds the one for F(2X) by at most X^(2/3).

Proof.
1. The coefficient of the squared generating polynomial is the number of
   ordered pairs with the prescribed sum of products (coeff lemma).
2. The product p q determines (p, q), because p <= q and p is the least prime
   factor of p q (minfac lemma).
3. The extra pairs E = F' minus F have p q - 2 a proper prime power at most
   2X. A proper prime power r^k with k >= 2 is a^2 (k even, a = r^(k/2)) or
   a^2 r (k odd, a = r^((k-1)/2), and r is the least prime factor of a), with
   a at most the integer square root of the bound. So there are at most
   2 (sqrt(2X) + 1) of them (pp lemma), and E is no larger.
4. An ordered pair counted for F' but not for F has its first or its second
   entry in E; the other entry is then determined by the sum. So the excess is
   at most 2 |E| <= 4 (sqrt(2X) + 1) (L4 and core lemmas).
5. For X >= 2^22, (4 (sqrt(2X) + 1))^3 <= X^2, hence
   4 (sqrt(2X) + 1) <= X^(2/3) (num lemma).

No analytic input is used.
-/

theorem Conjectures.Cuts.Task8bdafd1327353fcbecff0b41_minfac (a b : ℕ) (ha : Nat.Prime a) (hb : Nat.Prime b) (hab : a ≤ b) :
    (a * b).minFac = a := by
  apply le_antisymm
  · exact Nat.minFac_le_of_dvd ha.two_le (dvd_mul_right a b)
  · have hne : a * b ≠ 1 := by
      have := ha.two_le
      have := hb.two_le
      nlinarith
    have hpr := Nat.minFac_prime hne
    rcases (Nat.Prime.dvd_mul hpr).mp (Nat.minFac_dvd (a * b)) with h | h
    · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq hpr ha).mp h).symm
    · exact hab.trans (le_of_eq ((Nat.prime_dvd_prime_iff_eq hpr hb).mp h).symm)

theorem Conjectures.Cuts.Task8bdafd1327353fcbecff0b41_coeff (F : Finset (ℕ × ℕ)) (k : ℕ) :
    ((∑ x ∈ F, (Polynomial.monomial (x.1 * x.2) : ℕ → Polynomial ℕ) (1 : ℕ)) ^ (2 : ℕ)).coeff k
      = ((F ×ˢ F).filter (fun z => z.1.1 * z.1.2 + z.2.1 * z.2.2 = k)).card := by
  rw [sq, Finset.sum_mul_sum]
  simp only [Polynomial.monomial_mul_monomial, mul_one, Polynomial.finsetSum_coeff]
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
  exact Finsupp.single_apply

theorem Conjectures.Cuts.Task8bdafd1327353fcbecff0b41_pp (Z : ℕ) :
    ((Finset.range (Z + 1)).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)).card
      ≤ 2 * (Nat.sqrt Z + 1) := by
  have hsub : (Finset.range (Z + 1)).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)
      ⊆ ((Finset.range (Nat.sqrt Z + 1)) ×ˢ (Finset.univ : Finset Bool)).image
        (fun y => if y.2 then y.1 ^ 2 * y.1.minFac else y.1 ^ 2) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_range] at hn
    obtain ⟨hnZ, hpp, hnp⟩ := hn
    obtain ⟨r, k, hr, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
    have hk2 : 2 ≤ k := by
      by_contra h
      have : k = 1 := by omega
      subst this
      simp at hnp
      exact hnp hr
    rw [Finset.mem_image]
    rcases Nat.even_or_odd' k with ⟨j, hj | hj⟩
    · refine ⟨(r ^ j, false), ?_, ?_⟩
      · rw [Finset.mem_product, Finset.mem_range]
        refine ⟨?_, Finset.mem_univ _⟩
        have : r ^ j * r ^ j ≤ Z := by
          have e : r ^ j * r ^ j = r ^ k := by rw [hj, ← pow_add]; ring_nf
          omega
        exact Nat.lt_succ_of_le (Nat.le_sqrt.mpr this)
      · simp only [Bool.false_eq_true, ite_false]
        rw [hj, ← pow_mul]
        ring_nf
    · have hj1 : 1 ≤ j := by omega
      refine ⟨(r ^ j, true), ?_, ?_⟩
      · rw [Finset.mem_product, Finset.mem_range]
        refine ⟨?_, Finset.mem_univ _⟩
        have e : r ^ k = r ^ j * r ^ j * r := by rw [hj]; ring
        have hr1 : 1 ≤ r := hr.pos
        have : r ^ j * r ^ j ≤ Z := by
          have : r ^ j * r ^ j ≤ r ^ j * r ^ j * r := Nat.le_mul_of_pos_right _ hr.pos
          omega
        exact Nat.lt_succ_of_le (Nat.le_sqrt.mpr this)
      · simp only [ite_true]
        rw [Nat.Prime.pow_minFac hr (by omega), hj]
        ring
  calc _ ≤ (((Finset.range (Nat.sqrt Z + 1)) ×ˢ (Finset.univ : Finset Bool)).image
        (fun y => if y.2 then y.1 ^ 2 * y.1.minFac else y.1 ^ 2)).card := Finset.card_le_card hsub
    _ ≤ ((Finset.range (Nat.sqrt Z + 1)) ×ˢ (Finset.univ : Finset Bool)).card := Finset.card_image_le
    _ = 2 * (Nat.sqrt Z + 1) := by
      rw [Finset.card_product, Finset.card_range, Finset.card_univ, Fintype.card_bool]
      ring

theorem Conjectures.Cuts.Task8bdafd1327353fcbecff0b41_L4 (Ft Ff : Finset (ℕ × ℕ)) (_hsub : Ff ⊆ Ft)
    (hinj : ∀ x ∈ Ft, ∀ y ∈ Ft, x.1 * x.2 = y.1 * y.2 → x = y) (k : ℕ) :
    ((Ft ×ˢ Ft).filter (fun z => z.1.1 * z.1.2 + z.2.1 * z.2.2 = k)).card
      ≤ ((Ff ×ˢ Ff).filter (fun z => z.1.1 * z.1.2 + z.2.1 * z.2.2 = k)).card
        + 2 * (Ft \ Ff).card := by
  have hcover : (Ft ×ˢ Ft).filter (fun z => z.1.1 * z.1.2 + z.2.1 * z.2.2 = k)
      ⊆ (Ff ×ˢ Ff).filter (fun z => z.1.1 * z.1.2 + z.2.1 * z.2.2 = k)
        ∪ (((Ft ×ˢ Ft).filter (fun z => z.1.1 * z.1.2 + z.2.1 * z.2.2 = k)).filter
            (fun z => z.1 ∈ Ft \ Ff)
          ∪ ((Ft ×ˢ Ft).filter (fun z => z.1.1 * z.1.2 + z.2.1 * z.2.2 = k)).filter
            (fun z => z.2 ∈ Ft \ Ff)) := by
    intro z hz
    have hz' := hz
    rw [Finset.mem_filter, Finset.mem_product] at hz'
    obtain ⟨⟨h1, h2⟩, hk⟩ := hz'
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff]
    by_cases a1 : z.1 ∈ Ff
    · by_cases a2 : z.2 ∈ Ff
      · exact Or.inl ⟨⟨a1, a2⟩, hk⟩
      · exact Or.inr (Or.inr ⟨⟨⟨h1, h2⟩, hk⟩, h2, a2⟩)
    · exact Or.inr (Or.inl ⟨⟨⟨h1, h2⟩, hk⟩, h1, a1⟩)
  have c1 : (((Ft ×ˢ Ft).filter (fun z => z.1.1 * z.1.2 + z.2.1 * z.2.2 = k)).filter
      (fun z => z.1 ∈ Ft \ Ff)).card ≤ (Ft \ Ff).card := by
    refine Finset.card_le_card_of_injOn (fun z => z.1) ?_ ?_
    · intro z hz
      exact (Finset.mem_filter.mp hz).2
    · intro z hz w hw hzw
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter, Finset.mem_product] at hz hw
      obtain ⟨⟨⟨_, hz2⟩, hzk⟩, _⟩ := hz
      obtain ⟨⟨⟨_, hw2⟩, hwk⟩, _⟩ := hw
      have e1 : z.1 = w.1 := hzw
      have e2 : z.2 = w.2 := by
        apply hinj z.2 hz2 w.2 hw2
        rw [e1] at hzk
        omega
      exact Prod.ext e1 e2
  have c2 : (((Ft ×ˢ Ft).filter (fun z => z.1.1 * z.1.2 + z.2.1 * z.2.2 = k)).filter
      (fun z => z.2 ∈ Ft \ Ff)).card ≤ (Ft \ Ff).card := by
    refine Finset.card_le_card_of_injOn (fun z => z.2) ?_ ?_
    · intro z hz
      exact (Finset.mem_filter.mp hz).2
    · intro z hz w hw hzw
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter, Finset.mem_product] at hz hw
      obtain ⟨⟨⟨hz1, _⟩, hzk⟩, _⟩ := hz
      obtain ⟨⟨⟨hw1, _⟩, hwk⟩, _⟩ := hw
      have e2 : z.2 = w.2 := hzw
      have e1 : z.1 = w.1 := by
        apply hinj z.1 hz1 w.1 hw1
        rw [e2] at hzk
        omega
      exact Prod.ext e1 e2
  have h := (Finset.card_le_card hcover).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  omega

theorem Conjectures.Cuts.Task8bdafd1327353fcbecff0b41_core (Y k : ℕ) (R₁ R₂ : ℕ × ℕ → Prop) [DecidablePred R₁] [DecidablePred R₂]
    (h1 : ∀ x, R₁ x ↔ (Nat.Prime x.1 ∧ Nat.Prime x.2 ∧ x.1 ^ 4 ≤ x.2 ∧ x.2 ≤ x.1 ^ 5
      ∧ x.1 * x.2 ≤ Y + 2 ∧ IsPrimePow (x.1 * x.2 - 2)))
    (h2 : ∀ x, R₂ x ↔ (Nat.Prime x.1 ∧ Nat.Prime x.2 ∧ x.1 ^ 4 ≤ x.2 ∧ x.2 ≤ x.1 ^ 5
      ∧ x.1 * x.2 ≤ Y + 2 ∧ Nat.Prime (x.1 * x.2 - 2))) (D : Finset (ℕ × ℕ)) :
    (((D.filter R₁) ×ˢ (D.filter R₁)).filter (fun z => z.1.1 * z.1.2 + z.2.1 * z.2.2 = k)).card
      ≤ (((D.filter R₂) ×ˢ (D.filter R₂)).filter
          (fun z => z.1.1 * z.1.2 + z.2.1 * z.2.2 = k)).card
        + 4 * (Nat.sqrt Y + 1) := by
  have hsub : D.filter R₂ ⊆ D.filter R₁ := by
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    obtain ⟨hD, hR⟩ := hx
    obtain ⟨a, b, c, d, e, f⟩ := (h2 x).mp hR
    exact ⟨hD, (h1 x).mpr ⟨a, b, c, d, e, f.isPrimePow⟩⟩
  have hinj : ∀ x ∈ D.filter R₁, ∀ y ∈ D.filter R₁, x.1 * x.2 = y.1 * y.2 → x = y := by
    intro x hx y hy hxy
    obtain ⟨a, b, c, _, _, _⟩ := (h1 x).mp (Finset.mem_filter.mp hx).2
    obtain ⟨a', b', c', _, _, _⟩ := (h1 y).mp (Finset.mem_filter.mp hy).2
    have hle : x.1 ≤ x.2 := (Nat.le_self_pow (by norm_num) x.1).trans c
    have hle' : y.1 ≤ y.2 := (Nat.le_self_pow (by norm_num) y.1).trans c'
    have e1 : x.1 = y.1 := by
      rw [← Conjectures.Cuts.Task8bdafd1327353fcbecff0b41_minfac x.1 x.2 a b hle, ← Conjectures.Cuts.Task8bdafd1327353fcbecff0b41_minfac y.1 y.2 a' b' hle', hxy]
    have e2 : x.2 = y.2 := by
      rw [e1] at hxy
      exact Nat.eq_of_mul_eq_mul_left a'.pos hxy
    exact Prod.ext e1 e2
  have hE : (D.filter R₁ \ D.filter R₂).card ≤ 2 * (Nat.sqrt Y + 1) := by
    refine le_trans ?_ (Conjectures.Cuts.Task8bdafd1327353fcbecff0b41_pp Y)
    refine Finset.card_le_card_of_injOn (fun x => x.1 * x.2 - 2) ?_ ?_
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at hx
      obtain ⟨⟨hD, hR⟩, hnot⟩ := hx
      obtain ⟨a, b, c, d, e, f⟩ := (h1 x).mp hR
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, f, fun hp => hnot ⟨hD, (h2 x).mpr ⟨a, b, c, d, e, hp⟩⟩⟩
      show x.1 * x.2 - 2 < Y + 1
      omega
    · intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_sdiff] at hx hy
      obtain ⟨a, b, _, _, _, _⟩ := (h1 x).mp (Finset.mem_filter.mp hx.1).2
      obtain ⟨a', b', _, _, _, _⟩ := (h1 y).mp (Finset.mem_filter.mp hy.1).2
      have h4 : 4 ≤ x.1 * x.2 := by
        have := a.two_le
        have := b.two_le
        nlinarith
      have h4' : 4 ≤ y.1 * y.2 := by
        have := a'.two_le
        have := b'.two_le
        nlinarith
      have hxy' : x.1 * x.2 - 2 = y.1 * y.2 - 2 := hxy
      exact hinj x hx.1 y hy.1 (by omega)
  have h := Conjectures.Cuts.Task8bdafd1327353fcbecff0b41_L4 (D.filter R₁) (D.filter R₂) hsub hinj k
  omega

theorem Conjectures.Cuts.Task8bdafd1327353fcbecff0b41_num (X : ℕ) (hX : 2 ^ 22 ≤ X) :
    ((4 * (Nat.sqrt (2 * X) + 1) : ℕ) : ℝ) ≤ (↑X : ℝ) ^ (2 / 3 : ℝ) := by
  have hs : Nat.sqrt (2 * X) * Nat.sqrt (2 * X) ≤ 2 * X := Nat.sqrt_le (2 * X)
  have hs1 : 1 ≤ Nat.sqrt (2 * X) := Nat.le_sqrt.mpr (by omega)
  have hsX : 1024 * Nat.sqrt (2 * X) ≤ X := by
    by_contra hlt
    have hlt' : X < 1024 * Nat.sqrt (2 * X) := by omega
    have h1 : X * X < (1024 * Nat.sqrt (2 * X)) * (1024 * Nat.sqrt (2 * X)) :=
      Nat.mul_lt_mul'' hlt' hlt'
    have h2 : (1024 * Nat.sqrt (2 * X)) * (1024 * Nat.sqrt (2 * X))
        = 1048576 * (Nat.sqrt (2 * X) * Nat.sqrt (2 * X)) := by ring
    have h3 : 1048576 * (Nat.sqrt (2 * X) * Nat.sqrt (2 * X)) ≤ 1048576 * (2 * X) :=
      Nat.mul_le_mul_left _ hs
    have h4 : 1048576 * (2 * X) ≤ X * X := by
      have : 2097152 ≤ X := by
        have : (2 : ℕ) ^ 22 = 4194304 := by norm_num
        omega
      nlinarith
    omega
  have hcubeN : (4 * (Nat.sqrt (2 * X) + 1)) ^ 3 ≤ X ^ 2 := by
    have a1 : 4 * (Nat.sqrt (2 * X) + 1) ≤ 8 * Nat.sqrt (2 * X) := by omega
    have a2 : (4 * (Nat.sqrt (2 * X) + 1)) ^ 3 ≤ (8 * Nat.sqrt (2 * X)) ^ 3 :=
      Nat.pow_le_pow_left a1 3
    have a3 : (8 * Nat.sqrt (2 * X)) ^ 3
        = 512 * Nat.sqrt (2 * X) * (Nat.sqrt (2 * X) * Nat.sqrt (2 * X)) := by ring
    have a4 : 512 * Nat.sqrt (2 * X) * (Nat.sqrt (2 * X) * Nat.sqrt (2 * X))
        ≤ 512 * Nat.sqrt (2 * X) * (2 * X) := Nat.mul_le_mul_left _ hs
    have a5 : 512 * Nat.sqrt (2 * X) * (2 * X) = (1024 * Nat.sqrt (2 * X)) * X := by ring
    have a6 : (1024 * Nat.sqrt (2 * X)) * X ≤ X * X := Nat.mul_le_mul_right _ hsX
    have a7 : X * X = X ^ 2 := by ring
    omega
  have hcube : (((4 * (Nat.sqrt (2 * X) + 1) : ℕ) : ℝ)) ^ (3 : ℕ) ≤ ((↑X : ℝ)) ^ (2 : ℕ) := by
    exact_mod_cast hcubeN
  have hy0 : (0 : ℝ) ≤ ((4 * (Nat.sqrt (2 * X) + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
  have e1 : ((((4 * (Nat.sqrt (2 * X) + 1) : ℕ) : ℝ)) ^ (3 : ℕ)) ^ (((3 : ℕ) : ℝ)⁻¹)
      = ((4 * (Nat.sqrt (2 * X) + 1) : ℕ) : ℝ) := Real.pow_rpow_inv_natCast hy0 (by norm_num)
  have e2 : (((↑X : ℝ)) ^ (2 : ℕ)) ^ (((3 : ℕ) : ℝ)⁻¹) = (↑X : ℝ) ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg X)]
    norm_num
  rw [← e1, ← e2]
  exact Real.rpow_le_rpow (by positivity) hcube (by positivity)

theorem Conjectures.Cuts.Task8bdafd1327353fcbecff0b41 : (have x1 : Bool → ℕ → ℕ → ℕ := fun (x1 : Bool) (x2 x3 : ℕ) =>   have x4 : Finset (ℕ × ℕ) := {x4 ∈ (Finset.range (x2 + (3 : ℕ))).product (Finset.range (x2 + (3 : ℕ))) | Nat.Prime x4.1 ∧ Nat.Prime x4.2 ∧ x4.1 ^ (4 : ℕ) ≤ x4.2 ∧ x4.2 ≤ x4.1 ^ (5 : ℕ) ∧ x4.1 * x4.2 ≤ x2 + (2 : ℕ) ∧ if x1 = Bool.true then IsPrimePow (x4.1 * x4.2 - (2 : ℕ)) else Nat.Prime (x4.1 * x4.2 - (2 : ℕ))};   have x5 : Polynomial ℕ := ∑ x5 ∈ x4, (Polynomial.monomial (x5.1 * x5.2) : ℕ → Polynomial ℕ) (1 : ℕ);   ((x5 ^ (2 : ℕ)).coeff : ℕ → ℕ) (x3 + (4 : ℕ)); ∃ (x2 : ℕ), ∀ x3 ≥ x2, ∀ x5 ∈ Finset.Icc x3 ((2 : ℕ) * x3), (↑(x1 Bool.true ((2 : ℕ) * x3) x5) : ℝ) ≤ (↑(x1 Bool.false ((2 : ℕ) * x3) x5) : ℝ) + (↑x3 : ℝ) ^ (2 / 3 : ℝ)) := by
  dsimp only
  refine ⟨2 ^ 22, fun X hX m _ => ?_⟩
  rw [Conjectures.Cuts.Task8bdafd1327353fcbecff0b41_coeff,
    Conjectures.Cuts.Task8bdafd1327353fcbecff0b41_coeff]
  have hN := Conjectures.Cuts.Task8bdafd1327353fcbecff0b41_core (2 * X) (m + 4)
    (fun x : ℕ × ℕ => Nat.Prime x.1 ∧ Nat.Prime x.2 ∧ x.1 ^ 4 ≤ x.2 ∧ x.2 ≤ x.1 ^ 5
      ∧ x.1 * x.2 ≤ 2 * X + 2 ∧ if Bool.true = Bool.true then IsPrimePow (x.1 * x.2 - 2) else Nat.Prime (x.1 * x.2 - 2))
    (fun x : ℕ × ℕ => Nat.Prime x.1 ∧ Nat.Prime x.2 ∧ x.1 ^ 4 ≤ x.2 ∧ x.2 ≤ x.1 ^ 5
      ∧ x.1 * x.2 ≤ 2 * X + 2 ∧ if Bool.false = Bool.true then IsPrimePow (x.1 * x.2 - 2) else Nat.Prime (x.1 * x.2 - 2))
    (fun x => by simp) (fun x => by simp)
    ((Finset.range (2 * X + 3)).product (Finset.range (2 * X + 3)))
  have hR := Conjectures.Cuts.Task8bdafd1327353fcbecff0b41_num X hX
  refine le_trans ?_ (add_le_add (le_refl _) hR)
  exact_mod_cast hN
