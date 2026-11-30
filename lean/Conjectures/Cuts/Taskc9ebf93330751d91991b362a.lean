import Mathlib
import Conjectures.Cuts.Task7f8e9af21a4b2d0d31b4f289

open Filter

private theorem injectiveOnTail (P : Polynomial ℤ) (hdegree : 2 ≤ P.natDegree) :
    ∃ B : ℕ, ∀ a, B ≤ a → ∀ b, B ≤ b →
      P.eval (a : ℤ) = P.eval (b : ℤ) → a = b := by
  let Q := GoldbachPolynomialDifference.differencePolynomial P 1 0
  let R := Q.map (Int.castRingHom ℝ)
  have hQ : Q ≠ 0 := GoldbachPolynomialDifference.differencePolynomial_ne_zero P 1 0 hdegree (by decide)
  have hR : R ≠ 0 := by
    intro h
    apply hQ
    apply Polynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective
    simpa [R] using h
  have hlead : R.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hR
  have lim := R.tendsTo_atTop_div_nhds_leadingCoeff.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  let f (n : ℕ) := P.eval (n : ℤ)
  have heval (n : ℕ) : R.eval (n : ℝ) = ((f (n+1) - f n : ℤ) : ℝ) := by
    simp [R, Q, f, GoldbachPolynomialDifference.differencePolynomial_eval]
  have tail : (∀ᶠ n : ℕ in atTop, f n < f (n+1)) ∨
      (∀ᶠ n : ℕ in atTop, f (n+1) < f n) := by
    rcases lt_or_gt_of_ne hlead with hn | hp
    · right
      filter_upwards [lim.eventually (eventually_lt_nhds hn), eventually_ge_atTop 1]
        with n hr hn1
      change R.eval (n : ℝ) / (n : ℝ) ^ R.natDegree < 0 at hr
      have hd : 0 < (n : ℝ) ^ R.natDegree := by
        apply pow_pos
        exact_mod_cast (show 0 < n by omega)
      have hval : R.eval (n : ℝ) < 0 := by simpa using (div_lt_iff₀ hd).mp hr
      rw [heval] at hval
      exact sub_neg.mp (by exact_mod_cast hval : f (n+1) - f n < 0)
    · left
      filter_upwards [lim.eventually (eventually_gt_nhds hp), eventually_ge_atTop 1]
        with n hr hn1
      change 0 < R.eval (n : ℝ) / (n : ℝ) ^ R.natDegree at hr
      have hd : 0 < (n : ℝ) ^ R.natDegree := by
        apply pow_pos
        exact_mod_cast (show 0 < n by omega)
      have hval := (div_pos_iff_of_pos_right hd).mp hr
      rw [heval] at hval
      exact sub_pos.mp (by exact_mod_cast hval : 0 < f (n+1) - f n)
  suffices hs : ∃ B : ℕ, Function.Injective (fun n : ℕ => f (B+n)) by
    obtain ⟨B, hi⟩ := hs
    refine ⟨B, fun a ha b hb hab => ?_⟩
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le ha
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hb
    exact congrArg (B + ·) (hi hab)
  rcases tail with inc | dec
  · obtain ⟨B, hB⟩ := eventually_atTop.mp inc
    refine ⟨B, (strictMono_nat_of_lt_succ (f := fun n => f (B+n)) ?_).injective⟩
    intro n
    simpa [Nat.add_assoc] using hB (B+n) (Nat.le_add_right B n)
  · obtain ⟨B, hB⟩ := eventually_atTop.mp dec
    refine ⟨B, (strictAnti_nat_of_succ_lt (f := fun n => f (B+n)) ?_).injective⟩
    intro n
    simpa [Nat.add_assoc] using hB (B+n) (Nat.le_add_right B n)

private theorem finiteExceptions (f : ℕ → ℤ) (B : ℕ)
    (inj : ∀ a, B ≤ a → ∀ b, B ≤ b → f a = f b → a = b) :
    ∃ S : Finset ℕ, ∀ a b, a ≠ b → f a = f b → a ∈ S ∧ b ∈ S := by
  classical
  let other (k : ℕ) := if h : ∃ n, B ≤ n ∧ f n = f k then Classical.choose h else 0
  let S := Finset.range B ∪ (Finset.range B).image other
  have mem (a b : ℕ) (hne : a ≠ b) (heq : f a = f b) : a ∈ S := by
    by_cases ha : a < B
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr ha)
    have ha' : B ≤ a := Nat.le_of_not_gt ha
    have hb : b < B := by
      by_contra! hb
      exact hne (inj a ha' b hb heq)
    have he : ∃ n, B ≤ n ∧ f n = f b := ⟨a, ha', heq⟩
    have ho : other b = a := by
      dsimp [other]
      rw [dite_eq_left he]
      exact inj _ (Classical.choose_spec he).1 _ ha' ((Classical.choose_spec he).2.trans heq.symm)
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, Finset.mem_range.mpr hb, ho⟩)
  exact ⟨S, fun a b hn he => ⟨mem a b hn he, mem b a hn.symm he.symm⟩⟩

theorem Conjectures.Cuts.Taskc9ebf93330751d91991b362a : (∀ (x1 : Polynomial ℤ),   (4 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (3 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   have x10 : Finset (ℕ × ℕ) := {x10 ∈ x8 ×ˢ x8 | x10.1 ≠ x10.2};                   have x11 : ℕ × ℕ → ℤ := fun (x11 : ℕ × ℕ) => Polynomial.eval (↑x11.1) x1 - Polynomial.eval (↑x11.2) x1;                   ∀ (x12 : ℤ), ↑{x13 ∈ x10 | x11 x13 = x12}.card ≤ x5 * ↑x6 ^ x3) := by
  classical
  intro P hdegree s hs
  have hdegree₂ : 2 ≤ P.natDegree := by omega
  have hd : 0 < (P.natDegree : ℝ) := by exact_mod_cast (show 0 < P.natDegree by omega)
  let δ := s / (P.natDegree : ℝ)
  have hδ : 0 < δ := div_pos hs hd
  obtain ⟨D,hD,hdiv⟩ := GoldbachPolynomialDivisors.divisor_bound hδ
  obtain ⟨B,hinj⟩ := injectiveOnTail P hdegree₂
  obtain ⟨S,hS⟩ := finiteExceptions (fun n => P.eval (n : ℤ)) B hinj
  let K := (2 * (P.natDegree : ℝ)) * D * (GoldbachPolynomialMagnitude.coefficientBound P)^δ
  have hcoeff := GoldbachPolynomialMagnitude.coefficientBound_pos P
  have hK : 0 < K := by dsimp [K]; positivity
  let Z : ℝ := ((S ×ˢ S).card : ℝ)
  refine ⟨max K Z, hK.trans_le (le_max_left _ _), ?_⟩
  intro M hM A hA
  let E := (A ×ˢ A).filter (fun z => z.1 ≠ z.2)
  let d := fun z : ℕ × ℕ => P.eval (z.1 : ℤ) - P.eval (z.2 : ℤ)
  change ∀ h : ℤ, ((E.filter (fun z => d z = h)).card : ℝ) ≤ max K Z * (M : ℝ)^s
  intro h
  let F := E.filter (fun z => d z = h)
  change (F.card : ℝ) ≤ max K Z * (M : ℝ)^s
  have hMone : 1 ≤ (M : ℝ)^s := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ M by omega)) hs.le
  have hMpos : 0 ≤ (M : ℝ)^s := le_trans zero_le_one hMone
  by_cases hz : h = 0
  · subst h
    have hsub : F ⊆ S ×ˢ S := by
      intro z hz
      obtain ⟨he, hdif⟩ := Finset.mem_filter.mp hz
      have hne := (Finset.mem_filter.mp he).2
      change P.eval (z.1 : ℤ) - P.eval (z.2 : ℤ) = 0 at hdif
      exact Finset.mem_product.mpr (hS z.1 z.2 hne (sub_eq_zero.mp hdif))
    calc
      (F.card : ℝ) ≤ Z := by dsimp [Z]; exact_mod_cast Finset.card_le_card hsub
      _ ≤ Z * (M : ℝ)^s := le_mul_of_one_le_right (by dsimp [Z]; positivity) hMone
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hMpos
  · by_cases nonempty : F.Nonempty
    · obtain ⟨w,hw⟩ := nonempty
      obtain ⟨hwE,hwh⟩ := Finset.mem_filter.mp hw
      have hwA := Finset.mem_product.mp (Finset.mem_filter.mp hwE).1
      have hw₁ := (Finset.mem_Icc.mp (hA hwA.1)).2
      have hw₂ := (Finset.mem_Icc.mp (hA hwA.2)).2
      have hmag := GoldbachPolynomialMagnitude.rpow_natAbs_eval_sub_le P
        (by omega) s hs M w.1 w.2 (by omega) hw₁ hw₂
      change P.eval (w.1 : ℤ) - P.eval (w.2 : ℤ) = h at hwh
      rw [hwh] at hmag
      let I := A.image (fun n : ℕ => (n : ℤ))
      let G := GoldbachPolynomialDifference.differencePairs P I h
      let swapCast (z : ℕ × ℕ) : ℤ × ℤ := ((z.2 : ℤ), (z.1 : ℤ))
      have hcount : F.card ≤ G.card := by
        apply Finset.card_le_card_of_injOn swapCast
        · intro z hz
          obtain ⟨he,heq⟩ := Finset.mem_filter.mp hz
          obtain ⟨ha,hb⟩ := Finset.mem_product.mp (Finset.mem_filter.mp he).1
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_image.mpr ⟨z.2,hb,rfl⟩,Finset.mem_image.mpr ⟨z.1,ha,rfl⟩⟩,heq⟩
        · intro a ha b hb hab
          apply Prod.ext
          · have he : (a.1 : ℤ) = (b.1 : ℤ) := congrArg Prod.snd hab
            exact_mod_cast he
          · have he : (a.2 : ℤ) = (b.2 : ℤ) := congrArg Prod.fst hab
            exact_mod_cast he
      have hnat := hcount.trans (GoldbachPolynomialDifference.differencePairs_card_le P I h hdegree₂ hz)
      have hcast : (F.card : ℝ) ≤ (2 * (P.natDegree : ℝ)) * (h.natAbs.divisors.card : ℝ) := by
        exact_mod_cast hnat
      have hr : (h.natAbs : ℝ)^δ ≤ (GoldbachPolynomialMagnitude.coefficientBound P)^δ * (M : ℝ)^s := hmag
      calc
        (F.card : ℝ) ≤ (2 * (P.natDegree : ℝ)) * (h.natAbs.divisors.card : ℝ) := hcast
        _ ≤ (2 * (P.natDegree : ℝ)) * (D * (h.natAbs : ℝ)^δ) :=
          mul_le_mul_of_nonneg_left (hdiv _ (Int.natAbs_pos.mpr hz)) (by positivity)
        _ ≤ (2 * (P.natDegree : ℝ)) * (D * ((GoldbachPolynomialMagnitude.coefficientBound P)^δ * (M : ℝ)^s)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr hD.le) (by positivity)
        _ = K * (M : ℝ)^s := by dsimp [K]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hMpos
    · rw [Finset.not_nonempty_iff_eq_empty.mp nonempty]
      simp only [Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg (hK.trans_le (le_max_left _ _)).le hMpos
