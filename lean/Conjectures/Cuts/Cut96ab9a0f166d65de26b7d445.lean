import Mathlib

open Finset MeasureTheory

-- child 1 en: Bound the signed B33 packet contribution when only the wide arcs above the denominator cutoff are excluded.
-- child 1 zh: 仅剔除分母大于 n 的八分之一次方的宽弧，证明不同素数包贡献的逐点下界。
-- child 2 en: Show that the B33 packet contribution on the omitted small-denominator wide arcs is sublinear, after summing the signed Fourier coefficient.
-- child 2 zh: 证明小分母宽弧上的不同素数包有符号傅里叶系数为次线性量。
theorem Conjectures.Cuts.Cut96ab9a0f166d65de26b7d445
    (hLarge : by
      classical
      exact
          let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I)
          let K := fun (n : ℕ) (r : ℝ) => ⌊(n:ℝ)^r⌋₊
          let M := fun (n a : ℕ) => ∑ d ∈ a.divisors with K n (1/16) < d, ((ArithmeticFunction.moebius d:ℤ):ℝ)
          let W := fun (n l : ℕ) => {t : ℝ | ∃ q a : ℕ, l < q ∧ q ≤ K n (1/3) ∧ a ≤ q ∧ a.Coprime q ∧
            |t-(a:ℝ)/q| ≤ ((256*K n (1/3)*(Nat.log 2 (n+2))^2:ℕ):ℝ)/((q:ℝ)*(n:ℝ))}
          let F := fun n : ℕ => (Icc 1 n).filter (fun p => p.Prime ∧ K n (1/4) < p)
          let R := fun (n p : ℕ) (t : ℝ) => ∑ a ∈ range (n/p+1),
            (if K n (1/3) < a ∧ a ≤ K n (2/3) ∧ K n (1/16) < p then
              ((M n a*Real.log (p:ℝ):ℝ):ℂ) else 0)*E ((a:ℝ)*(p:ℝ)*t)
          let J := fun (s : Set ℝ) (n : ℕ) (f : ℝ → ℂ) =>
            ∫ t in (0:ℝ)..1, s.indicator (fun x => f x*E (-(n:ℝ)*x)) t
          let D := fun (n : ℕ) (t : ℝ) => ∑ p ∈ F n, R n p t*R n p t
          let T := fun (n : ℕ) (t : ℝ) => ∑ p ∈ F n, R n p t
          ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, Even n →
        -(ε*(n:ℝ)) ≤ (J (W n (K n (1/8)))ᶜ n (fun t => T n t*T n t-D n t)).re)
    (hSmall : by
      classical
      exact
          let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I)
          let K := fun (n : ℕ) (r : ℝ) => ⌊(n:ℝ)^r⌋₊
          let M := fun (n a : ℕ) => ∑ d ∈ a.divisors with K n (1/16) < d, ((ArithmeticFunction.moebius d:ℤ):ℝ)
          let W := fun (n l : ℕ) => {t : ℝ | ∃ q a : ℕ, l < q ∧ q ≤ K n (1/3) ∧ a ≤ q ∧ a.Coprime q ∧
            |t-(a:ℝ)/q| ≤ ((256*K n (1/3)*(Nat.log 2 (n+2))^2:ℕ):ℝ)/((q:ℝ)*(n:ℝ))}
          let F := fun n : ℕ => (Icc 1 n).filter (fun p => p.Prime ∧ K n (1/4) < p)
          let R := fun (n p : ℕ) (t : ℝ) => ∑ a ∈ range (n/p+1),
            (if K n (1/3) < a ∧ a ≤ K n (2/3) ∧ K n (1/16) < p then
              ((M n a*Real.log (p:ℝ):ℝ):ℂ) else 0)*E ((a:ℝ)*(p:ℝ)*t)
          let J := fun (s : Set ℝ) (n : ℕ) (f : ℝ → ℂ) =>
            ∫ t in (0:ℝ)..1, s.indicator (fun x => f x*E (-(n:ℝ)*x)) t
          let D := fun (n : ℕ) (t : ℝ) => ∑ p ∈ F n, R n p t*R n p t
          let T := fun (n : ℕ) (t : ℝ) => ∑ p ∈ F n, R n p t
          ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, Even n →
        ‖J (W n 0 \ W n (K n (1/8))) n (fun t => T n t*T n t-D n t)‖ ≤ ε*(n:ℝ)) :
    (have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x1) : ℂ) * Complex.I); have x2 : ℕ → ℝ → ℕ := fun (x2 : ℕ) (x3 : ℝ) => ⌊(↑x2 : ℝ) ^ x3⌋₊; have x3 : ℕ → ℕ → ℝ := fun (x3 x4 : ℕ) => ∑ x5 ∈ x4.divisors with x2 x3 (1 / 16 : ℝ) < x5, (↑((ArithmeticFunction.moebius : ℕ → ℤ) x5) : ℝ); have x4 : ℕ → Set ℝ := fun (x4 : ℕ) => {x5 : ℝ | ∃ (x6 : ℕ) (x7 : ℕ), (1 : ℕ) ≤ x6 ∧ x6 ≤ x2 x4 (1 / 3 : ℝ) ∧ x7 ≤ x6 ∧ x7.Coprime x6 ∧ |x5 - (↑x7 : ℝ) / (↑x6 : ℝ)| ≤ (↑((256 : ℕ) * x2 x4 (1 / 3 : ℝ) * Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ)) : ℝ) / ((↑x6 : ℝ) * (↑x4 : ℝ))}; have x5 : ℕ → Finset ℕ := fun (x5 : ℕ) => {x6 ∈ Finset.Icc (1 : ℕ) x5 | Nat.Prime x6 ∧ x2 x5 (1 / 4 : ℝ) < x6}; have x6 : ℕ → ℕ → ℝ → ℂ := fun (x6 x7 : ℕ) (x8 : ℝ) => ∑ x9 ∈ Finset.range (x6 / x7 + (1 : ℕ)), (if x2 x6 (1 / 3 : ℝ) < x9 ∧ x9 ≤ x2 x6 (2 / 3 : ℝ) ∧ x2 x6 (1 / 16 : ℝ) < x7 then (↑(x3 x6 x9 * Real.log (↑x7 : ℝ)) : ℂ) else (0 : ℂ)) * x1 ((↑x9 : ℝ) * (↑x7 : ℝ) * x8); have x7 : Set ℝ → ℕ → (ℝ → ℂ) → ℂ := fun (x7 : Set ℝ) (x8 : ℕ) (x9 : ℝ → ℂ) => ∫ (x10 : ℝ) in (0 : ℝ)..(1 : ℝ), x7.indicator (fun (x11 : ℝ) => x9 x11 * x1 (-(↑x8 : ℝ) * x11)) x10; have x8 : ℕ → ℝ → ℂ := fun (x8 : ℕ) (x9 : ℝ) => ∑ x10 ∈ x5 x8, x6 x8 x10 x9 * x6 x8 x10 x9; have x9 : ℕ → ℝ → ℂ := fun (x9 : ℕ) (x10 : ℝ) => ∑ x11 ∈ x5 x9, x6 x9 x11 x10; ∀ (x10 : ℝ), (0 : ℝ) < x10 → ∃ (x12 : ℕ), ∀ x13 ≥ x12, Even x13 → -(x10 * (↑x13 : ℝ)) ≤ (x7 (x4 x13)ᶜ x13 fun (x16 : ℝ) => x9 x13 x16 * x9 x13 x16 - x8 x13 x16).re) := by
  intro E K M W F R J D T ε hε
  have b33_denominator_mask_measurable (lo hi : ℕ) (width : ℕ → ℝ) :
      MeasurableSet {t : ℝ | ∃ q a : ℕ,
        lo < q ∧ q ≤ hi ∧ a ≤ q ∧ a.Coprime q ∧ |t-(a:ℝ)/q| ≤ width q} := by
    have he : {t : ℝ | ∃ q a : ℕ,
        lo < q ∧ q ≤ hi ∧ a ≤ q ∧ a.Coprime q ∧ |t-(a:ℝ)/q| ≤ width q} =
        ⋃ q : ℕ, ⋃ a : ℕ,
          {_t : ℝ | lo < q ∧ q ≤ hi ∧ a ≤ q ∧ a.Coprime q} ∩
            {t : ℝ | |t-(a:ℝ)/q| ≤ width q} := by
      apply Set.ext
      intro t
      constructor
      · rintro ⟨q,a,hq,hhi,ha,hcop,hr⟩
        exact Set.mem_iUnion.mpr ⟨q,Set.mem_iUnion.mpr ⟨a,⟨⟨hq,hhi,ha,hcop⟩,hr⟩⟩⟩
      · intro ht
        obtain ⟨q,ht⟩ := Set.mem_iUnion.mp ht
        obtain ⟨a,ht⟩ := Set.mem_iUnion.mp ht
        obtain ⟨⟨hq,hhi,ha,hcop⟩,hr⟩ := ht
        exact ⟨q,a,hq,hhi,ha,hcop,hr⟩
    rw [he]
    exact MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun a =>
      (MeasurableSet.const (lo < q ∧ q ≤ hi ∧ a ≤ q ∧ a.Coprime q)).inter
        (measurableSet_le ((continuous_id.sub continuous_const).abs.measurable) measurable_const)

  have b33_denominator_partition {A B : Set ℝ} (hBA : B ⊆ A)
      (hA : MeasurableSet A) (hB : MeasurableSet B) {f : ℝ → ℂ} (hf : Continuous f) :
      (∫ t in (0:ℝ)..1, Bᶜ.indicator f t) =
        (∫ t in (0:ℝ)..1, Aᶜ.indicator f t) + (∫ t in (0:ℝ)..1, (A\B).indicator f t) := by
    have hi (S : Set ℝ) (hS : MeasurableSet S) :
        IntervalIntegrable (S.indicator f) volume 0 1 :=
      ⟨(hf.intervalIntegrable 0 1).1.indicator hS,(hf.intervalIntegrable 0 1).2.indicator hS⟩
    rw [←intervalIntegral.integral_add (hi Aᶜ hA.compl) (hi (A\B) (hA.diff hB))]
    apply intervalIntegral.integral_congr
    intro t _
    by_cases ha : t ∈ A
    · by_cases hb : t ∈ B
      · simp [ha,hb]
      · simp [ha,hb]
    · have hb : t ∉ B := fun h => ha (hBA h)
      simp [ha,hb]
  have hPositive : 0 < ε/2 := div_pos hε zero_lt_two
  obtain ⟨N,hN⟩ := hLarge (ε/2) hPositive
  obtain ⟨N',hN'⟩ := hSmall (ε/2) hPositive
  refine ⟨max N N',?_⟩
  intro n hn hEven
  let L := {t : ℝ | ∃ q a : ℕ, K n (1/8) < q ∧ q ≤ K n (1/3) ∧ a ≤ q ∧ a.Coprime q ∧
      |t-(a:ℝ)/q| ≤ ((256*K n (1/3)*(Nat.log 2 (n+2))^2:ℕ):ℝ)/((q:ℝ)*(n:ℝ))}
  let f (t : ℝ) := T n t*T n t-D n t
  have hLW : L ⊆ W n := by
    rintro t ⟨q,a,hq,hhi,ha,hcop,hr⟩
    exact ⟨q,a,(Nat.zero_le _).trans_lt hq,hhi,ha,hcop,hr⟩
  have hmW : MeasurableSet (W n) :=
    b33_denominator_mask_measurable 0 (K n (1/3)) (fun q =>
      ((256*K n (1/3)*(Nat.log 2 (n+2))^2:ℕ):ℝ)/((q:ℝ)*(n:ℝ)))
  have hmL : MeasurableSet L :=
    b33_denominator_mask_measurable (K n (1/8)) (K n (1/3)) (fun q =>
      ((256*K n (1/3)*(Nat.log 2 (n+2))^2:ℕ):ℝ)/((q:ℝ)*(n:ℝ)))
  have hc : Continuous (fun t : ℝ => f t*E (-(n:ℝ)*t)) := by
    dsimp [f,T,D,R,E]
    fun_prop
  have he : J Lᶜ n f = J (W n)ᶜ n f + J (W n\L) n f :=
    b33_denominator_partition hLW hmW hmL hc
  have h1 : -(ε/2*(n:ℝ)) ≤ (J Lᶜ n f).re :=
    hN n ((le_max_left _ _).trans hn) hEven
  have h2 : ‖J (W n\L) n f‖ ≤ ε/2*(n:ℝ) :=
    hN' n ((le_max_right _ _).trans hn) hEven
  have hs : (J (W n\L) n f).re ≤ ε/2*(n:ℝ) :=
    (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans h2)
  change -(ε*(n:ℝ)) ≤ (J (W n)ᶜ n f).re
  rw [he,Complex.add_re] at h1
  linarith
