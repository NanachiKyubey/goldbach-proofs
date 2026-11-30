import Mathlib

-- child 1 zh: 对所有模数到 X 及所有剩余类给出逐模数初等上界；其中含有 d² 因子且 d>L 的模数总费用至多为 12Xlog²X/L，可用任意整数 d。
-- child 1 en: Give a uniform elementary majorant for every residue class up to X. Its total cost over moduli divisible by d squared for some integer d exceeding L is at most twelve times X log squared X divided by L.
-- child 2 zh: 仅对非平方自由且所有平方因子的平方根都不超过对数幂阈值的模数，证明三分之五水平的最坏既约剩余类平均误差界。
-- child 2 en: At level three fifths prove the worst reduced-residue estimate on nonsquarefree moduli all of whose square divisors have roots bounded by the stated logarithmic power.

theorem Conjectures.Cuts.Cut1cc83cafa36016d286154ff7
  (hLarge : let E := fun (X q a : ℕ) => |(∑ k ∈ (Finset.Icc 1 X).filter
      (fun (k : ℕ) => HMod.hMod k q = HMod.hMod a q), ArithmeticFunction.vonMangoldt k) -
      (X:ℝ)/(q.totient:ℝ)|
    let big := fun (L q : ℕ) => (q.divisors.filter (fun d => L<d ∧ d^2 ∣ q)).Nonempty
    ∀ X L : ℕ, 4≤X → 1≤L →
      (∀ q ∈ Finset.Icc 1 X, ∀ a : ℕ, E X q a ≤ 6*(X:ℝ)*Real.log (X:ℝ)/(q:ℝ)) ∧
      (∑ q ∈ (Finset.Icc 1 X).filter (big L), 6*(X:ℝ)*Real.log (X:ℝ)/(q:ℝ)) ≤
        12*(X:ℝ)*(Real.log (X:ℝ))^2/(L:ℝ))
  (hSmall : let R := fun X : ℕ => (Finset.Icc 1 ⌊(X:ℝ)^(3/5:ℝ)⌋₊).filter (fun q => ¬ Squarefree q)
    let E := fun (X q a : ℕ) => |(∑ k ∈ (Finset.Icc 1 X).filter
      (fun (k : ℕ) => HMod.hMod k q = HMod.hMod a q), ArithmeticFunction.vonMangoldt k) -
      (X:ℝ)/(q.totient:ℝ)|
    let big := fun (L q : ℕ) => (q.divisors.filter (fun d => L<d ∧ d^2 ∣ q)).Nonempty
    ∀ A : ℝ, 0<A → ∃ C : ℝ, ∃ T : ℕ, 0<C ∧ ∀ X ≥ T,
      let L := ⌈(Real.log (X:ℝ))^(A+2)⌉₊
      let S := (R X).filter (fun q => ¬big L q)
      ∃ B : ℕ → ℝ, (∀ q ∈ S, ∀ a : ℕ, a.Coprime q → E X q a ≤ B q) ∧
        (∑ q ∈ S, B q) ≤ C*(X:ℝ)/(Real.log (X:ℝ))^A) : (
have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.Icc (1 : ℕ) ⌊(↑x1 : ℝ) ^ (3 / 5 : ℝ)⌋₊ | ¬Squarefree x2}; have x2 : ℕ → ℕ → ℕ → ℝ := fun (x2 x3 x4 : ℕ) => |∑ x5 ∈ Finset.Icc (1 : ℕ) x2 with x5 % x3 = x4 % x3, (ArithmeticFunction.vonMangoldt : ℕ → ℝ) x5 - (↑x2 : ℝ) / (↑x3.totient : ℝ)|; ∀ (x3 : ℝ), (0 : ℝ) < x3 → ∃ (x5 : ℝ) (x6 : ℕ), (0 : ℝ) < x5 ∧ ∀ (x7 : ℕ), x6 ≤ x7 → ∃ (x9 : ℕ → ℝ), (∀ x10 ∈ x1 x7, ∀ (x12 : ℕ), x12.Coprime x10 → x2 x7 x10 x12 ≤ x9 x10) ∧ ∑ x10 ∈ x1 x7, x9 x10 ≤ x5 * (↑x7 : ℝ) / Real.log (↑x7 : ℝ) ^ x3
) := by
  classical
  intro R E A hA
  obtain ⟨C,T,hC,hs⟩ := hSmall A hA
  refine ⟨12+C,max 4 T,by linarith,?_⟩
  intro X hX
  let t := Real.log (X:ℝ)
  let L := ⌈t^(A+2)⌉₊
  let big (q : ℕ) := (q.divisors.filter (fun d => L<d ∧ d^2 ∣ q)).Nonempty
  let S := (R X).filter (fun q => ¬big q)
  let D := (R X).filter big
  let F (q : ℕ) := 6*(X:ℝ)*t/(q:ℝ)
  have h4 : 4≤X := by omega
  have hxR : (4:ℝ)≤X := by exact_mod_cast h4
  have h1 : 1≤t := by
    calc 1 = Real.log (Real.exp 1) := (Real.log_exp 1).symm
         _ ≤ _ := Real.log_le_log (Real.exp_pos _) (Real.exp_one_lt_three.le.trans (by linarith))
  have ht : 0<t := by linarith
  have hL : t^(A+2) ≤ (L:ℝ) := Nat.le_ceil _
  have hLp : 1≤L := by
    have hh := (Real.one_le_rpow h1 (show 0≤A+2 by linarith)).trans hL
    exact_mod_cast hh
  obtain ⟨G,hlocal,hsum⟩ := hs X (le_trans (le_max_right _ _) hX)
  change ∀ q ∈ S, ∀ a : ℕ, a.Coprime q → E X q a ≤ G q at hlocal
  change (∑ q ∈ S, G q) ≤ C*(X:ℝ)/t^A at hsum
  obtain ⟨hpoint,hbig⟩ := hLarge X L h4 hLp
  have hcap : ⌊(X:ℝ)^(3/5:ℝ)⌋₊ ≤ X := Nat.floor_le_of_le (by
    calc (X:ℝ)^(3/5:ℝ) ≤ (X:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
         _ = _ := Real.rpow_one _)
  have hR (q : ℕ) (hq : q ∈ R X) : q ∈ Finset.Icc 1 X := by
    obtain ⟨hi,_⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1,(Finset.mem_Icc.mp hi).2.trans hcap⟩
  have hD : (∑ q ∈ D,F q) ≤ 12*(X:ℝ)*t^2/(L:ℝ) := by
    apply le_trans _ hbig
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro q hq
      obtain ⟨hRX,hb⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨hR q hRX,hb⟩
    · intro q _ _
      dsimp [F]
      positivity
  have hslack : 12*(X:ℝ)*t^2/(L:ℝ) ≤ 12*(X:ℝ)/t^A := by
    apply (div_le_div_iff₀ (by exact_mod_cast (show 0<L by omega)) (Real.rpow_pos_of_pos ht A)).2
    rw [Real.rpow_add ht,Real.rpow_two] at hL
    nlinarith only [mul_le_mul_of_nonneg_left hL (show 0≤12*(X:ℝ) by positivity)]
  let B (q : ℕ) := if big q then F q else G q
  refine ⟨B,?_,?_⟩
  · intro q hq a ha
    by_cases hb : big q
    · simpa only [B,ite_eq_left hb] using hpoint q (hR q hq) a
    · simpa only [B,ite_eq_right hb] using hlocal q (Finset.mem_filter.mpr ⟨hq,hb⟩) a ha
  · have hsplit := Finset.sum_filter_add_sum_filter_not (R X) big B
    have hd' : (∑ q ∈ D,B q) = ∑ q ∈ D,F q :=
      Finset.sum_congr rfl (fun q hq => ite_eq_left (Finset.mem_filter.mp hq).2)
    have hs' : (∑ q ∈ S,B q) = ∑ q ∈ S,G q :=
      Finset.sum_congr rfl (fun q hq => ite_eq_right (Finset.mem_filter.mp hq).2)
    change (∑ q ∈ D,B q)+(∑ q ∈ S,B q)=_ at hsplit
    rw [←hsplit,hd',hs']
    calc _ ≤ 12*(X:ℝ)/t^A + C*(X:ℝ)/t^A := add_le_add (hD.trans hslack) hsum
         _ = _ := by dsimp [t]; ring
