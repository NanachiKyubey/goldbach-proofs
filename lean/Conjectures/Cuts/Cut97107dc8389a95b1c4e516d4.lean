import Mathlib
import Conjectures.Cuts.Cut552e85acde57b644a7505471
import Conjectures.Cuts.Taskbeec5f5a5c694c24f6b05670

/-!
Li and Liu, arXiv:2610.15784v1, equations (8), (9), (12), (59), (62).
We use their signed count on the odd sites and the verified first moment.
Modulo three a power of two is alternately 1 and -1. For one, two, and
three independent balanced signs, the probabilities of a zero sum are
0, 1/2, and 1/4. Each nonzero residue has half the remaining probability.
An odd prime different from three occupies either reduced class modulo six.
The predicted signed means per site, in units of L cubed, are therefore
27/16 on multiples of three and 39/32 on the other two classes.
With the limiting class proportions, these constants contribute 993/1024
in units of 2*K*L^6. The baseline 241/128 leaves 935/1024 for the
variance inside the classes. The verified reflection estimate allows a
further 1/1024, covering both finite errors at the same truncation.
-/

-- child 1 zh: 对充分大的 K、L 和全部容许的截断 B，三类奇数位置上的带符号平均数除以 L³ 后，与模 3 主项的误差至多为万分之一。三整除位置的主项为 27/16，其余为 39/32。
-- child 1 en: For large K and L and every admissible cutoff B, the signed means on odd sites in each residue modulo three differ from their predicted multiples of L cubed by at most L cubed over 10000. The multiples are 27/16 on residue zero and 39/32 elsewhere.
-- child 2 zh: 给定 L 的任意下限，每个充分大的 K 均可选取同一对容许参数 L、B，使各项减去本类实际均值后的平方和不超过 1827/2000 乘以 2K L⁶。
-- child 2 en: Given any minimum exponent cap, every large K admits parameters for which the sum of squared deviations from the actual residue-class means is at most 1827/2000 times 2K times L to the sixth power.

theorem Conjectures.Cuts.Cut97107dc8389a95b1c4e516d4
    (hMeans : ∃ T L₀ : ℕ, ∀ K L B : ℕ, T ≤ K → L₀ ≤ L →
      B + 3 * 2^L ≤ K / 1000000 →
      let weight := fun (j x : ℕ) => ∑ a : Fin j → Fin L,
        let p := x - ∑ i : Fin j, 2 ^ ((a i).val + 1)
        if B < p ∧ p.Prime then Real.log p else 0
      let f := fun i : Fin K =>
        let x := 2 * i.val + 1
        weight 3 x - (L : ℝ) / 4 * weight 2 x - (L : ℝ)^2 / 16 * weight 1 x
      let sites := fun r : Fin 3 =>
        Finset.univ.filter fun i : Fin K => Fin.ofNat 3 (2 * i.val + 1) = r
      let mean := fun r : Fin 3 => (∑ i ∈ sites r, f i) / ((sites r).card : ℝ)
      ∀ r : Fin 3, |mean r - (if r = 0 then (27:ℝ)/16 else 39/32) * (L:ℝ)^3|
        ≤ (L:ℝ)^3 / 10000)
    (hWithin : ∀ L₀ : ℕ, ∃ T : ℕ, ∀ K : ℕ, T ≤ K →
      ∃ L B : ℕ, L₀ ≤ L ∧ B + 3 * 2^L ≤ K / 1000000 ∧
      let weight := fun (j x : ℕ) => ∑ a : Fin j → Fin L,
        let p := x - ∑ i : Fin j, 2 ^ ((a i).val + 1)
        if B < p ∧ p.Prime then Real.log p else 0
      let f := fun i : Fin K =>
        let x := 2 * i.val + 1
        weight 3 x - (L : ℝ) / 4 * weight 2 x - (L : ℝ)^2 / 16 * weight 1 x
      let sites := fun r : Fin 3 =>
        Finset.univ.filter fun i : Fin K => Fin.ofNat 3 (2 * i.val + 1) = r
      let mean := fun r : Fin 3 => (∑ i ∈ sites r, f i) / ((sites r).card : ℝ)
      (∑ r : Fin 3, ∑ i ∈ sites r, (f i - mean r)^2)
        ≤ (1827/2000:ℝ) * (2*(K:ℝ)) * (L:ℝ)^6) :
    (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → ∃ (x5 : ℕ) (x6 : ℕ), Nat.Prime x5 ∧ Nat.Prime x6 ∧ ∃ (x7 : Fin (6 : ℕ) → ℕ), x2 = x5 + x6 + ∑ x8 : Fin (6 : ℕ), (2 : ℕ) ^ (x7 x8 + (1 : ℕ)) ∧ x5 ≤ x6) := by
  classical
  obtain ⟨T₁, L₀, hMean⟩ := hMeans
  obtain ⟨T₂, hVar⟩ := hWithin (max 1 L₀)
  apply Exists.elim
    (Conjectures.Cuts.Cut552e85acde57b644a7505471
      Conjectures.Cuts.Taskbeec5f5a5c694c24f6b05670 ?_)
  · intro T ht
    refine ⟨T, fun N hN hEven => ?_⟩
    obtain ⟨p, q, hp, hq, a, ha⟩ := ht N hN hEven
    rcases le_total p q with hpq | hqp
    · exact ⟨p, q, hp, hq, a, ha, hpq⟩
    · exact ⟨q, p, hq, hp, a, by simpa only [Nat.add_comm q p] using ha, hqp⟩
  · refine ⟨max 100000 (max T₁ T₂), fun K hK => ?_⟩
    obtain ⟨L, B, hL, hcut, hV⟩ := hVar K (by omega)
    have hM := hMean K L B (by omega) (by omega) hcut
    refine ⟨L, B, by omega, hcut, ?_⟩
    let f : Fin K → ℝ := LinnikSix.signedWeight L B
    let residue (i : Fin K) : Fin 3 := Fin.ofNat 3 (2 * i.val + 1)
    let sites (r : Fin 3) := Finset.univ.filter fun i : Fin K => residue i = r
    let mean (r : Fin 3) := (∑ i ∈ sites r, f i) / ((sites r).card : ℝ)
    let c (r : Fin 3) : ℝ := if r = 0 then 27/16 else 39/32
    change ∀ r, |mean r - c r * (L:ℝ)^3| ≤ (L:ℝ)^3 / 10000 at hM
    change (∑ r, ∑ i ∈ sites r, (f i - mean r)^2) ≤
      (1827/2000:ℝ) * (2*(K:ℝ)) * (L:ℝ)^6 at hV
    change (∑ i, (f i)^2) ≤ _

    have pop (r : Fin 3) : ((sites r).card : ℝ) ≤ (K:ℝ)/3 + 1 := by
      have rem (i : Fin K) (hi : i ∈ sites r) : (residue i).val = r.val :=
        congrArg Fin.val (Finset.mem_filter.mp hi).2
      have bound : (sites r).card ≤ (Finset.range (K/3+1)).card := by
        apply Finset.card_le_card_of_injOn (fun i : Fin K => i.val / 3)
        · intro i _
          apply Finset.mem_range.mpr
          change i.val / 3 < K / 3 + 1
          exact Nat.lt_succ_of_le (Nat.div_le_div_right i.isLt.le)
        · intro i hi j hj hij
          apply Fin.ext
          have hi' := rem i hi
          have hj' := rem j hj
          simp only [residue, Fin.val_ofNat] at hi' hj'
          change i.val / 3 = j.val / 3 at hij
          omega
      rw [Finset.card_range] at bound
      have hn : 3*(sites r).card ≤ K+3 := by omega
      have hreal : (3:ℝ) * (sites r).card ≤ (K:ℝ)+3 := by exact_mod_cast hn
      linarith

    have cpos (r : Fin 3) : 0 ≤ c r := by dsimp [c]; split <;> norm_num
    have meanSq (r : Fin 3) : (mean r)^2 ≤
        (c r + 1/10000)^2 * (L:ℝ)^6 := by
      have hm := hM r
      have hc : 0 ≤ c r * (L:ℝ)^3 := mul_nonneg (cpos r) (by positivity)
      have ha : |mean r| ≤ (c r + 1/10000) * (L:ℝ)^3 := by
        calc
          _ = |(mean r - c r * (L:ℝ)^3) + c r * (L:ℝ)^3| := by ring_nf
          _ ≤ |mean r - c r * (L:ℝ)^3| + |c r * (L:ℝ)^3| := abs_add_le ..
          _ ≤ _ := by rw [abs_of_nonneg hc]; linarith
      calc
        _ = |mean r|^2 := (sq_abs _).symm
        _ ≤ ((c r + 1/10000) * (L:ℝ)^3)^2 := pow_le_pow_left₀ (abs_nonneg _) ha 2
        _ = _ := by ring

    have between : (∑ r : Fin 3, ((sites r).card : ℝ) * (mean r)^2) ≤
        (97/100:ℝ) * (2*(K:ℝ)) * (L:ℝ)^6 := by
      calc
        _ ≤ ∑ r : Fin 3, ((K:ℝ)/3 + 1) * ((c r + 1/10000)^2 * (L:ℝ)^6) := by
          apply Finset.sum_le_sum
          intro r _
          exact mul_le_mul (pop r) (meanSq r) (sq_nonneg _) (by positivity)
        _ = (((K:ℝ)/3 + 1) * (((27/16:ℝ) + 1/10000)^2 +
              2 * ((39/32:ℝ) + 1/10000)^2)) * (L:ℝ)^6 := by
          rw [Fin.sum_univ_three]
          norm_num [c]
          ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have hK' : (100000:ℝ) ≤ K := by exact_mod_cast (show 100000 ≤ K by omega)
          linarith only [hK']

    have decomp (r : Fin 3) : (∑ i ∈ sites r, (f i)^2) =
        (∑ i ∈ sites r, (f i - mean r)^2) + ((sites r).card : ℝ) * (mean r)^2 := by
      by_cases h : (sites r).card = 0
      · simp [Finset.card_eq_zero.mp h]
      have hn : ((sites r).card : ℝ) ≠ 0 := by exact_mod_cast h
      have hsum : (∑ i ∈ sites r, f i) = (sites r).card * mean r := by
        dsimp [mean]
        field_simp
      have hexp : (∑ i ∈ sites r, (f i - mean r)^2) =
          (∑ i ∈ sites r, (f i)^2) - (2 * mean r) * (∑ i ∈ sites r, f i) +
          (sites r).card * (mean r)^2 := by
        simp only [Finset.mul_sum]
        rw [← Finset.sum_sub_distrib]
        simp only [← nsmul_eq_mul, ← Finset.sum_const]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      rw [hexp, hsum]
      ring
    have total : (∑ i, (f i)^2) = (∑ r, ∑ i ∈ sites r, (f i - mean r)^2) +
          ∑ r, ((sites r).card : ℝ) * (mean r)^2 := by
      calc
        _ = ∑ r, ∑ i ∈ sites r, (f i)^2 :=
          (Finset.sum_fiberwise Finset.univ residue (fun i => (f i)^2)).symm
        _ = _ := by simp_rw [decomp, Finset.sum_add_distrib]
    rw [total]
    have hscale : 0 ≤ (K:ℝ) * (L:ℝ)^6 := by positivity
    linarith only [between, hV, hscale]
