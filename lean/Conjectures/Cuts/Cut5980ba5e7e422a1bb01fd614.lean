import Mathlib

open MeasureTheory

-- child 1 zh: 对充分大的偶数 n，保持弧宽 H/(qn)，将分母上界从 n 的三分之一次幂扩至十二分之五次幂。证明新增弧带上的原加权积分为 o(n)。
-- child 1 en: Along even n, bound the weighted integral over the newly covered arcs by o(n) when the denominator cutoff grows from n^(1/3) to n^(5/12) at the original radii.
-- child 2 zh: 对充分大的偶数 n，证明在分母上界扩至 n 的十二分之五次幂后，所有弧之外的原加权积分为 o(n)。
-- child 2 en: Along even n, bound the weighted integral outside all arcs up to the enlarged denominator cutoff n^(5/12) by o(n), using the original radii.

theorem Conjectures.Cuts.Cut5980ba5e7e422a1bb01fd614
    (hBand : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      let b := ⌊(n : ℝ) ^ (1/3 : ℝ)⌋₊
      let d := max b ⌊(n : ℝ) ^ (5/12 : ℝ)⌋₊
      let h : ℕ := 256 * b * (Nat.log 2 (n+2))^2
      let arcs := fun r : ℕ => {x : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ r ∧ a ≤ q ∧
        a.Coprime q ∧ |x - (a : ℝ)/q| ≤ (h : ℝ)/(q*n)}
      let u := ⌊(n : ℝ) ^ (1/16 : ℝ)⌋₊
      let l := ⌊(n : ℝ) ^ (1/4 : ℝ)⌋₊
      let w := fun m : ℕ => ∑ a ∈ m.divisors.filter (fun a => l < a ∧ a ≤ b ∧ u < m/a),
        (∑ k ∈ a.divisors.filter (fun k => u < k), ((ArithmeticFunction.moebius k : ℤ) : ℝ)) *
          ArithmeticFunction.vonMangoldt (m/a)
      let phase := fun x : ℝ => Complex.exp (((2*Real.pi*x : ℝ) : ℂ) * Complex.I)
      let s := fun x : ℝ => ∑ k ∈ Finset.range (n+1), (w k : ℂ) * phase ((k : ℝ)*x)
      ‖intervalIntegral ((arcs d \ arcs b).indicator (fun x => s x * s x * phase (-(n : ℝ)*x)))
        (0 : ℝ) 1 MeasureTheory.volume‖ ≤ ε * n)
    (hOuter : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      let b := ⌊(n : ℝ) ^ (1/3 : ℝ)⌋₊
      let d := max b ⌊(n : ℝ) ^ (5/12 : ℝ)⌋₊
      let h : ℕ := 256 * b * (Nat.log 2 (n+2))^2
      let arcs := fun r : ℕ => {x : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ r ∧ a ≤ q ∧
        a.Coprime q ∧ |x - (a : ℝ)/q| ≤ (h : ℝ)/(q*n)}
      let u := ⌊(n : ℝ) ^ (1/16 : ℝ)⌋₊
      let l := ⌊(n : ℝ) ^ (1/4 : ℝ)⌋₊
      let w := fun m : ℕ => ∑ a ∈ m.divisors.filter (fun a => l < a ∧ a ≤ b ∧ u < m/a),
        (∑ k ∈ a.divisors.filter (fun k => u < k), ((ArithmeticFunction.moebius k : ℤ) : ℝ)) *
          ArithmeticFunction.vonMangoldt (m/a)
      let phase := fun x : ℝ => Complex.exp (((2*Real.pi*x : ℝ) : ℂ) * Complex.I)
      let s := fun x : ℝ => ∑ k ∈ Finset.range (n+1), (w k : ℂ) * phase ((k : ℝ)*x)
      ‖intervalIntegral (((arcs d)ᶜ).indicator (fun x => s x * s x * phase (-(n : ℝ)*x)))
        (0 : ℝ) 1 MeasureTheory.volume‖ ≤ ε * n) :
    (let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (u k:ℂ)*E ((k:ℝ)*t)); let Q := fun n : ℕ => (Nat.log 2 (n+2))^2; let Q₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let H := fun n : ℕ => 256 * Q₁ n * Q n; let wideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}; let Λ := ArithmeticFunction.vonMangoldt; let μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ); let U := fun n : ℕ => ⌊(n:ℝ)^(1/16:ℝ)⌋₊; let B₁ := fun n : ℕ => ⌊(n:ℝ)^(1/4:ℝ)⌋₊; let B₂ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let τ₂ := fun (n m : ℕ) => ∑ a ∈ (Nat.divisors m).filter (fun a => B₁ n < a ∧ a ≤ B₂ n ∧ U n < m / a), (∑ d ∈ (Nat.divisors a).filter (fun d => U n < d), μ d) * Λ (m / a); let Jdeep := fun (n : ℕ) (u v : ℕ → ℝ) => intervalIntegral (fun t => (wideArcs n)ᶜ.indicator (fun x => S n u x * S n v x * E (-(n:ℝ)*x)) t) (0:ℝ) 1 MeasureTheory.volume; ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → ‖Jdeep n (τ₂ n) (τ₂ n)‖ ≤ e * (n : ℝ)) := by
  classical
  intro E S Q Q₁ H wideArcs Λ μ U B₁ B₂ τ₂ Jdeep ε hε
  obtain ⟨Nb, hb⟩ := hBand (ε / 2) (half_pos hε)
  obtain ⟨No, ho⟩ := hOuter (ε / 2) (half_pos hε)
  refine ⟨max Nb No, ?_⟩
  intro n hn heven
  let arcs (r : ℕ) := {x : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ r ∧ a ≤ q ∧
    a.Coprime q ∧ |x - (a : ℝ)/q| ≤ (H n : ℝ)/((q : ℝ)*n)}
  let d := max (Q₁ n) ⌊(n : ℝ) ^ (5/12 : ℝ)⌋₊
  let small := arcs (Q₁ n)
  let large := arcs d
  let f := fun x : ℝ => S n (τ₂ n) x * S n (τ₂ n) x * E (-(n : ℝ)*x)
  let J := fun A : Set ℝ => intervalIntegral (A.indicator f) (0 : ℝ) 1 volume
  have hsmall : small ⊆ large := by
    rintro x ⟨q, a, hq, hr, ha, hc, hx⟩
    exact ⟨q, a, hq, hr.trans (le_max_left _ _), ha, hc, hx⟩
  have hmeas (r : ℕ) : MeasurableSet (arcs r) := by
    dsimp only [arcs]
    simp only [Set.ofPred_exists]
    refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun a => ?_
    by_cases h : 1 ≤ q ∧ q ≤ r ∧ a ≤ q ∧ a.Coprime q
    · obtain ⟨hq, hr, ha, hc⟩ := h
      simp only [hq, hr, ha, true_and]
      have hinterval := measurableSet_le (f := fun x : ℝ => |x - (a : ℝ)/q|)
        (g := fun _ : ℝ => (H n : ℝ)/((q : ℝ)*n)) (by fun_prop) measurable_const
      convert hinterval using 1
      ext x
      exact ⟨fun hx => hx.2, fun hx => ⟨hc, hx⟩⟩
    · convert MeasurableSet.empty (α := ℝ) using 1
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hq, hr, ha, hc, _⟩
      exact h ⟨hq, hr, ha, hc⟩
  have hcont : Continuous f := by
    dsimp only [f, S, E]
    fun_prop
  have hint {A : Set ℝ} (hA : MeasurableSet A) :
      IntervalIntegrable (A.indicator f) volume 0 1 := by
    have hi := hcont.intervalIntegrable (μ := volume) 0 1
    exact ⟨hi.1.indicator hA, hi.2.indicator hA⟩
  have splitIntegral : J smallᶜ = J (large \ small) + J largeᶜ := by
    dsimp only [J]
    rw [← intervalIntegral.integral_add
      (hint ((hmeas d).diff (hmeas (Q₁ n)))) (hint (hmeas d).compl)]
    apply intervalIntegral.integral_congr
    intro x _
    change smallᶜ.indicator f x = (large \ small).indicator f x + largeᶜ.indicator f x
    by_cases hs : x ∈ small
    · simp [hs, hsmall hs]
    · by_cases hl : x ∈ large <;> simp [hs, hl]
  have hband : ‖J (large \ small)‖ ≤ ε / 2 * n :=
    hb n ((le_max_left _ _).trans hn) heven
  have houter : ‖J largeᶜ‖ ≤ ε / 2 * n :=
    ho n ((le_max_right _ _).trans hn) heven
  change ‖J smallᶜ‖ ≤ ε * n
  rw [splitIntegral]
  exact (norm_add_le _ _).trans ((add_le_add hband houter).trans_eq (by ring))
