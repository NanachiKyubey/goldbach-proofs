import Mathlib

-- child 1 zh: 原始频率对角项：充分大的偶数 n 上 Re(I n w w) 至少为负的 n 除以 1152。
-- child 1 en: Original-frequency diagonal term: for all sufficiently large even n, the real part of I n w w is at least minus n over 1152.
-- child 2 zh: 交叉项上界：充分大的偶数 n 上 Re(I n w (low n)) 至多为 n 除以 1152。
-- child 2 en: Cross term upper bound: for all sufficiently large even n, the real part of I n w (low n) is at most n over 1152.
-- child 3 zh: 低频对角项：充分大的偶数 n 上 Re(I n (low n) (low n)) 至少为负的 n 除以 1152。
-- child 3 en: Low-frequency diagonal term: for all sufficiently large even n, the real part of I n (low n) (low n) is at least minus n over 1152.

theorem Conjectures.Cuts.Cutb01f97c8e9fb6e057e408ecb
    (h₁ : have w : ℕ → ℝ := fun k => if Nat.Prime k then Real.log (k:ℝ) else 0; have E : ℝ → ℂ := fun x => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); have S : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun n w t => Finset.sum (Finset.range (n+1)) (fun k => (w k:ℂ)*E ((k:ℝ)*t)); have Q : ℕ → ℕ := fun n => (Nat.log 2 (n+2))^2; have arcs : ℕ → Set ℝ := fun n => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n:ℝ)/((q:ℝ)*(n:ℝ))}; have low : ℕ → ℕ → ℝ := fun n k => if k^3≤n then w k else 0; have I : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℂ := fun n a b => intervalIntegral (fun t => (arcs n)ᶜ.indicator (fun u => S n a u*S n b u*E (-(n:ℝ)*u)) t) (0:ℝ) 1 MeasureTheory.volume; ∃ N : ℕ, ∀ n ≥ N, Even n → -(n:ℝ)/1152 ≤ (I n w w).re)
    (h₂ : have w : ℕ → ℝ := fun k => if Nat.Prime k then Real.log (k:ℝ) else 0; have E : ℝ → ℂ := fun x => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); have S : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun n w t => Finset.sum (Finset.range (n+1)) (fun k => (w k:ℂ)*E ((k:ℝ)*t)); have Q : ℕ → ℕ := fun n => (Nat.log 2 (n+2))^2; have arcs : ℕ → Set ℝ := fun n => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n:ℝ)/((q:ℝ)*(n:ℝ))}; have low : ℕ → ℕ → ℝ := fun n k => if k^3≤n then w k else 0; have I : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℂ := fun n a b => intervalIntegral (fun t => (arcs n)ᶜ.indicator (fun u => S n a u*S n b u*E (-(n:ℝ)*u)) t) (0:ℝ) 1 MeasureTheory.volume; ∃ N : ℕ, ∀ n ≥ N, Even n → (I n w (low n)).re ≤ (n:ℝ)/1152)
    (h₃ : have w : ℕ → ℝ := fun k => if Nat.Prime k then Real.log (k:ℝ) else 0; have E : ℝ → ℂ := fun x => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); have S : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun n w t => Finset.sum (Finset.range (n+1)) (fun k => (w k:ℂ)*E ((k:ℝ)*t)); have Q : ℕ → ℕ := fun n => (Nat.log 2 (n+2))^2; have arcs : ℕ → Set ℝ := fun n => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n:ℝ)/((q:ℝ)*(n:ℝ))}; have low : ℕ → ℕ → ℝ := fun n k => if k^3≤n then w k else 0; have I : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℂ := fun n a b => intervalIntegral (fun t => (arcs n)ᶜ.indicator (fun u => S n a u*S n b u*E (-(n:ℝ)*u)) t) (0:ℝ) 1 MeasureTheory.volume; ∃ N : ℕ, ∀ n ≥ N, Even n → -(n:ℝ)/1152 ≤ (I n (low n) (low n)).re)
    : (let w := fun k : ℕ => if Nat.Prime k then Real.log (k:ℝ) else 0; let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (w : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (w k:ℂ)*E ((k:ℝ)*t)); let Q := fun n : ℕ => (Nat.log 2 (n+2))^2; let arcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n:ℝ)/((q:ℝ)*(n:ℝ))}; let low := fun (n k : ℕ) => if k^3≤n then w k else 0; let high := fun (n k : ℕ) => w k-low n k; let I := fun (n:ℕ) (a b:ℕ→ℝ) => intervalIntegral (fun t => (arcs n)ᶜ.indicator (fun u => S n a u*S n b u*E (-(n:ℝ)*u)) t) (0:ℝ) 1 MeasureTheory.volume; ∃ N : ℕ, ∀ n ≥ N, Even n → -(n:ℝ)/288 ≤ (I n (high n) (high n)).re) := by
  intro w E S Q arcs low high I
  obtain ⟨N₁, h₁⟩ := h₁
  obtain ⟨N₂, h₂⟩ := h₂
  obtain ⟨N₃, h₃⟩ := h₃
  refine ⟨max (max N₁ N₂) N₃, ?_⟩
  intro n hn he
  have n₁ : N₁ ≤ n := le_trans (le_trans (le_max_left N₁ N₂) (le_max_left (max N₁ N₂) N₃)) hn
  have n₂ : N₂ ≤ n := le_trans (le_trans (le_max_right N₁ N₂) (le_max_left (max N₁ N₂) N₃)) hn
  have n₃ : N₃ ≤ n := le_trans (le_max_right (max N₁ N₂) N₃) hn
  have b1 : -(n:ℝ)/1152 ≤ (I n w w).re := h₁ n n₁ he
  have b2 : (I n w (low n)).re ≤ (n:ℝ)/1152 := h₂ n n₂ he
  have b3 : -(n:ℝ)/1152 ≤ (I n (low n) (low n)).re := h₃ n n₃ he
  have hS : ∀ (a b : ℕ → ℝ) (t : ℝ), S n (fun k => a k - b k) t = S n a t - S n b t := by
    intro a b t
    dsimp only [S]
    have hterm : ∀ k ∈ Finset.range (n+1), ((a k - b k : ℝ) : ℂ) * E ((k:ℝ)*t)
        = (a k:ℂ)*E ((k:ℝ)*t) - (b k:ℂ)*E ((k:ℝ)*t) := by
      intro k _
      push_cast
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
  have harcs : IsClosed (arcs n) := by
    have hEq : arcs n = ⋃ q ∈ (Finset.Icc 1 (Q n) : Finset ℕ), ⋃ a ∈ (Finset.Icc 0 q : Finset ℕ),
        {t : ℝ | Nat.Coprime a q ∧ |t - (a:ℝ)/(q:ℝ)| ≤ (Q n:ℝ)/((q:ℝ)*(n:ℝ))} := by
      ext t
      simp only [arcs, Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_Icc]
      constructor
      · rintro ⟨q, a, h1, h2, h3, h4, h5⟩
        exact ⟨q, ⟨h1, h2⟩, a, ⟨Nat.zero_le a, h3⟩, h4, h5⟩
      · rintro ⟨q, hq, a, ha, h4, h5⟩
        obtain ⟨h1, h2⟩ := hq
        obtain ⟨_, h3⟩ := ha
        exact ⟨q, a, h1, h2, h3, h4, h5⟩
    rw [hEq]
    apply isClosed_biUnion_finset
    intro q hq
    apply isClosed_biUnion_finset
    intro a ha
    by_cases hc : Nat.Coprime a q
    · have hSet : {t : ℝ | Nat.Coprime a q ∧ |t - (a:ℝ)/(q:ℝ)| ≤ (Q n:ℝ)/((q:ℝ)*(n:ℝ))}
          = {t : ℝ | |t - (a:ℝ)/(q:ℝ)| ≤ (Q n:ℝ)/((q:ℝ)*(n:ℝ))} := by
        ext t
        exact ⟨fun h => h.2, fun h => ⟨hc, h⟩⟩
      rw [hSet]
      exact isClosed_le (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
    · have hSet : {t : ℝ | Nat.Coprime a q ∧ |t - (a:ℝ)/(q:ℝ)| ≤ (Q n:ℝ)/((q:ℝ)*(n:ℝ))}
          = (∅ : Set ℝ) := by
        ext t
        exact ⟨fun h => hc h.1, fun h => h.elim⟩
      rw [hSet]
      exact isClosed_empty
  have hmeas : MeasurableSet ((arcs n)ᶜ : Set ℝ) := harcs.measurableSet.compl
  have hE : Continuous E := by
    show Continuous (fun x : ℝ => Complex.exp ((((2:ℝ)*Real.pi*x : ℝ) : ℂ) * Complex.I))
    fun_prop
  have hSa : ∀ a : ℕ → ℝ, Continuous (S n a) := by
    intro a
    show Continuous (fun u => Finset.sum (Finset.range (n+1)) (fun k => (a k:ℂ)*E ((k:ℝ)*u)))
    apply continuous_finsetSum
    intro k _
    exact continuous_const.mul (hE.comp (continuous_const.mul continuous_id))
  have hint_cont : ∀ a b : ℕ → ℝ, Continuous (fun u => S n a u * S n b u * E (-(n:ℝ)*u)) := fun a b =>
    ((hSa a).mul (hSa b)).mul (hE.comp (continuous_const.mul continuous_id))
  have hint_on : ∀ a b : ℕ → ℝ, MeasureTheory.Integrable (fun u => S n a u * S n b u * E (-(n:ℝ)*u))
      (MeasureTheory.volume.restrict (Set.Ioc (0:ℝ) 1)) := fun a b => (hint_cont a b).integrableOn_Ioc
  have hint : ∀ a b : ℕ → ℝ, MeasureTheory.Integrable
      ((arcs n)ᶜ.indicator (fun u => S n a u * S n b u * E (-(n:ℝ)*u)))
      (MeasureTheory.volume.restrict (Set.Ioc (0:ℝ) 1)) := fun a b => (hint_on a b).indicator hmeas
  have hint0 : ∀ f : ℝ → ℂ, MeasureTheory.Integrable f (MeasureTheory.volume.restrict (Set.Ioc (1:ℝ) 0)) := by
    intro f
    rw [Set.Ioc_eq_empty_of_le (by norm_num), MeasureTheory.Measure.restrict_empty]
    exact MeasureTheory.integrable_zero_measure
  have hcongr : ∀ (f g : ℝ → ℂ), (∀ t, f t = g t) →
      (∫ x in (0:ℝ)..1, f x ∂MeasureTheory.volume) = (∫ x in (0:ℝ)..1, g x ∂MeasureTheory.volume) := by
    intro f g h
    have e1 : (∫ x in Set.Ioc (0:ℝ) 1, f x ∂MeasureTheory.volume) = (∫ x in Set.Ioc (0:ℝ) 1, g x ∂MeasureTheory.volume) :=
      MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall h)
    have e0 : (∫ x in Set.Ioc (1:ℝ) 0, f x ∂MeasureTheory.volume) = (∫ x in Set.Ioc (1:ℝ) 0, g x ∂MeasureTheory.volume) :=
      MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall h)
    show (∫ x in Set.Ioc (0:ℝ) 1, f x ∂MeasureTheory.volume) - (∫ x in Set.Ioc (1:ℝ) 0, f x ∂MeasureTheory.volume)
        = (∫ x in Set.Ioc (0:ℝ) 1, g x ∂MeasureTheory.volume) - (∫ x in Set.Ioc (1:ℝ) 0, g x ∂MeasureTheory.volume)
    rw [e1, e0]
  have hlin_sub : ∀ (f g : ℝ → ℂ), MeasureTheory.Integrable f (MeasureTheory.volume.restrict (Set.Ioc (0:ℝ) 1)) →
      MeasureTheory.Integrable g (MeasureTheory.volume.restrict (Set.Ioc (0:ℝ) 1)) →
      (∫ x in (0:ℝ)..1, f x - g x ∂MeasureTheory.volume)
        = (∫ x in (0:ℝ)..1, f x ∂MeasureTheory.volume) - (∫ x in (0:ℝ)..1, g x ∂MeasureTheory.volume) := by
    intro f g hf hg
    have s1 : (∫ x in Set.Ioc (0:ℝ) 1, f x - g x ∂MeasureTheory.volume)
        = (∫ x in Set.Ioc (0:ℝ) 1, f x ∂MeasureTheory.volume) - (∫ x in Set.Ioc (0:ℝ) 1, g x ∂MeasureTheory.volume) :=
      MeasureTheory.integral_sub hf hg
    have s0 : (∫ x in Set.Ioc (1:ℝ) 0, f x - g x ∂MeasureTheory.volume)
        = (∫ x in Set.Ioc (1:ℝ) 0, f x ∂MeasureTheory.volume) - (∫ x in Set.Ioc (1:ℝ) 0, g x ∂MeasureTheory.volume) :=
      MeasureTheory.integral_sub (hint0 _) (hint0 _)
    show (∫ x in Set.Ioc (0:ℝ) 1, f x - g x ∂MeasureTheory.volume) - (∫ x in Set.Ioc (1:ℝ) 0, f x - g x ∂MeasureTheory.volume)
        = ((∫ x in Set.Ioc (0:ℝ) 1, f x ∂MeasureTheory.volume) - (∫ x in Set.Ioc (1:ℝ) 0, f x ∂MeasureTheory.volume))
          - ((∫ x in Set.Ioc (0:ℝ) 1, g x ∂MeasureTheory.volume) - (∫ x in Set.Ioc (1:ℝ) 0, g x ∂MeasureTheory.volume))
    rw [s1, s0]
    ring
  have hlin_add : ∀ (f g : ℝ → ℂ), MeasureTheory.Integrable f (MeasureTheory.volume.restrict (Set.Ioc (0:ℝ) 1)) →
      MeasureTheory.Integrable g (MeasureTheory.volume.restrict (Set.Ioc (0:ℝ) 1)) →
      (∫ x in (0:ℝ)..1, f x + g x ∂MeasureTheory.volume)
        = (∫ x in (0:ℝ)..1, f x ∂MeasureTheory.volume) + (∫ x in (0:ℝ)..1, g x ∂MeasureTheory.volume) := by
    intro f g hf hg
    have a1 : (∫ x in Set.Ioc (0:ℝ) 1, f x + g x ∂MeasureTheory.volume)
        = (∫ x in Set.Ioc (0:ℝ) 1, f x ∂MeasureTheory.volume) + (∫ x in Set.Ioc (0:ℝ) 1, g x ∂MeasureTheory.volume) :=
      MeasureTheory.integral_add hf hg
    have a0 : (∫ x in Set.Ioc (1:ℝ) 0, f x + g x ∂MeasureTheory.volume)
        = (∫ x in Set.Ioc (1:ℝ) 0, f x ∂MeasureTheory.volume) + (∫ x in Set.Ioc (1:ℝ) 0, g x ∂MeasureTheory.volume) :=
      MeasureTheory.integral_add (hint0 _) (hint0 _)
    show (∫ x in Set.Ioc (0:ℝ) 1, f x + g x ∂MeasureTheory.volume) - (∫ x in Set.Ioc (1:ℝ) 0, f x + g x ∂MeasureTheory.volume)
        = ((∫ x in Set.Ioc (0:ℝ) 1, f x ∂MeasureTheory.volume) - (∫ x in Set.Ioc (1:ℝ) 0, f x ∂MeasureTheory.volume))
          + ((∫ x in Set.Ioc (0:ℝ) 1, g x ∂MeasureTheory.volume) - (∫ x in Set.Ioc (1:ℝ) 0, g x ∂MeasureTheory.volume))
    rw [a1, a0]
    ring
  have hIsym : ∀ (a b : ℕ → ℝ), I n a b = I n b a := by
    intro a b
    dsimp only [I]
    apply hcongr
    intro t
    by_cases ht : t ∈ (arcs n)ᶜ
    · simp only [Set.indicator_of_mem ht]
      ring
    · simp [Set.indicator_of_notMem ht]
  have hIsub : ∀ (a b c d : ℕ → ℝ), I n (fun k => a k - b k) (fun k => c k - d k)
      = I n a c - I n a d - I n b c + I n b d := by
    intro a b c d
    have hpt : ∀ t : ℝ, (arcs n)ᶜ.indicator (fun u => S n (fun k => a k - b k) u * S n (fun k => c k - d k) u * E (-(n:ℝ)*u)) t
        = (arcs n)ᶜ.indicator (fun u => S n a u * S n c u * E (-(n:ℝ)*u)) t
          - (arcs n)ᶜ.indicator (fun u => S n a u * S n d u * E (-(n:ℝ)*u)) t
          - (arcs n)ᶜ.indicator (fun u => S n b u * S n c u * E (-(n:ℝ)*u)) t
          + (arcs n)ᶜ.indicator (fun u => S n b u * S n d u * E (-(n:ℝ)*u)) t := by
      intro t
      by_cases ht : t ∈ (arcs n)ᶜ
      · simp only [Set.indicator_of_mem ht, hS]
        ring
      · simp [Set.indicator_of_notMem ht]
    have step1 : I n (fun k => a k - b k) (fun k => c k - d k) =
        (∫ x in (0:ℝ)..1,
          (arcs n)ᶜ.indicator (fun u => S n a u * S n c u * E (-(n:ℝ)*u)) x
            - (arcs n)ᶜ.indicator (fun u => S n a u * S n d u * E (-(n:ℝ)*u)) x
            - (arcs n)ᶜ.indicator (fun u => S n b u * S n c u * E (-(n:ℝ)*u)) x
            + (arcs n)ᶜ.indicator (fun u => S n b u * S n d u * E (-(n:ℝ)*u)) x ∂MeasureTheory.volume) :=
      hcongr _ _ hpt
    have hAC : MeasureTheory.Integrable (fun x => (arcs n)ᶜ.indicator (fun u => S n a u * S n c u * E (-(n:ℝ)*u)) x)
        (MeasureTheory.volume.restrict (Set.Ioc (0:ℝ) 1)) := hint a c
    have hAD : MeasureTheory.Integrable (fun x => (arcs n)ᶜ.indicator (fun u => S n a u * S n d u * E (-(n:ℝ)*u)) x)
        (MeasureTheory.volume.restrict (Set.Ioc (0:ℝ) 1)) := hint a d
    have hBC : MeasureTheory.Integrable (fun x => (arcs n)ᶜ.indicator (fun u => S n b u * S n c u * E (-(n:ℝ)*u)) x)
        (MeasureTheory.volume.restrict (Set.Ioc (0:ℝ) 1)) := hint b c
    have hBD : MeasureTheory.Integrable (fun x => (arcs n)ᶜ.indicator (fun u => S n b u * S n d u * E (-(n:ℝ)*u)) x)
        (MeasureTheory.volume.restrict (Set.Ioc (0:ℝ) 1)) := hint b d
    have h1 : MeasureTheory.Integrable (fun x => (arcs n)ᶜ.indicator (fun u => S n a u * S n c u * E (-(n:ℝ)*u)) x
          - (arcs n)ᶜ.indicator (fun u => S n a u * S n d u * E (-(n:ℝ)*u)) x)
        (MeasureTheory.volume.restrict (Set.Ioc (0:ℝ) 1)) := MeasureTheory.Integrable.sub hAC hAD
    have h2 : MeasureTheory.Integrable (fun x => (arcs n)ᶜ.indicator (fun u => S n a u * S n c u * E (-(n:ℝ)*u)) x
          - (arcs n)ᶜ.indicator (fun u => S n a u * S n d u * E (-(n:ℝ)*u)) x
          - (arcs n)ᶜ.indicator (fun u => S n b u * S n c u * E (-(n:ℝ)*u)) x)
        (MeasureTheory.volume.restrict (Set.Ioc (0:ℝ) 1)) := MeasureTheory.Integrable.sub h1 hBC
    rw [step1]
    rw [hlin_add (fun x => (arcs n)ᶜ.indicator (fun u => S n a u * S n c u * E (-(n:ℝ)*u)) x
            - (arcs n)ᶜ.indicator (fun u => S n a u * S n d u * E (-(n:ℝ)*u)) x
            - (arcs n)ᶜ.indicator (fun u => S n b u * S n c u * E (-(n:ℝ)*u)) x)
          (fun x => (arcs n)ᶜ.indicator (fun u => S n b u * S n d u * E (-(n:ℝ)*u)) x) h2 hBD,
        hlin_sub (fun x => (arcs n)ᶜ.indicator (fun u => S n a u * S n c u * E (-(n:ℝ)*u)) x
            - (arcs n)ᶜ.indicator (fun u => S n a u * S n d u * E (-(n:ℝ)*u)) x)
          (fun x => (arcs n)ᶜ.indicator (fun u => S n b u * S n c u * E (-(n:ℝ)*u)) x) h1 hBC,
        hlin_sub (fun x => (arcs n)ᶜ.indicator (fun u => S n a u * S n c u * E (-(n:ℝ)*u)) x)
          (fun x => (arcs n)ᶜ.indicator (fun u => S n a u * S n d u * E (-(n:ℝ)*u)) x) hAC hAD]
  have hI : I n (high n) (high n) = I n w w - I n w (low n) - I n (low n) w + I n (low n) (low n) :=
    hIsub w (low n) w (low n)
  have hsym : I n (low n) w = I n w (low n) := hIsym (low n) w
  rw [hI, hsym, Complex.add_re, Complex.sub_re, Complex.sub_re]
  linarith [b1, b2, b3]
