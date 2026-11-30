import Mathlib

/-! A cut of the frozen proposition L-goldbach-packet-resonant-prime-energy.

The parent bounds the bulk-prime energy carried by the resonant minor mask

  B n = (arcs n)ᶜ ∩ {t | 1/2 < K n t}

by the budget n/576.  This cut slices that mask by the depth of the doubling
resonance, at the level 3/4:

  deep part    A n = B n ∩ {t | 3/4 < K n t}
  shallow part C n = B n \ {t | 3/4 < K n t}

Each half is asked for the stronger budget n/1152.  The assembly uses only the
partition B n = A n ∪ C n, disjointness of the two halves, additivity of the
interval integral over disjoint measurable sets, and linear arithmetic over
n/1152 + n/1152 = n/576.  No arithmetic estimate enters the assembly, and both
children are closed propositions.
-/

-- child 1 zh: 深度共振半区 B n 交 K 大于 3/4 的部分，其主体能量在预算 n/1152 内的上界。
-- child 1 en: Energy budget n/1152 for the deep half of the mask, where K exceeds 3/4.
-- child 2 zh: 浅度共振半区 B n 去掉 K 大于 3/4 的部分，其主体能量在预算 n/1152 内的上界。
-- child 2 en: Energy budget n/1152 for the shallow half of the mask, where K stays at most 3/4.

theorem Conjectures.Cuts.Cutb7513b053b07d96ce60a0015
    (h₁ : let w := fun k : ℕ => if Nat.Prime k then Real.log (k:ℝ) else 0; let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (w : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (w k:ℂ)*E ((k:ℝ)*t)); let Q := fun n : ℕ => (Nat.log 2 (n+2))^2; let arcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n:ℝ)/((q:ℝ)*(n:ℝ))}; let low := fun (n k : ℕ) => if k^3≤n then w k else 0; let high := fun (n k : ℕ) => w k-low n k; let L := fun n : ℕ => max 1 (Nat.log 2 n / 2); let K := fun (n : ℕ) (t : ℝ) => (∑ j ∈ Finset.range (L n), Real.cos (2*Real.pi*(2:ℝ)^(j+1)*t))/(L n:ℝ); let B := fun n : ℕ => {t : ℝ | t ∉ arcs n ∧ (1:ℝ)/2 < K n t}; ∃ N : ℕ, ∀ n ≥ N, Even n → intervalIntegral ((B n ∩ {t : ℝ | (3:ℝ)/4 < K n t}).indicator (fun t => ‖S n (high n) t‖^2)) (0:ℝ) 1 MeasureTheory.volume ≤ (n:ℝ)/1152)
    (h₂ : let w := fun k : ℕ => if Nat.Prime k then Real.log (k:ℝ) else 0; let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (w : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (w k:ℂ)*E ((k:ℝ)*t)); let Q := fun n : ℕ => (Nat.log 2 (n+2))^2; let arcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n:ℝ)/((q:ℝ)*(n:ℝ))}; let low := fun (n k : ℕ) => if k^3≤n then w k else 0; let high := fun (n k : ℕ) => w k-low n k; let L := fun n : ℕ => max 1 (Nat.log 2 n / 2); let K := fun (n : ℕ) (t : ℝ) => (∑ j ∈ Finset.range (L n), Real.cos (2*Real.pi*(2:ℝ)^(j+1)*t))/(L n:ℝ); let B := fun n : ℕ => {t : ℝ | t ∉ arcs n ∧ (1:ℝ)/2 < K n t}; ∃ N : ℕ, ∀ n ≥ N, Even n → intervalIntegral ((B n \ {t : ℝ | (3:ℝ)/4 < K n t}).indicator (fun t => ‖S n (high n) t‖^2)) (0:ℝ) 1 MeasureTheory.volume ≤ (n:ℝ)/1152) :
    let w := fun k : ℕ => if Nat.Prime k then Real.log (k:ℝ) else 0; let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (w : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (w k:ℂ)*E ((k:ℝ)*t)); let Q := fun n : ℕ => (Nat.log 2 (n+2))^2; let arcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n:ℝ)/((q:ℝ)*(n:ℝ))}; let low := fun (n k : ℕ) => if k^3≤n then w k else 0; let high := fun (n k : ℕ) => w k-low n k; let I := fun (n:ℕ) (a b:ℕ→ℝ) => intervalIntegral (fun t => (arcs n)ᶜ.indicator (fun u => S n a u*S n b u*E (-(n:ℝ)*u)) t) (0:ℝ) 1 MeasureTheory.volume; let L := fun n : ℕ => max 1 (Nat.log 2 n / 2); let K := fun (n : ℕ) (t : ℝ) => (∑ j ∈ Finset.range (L n), Real.cos (2*Real.pi*(2:ℝ)^(j+1)*t))/(L n:ℝ); let B := fun n : ℕ => {t : ℝ | t ∉ arcs n ∧ (1:ℝ)/2 < K n t}; let U := fun (n : ℕ) (a : ℕ → ℝ) => intervalIntegral ((B n).indicator (fun t => ‖S n a t‖^2)) (0:ℝ) 1 MeasureTheory.volume; ∃ N : ℕ, ∀ n ≥ N, Even n → U n (high n) ≤ (n:ℝ)/576 := by
  intro w E S Q arcs low high I L K B U
  obtain ⟨N₁, k₁⟩ := h₁
  obtain ⟨N₂, k₂⟩ := h₂
  refine ⟨max N₁ N₂, fun n hn hev => ?_⟩
  have a₁ : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have a₂ : N₂ ≤ n := le_trans (le_max_right _ _) hn
  have hKcont : Continuous (K n) := by
    simp only [K]
    exact (continuous_finsetSum _ fun j _ =>
      Real.continuous_cos.comp (continuous_const.mul continuous_id)).div_const _
  have hKmeas : Measurable (K n) := hKcont.measurable
  have hArcs : MeasurableSet (arcs n) := by
    simp only [arcs, Set.ofPred_exists, Set.ofPred_and]
    refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun a => ?_
    refine (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
      ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter ?_)))
    exact measurableSet_le (by fun_prop) measurable_const
  have hB : MeasurableSet (B n) := by
    simp only [B, Set.ofPred_and]
    exact hArcs.compl.inter (measurableSet_lt measurable_const hKmeas)
  have hD : MeasurableSet {t : ℝ | (3:ℝ)/4 < K n t} :=
    measurableSet_lt measurable_const hKmeas
  have hSc : Continuous (S n (high n)) := by
    simp only [S, E]
    fun_prop
  have hFc : Continuous (fun t : ℝ => ‖S n (high n) t‖ ^ 2) := hSc.norm.pow 2
  have hadd : ∀ (g : ℝ → ℝ), Continuous g → ∀ (P R : Set ℝ),
      MeasurableSet P → MeasurableSet R → Disjoint P R →
      intervalIntegral (fun t => (P ∪ R).indicator g t) (0:ℝ) 1 MeasureTheory.volume =
        intervalIntegral (fun t => P.indicator g t) (0:ℝ) 1 MeasureTheory.volume +
        intervalIntegral (fun t => R.indicator g t) (0:ℝ) 1 MeasureTheory.volume := by
    intro g hg P R hP hR hd
    have hi : ∀ D : Set ℝ, MeasurableSet D →
        IntervalIntegrable (fun t => D.indicator g t) MeasureTheory.volume 0 1 := by
      intro D hDm
      have h0 := hg.intervalIntegrable (μ := MeasureTheory.volume) 0 1
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h0 ⊢
      exact h0.indicator hDm
    have hfun : (fun t => (P ∪ R).indicator g t) =
        fun t => P.indicator g t + R.indicator g t := by
      funext t
      rw [Set.indicator_union_of_disjoint hd]
    rw [hfun, intervalIntegral.integral_add (hi P hP) (hi R hR)]
  have hsplit : B n =
      (B n ∩ {t : ℝ | (3:ℝ)/4 < K n t}) ∪ (B n \ {t : ℝ | (3:ℝ)/4 < K n t}) := by
    rw [Set.inter_union_sdiff]
  have hdisj : Disjoint (B n ∩ {t : ℝ | (3:ℝ)/4 < K n t})
      (B n \ {t : ℝ | (3:ℝ)/4 < K n t}) := by
    rw [Set.disjoint_left]
    intro t ht ht2
    exact ht2.2 ht.2
  have hkey : U n (high n) =
      intervalIntegral ((B n ∩ {t : ℝ | (3:ℝ)/4 < K n t}).indicator
          (fun t => ‖S n (high n) t‖ ^ 2)) (0:ℝ) 1 MeasureTheory.volume +
        intervalIntegral ((B n \ {t : ℝ | (3:ℝ)/4 < K n t}).indicator
          (fun t => ‖S n (high n) t‖ ^ 2)) (0:ℝ) 1 MeasureTheory.volume := by
    have hU : U n (high n) =
        intervalIntegral ((B n).indicator (fun t => ‖S n (high n) t‖ ^ 2))
          (0:ℝ) 1 MeasureTheory.volume := rfl
    rw [hU]
    conv_lhs => rw [hsplit]
    exact hadd (fun t => ‖S n (high n) t‖ ^ 2) hFc _ _ (hB.inter hD) (hB.diff hD) hdisj
  have b₁ : intervalIntegral ((B n ∩ {t : ℝ | (3:ℝ)/4 < K n t}).indicator
        (fun t => ‖S n (high n) t‖ ^ 2)) (0:ℝ) 1 MeasureTheory.volume ≤ (n:ℝ)/1152 :=
    k₁ n a₁ hev
  have b₂ : intervalIntegral ((B n \ {t : ℝ | (3:ℝ)/4 < K n t}).indicator
        (fun t => ‖S n (high n) t‖ ^ 2)) (0:ℝ) 1 MeasureTheory.volume ≤ (n:ℝ)/1152 :=
    k₂ n a₂ hev
  linarith [hkey, b₁, b₂]