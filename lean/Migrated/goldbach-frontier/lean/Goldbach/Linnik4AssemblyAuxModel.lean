import Goldbach.Linnik4AssemblyAuxClass
import Goldbach.Linnik4AssemblyAuxCircle
import Goldbach.LinnikAssemblyAuxModel

/-!
# Module 4H, part 5: the model main term and the mixed term

Fix the cutoff `R = Q₂ X = ⌊x^β⌋` (the only cutoff used here). For a target
`n` the summands of `addCount` run over `(lo, hi]`, `lo = n - (N+1)`, `hi = min N (n-1)`. The
weights split the count into the three classes `t` mod 3 of the first summand, with factor
`W(t) W(n - t)`; the inadmissible classes have factor zero, and the factors sum to `λ₃(n)`.

* model: `Σ_t W W · Σ_{m ≡ t} g g = (hi - lo)·2C₂ λ₃(n) localMass3 n + O(W₁² + N τ)`
  (`model_model_add`, `S3_sub_le`), and `hi - lo = N + O(2^ℓ)` costs `2^ℓ log N = o(N)`;
* mixed: `Σ_{m ≡ t} f₂ g = Σ Λ g - Σ g g = (hi - lo)(sing/2 - S3/3) + O(W₁ √x L² + W₁²)` (GRH);
* patterns of degree at most four have targets in `[N - 4·2^ℓ, N + 4·2^ℓ]` (closed range,
  degree restriction used), all even and in `(0, 2N]`.
-/

namespace Goldbach

open Finset Filter Linnik Linnik4 ModelCount Linnik4Pairs
open scoped Classical

noncomputable section

namespace Linnik4Assembly

local notation "Λv" => ArithmeticFunction.vonMangoldt

/-! ## The window and the class split -/

def loW (N n : ℕ) : ℕ := n - (N + 1)
def hiW (N n : ℕ) : ℕ := min N (n - 1)

lemma window_eq (N n : ℕ) :
    (Icc 1 N).filter (fun m => m < n ∧ n - m ≤ N) = Ioc (loW N n) (hiW N n) := by
  ext m
  simp only [mem_filter, mem_Icc, mem_Ioc, loW, hiW]
  omega

lemma addCount_class (κ : ℝ) (a b : ℕ → ℝ) (N n : ℕ) :
    (addCount (fun m => ((wt κ m * a m : ℝ) : ℂ)) (fun m => ((wt κ m * b m : ℝ) : ℂ)) N n).re =
      ∑ t ∈ range 3, wt κ t * wt κ ((n + 3 - t) % 3) *
        ∑ m ∈ clsI (loW N n) (hiW N n) t, a m * b (n - m) := by
  unfold addCount
  rw [window_eq, Complex.re_sum]
  have hpt : ∀ m, (((wt κ m * a m : ℝ) : ℂ) * ((wt κ (n - m) * b (n - m) : ℝ) : ℂ)).re =
      wt κ m * wt κ (n - m) * (a m * b (n - m)) := by
    intro m
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  simp only [hpt]
  rw [← sum_fiberwise_of_maps_to (s := Ioc (loW N n) (hiW N n)) (t := range 3)
    (g := fun m => m % 3) (fun m _ => mem_range.mpr (Nat.mod_lt _ (by norm_num)))]
  refine sum_congr rfl fun t _ => ?_
  unfold clsI
  rw [mul_sum]
  refine sum_congr rfl fun m hm => ?_
  have hm' := mem_filter.mp hm
  have hmI := mem_Ioc.mp hm'.1
  have hmt : m % 3 = t := hm'.2
  have hmn : (n - m) % 3 = (n + 3 - t) % 3 := by
    simp only [hiW, loW] at hmI
    omega
  rw [wt_mod κ m, hmt, wt_mod κ (n - m), hmn]

lemma lam3_eq (κ : ℝ) (n : ℕ) :
    ∑ t ∈ range 3, wt κ t * wt κ ((n + 3 - t) % 3) = lam3 κ n := by
  rw [sum_range_succ, sum_range_succ, sum_range_one]
  obtain h0 | h1 | h2 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  · have a : (n + 3 - 1) % 3 = 2 := by omega
    have b : (n + 3 - 2) % 3 = 1 := by omega
    simp only [a, b, wt, lam3, h0]; norm_num; ring
  · have a : (n + 3 - 1) % 3 = 0 := by omega
    have b : (n + 3 - 2) % 3 = 2 := by omega
    simp only [a, b, wt, lam3, h1]; norm_num; ring
  · have a : (n + 3 - 1) % 3 = 1 := by omega
    have b : (n + 3 - 2) % 3 = 0 := by omega
    simp only [a, b, wt, lam3, h2]; norm_num; ring

lemma abs_wt_le (κ : ℝ) (n : ℕ) : |wt κ n| ≤ 1 + |κ| := by
  unfold wt
  have := abs_nonneg κ
  split_ifs
  · exact (abs_add_le _ _).trans (by simp)
  · exact (abs_sub _ _).trans (by simp)
  · simp; linarith

lemma abs_wt_mul_le (κ : ℝ) (a b : ℕ) : |wt κ a * wt κ b| ≤ (1 + |κ|) ^ 2 := by
  rw [abs_mul, sq]
  exact mul_le_mul (abs_wt_le κ a) (abs_wt_le κ b) (abs_nonneg _) (by positivity)

lemma abs_lam3_le (κ : ℝ) (n : ℕ) : |lam3 κ n| ≤ 3 * (1 + |κ|) ^ 2 := by
  rw [← lam3_eq]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ t ∈ range 3, |wt κ t * wt κ ((n + 3 - t) % 3)|
      ≤ ∑ _t ∈ range 3, (1 + |κ|) ^ 2 := sum_le_sum fun t _ => abs_wt_mul_le κ _ _
    _ = 3 * (1 + |κ|) ^ 2 := by simp

lemma gW_eq (κ : ℝ) (X : ℕ) : gW κ X = fun m => ((wt κ m * modelR (Q₂ X) m : ℝ) : ℂ) := by
  funext m
  unfold gW g₂ model
  push_cast
  ring

lemma fW_fun (κ : ℝ) (X : ℕ) : fW κ X = fun m => ((wt κ m * f2r X m : ℝ) : ℂ) :=
  funext (fW_eq κ X)

/-- A weighted sum over the three classes is controlled by its admissible classes. -/
lemma class_sum_le (κ : ℝ) (n : ℕ) (S : ℕ → ℝ) (B : ℝ) (hB0 : 0 ≤ B)
    (hS : ∀ t : ℕ, t < 3 → t % 3 ≠ 0 → (n + 3 - t) % 3 ≠ 0 → |S t| ≤ B) :
    |∑ t ∈ range 3, wt κ t * wt κ ((n + 3 - t) % 3) * S t| ≤ 3 * ((1 + |κ|) ^ 2 * B) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ t ∈ range 3, |wt κ t * wt κ ((n + 3 - t) % 3) * S t| ≤ (1 + |κ|) ^ 2 * B := by
    intro t ht
    have ht3 := mem_range.mp ht
    by_cases h1 : t % 3 = 0
    · rw [wt_zero_of h1]; simp only [zero_mul, abs_zero]; positivity
    by_cases h2 : (n + 3 - t) % 3 = 0
    · rw [wt_zero_of (show (n + 3 - t) % 3 % 3 = 0 by omega)]
      simp only [mul_zero, zero_mul, abs_zero]; positivity
    rw [abs_mul]
    exact mul_le_mul (abs_wt_mul_le κ _ _) (hS t ht3 h1 h2) (abs_nonneg _) (by positivity)
  calc _ ≤ ∑ _t ∈ range 3, (1 + |κ|) ^ 2 * B := sum_le_sum hterm
    _ = 3 * ((1 + |κ|) ^ 2 * B) := by simp

lemma window_facts {N n : ℕ} (hn : 0 < n) (hn2 : n ≤ 2 * N) :
    hiW N n < n ∧ loW N n ≤ hiW N n ∧ hiW N n ≤ N ∧
      0 ≤ ((hiW N n : ℕ) : ℝ) - (loW N n : ℕ) ∧ ((hiW N n : ℕ) : ℝ) - (loW N n : ℕ) ≤ N := by
  have h1 : hiW N n < n := by unfold hiW; omega
  have h2 : loW N n ≤ hiW N n := by unfold loW hiW; omega
  have h3 : hiW N n ≤ N := by unfold hiW; omega
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · have : ((loW N n : ℕ) : ℝ) ≤ (hiW N n : ℕ) := by exact_mod_cast h2
    linarith
  · have : ((hiW N n : ℕ) : ℝ) ≤ N := by exact_mod_cast h3
    have : (0 : ℝ) ≤ (loW N n : ℕ) := Nat.cast_nonneg _
    linarith

/-! ## Per-target estimates at the cutoff `Q₂` -/

lemma error_W {X : ℕ} (hX : 1 ≤ X) {C : ℝ} (hC : 0 ≤ C) :
    weightTotal (Q₂ X) * (C * Real.sqrt (x X) * L X ^ 2) + weightTotal (Q₂ X) ^ 2 ≤
      (7 * C + 17) * (x X ^ (9999 / 10000 : ℝ) * L X ^ 4) := by
  have h := error_terms hX hC
  have hW0 := weightTotal_nonneg (Q₂ X)
  have h1 : 0 ≤ 4 * Real.sqrt (Y X) * Real.log (Y X) ^ 2 := by positivity
  have h2 : 0 ≤ weightTotal (Q₂ X) * (C * Real.sqrt (x X) * L X ^ 2) := by positivity
  have h3 : 0 ≤ Real.log (Y X) * (C * Real.sqrt (x X) * L X ^ 2) := by
    have := Real.log_natCast_nonneg (Y X)
    positivity
  dsimp only at h
  linarith

/-- The model-model coefficient at one target, against the overlap length. -/
lemma model_target (twin : lk_twin) (κ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, ∀ n : ℕ, 0 < n → n ≤ 2 * Y X → Even n →
      |pat (gW κ X) (gW κ X) (Y X) n -
        (((hiW (Y X) n : ℕ) : ℝ) - (loW (Y X) n : ℕ)) * (2 * C₂ * seriesW κ n)| ≤
        δ * (Y X : ℝ) := by
  set K := (1 + |κ|) ^ 2 with hK
  have hK1 : 1 ≤ K := by rw [hK]; nlinarith [abs_nonneg κ]
  set η := δ / (12 * K) with hη
  have hη0 : 0 < η := by positivity
  filter_upwards [tau_small twin hη0, budget 17 hη0, eventually_ge_atTop 1] with X hτ hbud hX1
  intro n hn hn2 he
  obtain ⟨hhi, hlh, -, hd0, hdN⟩ := window_facts hn hn2
  set d := ((hiW (Y X) n : ℕ) : ℝ) - (loW (Y X) n : ℕ) with hd
  have hN : (Y X : ℝ) = 2 * x X := PowerSavingGap.cast_Y X
  have hx0 : 0 ≤ x X := by unfold x; positivity
  have hWsq : weightTotal (Q₂ X) ^ 2 ≤ η * x X := by
    have := error_W hX1 (le_refl (0 : ℝ))
    have h0 : 0 ≤ weightTotal (Q₂ X) * (0 * Real.sqrt (x X) * L X ^ 2) := by simp
    linarith
  obtain ⟨hT1, hT2⟩ := hτ n hn hn2 he
  have hS3 := S3_sub_le hn he hT1 hT2
  rw [gW_eq]
  unfold pat
  rw [addCount_class, show 2 * C₂ * seriesW κ n = ∑ t ∈ range 3, wt κ t * wt κ ((n + 3 - t) % 3) *
      (2 * C₂ * localMass3 n) by rw [← sum_mul, lam3_eq]; unfold seriesW; ring, mul_sum,
    ← sum_sub_distrib]
  have hrw : ∀ t ∈ range 3, wt κ t * wt κ ((n + 3 - t) % 3) *
      ∑ m ∈ clsI (loW (Y X) n) (hiW (Y X) n) t, modelR (Q₂ X) m * modelR (Q₂ X) (n - m) -
      d * (wt κ t * wt κ ((n + 3 - t) % 3) * (2 * C₂ * localMass3 n)) =
      wt κ t * wt κ ((n + 3 - t) % 3) *
        (∑ m ∈ clsI (loW (Y X) n) (hiW (Y X) n) t, modelR (Q₂ X) m * modelR (Q₂ X) (n - m) -
          d * (2 * C₂ * localMass3 n)) := fun t _ => by ring
  rw [sum_congr rfl hrw]
  have hB0 : 0 ≤ weightTotal (Q₂ X) ^ 2 + d * η := by positivity
  refine (class_sum_le κ n _ _ hB0 fun t ht3 h1 h2 => ?_).trans ?_
  · have hmm := model_model_add (Q₂ X) _ _ n t ht3 h1 h2 hhi hlh
    rw [← hd] at hmm
    have hdS : |d * (S3 (Q₂ X) n / 3) - d * (2 * C₂ * localMass3 n)| ≤ d * η := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hd0]
      exact mul_le_mul_of_nonneg_left hS3 hd0
    calc _ = |(∑ m ∈ clsI (loW (Y X) n) (hiW (Y X) n) t, modelR (Q₂ X) m * modelR (Q₂ X) (n - m) -
          d * (S3 (Q₂ X) n / 3)) + (d * (S3 (Q₂ X) n / 3) - d * (2 * C₂ * localMass3 n))| := by
            ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add hmm hdS)
  · have hdη : d * η ≤ (Y X : ℝ) * η := mul_le_mul_of_nonneg_right hdN hη0.le
    have hKη : 3 * K * (2 * η) * (Y X : ℝ) ≤ δ * (Y X : ℝ) / 2 := by
      have : 3 * K * (2 * η) = δ / 2 := by rw [hη]; field_simp; ring
      rw [this]; linarith [Nat.cast_nonneg (α := ℝ) (Y X)]
    have hxN : η * x X ≤ η * (Y X : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ hη0.le; linarith
    nlinarith

/-- The mixed coefficient at one target (GRH). -/
lemma mixed_target (H : DirichletLZerosOnLine) (twin : lk_twin) (κ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, ∀ n : ℕ, 0 < n → n ≤ 2 * Y X → Even n →
      |pat (fW κ X) (gW κ X) (Y X) n| ≤ δ * (Y X : ℝ) := by
  obtain ⟨C, hC, hlam⟩ := lam_model_add H
  set K := (1 + |κ|) ^ 2 with hK
  have hK1 : 1 ≤ K := by rw [hK]; nlinarith [abs_nonneg κ]
  set η := δ / (12 * K) with hη
  have hη0 : 0 < η := by positivity
  filter_upwards [tau_small twin hη0, budget (7 * C + 17) hη0, eventually_three_Q₂,
    eventually_ge_atTop 3] with X hτ hbud h3Q hX3
  intro n hn hn2 he
  obtain ⟨hhi, hlh, hhiN, hd0, hdN⟩ := window_facts hn hn2
  set d := ((hiW (Y X) n : ℕ) : ℝ) - (loW (Y X) n : ℕ) with hd
  have hN : (Y X : ℝ) = 2 * x X := PowerSavingGap.cast_Y X
  have hx0 : 0 ≤ x X := by unfold x; positivity
  have hE : weightTotal (Q₂ X) * (C * Real.sqrt (x X) * L X ^ 2) + weightTotal (Q₂ X) ^ 2 ≤
      η * x X := by
    have := error_W (X := X) (by omega) hC.le
    calc _ ≤ (7 * C + 17) * (x X ^ (9999 / 10000 : ℝ) * L X ^ 4) := this
      _ = (7 * C + 17) * x X ^ (9999 / 10000 : ℝ) * L X ^ 4 := by ring
      _ ≤ η * x X := hbud
  obtain ⟨hT1, hT2⟩ := hτ n hn hn2 he
  have hsg := sing_sub_S3_le hT1 hT2
  rw [gW_eq, fW_fun]
  unfold pat
  rw [addCount_class]
  have hB0 : 0 ≤ weightTotal (Q₂ X) * (C * Real.sqrt (x X) * L X ^ 2) +
      weightTotal (Q₂ X) ^ 2 + d * η := by
    have := weightTotal_nonneg (Q₂ X)
    positivity
  refine (class_sum_le κ n _ _ hB0 fun t ht3 h1 h2 => ?_).trans ?_
  · have hmm := model_model_add (Q₂ X) _ _ n t ht3 h1 h2 hhi hlh
    have hlm := hlam X (Q₂ X) _ _ n t hX3 h3Q (by unfold hiW; omega) hlh hhi ht3 h1 h2
    rw [← hd] at hmm hlm
    have hsplit : ∑ m ∈ clsI (loW (Y X) n) (hiW (Y X) n) t, f2r X m * modelR (Q₂ X) (n - m) =
        (∑ m ∈ clsI (loW (Y X) n) (hiW (Y X) n) t, Λv m * modelR (Q₂ X) (n - m) -
          d * (sing (Q₂ X) (3 * n) / 2)) -
        (∑ m ∈ clsI (loW (Y X) n) (hiW (Y X) n) t, modelR (Q₂ X) m * modelR (Q₂ X) (n - m) -
          d * (S3 (Q₂ X) n / 3)) + d * (sing (Q₂ X) (3 * n) / 2 - S3 (Q₂ X) n / 3) := by
      have hsub : ∑ m ∈ clsI (loW (Y X) n) (hiW (Y X) n) t, f2r X m * modelR (Q₂ X) (n - m) =
          ∑ m ∈ clsI (loW (Y X) n) (hiW (Y X) n) t, Λv m * modelR (Q₂ X) (n - m) -
            ∑ m ∈ clsI (loW (Y X) n) (hiW (Y X) n) t, modelR (Q₂ X) m * modelR (Q₂ X) (n - m) := by
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun m _ => ?_
        unfold f2r
        ring
      rw [hsub]
      ring
    rw [hsplit]
    have hds : |d * (sing (Q₂ X) (3 * n) / 2 - S3 (Q₂ X) n / 3)| ≤ d * η := by
      rw [abs_mul, abs_of_nonneg hd0]
      exact mul_le_mul_of_nonneg_left hsg hd0
    calc _ ≤ |(∑ m ∈ clsI (loW (Y X) n) (hiW (Y X) n) t, Λv m * modelR (Q₂ X) (n - m) -
          d * (sing (Q₂ X) (3 * n) / 2)) -
        (∑ m ∈ clsI (loW (Y X) n) (hiW (Y X) n) t, modelR (Q₂ X) m * modelR (Q₂ X) (n - m) -
          d * (S3 (Q₂ X) n / 3))| + |d * (sing (Q₂ X) (3 * n) / 2 - S3 (Q₂ X) n / 3)| :=
          abs_add_le _ _
      _ ≤ (|∑ m ∈ clsI (loW (Y X) n) (hiW (Y X) n) t, Λv m * modelR (Q₂ X) (n - m) -
          d * (sing (Q₂ X) (3 * n) / 2)| +
        |∑ m ∈ clsI (loW (Y X) n) (hiW (Y X) n) t, modelR (Q₂ X) m * modelR (Q₂ X) (n - m) -
          d * (S3 (Q₂ X) n / 3)|) + d * η := add_le_add (abs_sub _ _) hds
      _ ≤ _ := by linarith
  · have hdη : d * η ≤ (Y X : ℝ) * η := mul_le_mul_of_nonneg_right hdN hη0.le
    have hKη : 3 * K * (2 * η) * (Y X : ℝ) ≤ δ * (Y X : ℝ) / 2 := by
      have : 3 * K * (2 * η) = δ / 2 := by rw [hη]; field_simp; ring
      rw [this]; linarith [Nat.cast_nonneg (α := ℝ) (Y X)]
    have hxN : η * x X ≤ η * (Y X : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ hη0.le; linarith
    nlinarith

/-! ## Pattern targets -/

lemma powS_le {k l : ℕ} {s : Finset ℕ} (hs : s ⊆ Icc 1 l) (p : Fin k → s) :
    powS p ≤ k * 2 ^ l := by
  unfold powS
  calc ∑ i, 2 ^ ((p i : ℕ)) ≤ ∑ _i : Fin k, 2 ^ l :=
        sum_le_sum fun i _ => Nat.pow_le_pow_right (by norm_num)
          (mem_Icc.mp (hs (p i).2)).2
    _ = k * 2 ^ l := by simp

lemma powS_even {k l : ℕ} {s : Finset ℕ} (hs : s ⊆ Icc 1 l) (p : Fin k → s) :
    Even (powS p) := by
  unfold powS
  refine Finset.even_sum _ fun i _ => ?_
  have h1 := (mem_Icc.mp (hs (p i).2)).1
  exact (Nat.even_pow' (by omega)).mpr even_two

lemma evens_sub (l : ℕ) : evens l ⊆ Icc 1 l := filter_subset _ _
lemma odds_sub (l : ℕ) : odds l ⊆ Icc 1 l := filter_subset _ _

/-- Targets of a pattern of degree at most four. -/
lemma pattern_target {N : ℕ} (hN : Even N) (h16 : 16 * 2 ^ ell N ≤ N) {m : Mono}
    (hm : m.deg ≤ 4) (pe : Fin m.a → evens (ell N)) (po : Fin m.b → odds (ell N))
    (qe : Fin m.c → evens (ell N)) (qo : Fin m.d → odds (ell N)) :
    let n := N + powS qe + powS qo - (powS pe + powS po)
    0 < n ∧ n ≤ 2 * N ∧ Even n ∧ |(n : ℝ) - N| ≤ 4 * 2 ^ ell N := by
  intro n
  have h1 := powS_le (evens_sub _) pe
  have h2 := powS_le (odds_sub _) po
  have h3 := powS_le (evens_sub _) qe
  have h4 := powS_le (odds_sub _) qo
  have hdeg : m.a + m.b + m.c + m.d ≤ 4 := hm
  have hP : powS pe + powS po ≤ 4 * 2 ^ ell N := by
    have := Nat.add_le_add h1 h2
    have : (m.a + m.b) * 2 ^ ell N ≤ 4 * 2 ^ ell N := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have hQ : powS qe + powS qo ≤ 4 * 2 ^ ell N := by
    have := Nat.add_le_add h3 h4
    have : (m.c + m.d) * 2 ^ ell N ≤ 4 * 2 ^ ell N := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have hpos : 0 < 2 ^ ell N := pow_pos (by norm_num) _
  have hn : n = N + (powS qe + powS qo) - (powS pe + powS po) := by
    show N + powS qe + powS qo - (powS pe + powS po) = _; omega
  refine ⟨by omega, by omega, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := hN
    obtain ⟨b1, hb1⟩ := powS_even (evens_sub _) pe
    obtain ⟨b2, hb2⟩ := powS_even (odds_sub _) po
    obtain ⟨b3, hb3⟩ := powS_even (evens_sub _) qe
    obtain ⟨b4, hb4⟩ := powS_even (odds_sub _) qo
    exact ⟨a + b3 + b4 - b1 - b2, by omega⟩
  · have hcast : (n : ℝ) = (N : ℝ) + ((powS qe + powS qo : ℕ) : ℝ) -
        ((powS pe + powS po : ℕ) : ℝ) := by
      rw [hn, Nat.cast_sub (by omega), Nat.cast_add]
    have hP' : ((powS pe + powS po : ℕ) : ℝ) ≤ 4 * 2 ^ ell N := by exact_mod_cast hP
    have hQ' : ((powS qe + powS qo : ℕ) : ℝ) ≤ 4 * 2 ^ ell N := by exact_mod_cast hQ
    have h0P : (0 : ℝ) ≤ ((powS pe + powS po : ℕ) : ℝ) := Nat.cast_nonneg _
    have h0Q : (0 : ℝ) ≤ ((powS qe + powS qo : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [hcast, abs_le]
    constructor <;> linarith

lemma card_evens_le (l : ℕ) : (evens l).card ≤ l := by
  have := card_filter_le (Icc 1 l) (fun ν => Even ν)
  simp only [Nat.card_Icc, Nat.add_sub_cancel] at this
  exact this

lemma card_odds_le (l : ℕ) : (odds l).card ≤ l := by
  have := card_filter_le (Icc 1 l) (fun ν => Odd ν)
  simp only [Nat.card_Icc, Nat.add_sub_cancel] at this
  exact this

/-- A pattern count is at most `ℓ^deg` times a uniform bound on its targets. -/
lemma abs_patCount_le (N : ℕ) (m : Mono) (w : ℕ → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ (pe : Fin m.a → evens (ell N)) (po : Fin m.b → odds (ell N))
      (qe : Fin m.c → evens (ell N)) (qo : Fin m.d → odds (ell N)),
      |w (N + powS qe + powS qo - (powS pe + powS po))| ≤ B) :
    |patCount N m w| ≤ (ell N : ℝ) ^ m.deg * B := by
  unfold patCount
  calc _ ≤ ∑ _pe : Fin m.a → evens (ell N), ∑ _po : Fin m.b → odds (ell N),
        ∑ _qe : Fin m.c → evens (ell N), ∑ _qo : Fin m.d → odds (ell N), B := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun pe _ => ?_)
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun po _ => ?_)
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun qe _ => ?_)
        exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun qo _ => hB pe po qe qo)
    _ = ((evens (ell N)).card : ℝ) ^ m.a * ((odds (ell N)).card : ℝ) ^ m.b *
        ((evens (ell N)).card : ℝ) ^ m.c * ((odds (ell N)).card : ℝ) ^ m.d * B := by
        simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
          nsmul_eq_mul]
        push_cast
        ring
    _ ≤ (ell N : ℝ) ^ m.a * (ell N : ℝ) ^ m.b * (ell N : ℝ) ^ m.c * (ell N : ℝ) ^ m.d * B := by
        have hE : ((evens (ell N)).card : ℝ) ≤ ell N := by exact_mod_cast card_evens_le _
        have hO : ((odds (ell N)).card : ℝ) ≤ ell N := by exact_mod_cast card_odds_le _
        gcongr
    _ = (ell N : ℝ) ^ m.deg * B := by unfold Mono.deg; rw [pow_add, pow_add, pow_add]

/-- A signed pattern count is at most `(Σ |c_m|) ℓ⁴` times a uniform bound on all targets. -/
lemma abs_signedPat_le (N : ℕ) (D : Design) (hD : ∀ mc ∈ D, mc.1.deg ≤ 4) (w : ℕ → ℝ)
    {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ m : Mono, m.deg ≤ 4 → ∀ (pe : Fin m.a → evens (ell N)) (po : Fin m.b → odds (ell N))
      (qe : Fin m.c → evens (ell N)) (qo : Fin m.d → odds (ell N)),
      |w (N + powS qe + powS qo - (powS pe + powS po))| ≤ B) :
    |signedPat D N w| ≤ (D.map fun mc => |mc.2|).sum * ((ell N : ℝ) ^ 4 * B) := by
  induction D with
  | nil => simp [signedPat]
  | cons mc D ih =>
    have hD' : ∀ mc ∈ D, mc.1.deg ≤ 4 := fun mc' h => hD mc' (List.mem_cons_of_mem _ h)
    have hmc : mc.1.deg ≤ 4 := hD mc List.mem_cons_self
    have ih' := ih hD'
    simp only [signedPat, List.map_cons, List.sum_cons] at ih' ⊢
    have hp := abs_patCount_le N mc.1 w hB0 (hB mc.1 hmc)
    have hhead : |mc.2 * (ell N : ℝ) ^ (4 - mc.1.deg) * patCount N mc.1 w| ≤
        |mc.2| * ((ell N : ℝ) ^ 4 * B) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (ell N : ℝ) ^ (4 - mc.1.deg))]
      have : (ell N : ℝ) ^ (4 - mc.1.deg) * |patCount N mc.1 w| ≤ (ell N : ℝ) ^ 4 * B := by
        calc (ell N : ℝ) ^ (4 - mc.1.deg) * |patCount N mc.1 w|
            ≤ (ell N : ℝ) ^ (4 - mc.1.deg) * ((ell N : ℝ) ^ mc.1.deg * B) :=
              mul_le_mul_of_nonneg_left hp (by positivity)
          _ = (ell N : ℝ) ^ 4 * B := by
              rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hmc]
      calc |mc.2| * (ell N : ℝ) ^ (4 - mc.1.deg) * |patCount N mc.1 w|
          = |mc.2| * ((ell N : ℝ) ^ (4 - mc.1.deg) * |patCount N mc.1 w|) := by ring
        _ ≤ |mc.2| * ((ell N : ℝ) ^ 4 * B) := mul_le_mul_of_nonneg_left this (abs_nonneg _)
    calc _ ≤ |mc.2 * (ell N : ℝ) ^ (4 - mc.1.deg) * patCount N mc.1 w| +
          |(List.map (fun mc => mc.2 * (ell N : ℝ) ^ (4 - mc.1.deg) * patCount N mc.1 w) D).sum| :=
          abs_add_le _ _
      _ ≤ _ := by linarith

lemma patCount_sub' (N : ℕ) (m : Mono) (u w : ℕ → ℝ) (c : ℝ) :
    patCount N m (fun n => u n - c * w n) = patCount N m u - c * patCount N m w := by
  unfold patCount
  simp only [sum_sub_distrib, mul_sum]

/-- The signed model count minus its main term is the signed count of the per-target error. -/
lemma signedPat_model_sub (κ : ℝ) {N : ℕ} (hl : ell N ≠ 0) (D : Design)
    (hD : ∀ mc ∈ D, mc.1.deg ≤ 4) (v : ℕ → ℝ) :
    signedPat D N v - scale N * (2 * C₂ * signedMean4 κ D N) =
      signedPat D N (fun n => v n - (N : ℝ) * (2 * C₂ * seriesW κ n)) := by
  have hl' : (ell N : ℝ) ≠ 0 := by exact_mod_cast hl
  induction D with
  | nil => simp [signedPat, signedMean4]
  | cons mc D ih =>
    have hD' : ∀ mc ∈ D, mc.1.deg ≤ 4 := fun mc' h => hD mc' (List.mem_cons_of_mem _ h)
    have hmc : mc.1.deg ≤ 4 := hD mc List.mem_cons_self
    have ih' := ih hD'
    simp only [signedPat, signedMean4, List.map_cons, List.sum_cons] at ih' ⊢
    rw [show (fun n => v n - (N : ℝ) * (2 * C₂ * seriesW κ n)) =
      (fun n => v n - ((N : ℝ) * (2 * C₂)) * seriesW κ n) by funext n; ring, patCount_sub']
    rw [show (fun n => v n - (N : ℝ) * (2 * C₂ * seriesW κ n)) =
      (fun n => v n - ((N : ℝ) * (2 * C₂)) * seriesW κ n) by funext n; ring] at ih'
    have hpow : (ell N : ℝ) ^ (4 - mc.1.deg) = (ell N : ℝ) ^ 4 / (ell N : ℝ) ^ mc.1.deg :=
      pow_sub₀ _ hl' hmc
    rw [hpow, ← ih']
    unfold scale
    ring

lemma window_len {N n : ℕ} (hn : 0 < n) (_hn2 : n ≤ 2 * N) :
    |((hiW N n : ℕ) : ℝ) - (loW N n : ℕ) - N| ≤ |(n : ℝ) - N| + 1 := by
  by_cases h : n ≤ N
  · have h1 : hiW N n = n - 1 := by unfold hiW; omega
    have h2 : loW N n = 0 := by unfold loW; omega
    rw [h1, h2, Nat.cast_sub (by omega)]
    have : (n : ℝ) ≤ N := by exact_mod_cast h
    rw [abs_le, abs_of_nonpos (by linarith)]
    push_cast
    constructor <;> linarith
  · have h1 : hiW N n = N := by unfold hiW; omega
    have h2 : loW N n = n - (N + 1) := rfl
    rw [h1, h2, Nat.cast_sub (by omega)]
    have : (N : ℝ) < n := by exact_mod_cast (not_le.mp h)
    rw [abs_le, abs_of_pos (by linarith)]
    push_cast
    constructor <;> linarith

lemma localMass3_le_localMass (n : ℕ) : localMass3 n ≤ localMass n := by
  unfold localMass3 localMass
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun d _ _ => LinnikAssembly.hWeight_nonneg d)

/-- `|2 C₂ seriesW κ n| ≤ K L` for `0 < n ≤ 2N`. -/
lemma seriesW_abs_le {X n : ℕ} {C : ℝ} (κ : ℝ) (hC : 0 < C)
    (hpartial : ∀ t : ℕ, 1 ≤ t → ∑ d ∈ Icc 1 t, hWeight d ≤ C * (1 + Real.log t))
    (hX : 1 ≤ X) (hn1 : 0 < n) (hn2 : n ≤ 2 * Y X) :
    |2 * C₂ * seriesW κ n| ≤ (2 * |C₂| * (3 * (1 + |κ|) ^ 2) * C * 2) * L X := by
  have hx1 := PowerSavingShell.one_le_x hX
  have hL1 := PowerSavingGap.one_le_L X
  have hlm0 := localMass3_nonneg n
  have hlog : 1 + Real.log n ≤ 2 * L X := by
    have hn4 : (n : ℝ) ≤ 2 * (2 * x X) := by
      have : (n : ℝ) ≤ 2 * (Y X : ℝ) := by exact_mod_cast hn2
      rw [PowerSavingGap.cast_Y X] at this; linarith
    have h1 : Real.log n ≤ Real.log (2 * (2 * x X)) :=
      Real.log_le_log (by exact_mod_cast hn1) hn4
    rw [Real.log_mul (by norm_num) (by positivity)] at h1
    have h2 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9; linarith
    unfold L at hL1 ⊢
    linarith
  have hlm : localMass3 n ≤ C * (2 * L X) := by
    calc localMass3 n ≤ localMass n := localMass3_le_localMass n
      _ ≤ ∑ d ∈ Icc 1 n, hWeight d := LinnikAssembly.localMass_le_sum hn1
      _ ≤ C * (1 + Real.log n) := hpartial n hn1
      _ ≤ C * (2 * L X) := mul_le_mul_of_nonneg_left hlog hC.le
  unfold seriesW
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hlm0, abs_two]
  have hl3 := abs_lam3_le κ n
  have : |lam3 κ n| * localMass3 n ≤ (3 * (1 + |κ|) ^ 2) * (C * (2 * L X)) :=
    mul_le_mul hl3 hlm hlm0 (by positivity)
  calc 2 * |C₂| * (|lam3 κ n| * localMass3 n) ≤ 2 * |C₂| * ((3 * (1 + |κ|) ^ 2) * (C * (2 * L X))) :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := by ring

lemma sixteen_le {N : ℕ} (h1 : (2 : ℝ) ^ ell N ≤ (N : ℝ) / (16 * Real.log (N : ℝ) ^ 2))
    (hlg : 1 ≤ Real.log (N : ℝ)) : 16 * 2 ^ ell N ≤ N := by
  have hden : 0 < 16 * Real.log (N : ℝ) ^ 2 := by positivity
  have hP : (2 : ℝ) ^ ell N * (16 * Real.log (N : ℝ) ^ 2) ≤ N := (le_div_iff₀ hden).mp h1
  have hsq : 1 ≤ Real.log (N : ℝ) ^ 2 := by nlinarith
  have : ((16 * 2 ^ ell N : ℕ) : ℝ) ≤ N := by
    push_cast
    have h0 : (0 : ℝ) ≤ 2 ^ ell N := by positivity
    nlinarith
  exact_mod_cast this

end Linnik4Assembly

open Linnik4Assembly

/-- The signed model contribution, at the frozen cutoff `Q₂`. -/
theorem lk4_model_main_of (harith : lk_arithmetic) (hcut : lk_cutoff) (twin : lk_twin) :
    lk4_model_main := by
  intro κ D hD ε hε
  obtain ⟨-, ⟨C, hC, hpartial⟩, -⟩ := harith
  set A := (D.map fun mc => |mc.2|).sum with hA
  have hA0 : 0 ≤ A := by
    rw [hA]
    clear hD hA
    induction D with
    | nil => simp
    | cons mc D ih => simp only [List.map_cons, List.sum_cons]; positivity
  set δ := ε / (A + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  set K' := 2 * |C₂| * (3 * (1 + |κ|) ^ 2) * C * 2 with hK'
  have hK'0 : 0 ≤ K' := by positivity
  obtain ⟨X₄, -, hX₄⟩ := ps_log_budget_of (6 * K' / (δ / 2)) 1 1 (by norm_num)
  filter_upwards [model_target twin κ (half_pos hδ0), LinnikAssembly.tendsto_Y.eventually hcut.2.2.1,
    LinnikAssembly.eventually_log_Y_ge (max 1 (3 * K' / (δ / 2))),
    LinnikAssembly.tendsto_Y.eventually (hcut.1.eventually_ge_atTop 1), eventually_ge_atTop X₄,
    eventually_ge_atTop 1] with X hmod h1 h2 hl h4 hX1
  show |signedPat D (Y X) (pat (gW κ X) (gW κ X) (Y X)) -
    scale (Y X) * (2 * C₂ * signedMean4 κ D (Y X))| ≤ ε * scale (Y X)
  have hlg1 : 1 ≤ Real.log (Y X : ℝ) := le_trans (le_max_left _ _) h2
  have hKlg : 3 * K' ≤ δ / 2 * Real.log (Y X : ℝ) := by
    have := le_trans (le_max_right _ _) h2
    rw [div_le_iff₀ (half_pos hδ0)] at this
    linarith
  have hKL : 6 * (K' * L X) ≤ δ / 2 * (Y X : ℝ) := by
    have h4' := hX₄ X h4
    rw [pow_one, Real.rpow_one,
      abs_of_nonneg (div_nonneg (mul_nonneg (by norm_num) hK'0) (half_pos hδ0).le),
      div_mul_eq_mul_div, div_le_iff₀ (half_pos hδ0)] at h4'
    rw [PowerSavingGap.cast_Y X]
    have e1 : δ / 2 * (2 * x X) = 2 * (x X * (δ / 2)) := by ring
    have e2 : 6 * (K' * L X) = 6 * K' * L X := by ring
    have hx0 : 0 ≤ x X * (δ / 2) := by
      have : 0 ≤ x X := by unfold x; positivity
      positivity
    rw [e1, e2]
    linarith
  have hL : L X = 1 + Real.log (Y X : ℝ) := by rw [PowerSavingGap.cast_Y X]; rfl
  have hP : (2 : ℝ) ^ ell (Y X) * (16 * Real.log (Y X : ℝ) ^ 2) ≤ (Y X : ℝ) := by
    have hden : 0 < 16 * Real.log (Y X : ℝ) ^ 2 := by positivity
    exact (le_div_iff₀ hden).mp h1
  have h16 := sixteen_le h1 hlg1
  have hev : Even (Y X) := ⟨X, by unfold Y; ring⟩
  rw [signedPat_model_sub κ (by omega) D hD]
  have hY0 : (0 : ℝ) ≤ (Y X : ℝ) := Nat.cast_nonneg _
  have hbound := abs_signedPat_le (Y X) D hD
    (fun n => pat (gW κ X) (gW κ X) (Y X) n - ((Y X : ℕ) : ℝ) * (2 * C₂ * seriesW κ n))
    (B := δ * (Y X : ℝ)) (by positivity) (fun m hm pe po qe qo => by
      obtain ⟨hn0, hn2, hne, hnN⟩ := pattern_target hev h16 hm pe po qe qo
      set n := Y X + powS qe + powS qo - (powS pe + powS po)
      have hmt := hmod n hn0 hn2 hne
      have hS := seriesW_abs_le κ hC hpartial hX1 hn0 hn2
      have hwl := window_len hn0 hn2
      have hshift := LinnikAssembly.shift_cost_le (P := (2 : ℝ) ^ ell (Y X)) (K := K')
        (lg := Real.log (Y X : ℝ)) (Lx := L X) (N := (Y X : ℝ)) (s := |(n : ℝ) - Y X|)
        (S := 2 * C₂ * seriesW κ n) (pow_nonneg zero_le_two _) hK'0 (half_pos hδ0) hlg1 hL hP
        hKlg hKL hnN hS
      have hsplit : pat (gW κ X) (gW κ X) (Y X) n - (Y X : ℝ) * (2 * C₂ * seriesW κ n) =
          (pat (gW κ X) (gW κ X) (Y X) n -
            (((hiW (Y X) n : ℕ) : ℝ) - (loW (Y X) n : ℕ)) * (2 * C₂ * seriesW κ n)) +
          ((((hiW (Y X) n : ℕ) : ℝ) - (loW (Y X) n : ℕ)) - Y X) * (2 * C₂ * seriesW κ n) := by
        ring
      show |pat (gW κ X) (gW κ X) (Y X) n - (Y X : ℝ) * (2 * C₂ * seriesW κ n)| ≤ δ * (Y X : ℝ)
      rw [hsplit]
      have h2t : |((((hiW (Y X) n : ℕ) : ℝ) - (loW (Y X) n : ℕ)) - Y X) *
          (2 * C₂ * seriesW κ n)| ≤ (|(n : ℝ) - Y X| + 1) * |2 * C₂ * seriesW κ n| := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right hwl (abs_nonneg _)
      refine (abs_add_le _ _).trans ?_
      calc _ ≤ δ / 2 * (Y X : ℝ) + δ / 2 * (Y X : ℝ) / 3 := add_le_add hmt (h2t.trans hshift)
        _ ≤ δ * (Y X : ℝ) := by nlinarith)
  calc _ ≤ A * ((ell (Y X) : ℝ) ^ 4 * (δ * (Y X : ℝ))) := hbound
    _ ≤ ε * scale (Y X) := by
      unfold scale
      have hAδ : A * δ ≤ ε := by
        rw [hδ, mul_div_assoc']
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      have h0 : 0 ≤ (ell (Y X) : ℝ) ^ 4 * (Y X : ℝ) := by positivity
      calc A * ((ell (Y X) : ℝ) ^ 4 * (δ * (Y X : ℝ))) =
          (A * δ) * ((ell (Y X) : ℝ) ^ 4 * (Y X : ℝ)) := by ring
        _ ≤ ε * ((ell (Y X) : ℝ) ^ 4 * (Y X : ℝ)) := mul_le_mul_of_nonneg_right hAδ h0
        _ = _ := by ring

/-- The signed mixed contribution is `o(N ℓ⁴)` under GRH, at the frozen cutoff `Q₂`. -/
theorem lk4_mixed_of (hcut : lk_cutoff) (twin : lk_twin) : lk4_mixed := by
  intro H κ D hD ε hε
  set A := (D.map fun mc => |mc.2|).sum with hA
  have hA0 : 0 ≤ A := by
    rw [hA]
    clear hD hA
    induction D with
    | nil => simp
    | cons mc D ih => simp only [List.map_cons, List.sum_cons]; positivity
  set δ := ε / (A + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  filter_upwards [mixed_target H twin κ hδ0, LinnikAssembly.tendsto_Y.eventually hcut.2.2.1,
    LinnikAssembly.eventually_log_Y_ge 1] with X hmix h1 h2
  show |signedPat D (Y X) (pat (fW κ X) (gW κ X) (Y X))| ≤ ε * scale (Y X)
  have h16 := sixteen_le h1 h2
  have hev : Even (Y X) := ⟨X, by unfold Y; ring⟩
  have hbound := abs_signedPat_le (Y X) D hD (pat (fW κ X) (gW κ X) (Y X))
    (B := δ * (Y X : ℝ)) (by positivity) (fun m hm pe po qe qo => by
      obtain ⟨hn0, hn2, hne, -⟩ := pattern_target hev h16 hm pe po qe qo
      exact hmix _ hn0 hn2 hne)
  calc _ ≤ A * ((ell (Y X) : ℝ) ^ 4 * (δ * (Y X : ℝ))) := hbound
    _ ≤ ε * scale (Y X) := by
      unfold scale
      have hAδ : A * δ ≤ ε := by
        rw [hδ, mul_div_assoc']
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      have h0 : 0 ≤ (ell (Y X) : ℝ) ^ 4 * (Y X : ℝ) := by positivity
      calc A * ((ell (Y X) : ℝ) ^ 4 * (δ * (Y X : ℝ))) =
          (A * δ) * ((ell (Y X) : ℝ) ^ 4 * (Y X : ℝ)) := by ring
        _ ≤ ε * ((ell (Y X) : ℝ) ^ 4 * (Y X : ℝ)) := mul_le_mul_of_nonneg_right hAδ h0
        _ = _ := by ring

end
end Goldbach
