import Goldbach.DoubleSieve3SignsClassesC
import Goldbach.SieveRangeGapAuxClasses

/-! # Double sieve 3, module M2s: residue classes, part D

The nonprincipal twists of the physical weight on a subinterval `(lo, hi]` of either support, and
the uniform class estimate `ds3_classes_of`.

Copy of `SieveRange4MeanAuxClassesD`. The private stage-1 lemmas `norm_prime_interval` and
`recip_sqrt_sum_le` are copied (the first one for prime intervals below `X / u`, which is needed
for the majorant, whose support reaches `X`). The number of score levels is `4504`, the weight
bound `16000 log x`. -/

namespace Goldbach

open Finset
open scoped Classical

noncomputable section

namespace Ds3Signs

open SieveRangeMean (phi_eq_one_iff)
open SieveRangeGap (cutoff_cast_le log_X_le_L)

lemma prime_interval_sub_prefix {d lo hi : ℕ} (χ : DirichletCharacter ℂ d) (hlo : lo ≤ hi) :
    (∑ q ∈ (Ioc lo hi).filter Nat.Prime, χ (q : ZMod d)) =
      (∑ q ∈ (Icc 1 hi).filter Nat.Prime, χ (q : ZMod d)) -
      (∑ q ∈ (Icc 1 lo).filter Nat.Prime, χ (q : ZMod d)) := by
  have hs : (Ioc lo hi).filter Nat.Prime ∪ (Icc 1 lo).filter Nat.Prime =
      (Icc 1 hi).filter Nat.Prime := by
    ext q
    simp only [mem_union, mem_filter, mem_Icc, mem_Ioc]
    by_cases hq : q.Prime
    · simp only [hq, and_true]
      have := hq.pos
      omega
    · simp [hq]
  have hdis : Disjoint ((Ioc lo hi).filter Nat.Prime) ((Icc 1 lo).filter Nat.Prime) :=
    disjoint_left.mpr fun _ hq hq' =>
      (not_lt_of_ge (mem_Icc.mp (mem_filter.mp hq').1).2) (mem_Ioc.mp (mem_filter.mp hq).1).1
  apply eq_sub_of_add_eq
  rw [← sum_union hdis, hs]

/-- Prime sums over an interval below `X / u`, from the GRH prefix bound. -/
lemma norm_prime_interval {X u d : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (χ : DirichletCharacter ℂ d)
    (hprefix : ∀ y, 1 ≤ y → y ≤ Y X →
      ‖∑ q ∈ (Icc 1 y).filter Nat.Prime, χ (q : ZMod d)‖ ≤ C * Real.sqrt y * L X ^ 3)
    (hu : 0 < u) {lo hi : ℕ} (hhi : hi ≤ X / u) :
    ‖∑ q ∈ (Ioc lo hi).filter Nat.Prime, χ (q : ZMod d)‖ ≤
      2 * C * Real.sqrt (x X / u) * L X ^ 3 := by
  have hL : 0 ≤ L X := zero_le_one.trans (PowerSavingGap.one_le_L X)
  have hpref (y : ℕ) (hy : y ≤ X / u) :
      ‖∑ q ∈ (Icc 1 y).filter Nat.Prime, χ (q : ZMod d)‖ ≤ C * Real.sqrt (x X / u) * L X ^ 3 := by
    rcases Nat.eq_zero_or_pos y with rfl | hy₀
    · simp only [Icc_eq_empty_of_lt (by norm_num : (0 : ℕ) < 1), filter_empty, sum_empty, norm_zero]
      positivity
    · have hyX : y ≤ X := hy.trans (Nat.div_le_self _ _)
      have hyY : y ≤ Y X := by unfold Y; omega
      have hmul : y * u ≤ X := (Nat.le_div_iff_mul_le hu).mp hy
      have hy' : (y : ℝ) ≤ x X / (u : ℝ) :=
        (le_div_iff₀ (Nat.cast_pos.mpr hu)).mpr (by unfold x; exact_mod_cast hmul)
      exact (hprefix y hy₀ hyY).trans (by gcongr)
  by_cases hlo : lo ≤ hi
  · rw [prime_interval_sub_prefix χ hlo]
    exact (norm_sub_le _ _).trans
      ((add_le_add (hpref hi hhi) (hpref lo (hlo.trans hhi))).trans_eq (by ring))
  · have hempty : Ioc lo hi = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun n hn => ?_
      exact hlo ((mem_Ioc.mp hn).1.le.trans (mem_Ioc.mp hn).2)
    rw [hempty, filter_empty, sum_empty, norm_zero]
    positivity

lemma recip_sqrt_sum_le (V : ℕ) :
    (∑ u ∈ Icc 1 V, (Real.sqrt (u : ℝ))⁻¹) ≤ 2 * Real.sqrt V := by
  induction V with
  | zero => simp
  | succ V ih =>
    have hset : Icc 1 (V + 1) = insert (V + 1) (Icc 1 V) := by
      ext u
      simp only [mem_Icc, mem_insert]
      omega
    have hnot : V + 1 ∉ Icc 1 V := by simp
    have hs : 0 < Real.sqrt (↑(V + 1 : ℕ) : ℝ) := by positivity
    have hstep : (Real.sqrt (↑(V + 1 : ℕ) : ℝ))⁻¹ ≤
        2 * (Real.sqrt (↑(V + 1 : ℕ) : ℝ) - Real.sqrt V) := by
      apply (inv_le_iff_one_le_mul₀ hs).mpr
      have h1 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (V + 1))
      have h0 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) V)
      rw [Nat.cast_add, Nat.cast_one] at h1 ⊢
      nlinarith only [h1, h0, sq_nonneg (Real.sqrt ((V : ℝ) + 1) - Real.sqrt V)]
    rw [hset, sum_insert hnot]
    linarith only [hstep, ih]

lemma z_two_le {X : ℕ} (hX : 2 ≤ X) : 2 ≤ sr2Z X ds3Theta := by
  have hx : 1 < x X := by unfold x; exact_mod_cast (show 1 < X by omega)
  have h1 : 1 < x X ^ ds3Theta := Real.one_lt_rpow hx (by norm_num [ds3Theta])
  have : 1 < sr2Z X ds3Theta := by
    unfold sr2Z
    exact Nat.lt_ceil.mpr (by exact_mod_cast h1)
  omega

/-- One prime fibre: boundedly many prime intervals and one repeated top prime. -/
lemma fibre_bound {τ : DSTable} {plus : Bool} {X lo hi u d : ℕ} (hτ : ds3TableOK τ)
    (hX : 16 ≤ X) (hsub : Ioc lo hi ⊆ dsIv plus X) (hhi : hi ≤ X) {C : ℝ} (hC : 0 ≤ C)
    (χ : DirichletCharacter ℂ d)
    (hprefix : ∀ y, 1 ≤ y → y ≤ Y X →
      ‖∑ q ∈ (Icc 1 y).filter Nat.Prime, χ (q : ZMod d)‖ ≤ C * Real.sqrt y * L X ^ 3)
    (hu : u ∈ cofactorsDs X) :
    ‖∑ q ∈ primeFibre X lo hi u, dsWC (ds3W τ plus) X (u * q) * χ (↑(u * q) : ZMod d)‖ ≤
      4504 * (16000 * Real.log (x X)) * (2 * C * Real.sqrt (x X / u) * L X ^ 3) +
        16000 * Real.log (x X) := by
  have hu0 : 0 < u := (mem_Icc.mp (mem_filter.mp hu).1).1
  have hrough := (mem_filter.mp hu).2
  set B := 16000 * Real.log (x X) with hB
  set P := 2 * C * Real.sqrt (x X / u) * L X ^ 3 with hP
  have hlog : 0 ≤ Real.log (x X) := Real.log_natCast_nonneg X
  have hB0 : 0 ≤ B := by positivity
  have hL : 0 ≤ L X := zero_le_one.trans (PowerSavingGap.one_le_L X)
  have hP0 : 0 ≤ P := by positivity
  have hterm : ∀ q, ‖dsWC (ds3W τ plus) X (u * q) * χ (↑(u * q) : ZMod d)‖ ≤ B := by
    intro q
    rw [norm_mul, dsWC, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one _)).trans
      (weight_abs_le hτ plus hX)
  rw [← sum_filter_add_sum_filter_not (primeFibre X lo hi u) (fun q => topPrime u < q)]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · -- the strict part
    set F₁ := (primeFibre X lo hi u).filter (fun q => topPrime u < q) with hF₁
    by_cases hne : F₁.Nonempty
    · obtain ⟨q₁, hq₁⟩ := hne
      have hq₁f := (mem_filter.mp hq₁).1
      obtain ⟨hp₁, hI₁, hZ₁, -⟩ := (mem_primeFibre hu0).mp hq₁f
      have hω : u.primeFactors.card ≤ 7 := by
        have hI₁' := hsub hI₁
        have h7 := omega_le_seven (by omega) (by have := mem_Ioc.mp hI₁; omega) (iv_le hI₁')
          (phi_mul_prime' hrough hp₁ hZ₁)
        refine le_trans (card_le_card ?_) h7
        exact Nat.primeFactors_mono (dvd_mul_right u q₁) (Nat.mul_pos hu0 hp₁.pos).ne'
      have hZ2 := z_two_le (X := X) (by omega)
      have hmaps : ∀ q ∈ F₁, score X u q ∈ range 4504 := by
        intro q hq
        obtain ⟨hp, -, -, -⟩ := (mem_primeFibre hu0).mp (mem_filter.mp hq).1
        exact mem_range.mpr (score_lt hu0 hp.two_le hω)
      rw [← sum_fiberwise_of_maps_to hmaps]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ s ∈ range 4504, ‖∑ q ∈ F₁.filter (fun q => score X u q = s),
            dsWC (ds3W τ plus) X (u * q) * χ (↑(u * q) : ZMod d)‖
          ≤ ∑ _s ∈ range 4504, B * P := by
            refine sum_le_sum fun s _ => ?_
            set lo' := max (primeFibreLo X lo u) (topPrime u) with hlo'
            have hmono : ∀ q q', lo' < q → q ≤ q' → score X u q ≤ score X u q' := by
              intro q q' hq hqq
              have : sr2Z X ds3Theta - 1 ≤ lo' := by
                simp only [hlo', primeFibreLo]
                omega
              exact score_mono hu0 (by omega) hqq
            obtain ⟨a, b, hb, hab⟩ := level_interval (σ := score X u) (lo := lo')
              (hi := hi / u) hmono s
            have hset : F₁.filter (fun q => score X u q = s) = (Ioc a b).filter Nat.Prime := by
              rw [← hab]
              ext q
              simp only [hF₁, primeFibre, mem_filter, mem_Ioc, hlo', max_lt_iff]
              constructor
              · rintro ⟨⟨⟨⟨h1, h2⟩, hp⟩, htop⟩, hs⟩
                exact ⟨⟨⟨⟨h1, htop⟩, h2⟩, hs⟩, hp⟩
              · rintro ⟨⟨⟨⟨h1, htop⟩, h2⟩, hs⟩, hp⟩
                exact ⟨⟨⟨⟨h1, h2⟩, hp⟩, htop⟩, hs⟩
            rw [hset]
            by_cases hne' : ((Ioc a b).filter Nat.Prime).Nonempty
            · obtain ⟨q₀, hq₀⟩ := hne'
              have hq₀F : q₀ ∈ F₁.filter (fun q => score X u q = s) := by rwa [hset]
              have hconst : ∀ q ∈ (Ioc a b).filter Nat.Prime,
                  dsWC (ds3W τ plus) X (u * q) * χ (↑(u * q) : ZMod d) =
                    (ds3W τ plus X (u * q₀) : ℂ) * χ (u : ZMod d) * χ (q : ZMod d) := by
                intro q hq
                have hqF : q ∈ F₁.filter (fun q => score X u q = s) := by rwa [hset]
                obtain ⟨hqF₁, hqs⟩ := mem_filter.mp hqF
                obtain ⟨hq₀F₁, hq₀s⟩ := mem_filter.mp hq₀F
                obtain ⟨hqfib, hqtop⟩ := mem_filter.mp hqF₁
                obtain ⟨hq₀fib, hq₀top⟩ := mem_filter.mp hq₀F₁
                obtain ⟨hp, hqI, hqZ, -⟩ := (mem_primeFibre hu0).mp hqfib
                obtain ⟨hp₀, hq₀I, hq₀Z, -⟩ := (mem_primeFibre hu0).mp hq₀fib
                have hW : ds3W τ plus X (u * q) = ds3W τ plus X (u * q₀) := by
                  rcases le_total q q₀ with hle | hle
                  · exact weight_level_eq hu0 hrough hp hp₀ hqZ hq₀Z (hsub hqI) (hsub hq₀I)
                      hqtop hq₀top
                      (sameCells_of_score hu0 hp.two_le hle (hqs.trans hq₀s.symm))
                  · exact weight_level_eq hu0 hrough hp hp₀ hqZ hq₀Z (hsub hqI) (hsub hq₀I)
                      hqtop hq₀top (sameCells_symm
                      (sameCells_of_score hu0 hp₀.two_le hle (hq₀s.trans hqs.symm)))
                rw [dsWC, hW, Nat.cast_mul, map_mul]
                ring
              rw [sum_congr rfl hconst, ← mul_sum, norm_mul, norm_mul, Complex.norm_real,
                Real.norm_eq_abs]
              refine mul_le_mul ((mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one _)).trans
                (weight_abs_le hτ plus hX)) ?_ (norm_nonneg _) hB0
              exact norm_prime_interval hC χ hprefix hu0 (hb.trans (Nat.div_le_div_right hhi))
            · rw [not_nonempty_iff_eq_empty.mp hne', sum_empty, norm_zero]
              positivity
        _ = 4504 * B * P := by
            rw [sum_const, card_range, nsmul_eq_mul]
            push_cast
            ring
    · rw [not_nonempty_iff_eq_empty.mp hne, sum_empty, norm_zero]
      positivity
  · -- at most one repeated top prime
    have hcard : ((primeFibre X lo hi u).filter (fun q => ¬ topPrime u < q)).card ≤ 1 := by
      apply card_le_one.mpr
      intro a ha b hb
      obtain ⟨haf, hat⟩ := mem_filter.mp ha
      obtain ⟨hbf, hbt⟩ := mem_filter.mp hb
      have ha' := ((mem_primeFibre hu0).mp haf).2.2.2
      have hb' := ((mem_primeFibre hu0).mp hbf).2.2.2
      omega
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ _q ∈ (primeFibre X lo hi u).filter (fun q => ¬ topPrime u < q), B :=
          sum_le_sum fun q _ => hterm q
      _ = ((primeFibre X lo hi u).filter (fun q => ¬ topPrime u < q)).card * B := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ 1 * B := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hB0
      _ = B := one_mul B

lemma cofactor_limit_le {X : ℕ} (hX : 0 < X) :
    ((X / sr2Z X ds3Theta : ℕ) : ℝ) ≤ x X ^ (1 - ds3Theta) := by
  have hx : 0 < x X := Nat.cast_pos.mpr hX
  have hz : 0 < x X ^ ds3Theta := Real.rpow_pos_of_pos hx _
  have hceil : x X ^ ds3Theta ≤ (sr2Z X ds3Theta : ℝ) := Nat.le_ceil _
  have hmul : (X / sr2Z X ds3Theta) * sr2Z X ds3Theta ≤ X := Nat.div_mul_le_self X _
  calc ((X / sr2Z X ds3Theta : ℕ) : ℝ) ≤ x X / (sr2Z X ds3Theta : ℝ) :=
        (le_div_iff₀ (hz.trans_le hceil)).mpr (by unfold x; exact_mod_cast hmul)
    _ ≤ x X / x X ^ ds3Theta := div_le_div_of_nonneg_left hx.le hz hceil
    _ = x X ^ (1 : ℝ) / x X ^ ds3Theta := by rw [Real.rpow_one]
    _ = _ := (Real.rpow_sub hx _ _).symm

/-- The nonprincipal twists save `x^(θ/2)` up to logarithms. -/
lemma norm_twist {τ : DSTable} {plus : Bool} {X lo hi d : ℕ} (hτ : ds3TableOK τ) (hX : 16 ≤ X)
    (hsub : Ioc lo hi ⊆ dsIv plus X) (hlo : 1 ≤ lo) (hhi : hi ≤ X) {C : ℝ} (hC : 0 < C)
    (χ : DirichletCharacter ℂ d)
    (hprefix : ∀ y, 1 ≤ y → y ≤ Y X →
      ‖∑ q ∈ (Icc 1 y).filter Nat.Prime, χ (q : ZMod d)‖ ≤ C * Real.sqrt y * L X ^ 3) :
    ‖∑ j ∈ Ioc lo hi, dsWC (ds3W τ plus) X j * χ (j : ZMod d)‖ ≤
      (4504 * 16000 * 4 * C + 16000) * L X ^ 4 * x X ^ (1 - ds3Theta / 2) := by
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  have hx1 : 1 ≤ x X := by unfold x; exact_mod_cast (show 1 ≤ X by omega)
  have hlog : 0 ≤ Real.log (x X) := Real.log_natCast_nonneg X
  have hL1 : 1 ≤ L X := PowerSavingGap.one_le_L X
  have hlogL := log_X_le_L (X := X) (by omega)
  set V := X / sr2Z X ds3Theta with hV
  have hVx := cofactor_limit_le (X := X) (by omega)
  have hsqV : Real.sqrt (V : ℝ) ≤ x X ^ ((1 - ds3Theta) / 2) := by
    refine (Real.sqrt_le_sqrt hVx).trans_eq ?_
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx.le]
    congr 1
    ring
  rw [twist_by_largest hlo hhi χ (fun j hj => support_rough hj) (by omega)]
  have hcard : ((cofactorsDs X).card : ℝ) ≤ V := by
    have : (cofactorsDs X).card ≤ V := by
      refine (card_le_card (filter_subset _ _)).trans ?_
      rw [Nat.card_Icc]
      exact Nat.le_of_eq (by simp [hV])
    exact_mod_cast this
  calc ‖∑ u ∈ cofactorsDs X, ∑ q ∈ primeFibre X lo hi u,
        dsWC (ds3W τ plus) X (u * q) * χ (↑(u * q) : ZMod d)‖
      ≤ ∑ u ∈ cofactorsDs X, (4504 * (16000 * Real.log (x X)) *
          (2 * C * Real.sqrt (x X / u) * L X ^ 3) + 16000 * Real.log (x X)) :=
        (norm_sum_le _ _).trans
          (sum_le_sum fun u hu => fibre_bound hτ hX hsub hhi hC.le χ hprefix hu)
    _ = 4504 * 16000 * 2 * C * Real.log (x X) * L X ^ 3 * Real.sqrt (x X) *
          (∑ u ∈ cofactorsDs X, (Real.sqrt (u : ℝ))⁻¹) +
        16000 * Real.log (x X) * (cofactorsDs X).card := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_sum]
        congr 1
        · refine sum_congr rfl fun u _ => ?_
          rw [Real.sqrt_div hx.le, div_eq_mul_inv]
          ring
        · ring
    _ ≤ 4504 * 16000 * 2 * C * Real.log (x X) * L X ^ 3 * Real.sqrt (x X) *
          (2 * x X ^ ((1 - ds3Theta) / 2)) + 16000 * Real.log (x X) * x X ^ (1 - ds3Theta) := by
        apply add_le_add
        · apply mul_le_mul_of_nonneg_left _ (by positivity)
          calc (∑ u ∈ cofactorsDs X, (Real.sqrt (u : ℝ))⁻¹)
              ≤ ∑ u ∈ Icc 1 V, (Real.sqrt (u : ℝ))⁻¹ :=
                sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
            _ ≤ 2 * Real.sqrt V := recip_sqrt_sum_le V
            _ ≤ 2 * x X ^ ((1 - ds3Theta) / 2) := by linarith
        · exact mul_le_mul_of_nonneg_left (hcard.trans hVx) (by positivity)
    _ ≤ (4504 * 16000 * 4 * C + 16000) * L X ^ 4 * x X ^ (1 - ds3Theta / 2) := by
        have hsplit : Real.sqrt (x X) * x X ^ ((1 - ds3Theta) / 2) = x X ^ (1 - ds3Theta / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx]
          congr 1
          ring
        have hpow : x X ^ (1 - ds3Theta) ≤ x X ^ (1 - ds3Theta / 2) :=
          Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [ds3Theta])
        have hp0 : 0 ≤ x X ^ (1 - ds3Theta / 2) := by positivity
        have hL3 : L X ^ 3 ≤ L X ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
        have hL4 : L X ≤ L X ^ 4 := by
          calc L X = L X ^ 1 := (pow_one _).symm
            _ ≤ L X ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
        have e1 : 4504 * 16000 * 2 * C * Real.log (x X) * L X ^ 3 * Real.sqrt (x X) *
            (2 * x X ^ ((1 - ds3Theta) / 2)) =
            4504 * 16000 * 4 * C * (Real.log (x X) * L X ^ 3) * x X ^ (1 - ds3Theta / 2) := by
          rw [← hsplit]
          ring
        rw [e1]
        have h1 : Real.log (x X) * L X ^ 3 ≤ L X ^ 4 := by
          calc Real.log (x X) * L X ^ 3 ≤ L X * L X ^ 3 :=
                mul_le_mul_of_nonneg_right hlogL (by positivity)
            _ = L X ^ 4 := by ring
        have h2 : Real.log (x X) * x X ^ (1 - ds3Theta) ≤ L X ^ 4 * x X ^ (1 - ds3Theta / 2) :=
          mul_le_mul (hlogL.trans hL4) hpow (by positivity) (by positivity)
        have h3 : C * (Real.log (x X) * L X ^ 3) * x X ^ (1 - ds3Theta / 2) ≤
            C * L X ^ 4 * x X ^ (1 - ds3Theta / 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hC.le) hp0
        nlinarith

lemma coprime_of_rough {X j d : ℕ} (hd : 0 < d) (hdz : d < sr2Z X ds3Theta)
    (hrough : srPhi (sr2Z X ds3Theta) j = 1) : j.Coprime d := by
  obtain ⟨hj, hrough⟩ := phi_eq_one_iff.mp hrough
  apply (Nat.disjoint_primeFactors hj.ne' hd.ne').mp
  exact disjoint_left.mpr fun q hq hqd =>
    (not_le_of_gt (hdz.trans_le (hrough q hq))) (Nat.le_of_mem_primeFactors hqd)

lemma nu_eq (p : DS3Params) : srNu p.primeSide = 1 / 30 := by
  norm_num [srNu, DS3Params.primeSide, DS3Params.layoutProxy, SRParams2.primeSide]

lemma cutoff_lt_z {X : ℕ} (hX : 1 < X) (p : DS3Params) :
    srR₀ X p.primeSide < sr2Z X ds3Theta := by
  have hx : 1 < x X := Nat.one_lt_cast.mpr hX
  have hν : srNu p.primeSide < ds3Theta := by
    rw [nu_eq]
    norm_num [ds3Theta]
  exact Nat.cast_lt.mp ((cutoff_cast_le X p.primeSide).trans_lt
    ((Real.rpow_lt_rpow_of_exponent_lt hx hν).trans_le (Nat.le_ceil (x X ^ ds3Theta))))

end Ds3Signs

open Ds3Signs

/-- Class distribution of either physical weight on every subinterval of its support,
for moduli up to `x^(1/30)`. -/
theorem ds3_classes_of : ds3_classes := by
  intro H τ hτ plus p
  obtain ⟨C, hC, hprefix⟩ := sr_prime_character_of H
  obtain ⟨Xl, _, hlog⟩ := ps_log_budget_of (4504 * 16000 * 4 * C + 16000)
    (srEps p.primeSide) 4 (SieveRangeGap.eps_pos p.primeSide)
  refine ⟨max 16 Xl, by omega, ?_⟩
  intro X hX d b lo hi hd hdR hlo hlohi hhi
  have hX16 : 16 ≤ X := by omega
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  have : NeZero d := ⟨by omega⟩
  have hdX := hdR.trans (SieveRangeGap.cutoff_le_X (by omega) p.primeSide)
  have hdZ := hdR.trans_lt (cutoff_lt_z (by omega) p)
  have hsub : Ioc lo hi ⊆ dsIv plus X := Ioc_subset_Ioc hlo hhi
  have hhiX : hi ≤ X := by
    have : dsHi plus X ≤ X := by
      cases plus <;> simp only [dsHi, Bool.false_eq_true, if_false, if_true] <;> omega
    omega
  have hlo1 : 1 ≤ lo := by
    have : X / 4 ≤ dsLo plus X := by
      cases plus <;> simp only [dsLo, Bool.false_eq_true, if_false, if_true] <;> omega
    omega
  let E := (4504 * 16000 * 4 * C + 16000) * L X ^ 4 * x X ^ (1 - ds3Theta / 2)
  have hclass := class_error_of_twists (τ := τ) (plus := plus) (X := X) (lo := lo) (hi := hi)
    (b := b) (E := E) (by positivity)
    (fun j hj => coprime_of_rough hd hdZ (support_rough hj))
    (fun χ hχ => norm_twist hτ hX16 hsub hlo1 hhiX hC χ (hprefix X (by omega) d hdX χ hχ))
  have hbudget := hlog X (by omega)
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4504 * 16000 * 4 * C + 16000)] at hbudget
  calc _ ≤ E := hclass
    _ ≤ x X ^ srEps p.primeSide * x X ^ (1 - ds3Theta / 2) :=
      mul_le_mul_of_nonneg_right hbudget (Real.rpow_nonneg hx.le _)
    _ = _ := by rw [mul_comm, ← Real.rpow_add hx]

end
end Goldbach
