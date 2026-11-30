import Mathlib
import Conjectures.Cuts.Cut218d855612afdaffe0ceaada
import Conjectures.Cuts.Task71799e0ede6b7191722a0363
import Conjectures.Cuts.Task31e1f893f221331ee19710f3

open Finset Filter
open scoped BigOperators ComplexConjugate

namespace MixedPSFejer

open Finset Real LeanLab.BakerHarmanPintz1997.PortedVanDerCorput

noncomputable section

private theorem half_block_total {ι : Type*} (F : ι → ℕ → ℂ) (G : ℕ → ℝ) {p A : ℝ} {N : ℕ}
    (hp : 0 < p) (hA : 0 ≤ A) (hN : 1 ≤ N)
    (hG : ∀ k, 0 ≤ G k) (hF : ∀ t k, ‖F t k‖ ≤ G k)
    (hblock : ∀ X : ℕ, N ≤ X → ∀ t : ι,
      ‖∑ k ∈ Ioc (X / 2) X, F t k‖ ≤ A * ((X : ℝ) + 1)^p) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, ∀ t : ι,
      ‖∑ k ∈ range (X + 1), F t k‖ ≤ C * ((X : ℝ) + 1)^p := by
  let r := (3 / 4 : ℝ)^p
  have hr0 : 0 < r := Real.rpow_pos_of_pos (by norm_num) p
  have hr1 : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hp
  have hd : 0 < 1 - r := sub_pos.mpr hr1
  let K := ∑ k ∈ range (N + 1), G k
  have hK : 0 ≤ K := sum_nonneg (fun k _ => hG k)
  let C := 1 + K + A / (1 - r)
  have hC : 0 < C := by
    dsimp only [C]
    linarith only [hK, div_nonneg hA hd.le]
  have hKC : K ≤ C := by
    dsimp only [C]
    linarith only [div_nonneg hA hd.le]
  have hCA : C * r + A ≤ C := by
    have h : A ≤ C * (1 - r) := by
      apply (div_le_iff₀ hd).1
      dsimp only [C]
      linarith only [hK]
    linarith only [h, mul_sub C 1 r, mul_one C]
  refine ⟨C, hC, ?_⟩
  intro X
  induction X using Nat.strong_induction_on with
  | ind X ih =>
    intro t
    have hXbase : 1 ≤ (X : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) X]
    by_cases hXN : N ≤ X
    · have hX0 : 0 < X := by omega
      have hhalf : X / 2 < X := Nat.div_lt_self hX0 (by decide)
      have hpart : range (X + 1) = range (X / 2 + 1) ∪ Ioc (X / 2) X := by
        ext k
        simp only [mem_range, mem_union, mem_Ioc]
        omega
      have hdisj : Disjoint (range (X / 2 + 1)) (Ioc (X / 2) X) := by
        apply disjoint_left.2
        intro k hk₁ hk₂
        have := mem_range.1 hk₁
        have := (mem_Ioc.1 hk₂).1
        omega
      have hh₀ : ((X / 2 : ℕ) : ℝ) * 2 ≤ (X : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self X 2
      have hXr : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
      have hh : ((X / 2 : ℕ) : ℝ) + 1 ≤ (3 / 4 : ℝ) * ((X : ℝ) + 1) := by
        linarith only [hh₀, hXr]
      have hpowers : (((X / 2 : ℕ) : ℝ) + 1)^p ≤ r * ((X : ℝ) + 1)^p := by
        calc
          _ ≤ ((3 / 4 : ℝ) * ((X : ℝ) + 1))^p :=
            Real.rpow_le_rpow (by positivity) hh hp.le
          _ = _ := Real.mul_rpow (by norm_num) (by positivity)
      rw [hpart, sum_union hdisj]
      calc
        _ ≤ ‖∑ k ∈ range (X / 2 + 1), F t k‖ + ‖∑ k ∈ Ioc (X / 2) X, F t k‖ :=
          norm_add_le _ _
        _ ≤ C * (r * ((X : ℝ) + 1)^p) + A * ((X : ℝ) + 1)^p := add_le_add ((ih (X / 2) hhalf t).trans (mul_le_mul_of_nonneg_left hpowers hC.le))
            (hblock X hXN t)
        _ = (C * r + A) * ((X : ℝ) + 1)^p := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hCA (by positivity)
    · calc
        _ ≤ ∑ k ∈ range (X + 1), ‖F t k‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ range (X + 1), G k := sum_le_sum (fun k _ => hF t k)
        _ ≤ K := sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun k _ _ => hG k)
        _ ≤ C := hKC
        _ ≤ C * ((X : ℝ) + 1)^p := le_mul_of_one_le_right hC.le (Real.one_le_rpow hXbase hp.le)


private theorem mode_bound_pos {g : ℝ} (hg : (9/10:ℝ) ≤ g) (hg1 : g < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q h : ℕ), 1 ≤ h → ∀ t : ℝ,
      ‖∑ n ∈ range q, eK (t*n + (h:ℝ)*(n:ℝ)^g)‖ ≤
        C * Real.sqrt h * (q:ℝ)^(3/5:ℝ) := by
  let K := 256 + 64 / Real.sqrt (g * (1-g))
  have hg0 : 0 < g := by linarith
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let F := fun (i : ℝ × {h : ℕ // 1 ≤ h}) (n : ℕ) =>
    eK (i.1*n + (i.2.val:ℝ)*(n:ℝ)^g) / (Real.sqrt i.2.val : ℂ)
  have hs (h : ℕ) (hh : 1 ≤ h) : 1 ≤ Real.sqrt h := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg h)]
    exact_mod_cast hh
  have hall (i : ℝ × {h : ℕ // 1 ≤ h}) (n : ℕ) : ‖F i n‖ ≤ 1 := by
    simp only [F, norm_div, eK_norm, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_one_of_le₀ (hs _ i.2.property) (Real.sqrt_nonneg _)
  have hb (X : ℕ) (hX : 64 ≤ X) (i : ℝ × {h : ℕ // 1 ≤ h}) :
      ‖∑ n ∈ Ioc (X/2) X, F i n‖ ≤ (2*K) * ((X:ℝ)+1)^(3/5:ℝ) := by
    let x : ℝ := X-1
    have h64 : (64:ℝ) ≤ X := by exact_mod_cast hX
    have hx : 16 ≤ x := by dsimp [x]; linarith
    have hx1 : 1 ≤ x := by linarith
    have hx0 : 0 ≤ x := by linarith
    have h2 : (X:ℝ) ≤ 2*((X/2:ℕ):ℝ)+1 := by
      exact_mod_cast (show X ≤ 2*(X/2)+1 by omega)
    have ha : x / (2*((1:ℕ):ℝ)) ≤ ((X/2:ℕ):ℝ) := by dsimp [x]; norm_num; linarith
    have hbi : (X:ℝ) ≤ 2*x/((1:ℕ):ℝ) := by dsimp [x]; norm_num; linarith
    have hmain := PSScratch.TypeI.typeI_method1_inner (α := i.1) (u := 0)
      (g := g) (x := x) (h := i.2.val) (m := 1) (a_n := X/2) (b_n := X)
      hg0 hg1 le_rfl (by norm_num) hx i.2.property le_rfl
      (by omega) ha hbi (by norm_num; linarith)
    simp only [Nat.cast_one, one_mul, mul_one, add_zero] at hmain
    have hc (p : ℝ) (hp : p ≤ 3/5) : x^p ≤ ((X:ℝ)+1)^(3/5:ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hx1 hp).trans
        (Real.rpow_le_rpow hx0 (by dsimp [x]; linarith) (by norm_num))
    have hsq := hs _ i.2.property
    have hsqp : 0 < Real.sqrt i.2.val := by linarith
    have hinv : 1 / Real.sqrt i.2.val ≤ Real.sqrt i.2.val :=
      (div_le_one_of_le₀ hsq hsqp.le).trans hsq
    have h1 := mul_le_mul_of_nonneg_left (hc (g/2) (by linarith)) hsqp.le
    have h2' := mul_le_mul hinv (hc (1-g/2) (by linarith))
      (Real.rpow_nonneg hx0 _) hsqp.le
    dsimp only [F]
    rw [← Finset.sum_div, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hsqp.le, div_le_iff₀ hsqp]
    calc
      _ ≤ K * (Real.sqrt i.2.val * x^(g/2) + 1 / Real.sqrt i.2.val * x^(1-g/2)) := hmain
      _ ≤ K * (Real.sqrt i.2.val * ((X:ℝ)+1)^(3/5:ℝ) +
          Real.sqrt i.2.val * ((X:ℝ)+1)^(3/5:ℝ)) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2') hK
      _ = _ := by ring
  obtain ⟨C,hC,h⟩ := half_block_total F (fun _ => 1) (p:=3/5) (A:=2*K) (N:=64)
    (by norm_num) (by positivity) (by norm_num) (by simp) hall hb
  refine ⟨C,hC,?_⟩
  intro q h' hh t
  cases q with
  | zero => simp
  | succ X =>
    have hsqp : 0 < Real.sqrt h' := lt_of_lt_of_le (by norm_num) (hs h' hh)
    have haux := h X (t,⟨h',hh⟩)
    dsimp only [F] at haux
    rw [← Finset.sum_div, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hsqp.le, div_le_iff₀ hsqp] at haux
    simpa only [Nat.cast_succ, mul_right_comm C] using haux

private theorem mode_bound {g : ℝ} (hg : (9/10:ℝ) ≤ g) (hg1 : g < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) (h : ℤ), h ≠ 0 → ∀ t : ℝ,
      ‖∑ n ∈ range q, eK (t*n + (h:ℝ)*(n:ℝ)^g)‖ ≤
        C * Real.sqrt h.natAbs * (q:ℝ)^(3/5:ℝ) := by
  obtain ⟨C,hC,hb⟩ := mode_bound_pos hg hg1
  refine ⟨C,hC,?_⟩
  intro q h hn t
  have hh : 1 ≤ h.natAbs := by exact Nat.succ_le_of_lt (Int.natAbs_pos.mpr hn)
  rcases le_or_gt 0 h with hp|hp
  · have he : (h:ℝ) = (h.natAbs:ℝ) := by rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_nonneg hp]
    rw [he]
    exact hb q _ hh t
  · have he : (h:ℝ) = -(h.natAbs:ℝ) := by rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_nonpos hp.le, Int.cast_neg, neg_neg]
    have hsum : (∑ n ∈ range q, eK (t*n + (h:ℝ)*(n:ℝ)^g)) =
        (starRingEnd ℂ) (∑ n ∈ range q, eK (-t*n + (h.natAbs:ℝ)*(n:ℝ)^g)) := by
      rw [map_sum]
      apply sum_congr rfl
      intro n hn'
      rw [← eK_neg, he]
      congr 1
      ring
    rw [hsum, Complex.norm_conj]
    exact hb q _ hh (-t)

private theorem phase_fract (x : ℝ) (h : ℤ) :
    eK ((Int.fract x)*(h:ℝ)) = eK (x*(h:ℝ)) := by
  have he : x*(h:ℝ) = (Int.fract x)*(h:ℝ) + ((⌊x⌋ * h : ℤ):ℝ) := by
    push_cast
    rw [← add_mul, Int.fract_add_floor]
  rw [he, eK_add_intCast]

private theorem near_integer {x : ℝ} {j : ℕ} (hj : x ≤ (j:ℝ)) :
    min (Int.fract x) (1 - Int.fract x) ≤ (j:ℝ)-x := by
  rcases Int.fract_eq_zero_or_add_one_sub_ceil x with h|h
  · rw [h]
    simpa using sub_nonneg.mpr hj
  · have hc : ⌈x⌉ ≤ (j:ℤ) := Int.ceil_le.mpr (by exact_mod_cast hj)
    have hcr : ((⌈x⌉:ℤ):ℝ) ≤ (j:ℝ) := by exact_mod_cast hc
    calc
      _ ≤ 1 - Int.fract x := min_le_right _ _
      _ ≤ (j:ℝ)-x := by rw [h]; linarith

private theorem witness_near {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) (hnw : PSScratch.PSIndicator.psWitness g n) :
    let x := (n:ℝ)^g
    min (Int.fract x) (1 - Int.fract x) ≤ (n:ℝ)^(g-1) := by
  dsimp only
  obtain ⟨j,hj,hj'⟩ := (PSScratch.PSIndicator.witness_iff_interval hg hn).mp hnw
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have hd := (PSScratch.PSIndicator.increment_bounds hg hg1 hn0).2
  calc
    _ ≤ (j:ℝ) - (n:ℝ)^g := near_integer hj
    _ ≤ g*(n:ℝ)^(g-1) := by linarith
    _ ≤ (n:ℝ)^(g-1) := mul_le_of_le_one_left (Real.rpow_nonneg hn0.le _) hg1

private theorem single_kernel (m : ℕ) (hm : 1 ≤ m) :
    ∃ (c : ℤ → ℂ) (k : ℝ → ℝ),
      (∀ h, ‖c h‖ ≤ 2) ∧ (∀ x, 0 ≤ k x) ∧
      (∀ x, (k x : ℂ) = ∑ h ∈ Icc (-(m:ℤ)) m, c h * eK (x*(h:ℝ))) ∧
      ∀ x, (m:ℝ)*min (Int.fract x) (1-Int.fract x) ≤ 1 →
        (m:ℝ) ≤ (3*Real.pi)^2 * k x := by
  let T := Icc (-(m:ℤ)) (m:ℤ)
  obtain ⟨a,ha,hat⟩ := LeanLab.Song2020.Repair591FourierMajorant.fejer_majorant591 m m hm (by omega)
  let c := fun h : ℤ => (m:ℂ)*a h
  let A := fun x : ℝ => ∑ h ∈ T, a h * eK (x*(h:ℝ))
  let k := fun x : ℝ => (m:ℝ) * (A x).re
  have hmr : (0:ℝ)< m := by exact_mod_cast (show 0< m by omega)
  have ht (x : ℝ) :
      (A x).im = 0 ∧
      4 / (Real.pi^2*(1+2*(m:ℝ)*min (Int.fract x) (1-Int.fract x))^2) ≤ (A x).re := by
    have h := hat (Int.fract x) (Int.fract_nonneg _) (Int.fract_lt_one _)
    have he : (∑ l ∈ T, a l * LeanLab.Song2020.Repair591FourierMajorant.eC
        ((Int.fract x)*(l:ℝ))) = A x := by
      apply sum_congr rfl
      intro l hl
      rw [PSScratch.VaalerReduction.phase_eq]
      exact congrArg (a l * ·) (phase_fract x l)
    change (_ : ℂ).im = 0 ∧ _ ≤ (_:ℂ).re at h
    rw [he] at h
    exact h
  refine ⟨c,k,?_,?_,?_,?_⟩
  · intro h
    dsimp [c]
    rw [norm_mul, Complex.norm_natCast]
    calc
      _ ≤ (m:ℝ)*(2/(m:ℝ)) := mul_le_mul_of_nonneg_left (ha h) hmr.le
      _ = 2 := by field_simp
  · intro x
    have hc := (ht x).2
    exact mul_nonneg hmr.le (le_trans (by positivity) hc)
  · intro x
    have hA : ((A x).re : ℂ) = A x := by
      apply Complex.ext
      · simp
      · simpa using (ht x).1.symm
    dsimp only [k,c]
    push_cast
    rw [hA]
    dsimp only [A,T]
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro l hl
    ring
  · intro x hx
    let d := min (Int.fract x) (1-Int.fract x)
    have hd : 0 ≤ d := le_min (Int.fract_nonneg _) (sub_nonneg.mpr (Int.fract_lt_one _).le)
    have hD : 0 < Real.pi^2*(1+2*(m:ℝ)*d)^2 := by positivity
    have hD' : Real.pi^2*(1+2*(m:ℝ)*d)^2 ≤ (3*Real.pi)^2 := by
      have ht' : 0 ≤ 1+2*(m:ℝ)*d := by positivity
      have ht'' : 1+2*(m:ℝ)*d ≤ 3 := by change (m:ℝ)*d ≤ 1 at hx; linarith
      have hsq := pow_le_pow_left₀ ht' ht'' 2
      nlinarith only [mul_le_mul_of_nonneg_left hsq (sq_nonneg Real.pi)]
    have hh : 4 ≤ (A x).re * (Real.pi^2*(1+2*(m:ℝ)*d)^2) :=
      (div_le_iff₀ hD).mp (ht x).2
    have hp : 0 ≤ (A x).re := le_trans (by positivity) (ht x).2
    have hlarge := mul_le_mul_of_nonneg_left hD' hp
    have hsmall : 1 ≤ (A x).re * (3*Real.pi)^2 := by linarith
    have := mul_le_mul_of_nonneg_left hsmall hmr.le
    dsimp only [k]
    linarith only [this, mul_one (m:ℝ), mul_comm ((3*Real.pi)^2) ((m:ℝ)*(A x).re),
      mul_assoc (m:ℝ) (A x).re ((3*Real.pi)^2)]

private theorem single_error {g C : ℝ} (hC : 0 < C)
    (hB : ∀ (q : ℕ) (h : ℤ), h ≠ 0 → ∀ t : ℝ,
      ‖∑ n ∈ range q, eK (t*n + (h:ℝ)*(n:ℝ)^g)‖ ≤
        C * Real.sqrt h.natAbs * (q:ℝ)^(3/5:ℝ))
    {m q : ℕ} (hm : 1 ≤ m) (hq : 2 ≤ q)
    (hM : (m:ℝ) ≤ (q:ℝ)^(1/10:ℝ))
    (c : ℤ → ℂ) (k : ℝ → ℝ) (hc : ∀ h, ‖c h‖ ≤ 2)
    (hk : ∀ x, (k x : ℂ) = ∑ h ∈ Icc (-(m:ℤ)) m, c h * eK (x*(h:ℝ)))
    (t : ℝ) :
    ‖(∑ n ∈ range q, (k ((n:ℝ)^g):ℂ) * eK (t*n)) -
        c 0 * (∑ n ∈ range q, eK (t*n))‖ ≤ 6*C*(q:ℝ)^(3/4:ℝ) := by
  let T := Icc (-(m:ℤ)) (m:ℤ)
  let A := fun h : ℤ => ∑ n ∈ range q, eK (t*n+(h:ℝ)*(n:ℝ)^g)
  have h0 : (0:ℤ) ∈ T := mem_Icc.mpr ⟨by omega, by omega⟩
  have hsum :
      (∑ n ∈ range q, (k ((n:ℝ)^g):ℂ) * eK (t*n)) = ∑ h ∈ T, c h * A h := by
    simp_rw [hk, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro h hh
    dsimp only [A]
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro n hn
    rw [mul_assoc, ←eK_add]
    congr 2 <;> ring
  have hzero : A 0 = ∑ n ∈ range q, eK (t*n) := by simp [A]
  rw [hsum, ←hzero, ←sum_erase_add _ _ h0, add_sub_cancel_right]
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast (show 1≤q by omega)
  have hqp : (0:ℝ)< q := by linarith
  have hM1 : (1:ℝ) ≤ (q:ℝ)^(1/10:ℝ) := Real.one_le_rpow hq1 (by norm_num)
  have hcT : ((T.erase 0).card:ℝ) ≤ 3*(q:ℝ)^(1/10:ℝ) := by
    have hsize : T.card = 2*m+1 := by
      dsimp only [T]
      rw [Int.card_Icc]
      omega
    have hle : (T.erase 0).card ≤ 2*m+1 := (card_le_card (erase_subset _ _)).trans_eq hsize
    have hc' : ((T.erase 0).card:ℝ) ≤ 2*(m:ℝ)+1 := by exact_mod_cast hle
    linarith
  have hpt (h : ℤ) (hh : h ∈ T.erase 0) :
      ‖c h * A h‖ ≤ 2*C*(q:ℝ)^(1/20:ℝ)*(q:ℝ)^(3/5:ℝ) := by
    have ⟨hne,hmem⟩ := mem_erase.mp hh
    have ⟨hl,hr⟩ := mem_Icc.mp hmem
    have ha : (h.natAbs:ℤ) ≤ m := by rw [Int.natCast_natAbs]; exact abs_le.mpr ⟨hl,hr⟩
    have har : (h.natAbs:ℝ) ≤ m := by exact_mod_cast ha
    have hhq : Real.sqrt h.natAbs ≤ (q:ℝ)^(1/20:ℝ) := by
      calc
        _ ≤ Real.sqrt ((q:ℝ)^(1/10:ℝ)) := Real.sqrt_le_sqrt (har.trans hM)
        _ = _ := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hqp.le]; norm_num
    rw [norm_mul]
    have h1 := hB q h hne t
    calc
      _ ≤ 2 * (C * Real.sqrt h.natAbs * (q:ℝ)^(3/5:ℝ)) :=
        mul_le_mul (hc h) h1 (norm_nonneg _) (by norm_num)
      _ ≤ 2 * (C * (q:ℝ)^(1/20:ℝ) * (q:ℝ)^(3/5:ℝ)) := by gcongr
      _ = _ := by ring
  calc
    _ ≤ ∑ h ∈ T.erase 0, ‖c h * A h‖ := norm_sum_le _ _
    _ ≤ ∑ _h ∈ T.erase 0, (2*C*(q:ℝ)^(1/20:ℝ)*(q:ℝ)^(3/5:ℝ)) := sum_le_sum hpt
    _ = ((T.erase 0).card:ℝ) * (2*C*(q:ℝ)^(1/20:ℝ)*(q:ℝ)^(3/5:ℝ)) := by simp
    _ ≤ 3*(q:ℝ)^(1/10:ℝ) * (2*C*(q:ℝ)^(1/20:ℝ)*(q:ℝ)^(3/5:ℝ)) :=
      mul_le_mul_of_nonneg_right hcT (by positivity)
    _ = _ := by
      have he : (q:ℝ)^(1/10:ℝ)*(q:ℝ)^(1/20:ℝ)*(q:ℝ)^(3/5:ℝ) = (q:ℝ)^(3/4:ℝ) := by
        rw [← Real.rpow_add hqp, ← Real.rpow_add hqp]
        norm_num
      linear_combination (6*C)*he

private theorem whole_majorant {g : ℝ} (hg : (9/10:ℝ) ≤ g) (hg1 : g < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ q : ℕ, 2 ≤ q → ∃ (v : ℕ → ℝ) (b : ℂ),
      (∀ n, 1 ≤ v n) ∧
      (∀ n, 1 ≤ n → n < q → PSScratch.PSIndicator.psWitness g n →
        (n:ℝ)^(1-g) ≤ K*v n) ∧
      ‖b‖ ≤ K*(1+Real.log q) ∧
      ∀ t : ℝ, ‖(∑ n ∈ range q, (v n:ℂ)*eK (t*n)) -
        b*(∑ n ∈ range q, eK (t*n))‖ ≤ K*(q:ℝ)^(4/5:ℝ) := by
  classical
  obtain ⟨C,hC,hB⟩ := mode_bound hg hg1
  let M := fun j : ℕ => 2^j
  have hMp (j : ℕ) : 1 ≤ M j := Nat.one_le_pow j 2 (by decide)
  choose c k hc hk hek hkm using fun j : ℕ => single_kernel (M j) (hMp j)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let B : ℝ := 1 + 20 / Real.log 2
  have hB1 : 1 ≤ B := by dsimp [B]; linarith [div_nonneg (by norm_num : (0:ℝ) ≤ 20) hl2.le]
  let K := 1 + 2*(3*Real.pi)^2 + 3*B + 6*C*B
  have hK : 0 < K := by dsimp [K]; positivity
  have hKa : 2*(3*Real.pi)^2 ≤ K := by dsimp [K]; nlinarith [mul_nonneg hC.le (show 0≤B by linarith)]
  have hKb : 3*B ≤ K := by dsimp [K]; nlinarith [mul_nonneg hC.le (show 0≤B by linarith), sq_nonneg (3*Real.pi)]
  have hKc : 6*C*B ≤ K := by dsimp [K]; nlinarith [sq_nonneg (3*Real.pi)]
  refine ⟨K,hK,?_⟩
  intro q hq
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast (show 1≤q by omega)
  have hqp : (0:ℝ) < q := by linarith
  have hqlog : 0 ≤ Real.log q := Real.log_nonneg hq1
  let A : ℕ := ⌊(q:ℝ)^(1/10:ℝ)⌋₊
  let L := Nat.log 2 A
  let J := range (L+1)
  have ha : 1 ≤ A := (Nat.le_floor_iff (Real.rpow_nonneg hqp.le _)).mpr
    (by simpa only [Nat.cast_one] using Real.one_le_rpow hq1 (by norm_num : 0≤(1/10:ℝ)))
  have haR : (A:ℝ) ≤ (q:ℝ)^(1/10:ℝ) := Nat.floor_le (Real.rpow_nonneg hqp.le _)
  have hAq : A ≤ q := by
    have h : (A:ℝ) ≤ q := haR.trans (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hq1 (show (1/10:ℝ) ≤ 1 by norm_num))
    exact_mod_cast h
  have hqL : (L:ℝ) ≤ Real.log q / Real.log 2 := by
    calc
      _ ≤ ((Nat.log 2 q : ℕ):ℝ) := by exact_mod_cast Nat.log_mono_right (b:=2) hAq
      _ ≤ Real.logb 2 q := Real.natLog_le_logb _ _
      _ = _ := rfl
  have hlen : ((L+1:ℕ):ℝ) ≤ B*(1+Real.log q) := by
    have hb' : 1/Real.log 2 ≤ B := by
      dsimp only [B]
      have hs : (1:ℝ)/Real.log 2 ≤ 20/Real.log 2 := div_le_div_of_nonneg_right (by norm_num) hl2.le
      linarith
    have h := mul_le_mul_of_nonneg_right hb' hqlog
    push_cast
    dsimp only [L] at hqL ⊢
    calc
      _ ≤ Real.log q / Real.log 2 + 1 := by linarith
      _ = 1 + (1/Real.log 2)*Real.log q := by ring
      _ ≤ B + B*Real.log q := add_le_add hB1 h
      _ = _ := by ring
  have hlen' : ((L+1:ℕ):ℝ) ≤ B*(q:ℝ)^(1/20:ℝ) := by
    have hlog : Real.log q ≤ (q:ℝ)^(1/20:ℝ) / (1/20:ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hqp (1/20:ℝ))
      rw [Real.log_rpow hqp] at h1
      linarith
    have h1 := Real.one_le_rpow hq1 (by norm_num : 0≤(1/20:ℝ))
    have hl := div_le_div_of_nonneg_right hlog hl2.le
    push_cast
    calc
      _ ≤ Real.log q / Real.log 2 + 1 := by linarith
      _ ≤ ((q:ℝ)^(1/20:ℝ)/(1/20:ℝ))/Real.log 2 + (q:ℝ)^(1/20:ℝ) := add_le_add hl h1
      _ = _ := by dsimp [B]; ring
  have hbound (j : ℕ) (hj : j ∈ J) : (M j:ℝ) ≤ (q:ℝ)^(1/10:ℝ) := by
    have hj' : j ≤ L := by simpa [J] using hj
    have ht : M j ≤ A := (Nat.pow_le_pow_right (by decide : 0<2) hj').trans
      (Nat.pow_log_le_self 2 (by omega : A ≠ 0))
    exact (show (M j:ℝ) ≤ A by exact_mod_cast ht).trans haR
  let v := fun n : ℕ => 1 + ∑ j ∈ J, k j ((n:ℝ)^g)
  let b : ℂ := 1 + ∑ j ∈ J, c j 0
  refine ⟨v,b,?_,?_,?_,?_⟩
  · intro n
    dsimp only [v]
    linarith [sum_nonneg (fun j (_ : j ∈ J) => hk j ((n:ℝ)^g))]
  · intro n hn hnq hnw
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hnp : (0:ℝ) < n := by linarith
    let u := (n:ℝ)^(1-g)
    have hu : 1 ≤ u := Real.one_le_rpow hn1 (by linarith)
    have huq : u ≤ (q:ℝ)^(1/10:ℝ) := by
      calc
        _ ≤ (n:ℝ)^(1/10:ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
        _ ≤ _ := Real.rpow_le_rpow hnp.le (by exact_mod_cast hnq.le) (by norm_num)
    let s : ℕ := ⌊u⌋₊
    have hs : 1 ≤ s := Nat.le_floor hu
    let j := Nat.log 2 s
    have hj : j ∈ J := by
      apply mem_range.mpr
      exact Nat.lt_succ_of_le (Nat.log_mono_right (Nat.floor_mono huq))
    have hpow : M j ≤ s := Nat.pow_log_le_self 2 (by omega)
    have hMu : (M j:ℝ) ≤ u := (show (M j:ℝ) ≤ s by exact_mod_cast hpow).trans (Nat.floor_le (by linarith))
    have huM : u ≤ 2*(M j:ℝ) := by
      have hlt := Nat.lt_pow_succ_log_self (by decide : 1<2) s
      change s < 2^(j+1) at hlt
      rw [pow_succ] at hlt
      have hz : s+1 ≤ 2*(M j) := by dsimp only [M]; omega
      have := Nat.lt_floor_add_one u
      change u < (s:ℝ)+1 at this
      exact this.le.trans (by exact_mod_cast hz)
    let d := min (Int.fract ((n:ℝ)^g)) (1-Int.fract ((n:ℝ)^g))
    have hd := witness_near (show 0<g by linarith) hg1.le hn hnw
    change d ≤ (n:ℝ)^(g-1) at hd
    have hd0 : 0 ≤ d := le_min (Int.fract_nonneg _) (sub_nonneg.mpr (Int.fract_lt_one _).le)
    have hloc : (M j:ℝ)*d ≤ 1 := by
      calc
        _ ≤ u*(n:ℝ)^(g-1) := mul_le_mul hMu hd hd0 (by linarith)
        _ = 1 := by dsimp [u]; rw [← Real.rpow_add hnp]; ring_nf; simp
    have hker := hkm j _ hloc
    have hle : k j ((n:ℝ)^g) ≤ v n := by
      have h := single_le_sum (f:=fun l => k l ((n:ℝ)^g)) (fun l (_:l∈J) => hk l _) hj
      dsimp only [v]
      linarith
    have hv0 : 0 ≤ v n := le_trans (hk j _) hle
    calc
      _ ≤ 2*(M j:ℝ) := huM
      _ ≤ 2*(3*Real.pi)^2 * k j ((n:ℝ)^g) := by linarith only [hker, mul_assoc 2 ((3*Real.pi)^2) (k j ((n:ℝ)^g))]
      _ ≤ 2*(3*Real.pi)^2 * v n := mul_le_mul_of_nonneg_left hle (by positivity)
      _ ≤ K*v n := mul_le_mul_of_nonneg_right hKa hv0
  · have hb : ‖b‖ ≤ 1+2*((L+1:ℕ):ℝ) := by
      calc
        _ ≤ 1+∑ j ∈ J, ‖c j 0‖ := (norm_add_le _ _).trans (by simpa using add_le_add_left (norm_sum_le J _) 1)
        _ ≤ 1+∑ _j ∈ J, (2:ℝ) := by gcongr with j; exact hc j 0
        _ = _ := by simp [J]; ring
    calc
      _ ≤ 1+2*((L+1:ℕ):ℝ) := hb
      _ ≤ 3*B*(1+Real.log q) := by nlinarith [mul_nonneg (show 0≤B by linarith) hqlog]
      _ ≤ K*(1+Real.log q) := mul_le_mul_of_nonneg_right hKb (by linarith)
  · intro t
    let S := ∑ n ∈ range q, eK (t*n)
    let F := fun j => ∑ n ∈ range q, (k j ((n:ℝ)^g):ℂ)*eK (t*n)
    have heq : (∑ n ∈ range q, (v n:ℂ)*eK (t*n)) - b*S = ∑ j ∈ J, (F j - c j 0 * S) := by
      dsimp only [v,b,F]
      push_cast
      simp only [add_mul, one_mul, Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [Finset.sum_comm (s:=range q) (t:=J)]
      dsimp only [S]
      abel
    rw [show (∑ n ∈ range q, eK (t*n)) = S from rfl, heq]
    calc
      _ ≤ ∑ j ∈ J, ‖F j - c j 0*S‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ J, (6*C*(q:ℝ)^(3/4:ℝ)) := sum_le_sum (fun j hj =>
        single_error hC hB (hMp j) hq (hbound j hj) (c j) (k j) (hc j) (hek j) t)
      _ = ((L+1:ℕ):ℝ)*(6*C*(q:ℝ)^(3/4:ℝ)) := by simp [J]
      _ ≤ (B*(q:ℝ)^(1/20:ℝ))*(6*C*(q:ℝ)^(3/4:ℝ)) :=
        mul_le_mul_of_nonneg_right hlen' (by positivity)
      _ = (6*C*B)*(q:ℝ)^(4/5:ℝ) := by
        have he : (q:ℝ)^(1/20:ℝ)*(q:ℝ)^(3/4:ℝ) = (q:ℝ)^(4/5:ℝ) := by
          rw [← Real.rpow_add hqp]; norm_num
        linear_combination (6*C*B)*he
      _ ≤ K*(q:ℝ)^(4/5:ℝ) := mul_le_mul_of_nonneg_right hKc (by positivity)

private theorem discrete_phase_zero {q r : ℕ} (hr : 0 < r) (hrq : r < q) :
    ∑ n ∈ range q, eK (((r:ℝ)/q)*n) = 0 := by
  let t : ℝ := (r:ℝ)/q
  have hqp : (0:ℝ) < q := by exact_mod_cast (show 0<q by omega)
  have ht : 0 < t := div_pos (by exact_mod_cast hr) hqp
  have ht1 : t < 1 := (div_lt_one hqp).mpr (by exact_mod_cast hrq)
  have hz : eK t ≠ 1 := by
    intro hz
    obtain ⟨j,hj⟩ := Complex.exp_eq_one_iff.mp hz
    have hi := congrArg Complex.im hj
    simp [Complex.mul_im] at hi
    have he : t = (j:ℝ) := by
      apply mul_left_cancel₀ (show (2*Real.pi:ℝ) ≠ 0 by positivity)
      linear_combination hi
    have hj0 : (0:ℤ) < j := by exact_mod_cast (he ▸ ht)
    have hj1 : j < (1:ℤ) := by exact_mod_cast (he ▸ ht1)
    omega
  have hstep (z : ℕ) :
      (∑ n ∈ range z, eK (t*n)) * (eK t-1) = eK (t*z) - 1 := by
    induction z with
    | zero => simp [eK]
    | succ z ih =>
      rw [sum_range_succ, add_mul, ih, Nat.cast_succ, mul_add, mul_one, eK_add]
      ring
  have h := hstep q
  have htq : t*(q:ℝ)=(r:ℝ) := div_mul_cancel₀ _ hqp.ne'
  rw [htq] at h
  have hnie : eK (r:ℝ)=1 := by
    have hh := eK_add_intCast 0 (r:ℤ)
    simpa [eK] using hh
  rw [hnie,sub_self] at h
  exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hz)

theorem ps_integer_majorant {g : ℝ} (hg : (9/10:ℝ) ≤ g) (hg1 : g < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in Filter.atTop, ∃ v : ℕ → ℝ,
      (∀ n < q, 1 ≤ v n) ∧
      (∀ n, 0 < n → n < q → (∃ j : ℕ, 0 < j ∧ ⌊(j:ℝ)^(1/g)⌋₊ = n) →
        (n:ℝ)^(1-g) ≤ C*v n) ∧
      (∑ n ∈ range q, v n) ≤ C*(q:ℝ)*(1+Real.log q) ∧
      (∀ r : ℕ, 0 < r → r < q → ‖∑ n ∈ range q, (v n:ℂ) *
        eK ((n:ℝ)*((r:ℝ)/q))‖ ≤ C*(q:ℝ)^(4/5:ℝ)) := by
  obtain ⟨K,hK,h⟩ := whole_majorant hg hg1
  refine ⟨2*K, by positivity,?_⟩
  filter_upwards [Filter.eventually_ge_atTop (2:ℕ)] with q hq
  obtain ⟨v,b,hv,hw,hb,herr⟩ := h q hq
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast (show 1≤q by omega)
  have hl : 0 ≤ Real.log q := Real.log_nonneg hq1
  refine ⟨v,fun n _ => hv n,?_,?_,?_⟩
  · intro n hn hnq hnw
    exact (hw n hn hnq hnw).trans (mul_le_mul_of_nonneg_right (by linarith) (le_trans zero_le_one (hv n)))
  · have hz := herr 0
    simp only [zero_mul, eK, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      one_mul, mul_one, Finset.sum_const, card_range, nsmul_eq_mul] at hz
    have hsum0 : 0 ≤ ∑ n ∈ range q, v n := sum_nonneg (fun n _ => le_trans zero_le_one (hv n))
    have he : (∑ n ∈ range q, (v n:ℂ)) = ((∑ n ∈ range q, v n:ℝ):ℂ) := by push_cast; rfl
    rw [he] at hz
    have hqpower : (q:ℝ)^(4/5:ℝ) ≤ q := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hq1 (show (4/5:ℝ) ≤ 1 by norm_num)
    calc
      _ = ‖((∑ n ∈ range q, v n:ℝ):ℂ)‖ := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hsum0]
      _ ≤ ‖((∑ n ∈ range q, v n:ℝ):ℂ)-b*(q:ℂ)‖ + ‖b*(q:ℂ)‖ := norm_le_norm_sub_add _ _
      _ ≤ K*(q:ℝ)^(4/5:ℝ) + (K*(1+Real.log q))*(q:ℝ) := by
        have hc : ‖b*(q:ℂ)‖ ≤ (K*(1+Real.log q))*(q:ℝ) := by
          rw [norm_mul, Complex.norm_natCast]
          gcongr
        linarith only [hz, hc]
      _ ≤ K*(q:ℝ)+(K*(1+Real.log q))*(q:ℝ) := by gcongr
      _ ≤ 2*K*(q:ℝ)*(1+Real.log q) := by nlinarith [mul_nonneg (mul_nonneg hK.le (Nat.cast_nonneg q)) hl]
  · intro r hr hrq
    have hsum := herr ((r:ℝ)/q)
    rw [discrete_phase_zero hr hrq, mul_zero, sub_zero] at hsum
    simpa only [mul_comm ((r:ℝ)/q)] using hsum.trans
      (mul_le_mul_of_nonneg_right (show K ≤ 2*K by linarith) (Real.rpow_nonneg (Nat.cast_nonneg q) _))

end

end MixedPSFejer

namespace MixedPS

noncomputable section

def spec {q : ℕ} [NeZero q] (f : ZMod q → ℂ) (r : ZMod q) : ℂ :=
  ∑ x, f x * ZMod.stdAddChar (r * x)

def trunc {q : ℕ} [NeZero q] (X : ℕ) (w : ℕ → ℝ) (x : ZMod q) : ℂ :=
  if x.val ≤ X then (w x.val : ℂ) else 0

private theorem sum_representatives {A : Type*} [AddCommMonoid A] (q : ℕ) [NeZero q]
    (f : ZMod q → A) : (∑ x, f x) = ∑ n ∈ range q, f n := by
  cases q with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ q =>
    rw [← Fin.sum_univ_eq_sum_range]
    change (∑ z : Fin (q+1), f z) = _
    refine sum_congr rfl fun z _ => congrArg f ?_
    exact (Fin.cast_val_eq_self z).symm

def phase (t : ℝ) : ℂ := Complex.exp (((2*Real.pi*t : ℝ) : ℂ)*Complex.I)

private theorem phase_at_fraction (q a n : ℕ) [NeZero q] :
    ZMod.stdAddChar ((a : ZMod q) * (n : ZMod q)) = phase ((n:ℝ) * ((a:ℝ) / q)) := by
  have hc := ZMod.stdAddChar_coe (N := q) ((a*n : ℕ) : ℤ)
  push_cast at hc
  rw [hc]
  unfold phase
  push_cast
  congr 1
  ring

private theorem spec_sample {q : ℕ} [NeZero q] (w : ℕ → ℝ) (r : ZMod q) :
    spec (fun x : ZMod q => (w x.val : ℂ)) r =
      ∑ n ∈ range q, (w n : ℂ) * phase ((n : ℝ) * ((r.val : ℝ) / q)) := by
  rw [spec, sum_representatives]
  refine sum_congr rfl fun n hn => ?_
  rw [ZMod.val_natCast_of_lt (mem_range.mp hn), ← phase_at_fraction, ZMod.natCast_zmod_val]

private theorem spec_trunc_sample {q X : ℕ} [NeZero q] (hX : X < q) (w : ℕ → ℝ)
    (r : ZMod q) : spec (trunc X w) r =
      ∑ n ∈ range (X+1), (w n : ℂ) * phase ((n : ℝ) * ((r.val : ℝ) / q)) := by
  unfold spec
  rw [sum_representatives]
  symm
  calc
    _ = ∑ n ∈ range (X+1), trunc (q := q) X w n * ZMod.stdAddChar (r*(n : ZMod q)) := by
      apply sum_congr rfl
      intro n hn
      have hnX : n ≤ X := Nat.lt_succ_iff.mp (mem_range.mp hn)
      rw [trunc, ZMod.val_natCast_of_lt (hnX.trans_lt hX), if_pos hnX,
        ← phase_at_fraction, ZMod.natCast_zmod_val]
    _ = _ := by
      apply sum_subset (range_mono hX)
      intro n hn hnot
      have hlarge : ¬ n ≤ X := by simpa using hnot
      simp [trunc, ZMod.val_natCast_of_lt (mem_range.mp hn), hlarge]

private theorem ps_ortho {q : ℕ} [NeZero q] (x : ZMod q) :
    ∑ r : ZMod q, ZMod.stdAddChar (r * x) = if x = 0 then (q : ℂ) else 0 := by
  rw [AddChar.sum_mulShift x (ZMod.isPrimitive_stdAddChar q)]
  simp only [ZMod.card]
  split_ifs <;> push_cast <;> ring

theorem spec_parseval {q : ℕ} [NeZero q] (f : ZMod q → ℂ) :
    (∑ r, ‖spec f r‖ ^ 2) = (q : ℝ) * ∑ x, ‖f x‖ ^ 2 := by
  classical
  have h : (∑ r, spec f r * conj (spec f r)) = (q : ℂ) * ∑ x, f x * conj (f x) := by
    calc
      _ = ∑ r, ∑ x, ∑ y, (f x * conj (f y)) * ZMod.stdAddChar (r * (x-y)) := by
        refine sum_congr rfl fun r _ => ?_
        simp only [spec, map_sum, map_mul, sum_mul_sum]
        refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
        have hp : ZMod.stdAddChar (r * (x-y)) =
            ZMod.stdAddChar (r*x) * conj (ZMod.stdAddChar (r*y)) := by
          rw [mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]
        rw [hp]
        ring
      _ = ∑ x, ∑ y, ∑ r, (f x * conj (f y)) * ZMod.stdAddChar (r * (x-y)) := by
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_comm
      _ = ∑ x, ∑ y, (f x * conj (f y)) * (if x-y = 0 then (q : ℂ) else 0) := by
        simp_rw [← mul_sum, ps_ortho]
      _ = _ := by
        rw [mul_sum]
        apply sum_congr rfl
        intro x _
        simp [sub_eq_zero, mul_comm]
  simp only [Complex.mul_conj'] at h
  exact_mod_cast h

def cycConv {q : ℕ} [NeZero q] (f g : ZMod q → ℂ) (n : ZMod q) : ℂ :=
  ∑ x, f x * g (n-x)

theorem spec_cycConv {q : ℕ} [NeZero q] (f g : ZMod q → ℂ) (r : ZMod q) :
    spec (cycConv f g) r = spec f r * spec g r := by
  classical
  simp only [spec, cycConv, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  calc
    _ = ∑ y, (f x * g ((x+y)-x)) * ZMod.stdAddChar (r*(x+y)) := by
      exact (Equiv.sum_comp (Equiv.addLeft x)
        (fun n => (f x * g (n-x)) * ZMod.stdAddChar (r*n))).symm
    _ = _ := by
      rw [mul_sum]
      refine sum_congr rfl fun y _ => ?_
      rw [add_sub_cancel_left, mul_add, AddChar.map_add_eq_mul]
      ring

private theorem sum_ps_range {A : Type*} [AddCommMonoid A] (X : ℕ)
    (F : ZMod (2*X+1) → A) :
    (∑ z, F z) = ∑ n ∈ range (2*X+1), F n := by
  rw [← Fin.sum_univ_eq_sum_range]
  change (∑ z : Fin (2*X+1), F z) = _
  refine sum_congr rfl fun z _ => ?_
  refine congrArg F ?_
  exact (Fin.cast_val_eq_self z).symm

theorem cycConv_trunc (X : ℕ) (u v : ℕ → ℝ) {n : ℕ} (hn : n ≤ X) :
    cycConv (trunc (q := 2*X+1) X u) (trunc X v) n =
      ((∑ k ∈ range (n+1), u k * v (n-k) : ℝ) : ℂ) := by
  classical
  have hnval : (n : ZMod (2*X+1)).val = n := ZMod.val_natCast_of_lt (by omega)
  rw [cycConv, sum_ps_range]
  calc
    _ = ∑ k ∈ range (n+1), trunc (q := 2*X+1) X u k *
        trunc X v ((n : ZMod (2*X+1))-(k : ZMod (2*X+1))) := by
      symm
      refine sum_subset (range_mono (by omega)) ?_
      intro k hK hkn
      have hq := mem_range.mp hK
      have hl : n < k := by simp only [mem_range] at hkn; omega
      have hkval : (k : ZMod (2*X+1)).val = k := ZMod.val_natCast_of_lt hq
      by_cases hk : k ≤ X
      · have hw : ¬ ((n : ZMod (2*X+1))-(k : ZMod (2*X+1))).val ≤ X := by
          intro h
          have hadd := ZMod.val_add_of_lt (a := (n : ZMod (2*X+1))-(k : ZMod (2*X+1))) (b := k)
            (show ((n : ZMod (2*X+1))-(k : ZMod (2*X+1))).val + (k : ZMod (2*X+1)).val < 2*X+1 by
              rw [hkval]; omega)
          rw [sub_add_cancel, hnval, hkval] at hadd
          omega
        simp [trunc, hw]
      · simp [trunc, hkval, hk]
    _ = _ := by
      push_cast
      refine sum_congr rfl fun k hk => ?_
      have hk' := mem_range.mp hk
      have hkval : (k : ZMod (2*X+1)).val = k := ZMod.val_natCast_of_lt (by omega)
      have hd := ZMod.val_sub (a := (n : ZMod (2*X+1))) (b := k)
        (by rw [hnval, hkval]; omega)
      rw [hnval, hkval] at hd
      simp [trunc, hkval, hd, show k ≤ X by omega, show n-k ≤ X by omega]

theorem conv_fourth_bound (X : ℕ) (u v : ℕ → ℝ) :
    (∑ n ∈ range (X+1), |∑ k ∈ range (n+1), u k * v (n-k)|) ^ 2 ≤
      ((X+1 : ℕ) : ℝ) / ((2*X+1 : ℕ) : ℝ) *
        ((∑ r : ZMod (2*X+1), ‖spec (trunc X u) r‖ ^ 4) +
         (∑ r : ZMod (2*X+1), ‖spec (trunc X v) r‖ ^ 4)) / 2 := by
  classical
  let F := trunc (q := 2*X+1) X u
  let G := trunc (q := 2*X+1) X v
  let C := cycConv F G
  let A := fun n : ℕ => |∑ k ∈ range (n+1), u k * v (n-k)|
  have hrep (n : ℕ) (hn : n ≤ X) : A n = ‖C n‖ := by
    dsimp only [C,F,G]
    rw [cycConv_trunc _ _ _ hn, Complex.norm_real, Real.norm_eq_abs]
  have hs : (∑ n ∈ range (X+1), A n ^ 2) ≤ ∑ n : ZMod (2*X+1), ‖C n‖ ^ 2 := by
    rw [sum_ps_range]
    calc
      _ = ∑ n ∈ range (X+1), ‖C n‖ ^ 2 := by
        exact sum_congr rfl fun i hi => by rw [hrep i (by have := mem_range.mp hi; omega)]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (by intros; positivity)
  have hf : (∑ r, ‖spec C r‖ ^ 2) ≤
      ((∑ r, ‖spec F r‖ ^ 4) + (∑ r, ‖spec G r‖ ^ 4)) / 2 := by
    rw [← sum_add_distrib, sum_div]
    refine sum_le_sum fun r _ => ?_
    rw [show spec C r = spec F r * spec G r from spec_cycConv _ _ _, norm_mul]
    nlinarith [sq_nonneg (‖spec F r‖ ^ 2 - ‖spec G r‖ ^ 2)]
  rw [spec_parseval] at hf
  have hq : (0 : ℝ) < ((2*X+1 : ℕ) : ℝ) := by positivity
  have he : (∑ n, ‖C n‖ ^ 2) ≤
      (((∑ r, ‖spec F r‖ ^ 4) + (∑ r, ‖spec G r‖ ^ 4)) / 2) / ((2*X+1 : ℕ) : ℝ) := by
    apply (le_div_iff₀ hq).2
    simpa only [mul_comm] using hf
  calc
    _ ≤ ((X+1 : ℕ) : ℝ) * (∑ n ∈ range (X+1), A n ^ 2) := by
      simpa only [card_range] using (sq_sum_le_card_mul_sum_sq (s := range (X+1)) (f := A))
    _ ≤ _ := (mul_le_mul_of_nonneg_left (hs.trans he) (Nat.cast_nonneg _)).trans_eq (by
      dsimp only [F,G]
      ring)

private theorem cast_sq_norm (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  rw [Complex.star_def, Complex.ofReal_pow]
  exact (RCLike.mul_conj z).symm

private theorem char_prod {q : ℕ} [NeZero q] (r s x : ZMod q) :
    ZMod.stdAddChar (x * r) * star (ZMod.stdAddChar (x * s)) =
      ZMod.stdAddChar ((r - s) * x) := by
  rw [Complex.star_def, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
  congr 1
  ring

private theorem weighted_expansion {q : ℕ} [NeZero q] (ν : ZMod q → ℝ)
    (a : ZMod q → ℂ) :
    ((∑ x, ν x * ‖spec a x‖ ^ 2 : ℝ) : ℂ) =
      ∑ r, ∑ s, a r * star (a s) * spec (fun x => (ν x : ℂ)) (r-s) := by
  classical
  have hx (x : ZMod q) : (ν x : ℂ) * ((‖spec a x‖^2 : ℝ) : ℂ) =
      ∑ r, ∑ s, a r * star (a s) * ((ν x : ℂ) * ZMod.stdAddChar ((r-s)*x)) := by
    rw [cast_sq_norm, spec, star_sum, sum_mul_sum, mul_sum]
    apply sum_congr rfl
    intro r _
    rw [mul_sum]
    apply sum_congr rfl
    intro s _
    rw [star_mul]
    calc
      _ = (ν x : ℂ) * (a r * star (a s)) *
          (ZMod.stdAddChar (x*r) * star (ZMod.stdAddChar (x*s))) := by ring
      _ = _ := by rw [char_prod]; ring
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, hx]
  simp_rw [spec, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  rw [sum_comm]

private theorem weighted_spec_sq {q : ℕ} [NeZero q]
    (ν : ZMod q → ℝ) (hν : ∀ x, 0 ≤ ν x) (a : ZMod q → ℂ)
    {M ρ : ℝ} (hM : ∑ x, ν x ≤ M) (hρ : 0 ≤ ρ)
    (hsmall : ∀ r ≠ 0, ‖spec (fun x => (ν x : ℂ)) r‖ ≤ ρ) :
    ∑ x, ν x * ‖spec a x‖ ^ 2 ≤
      M * (∑ r, ‖a r‖^2) + ρ * (∑ r, ‖a r‖)^2 := by
  classical
  have hmass : 0 ≤ ∑ x, ν x := sum_nonneg fun x _ => hν x
  have hz : ‖spec (fun x => (ν x : ℂ)) 0‖ ≤ M := by
    simpa [spec, ← Complex.ofReal_sum, Real.norm_eq_abs, abs_of_nonneg hmass] using hM
  have hp (r s : ZMod q) :
      ‖a r * star (a s) * spec (fun x => (ν x : ℂ)) (r-s)‖ ≤
      (if r=s then M * ‖a r‖^2 else 0) + ρ * ‖a r‖ * ‖a s‖ := by
    simp only [norm_mul, norm_star]
    by_cases h : r = s
    · subst s
      rw [if_pos rfl, sub_self]
      calc
        _ ≤ ‖a r‖ * ‖a r‖ * M := by gcongr
        _ ≤ _ := by nlinarith [mul_nonneg hρ (sq_nonneg ‖a r‖)]
    · rw [if_neg h, zero_add]
      calc
        _ ≤ ‖a r‖ * ‖a s‖ * ρ := by
          exact mul_le_mul_of_nonneg_left (hsmall _ (sub_ne_zero.mpr h)) (by positivity)
        _ = _ := by ring
  have hpos : 0 ≤ ∑ x, ν x * ‖spec a x‖ ^ 2 :=
    sum_nonneg fun x _ => mul_nonneg (hν x) (sq_nonneg _)
  calc
    _ = ‖((∑ x, ν x * ‖spec a x‖ ^ 2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos]
    _ = _ := congrArg norm (weighted_expansion ν a)
    _ ≤ ∑ r, ∑ s, ‖a r * star (a s) * spec (fun x => (ν x : ℂ)) (r-s)‖ :=
      (norm_sum_le _ _).trans (sum_le_sum fun r _ => norm_sum_le _ _)
    _ ≤ _ := sum_le_sum fun r _ => sum_le_sum fun s _ => hp r s
    _ = _ := by
      simp_rw [sum_add_distrib]
      simp [← mul_sum, ← sum_mul, sq, mul_assoc]

private theorem spec_pairing {q : ℕ} [NeZero q] (f a : ZMod q → ℂ) :
    (∑ r, a r * spec f r) = ∑ x, f x * spec a x := by
  simp_rw [spec, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro r _
  rw [mul_comm r x]
  ring

theorem fourth_moment_bound {q : ℕ} [NeZero q] (f : ZMod q → ℂ)
    (ν : ZMod q → ℝ) {B M ρ U : ℝ}
    (hν : ∀ x, 0 ≤ ν x) (hB : 0 ≤ B) (hρ : 0 ≤ ρ)
    (hdom : ∀ x, ‖f x‖ ≤ B * ν x) (hM : ∑ x, ν x ≤ M)
    (hsmall : ∀ r ≠ 0, ‖spec (fun x => (ν x : ℂ)) r‖ ≤ ρ)
    (hU : ∀ r, ‖spec f r‖ ≤ U) :
    ∑ r, ‖spec f r‖^4 ≤ B^2 * M * (M * U^2 + ρ * (∑ r, ‖spec f r‖^2)) := by
  classical
  let F := spec f
  let a := fun r => ((‖F r‖^2 : ℝ) : ℂ) * star (F r)
  let T := ∑ r, ‖F r‖ ^ 4
  have hT : 0 ≤ T := sum_nonneg fun r _ => by positivity
  have hM0 : 0 ≤ M := (sum_nonneg fun x _ => hν x).trans hM
  have ha (r) : ‖a r‖ = ‖F r‖^3 := by
    simp [a] <;> ring
  have hid : (T : ℂ) = ∑ x, f x * spec a x := by
    rw [← spec_pairing]
    dsimp only [T]
    push_cast
    apply sum_congr rfl
    intro r _
    change (‖F r‖ : ℂ)^4 = ((‖F r‖^2 : ℝ) : ℂ) * star (F r) * F r
    calc
      _ = ((‖F r‖^2 : ℝ) : ℂ) * ((‖F r‖^2 : ℝ) : ℂ) := by push_cast; ring
      _ = _ := by rw [cast_sq_norm]; ring
  have hpair : T ≤ B * (∑ x, ν x * ‖spec a x‖) := by
    calc
      _ = ‖(T : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hT]
      _ ≤ ∑ x, ‖f x * spec a x‖ := by rw [hid]; exact norm_sum_le _ _
      _ ≤ _ := by
        rw [mul_sum]
        exact sum_le_sum fun x _ => by rw [norm_mul, ← mul_assoc]; gcongr; exact hdom x
  have hcs : (∑ x, ν x * ‖spec a x‖)^2 ≤
      (∑ x, ν x) * (∑ x, ν x * ‖spec a x‖^2) := by
    have hc := sum_mul_sq_le_sq_mul_sq univ (fun x => Real.sqrt (ν x))
      (fun x => Real.sqrt (ν x) * ‖spec a x‖)
    simpa only [← mul_assoc, ← sq, mul_pow, Real.sq_sqrt (hν _)] using hc
  have h6 : (∑ r, ‖a r‖^2) ≤ U^2 * T := by
    dsimp only [T]
    rw [mul_sum]
    apply sum_le_sum
    intro r _
    rw [ha]
    calc
      _ = ‖F r‖^2 * ‖F r‖^4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hU r) 2) (by positivity)
  have h3 : (∑ r, ‖a r‖)^2 ≤ (∑ r, ‖F r‖^2) * T := by
    have hc := sum_mul_sq_le_sq_mul_sq univ (fun r => ‖F r‖) (fun r => ‖F r‖^2)
    simpa only [ha, T, ← pow_succ', ← pow_mul] using hc
  have henergy := weighted_spec_sq ν hν a hM hρ hsmall
  have hE0 : 0 ≤ ∑ x, ν x * ‖spec a x‖^2 := sum_nonneg fun x _ => by
    exact mul_nonneg (hν x) (sq_nonneg _)
  have hfinal : T^2 ≤ (B^2 * M * (M * U^2 + ρ * (∑ r, ‖F r‖^2))) * T := calc
    _ ≤ (B * (∑ x, ν x * ‖spec a x‖))^2 := pow_le_pow_left₀ hT hpair 2
    _ ≤ B^2 * (M * (∑ x, ν x * ‖spec a x‖^2)) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_right hM hE0)) (sq_nonneg _)
    _ ≤ B^2 * (M * (M * (U^2 * T) + ρ * ((∑ r, ‖F r‖^2) * T))) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply mul_le_mul_of_nonneg_left _ hM0
      exact henergy.trans (add_le_add (mul_le_mul_of_nonneg_left h6 hM0)
        (mul_le_mul_of_nonneg_left h3 hρ))
    _ = _ := by ring

  change T ≤ _
  by_cases ht : T = 0
  · rw [ht]
    positivity
  · exact le_of_mul_le_mul_right (by simpa only [sq] using hfinal)
      (lt_of_le_of_ne hT (Ne.symm ht))

private def psError (g : ℝ) (p : ℕ) : ℝ :=
  {n : ℕ | Nat.Prime n ∧ ∃ j : ℕ, 0 < j ∧ ⌊(j : ℝ)^(1/g)⌋₊ = n}.indicator
      (fun n => (n : ℝ)^(1-g) * Real.log n / g) p -
    (if Nat.Prime p then Real.log (p : ℝ) else 0)

private theorem psError_bound {g L : ℝ} {n q : ℕ} (hg : 0 < g) (hnq : n < q)
    (hL : 1 ≤ L)
    (hcap : n.Prime → (∃ j : ℕ, 0 < j ∧ ⌊(j : ℝ)^(1/g)⌋₊ = n) → (n : ℝ)^(1-g) ≤ L) :
    |psError g n| ≤ ((1/g+1) * (1 + Real.log q)) * L := by
  classical
  have hQ : 0 ≤ Real.log (q : ℝ) := Real.log_natCast_nonneg _
  have hN : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg _
  have hs : (0:ℝ) ≤ (n:ℝ)^(1-g) * Real.log n / g := by positivity
  by_cases hp : n.Prime
  · have hlog : Real.log (n : ℝ) ≤ Real.log q :=
      Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hnq.le)
    by_cases h : ∃ j : ℕ, 0 < j ∧ ⌊(j : ℝ)^(1/g)⌋₊ = n
    · have hm : n ∈ {n : ℕ | Nat.Prime n ∧ ∃ j : ℕ, 0 < j ∧ ⌊(j : ℝ)^(1/g)⌋₊ = n} :=
        ⟨hp,h⟩
      rw [psError, Set.indicator_of_mem hm, if_pos hp]
      calc
        _ ≤ |(n:ℝ)^(1-g) * Real.log n / g| + |Real.log (n:ℝ)| := abs_sub _ _
        _ ≤ L * (1+Real.log q) / g + L * (1+Real.log q) := by
          rw [abs_of_nonneg hs, abs_of_nonneg hN]
          apply add_le_add
          · exact div_le_div_of_nonneg_right
              (mul_le_mul (hcap hp h) (by linarith) hN (by linarith)) hg.le
          · calc
              _ ≤ 1 + Real.log q := by linarith
              _ ≤ L * (1+Real.log q) := le_mul_of_one_le_left (by linarith) hL
        _ = _ := by ring
    · have hm : n ∉ {n : ℕ | Nat.Prime n ∧ ∃ j : ℕ, 0 < j ∧ ⌊(j : ℝ)^(1/g)⌋₊ = n} :=
        fun hh => h hh.2
      rw [psError, Set.indicator_of_notMem hm, if_pos hp, zero_sub, abs_neg, abs_of_nonneg hN]
      calc
        _ ≤ 1 + Real.log q := by linarith
        _ ≤ (1/g+1) * (1+Real.log q) := le_mul_of_one_le_left (by linarith) (by
          have := one_div_nonneg.mpr hg.le; linarith)
        _ ≤ _ := le_mul_of_one_le_right (by positivity) hL
  · have hm : n ∉ {n : ℕ | Nat.Prime n ∧ ∃ j : ℕ, 0 < j ∧ ⌊(j : ℝ)^(1/g)⌋₊ = n} :=
      fun hh => hp hh.1
    rw [psError, Set.indicator_of_notMem hm, if_neg hp, sub_zero, abs_zero]
    exact mul_nonneg (by positivity) (by linarith)

private theorem absorb_log (K s : ℝ) (hK : 0 < K) (hs : 0 < s) :
    ∀ᶠ q : ℕ in atTop, K * (1 + Real.log q) ≤ (q : ℝ)^s := by
  have hlog := ((isLittleO_log_rpow_atTop hs).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).def (show 0 < 1/(2*K) by positivity)
  have hlarge := ((tendsto_rpow_atTop hs).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually (eventually_ge_atTop (2*K))
  filter_upwards [hlog,hlarge] with q hq hq'
  change ‖Real.log (q:ℝ)‖ ≤ (1/(2*K)) * ‖(q:ℝ)^s‖ at hq
  change 2*K ≤ (q:ℝ)^s at hq'
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_natCast_nonneg _), Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hq
  have hm := mul_le_mul_of_nonneg_left hq hK.le
  have hcancel : K * (1/(2*K)) = 1/2 := by field_simp
  rw [← mul_assoc, hcancel] at hm
  linarith

private theorem period_tends : Tendsto (fun X : ℕ => 2*X+1) atTop atTop :=
  tendsto_atTop.mpr fun a => (eventually_ge_atTop a).mono fun _ h => by omega

def Majorant (g : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in Filter.atTop, ∃ ν : ℕ → ℝ,
    (∀ n < q, 1 ≤ ν n) ∧
    (∀ n < q, 0 < n →
      (∃ j : ℕ, 0 < j ∧ ⌊(j : ℝ) ^ (1/g)⌋₊ = n) →
        (n : ℝ)^(1-g) ≤ C * ν n) ∧
    (∑ n ∈ range q, ν n) ≤ C * q * (1 + Real.log q) ∧
    (∀ r : ℕ, 0 < r → r < q →
      ‖∑ n ∈ range q, (ν n : ℂ) * phase ((n : ℝ) * ((r : ℝ) / q))‖ ≤
        C * (q : ℝ) ^ (4/5 : ℝ))

private theorem fourth_moment_powers {q : ℕ} [NeZero q] (f : ZMod q → ℂ)
    (ν : ZMod q → ℝ) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1/100)
    (hν : ∀ x, 0 ≤ ν x)
    (hf : ∀ x, ‖f x‖ ≤ (q : ℝ)^s * ν x)
    (hf' : ∀ x, ‖f x‖ ≤ (q : ℝ)^(1/10+s))
    (hm : ∑ x, ν x ≤ (q : ℝ)^(1+s))
    (hr : ∀ r ≠ 0, ‖spec (fun x => (ν x : ℂ)) r‖ ≤ (q : ℝ)^(4/5+s))
    (hu : ∀ r, ‖spec f r‖ ≤ (q : ℝ)^(1-5*s)) :
    (∑ r, ‖spec f r‖^4) ≤ 2 * (q : ℝ)^(4-s) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hs2 : (∑ r, ‖spec f r‖^2) ≤ (q : ℝ)^(21/10 + 3*s) := calc
    _ = (q : ℝ) * ∑ x, ‖f x‖^2 := spec_parseval f
    _ ≤ (q : ℝ) * ∑ x, ((q : ℝ)^(1/10+s) * (q : ℝ)^s) * ν x := by
      apply mul_le_mul_of_nonneg_left _ hq.le
      apply sum_le_sum
      intro x _
      rw [sq, mul_assoc]
      exact mul_le_mul (hf' x) (hf x) (norm_nonneg _) (by positivity)
    _ ≤ (q : ℝ) * (((q : ℝ)^(1/10+s) * (q : ℝ)^s) * (q : ℝ)^(1+s)) := by
      rw [← mul_sum]
      gcongr
    _ = _ := by
      conv_lhs => lhs; rw [← Real.rpow_one (q : ℝ)]
      simp only [← Real.rpow_add hq]
      congr 1 <;> ring
  have hb := fourth_moment_bound f ν hν (Real.rpow_nonneg hq.le s)
    (Real.rpow_nonneg hq.le _) hf hm hr hu
  apply hb.trans
  calc
    _ ≤ ((q : ℝ)^s)^2 * (q : ℝ)^(1+s) *
       ((q : ℝ)^(1+s) * ((q : ℝ)^(1-5*s))^2 +
         (q : ℝ)^(4/5+s) * (q : ℝ)^(21/10+3*s)) := by gcongr
    _ = (q : ℝ)^(4-6*s) + (q : ℝ)^(39/10+7*s) := by
      rw [mul_add]
      simp only [sq, ← Real.rpow_add hq]
      congr 2 <;> ring
    _ ≤ (q : ℝ)^(4-s) + (q : ℝ)^(4-s) := by
      exact add_le_add (Real.rpow_le_rpow_of_exponent_le hq1 (by linarith))
        (Real.rpow_le_rpow_of_exponent_le hq1 (by linarith))
    _ = _ := by ring

private def HasSup (g : ℝ) : Prop :=
  ∃ A d : ℝ, 0 < A ∧ 0 < d ∧ ∀ᶠ X : ℕ in atTop,
    ∀ t ∈ Set.Icc (0:ℝ) 1,
      ‖∑ n ∈ range (X+1), (psError g n : ℂ) * phase ((n:ℝ)*t)‖ ≤ A*(X:ℝ)^(1-d)

private theorem ps_fourth_of_majorant {g : ℝ} (hg : 9/10 ≤ g) (hg' : g ≤ 1)
    (hsup : HasSup g) (hmajor : Majorant g) :
    ∃ s : ℝ, 0 < s ∧ ∀ᶠ X : ℕ in atTop,
      (∑ r : ZMod (2*X+1), ‖spec (trunc X (psError g)) r‖^4) ≤
        2 * ((2*X+1 : ℕ) : ℝ)^(4-s) := by
  classical
  obtain ⟨A,d,hA,hd,hpow⟩ := hsup
  obtain ⟨C,hC,hmaj⟩ := hmajor
  let D := max 1 C
  let K := A + C + (1/g+1)*D + 1
  let s := min (min d 1) (1/100) / 10
  have hgpos : 0 < g := by linarith
  have hD : 1 ≤ D := le_max_left _ _
  have hDC : C ≤ D := le_max_right _ _
  have hfac : 0 < 1/g+1 := by positivity
  have hT : 0 < (1/g+1)*D := mul_pos hfac (by linarith)
  have hK : 0 < K := by dsimp [K]; linarith
  have hKA : A ≤ K := by dsimp [K]; linarith
  have hKC : C ≤ K := by dsimp [K]; linarith
  have hKT : (1/g+1)*D ≤ K := by dsimp [K]; linarith
  have hKF : 1/g+1 ≤ K := (le_mul_of_one_le_right hfac.le hD).trans hKT
  have hs : 0 < s := by dsimp [s]; positivity
  have hs1 : s ≤ 1/100 := by
    have := min_le_right (min d 1) (1/100 : ℝ)
    dsimp [s]; linarith
  have hs6 : 6*s ≤ min d 1 := by
    have h := min_le_left (min d 1) (1/100 : ℝ)
    dsimp [s] at hs ⊢; linarith
  refine ⟨s,hs,?_⟩
  filter_upwards [hpow, period_tends.eventually hmaj,
    period_tends.eventually (absorb_log K s hK hs), eventually_ge_atTop (1:ℕ)]
    with X hU hV hlog hX
  let q := 2*X+1
  have hXq : X < q := by dsimp [q]; omega
  have hq0 : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hX1 : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hXq' : (X:ℝ) ≤ q := by exact_mod_cast hXq.le
  have hL : 0 ≤ Real.log (q:ℝ) := Real.log_natCast_nonneg _
  change K*(1+Real.log q) ≤ (q:ℝ)^s at hlog
  have hKpow : K ≤ (q:ℝ)^s :=
    (le_mul_of_one_le_right hK.le (by linarith : 1 ≤ 1+Real.log q)).trans hlog
  obtain ⟨ν,hν,hcap,hm,hr⟩ := hV
  let μ := fun x : ZMod q => ν x.val
  let f := trunc (q := q) X (psError g)
  have hμ (x : ZMod q) : 1 ≤ μ x := hν x.val x.val_lt
  have hμ0 (x : ZMod q) : 0 ≤ μ x := zero_le_one.trans (hμ x)
  have hw (x : ZMod q) : ‖f x‖ ≤ (q:ℝ)^s * μ x := by
    by_cases hx : x.val ≤ X
    · have hc := psError_bound hgpos x.val_lt
          (one_le_mul_of_one_le_of_one_le hD (hμ x)) (fun hp hh =>
            (hcap x.val x.val_lt hp.pos hh).trans
              (mul_le_mul_of_nonneg_right hDC (hμ0 x)))
      rw [show f x = (psError g x.val : ℂ) by simp [f,trunc,hx],
        Complex.norm_real, Real.norm_eq_abs]
      apply hc.trans
      calc
        _ = ((1/g+1)*D * (1+Real.log q)) * μ x := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_right hKT (by linarith)).trans hlog) (hμ0 x)
    · simp only [f,trunc,if_neg hx,norm_zero]
      exact mul_nonneg (Real.rpow_nonneg hq0.le _) (hμ0 x)
  have hp (x : ZMod q) : ‖f x‖ ≤ (q:ℝ)^(1/10+s) := by
    by_cases hx : x.val ≤ X
    · have hc := psError_bound (n := x.val) (q := q) hgpos x.val_lt
          (Real.one_le_rpow hq1 (by norm_num : (0:ℝ) ≤ 1/10)) (fun _ _ => calc
            _ ≤ (q:ℝ)^(1-g) := Real.rpow_le_rpow (Nat.cast_nonneg _)
                (by exact_mod_cast x.val_lt.le) (by linarith)
            _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hq1 (by linarith))
      rw [show f x = (psError g x.val : ℂ) by simp [f,trunc,hx],
        Complex.norm_real, Real.norm_eq_abs]
      apply hc.trans
      rw [Real.rpow_add hq0, mul_comm ((q:ℝ)^(1/10 : ℝ))]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right hKF (by linarith)).trans hlog) (by positivity)
    · simp [f,trunc,hx,Real.rpow_nonneg hq0.le]
  apply fourth_moment_powers f μ hs hs1 hμ0 hw hp
  · have hm' : ∑ x, μ x = ∑ n ∈ range q, ν n := by
      rw [sum_representatives]
      exact sum_congr rfl fun n hn => congrArg ν (ZMod.val_natCast_of_lt (mem_range.mp hn))
    rw [hm', Real.rpow_add hq0, Real.rpow_one]
    calc
      _ ≤ C * (q:ℝ) * (1+Real.log q) := hm
      _ = (q:ℝ) * (C*(1+Real.log q)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right hKC (by linarith)).trans hlog) hq0.le
  · intro r hne
    rw [show (fun x : ZMod q => (μ x : ℂ)) = (fun x => (ν x.val : ℂ)) from rfl,
      spec_sample]
    have hval : 0 < r.val := Nat.pos_of_ne_zero fun hz => hne (by
      calc
        r = (r.val : ZMod q) := (ZMod.natCast_zmod_val r).symm
        _ = 0 := by rw [hz, Nat.cast_zero])
    apply (hr r.val hval r.val_lt).trans
    rw [Real.rpow_add hq0, mul_comm ((q:ℝ)^(4/5 : ℝ))]
    exact mul_le_mul_of_nonneg_right (hKC.trans hKpow) (by positivity)
  · intro r
    rw [show f = trunc (q := q) X (psError g) from rfl, spec_trunc_sample hXq]
    have ht : (r.val : ℝ) / q ∈ Set.Icc (0:ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg _) hq0.le, (div_le_one hq0).mpr (by exact_mod_cast r.val_lt.le)⟩
    apply (hU _ ht).trans
    have hex : 0 ≤ 1 - min d 1 := sub_nonneg.mpr (min_le_right _ _)
    calc
      _ ≤ (q:ℝ)^s * (q:ℝ)^(1-min d 1) := by
        apply mul_le_mul (hKA.trans hKpow) _ (by positivity) (by positivity)
        exact (Real.rpow_le_rpow_of_exponent_le hX1
          (sub_le_sub_left (min_le_left d 1) 1)).trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hXq' hex)
      _ ≤ _ := by
        rw [← Real.rpow_add hq0]
        apply Real.rpow_le_rpow_of_exponent_le hq1
        linarith


private theorem ps_has_sup {g : ℝ} (hg : (9/10 : ℝ) ≤ g) (hg1 : g < 1) : HasSup g := by
  refine PSScratch.CompensatedPowerBound.compensated_power_bound_of_mangoldt ?_ g hg hg1
  intro v hv hv1
  apply PSScratch.HeathBrownDyadic.mangoldt_oscillatory_bound_of_prop2_prop3 hv hv1
  · exact PSScratch.TypeIIProp2.bf_prop2 hv hv1
  · exact PSScratch.TypeIBeta.typeI_beta_bound_of_method2 hv hv1
      (PSScratch.TypeIMethod2.typeI_method2_inner (by linarith) hv1)

private theorem ps_fejer_majorant {g : ℝ} (hg : (9/10:ℝ) ≤ g) (hg1 : g < 1) :
    Majorant g := by
  obtain ⟨C,hC,h⟩ := MixedPSFejer.ps_integer_majorant hg hg1
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with q hq
  obtain ⟨v,hv,hw,h0,hr⟩ := hq
  exact ⟨v,hv,fun n hn hn' => hw n hn' hn,h0,hr⟩

private theorem ps_fourth_one (s : ℝ) (X : ℕ) :
    (∑ r : ZMod (2*X+1), ‖spec (trunc X (psError 1)) r‖^4) ≤
      2*((2*X+1 : ℕ):ℝ)^(4-s) := by
  have hz (n : ℕ) : psError 1 n = 0 := PSScratch.ExceptionalCount.compensation_one n
  have htr (x : ZMod (2*X+1)) : trunc X (psError 1) x = 0 := by simp [trunc,hz]
  have hzero (r : ZMod (2*X+1)) : spec (trunc X (psError 1)) r = 0 := by simp [spec,htr]
  simp only [hzero,norm_zero,zero_pow (by decide : 4 ≠ 0),Finset.sum_const_zero]
  positivity

private theorem ps_fourth_all {g : ℝ} (hg : (9/10:ℝ) ≤ g) (hg1 : g ≤ 1) :
    ∃ s : ℝ, 0 < s ∧ ∀ᶠ X : ℕ in atTop,
      (∑ r : ZMod (2*X+1), ‖spec (trunc X (psError g)) r‖^4) ≤
        2 * ((2*X+1 : ℕ) : ℝ)^(4-s) := by
  rcases lt_or_eq_of_le hg1 with hlt|rfl
  · exact ps_fourth_of_majorant hg hlt.le (ps_has_sup hg hlt) (ps_fejer_majorant hg hlt)
  · exact ⟨1,zero_lt_one,Filter.Eventually.of_forall (ps_fourth_one 1)⟩

theorem fourth_little_of_power (S : ℕ → ℝ)
    (h : ∃ s : ℝ, 0 < s ∧ ∀ᶠ X : ℕ in atTop,
      S X ≤ 2 * ((2*X+1 : ℕ) : ℝ)^(4-s)) :
    ∀ η : ℝ, 0 < η → ∀ᶠ X : ℕ in atTop, S X ≤ η * (X : ℝ)^4 := by
  obtain ⟨s, hs, hS⟩ := h
  intro η hη
  have ht : Tendsto (fun X : ℕ => ((2*X+1 : ℕ) : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp
      (tendsto_atTop.mpr fun n => (eventually_ge_atTop n).mono fun _ h => by omega)
  have hbig := ((tendsto_rpow_atTop hs).comp ht).eventually (eventually_ge_atTop (162/η))
  filter_upwards [hS, hbig, eventually_ge_atTop 1] with X hX hb hXpos
  let q : ℝ := ((2*X+1 : ℕ) : ℝ)
  change 162 / η ≤ q ^ s at hb
  change S X ≤ 2 * q ^ (4-s) at hX
  have hq : 0 < q := by dsimp [q]; positivity
  have hlinear : q ≤ 3 * (X : ℝ) := by
    dsimp only [q]
    exact_mod_cast (show 2*X+1 ≤ 3*X by omega)
  have h4 := pow_le_pow_left₀ hq.le hlinear 4
  have hηs : 162 ≤ η * q^s := by rw [mul_comm]; exact (div_le_iff₀ hη).mp hb
  calc
    _ ≤ 2 * q^(4-s) := hX
    _ = (2*q^4) / q^s := by rw [Real.rpow_sub hq]; norm_num; ring
    _ ≤ _ := by
      apply (div_le_iff₀ (Real.rpow_pos_of_pos hq _)).2
      calc
        _ ≤ 162 * (X : ℝ)^4 := by nlinarith
        _ ≤ (η * q^s) * (X : ℝ)^4 := mul_le_mul_of_nonneg_right hηs (by positivity)
        _ = _ := by ring

theorem conv_little_of_fourth (u v : ℕ → ℝ)
    (hu : ∀ η : ℝ, 0 < η → ∀ᶠ X : ℕ in atTop,
      (∑ r : ZMod (2*X+1), ‖spec (trunc X u) r‖^4) ≤ η * (X : ℝ)^4)
    (hv : ∀ η : ℝ, 0 < η → ∀ᶠ X : ℕ in atTop,
      (∑ r : ZMod (2*X+1), ‖spec (trunc X v) r‖^4) ≤ η * (X : ℝ)^4) :
    ∀ η : ℝ, 0 < η → ∀ᶠ X : ℕ in atTop,
      (∑ n ∈ range (X+1), |∑ k ∈ range (n+1), u k * v (n-k)|) ≤ η * (X : ℝ)^2 := by
  intro η hη
  filter_upwards [hu (η^2) (by positivity), hv (η^2) (by positivity)] with X hU hV
  have hq : (0 : ℝ) < ((2*X+1 : ℕ) : ℝ) := by positivity
  have hr : ((X+1 : ℕ) : ℝ) / ((2*X+1 : ℕ) : ℝ) ≤ 1 :=
    (div_le_one hq).2 (by exact_mod_cast (show X+1 ≤ 2*X+1 by omega))
  have hsum : (∑ r : ZMod (2*X+1), ‖spec (trunc X u) r‖^4) +
      (∑ r : ZMod (2*X+1), ‖spec (trunc X v) r‖^4) ≤ 2*(η^2*(X:ℝ)^4) := by linarith
  have hp := mul_le_mul hr hsum (by positivity) (show (0:ℝ) ≤ 1 by norm_num)
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  calc
    _ ≤ _ := conv_fourth_bound X u v
    _ ≤ 1 * (2 * (η^2 * (X:ℝ)^4)) / 2 := div_le_div_of_nonneg_right hp (by norm_num)
    _ = _ := by ring

end

end MixedPS

private def psExceptional (series f : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ X : ℕ, N ≤ X → ∀ s ⊆ Icc 4 X,
    (∀ n ∈ s, Even n ∧ ε * series n * (n : ℝ) < |f n|) →
      (s.card : ℝ) ≤ ε * (X : ℝ)

private theorem psExceptional_add {series f g : ℕ → ℝ}
    (hf : psExceptional series f) (hg : psExceptional series g) :
    psExceptional series (fun n => f n + g n) := by
  classical
  intro ε hε
  let η := ε / 2
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨Nf, hNf⟩ := hf η hη
  obtain ⟨Ng, hNg⟩ := hg η hη
  refine ⟨max Nf Ng, ?_⟩
  intro X hX s hs hbad
  let A := s.filter fun n => η * series n * (n : ℝ) < |f n|
  let B := s.filter fun n => ¬ η * series n * (n : ℝ) < |f n|
  have hA : (A.card : ℝ) ≤ η * X :=
    hNf X ((le_max_left _ _).trans hX) A (fun _ hn => hs (mem_filter.1 hn).1)
      (fun n hn => ⟨(hbad n (mem_filter.1 hn).1).1, (mem_filter.1 hn).2⟩)
  have hB : (B.card : ℝ) ≤ η * X := by
    apply hNg X ((le_max_right _ _).trans hX) B (fun _ hn => hs (mem_filter.1 hn).1)
    intro n hn
    obtain ⟨hns, hsmall⟩ := mem_filter.1 hn
    refine ⟨(hbad n hns).1, ?_⟩
    have hsum := (hbad n hns).2.trans_le (abs_add_le (f n) (g n))
    have hle := le_of_not_gt hsmall
    dsimp [η] at hle ⊢
    linarith
  have hcards : (A.card : ℝ) + (B.card : ℝ) = s.card := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := s)
      (p := fun n => η * series n * (n : ℝ) < |f n|))
  dsimp [η] at hA hB
  linarith

private theorem psExceptional_of_first_moment {series f : ℕ → ℝ}
    (hseries : ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ series n)
    (hsmall : ∀ η : ℝ, 0 < η → ∀ᶠ X : ℕ in atTop,
      ∑ n ∈ range (X + 1), |f n| ≤ η * (X : ℝ)^2) :
    psExceptional series f := by
  classical
  obtain ⟨c, hc, hseries⟩ := hseries
  intro ε hε
  let q := ε / 4
  let a := ε * c * q
  have hq : 0 < q := by dsimp [q]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hη : 0 < (ε / 2) * a := by positivity
  have hq_top : Tendsto (fun X : ℕ => q * (X : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop hq tendsto_natCast_atTop_atTop
  have hb : ∀ᶠ X : ℕ in atTop, 1 ≤ q * (X : ℝ) :=
    hq_top.eventually (eventually_ge_atTop (1 : ℝ))
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((hsmall ((ε / 2) * a) hη).and (hb.and (eventually_ge_atTop (1 : ℕ))))
  refine ⟨N, ?_⟩
  intro X hX s hs hbad
  obtain ⟨henergy, hqX, hXpos⟩ := hN X hX
  let t := s.filter fun (n : ℕ) => q * (X : ℝ) < (n : ℝ)
  let u := s.filter fun (n : ℕ) => ¬ q * (X : ℝ) < (n : ℝ)
  have hu_sub : u ⊆ range (⌊q * (X : ℝ)⌋₊ + 1) := by
    intro n hn
    exact mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor (le_of_not_gt (mem_filter.1 hn).2)))
  have hu : (u.card : ℝ) ≤ ε * (X : ℝ) / 2 := by
    calc
      _ ≤ ((⌊q * (X : ℝ)⌋₊ : ℕ) : ℝ) + 1 := by
        exact_mod_cast (show u.card ≤ ⌊q * (X : ℝ)⌋₊ + 1 by simpa using card_le_card hu_sub)
      _ ≤ q * (X : ℝ) + 1 := add_le_add (Nat.floor_le (mul_nonneg hq.le (Nat.cast_nonneg X))) le_rfl
      _ ≤ _ := by dsimp [q] at hqX ⊢; linarith only [hqX]
  have ht_sub : t ⊆ range (X + 1) := by
    intro n hn
    exact mem_range.2 (Nat.lt_succ_of_le (mem_Icc.1 (hs (mem_filter.1 hn).1)).2)
  have ht : (t.card : ℝ) ≤ ε * (X : ℝ) / 2 := by
    have hpoint : ∀ n ∈ t, a * (X : ℝ) ≤ |f n| := by
      intro n hn
      obtain ⟨hn, hnX⟩ := mem_filter.1 hn
      calc
        _ = ε * c * (q * (X : ℝ)) := by dsimp [a]; ring
        _ ≤ ε * c * (n : ℝ) := mul_le_mul_of_nonneg_left hnX.le (by positivity)
        _ ≤ ε * series n * (n : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hseries n) hε.le) (by positivity)
        _ ≤ _ := (hbad n hn).2.le
    have hmul : (t.card : ℝ) * (a * (X : ℝ)) ≤ (ε * (X : ℝ) / 2) * (a * (X : ℝ)) := calc
      _ = ∑ _n ∈ t, (a * (X : ℝ)) := by simp
      _ ≤ ∑ n ∈ t, |f n| := sum_le_sum hpoint
      _ ≤ ∑ n ∈ range (X + 1), |f n| :=
        sum_le_sum_of_subset_of_nonneg ht_sub (fun n _ _ => abs_nonneg _)
      _ ≤ (ε / 2) * a * (X : ℝ)^2 := henergy
      _ = _ := by ring
    have hXr : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
    exact le_of_mul_le_mul_right hmul (by positivity)
  have hcards : (t.card : ℝ) + (u.card : ℝ) = s.card := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := s)
      (p := fun (n : ℕ) => q * (X : ℝ) < (n : ℝ)))
  linarith only [hcards, ht, hu]

open PSScratch.ExceptionalCount

private lemma psConv_comm (u v : ℕ → ℝ) :
    convolution u v = convolution v u := by
  funext n
  unfold PSScratch.ExceptionalCount.convolution
  rw [← Finset.sum_range_reflect (fun j => v j * u (n - j)) (n + 1)]
  apply Finset.sum_congr rfl
  intro j hj
  have hjle : j ≤ n := by have := Finset.mem_range.mp hj; omega
  have h1 : n + 1 - 1 - j = n - j := by omega
  have h2 : n - (n - j) = j := by omega
  rw [h1, h2]
  ring

theorem Conjectures.Goldbach.MixedPiatetskiShapiroAsymptotic :
    let ps := fun (g : ℝ) (p : ℕ) => ∃ j : ℕ, 0 < j ∧ ⌊(j : ℝ)^(1/g)⌋₊=p; let c₀ : ℝ := ∏' l : ℕ, if Nat.Prime l ∧ 2 < l then 1-1/((l : ℝ)-1)^2 else 1; let sing := fun n : ℕ => 2*c₀*∏ l ∈ n.primeFactors.filter (fun l => 2 < l), ((l : ℝ)-1)/((l : ℝ)-2); ∀ u v : ℝ, 9/10 ≤ u → u ≤ 1 → 9/10 ≤ v → v ≤ 1 → let w := fun (g : ℝ) (p : ℕ) => @ite ℝ (Nat.Prime p ∧ ps g p) (Classical.propDecidable _) ((p : ℝ)^(1-g)*Real.log (p : ℝ)/g) 0; ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → let bad := fun n : ℕ => Even n ∧ ε*sing n*(n : ℝ) < |(∑ p ∈ Finset.range (n+1), w u p*w v (n-p))-sing n*(n : ℝ)|; ((@Finset.filter ℕ bad (Classical.decPred bad) (Finset.Icc 4 X)).card : ℝ) ≤ ε*(X : ℝ) := by
  classical
  have hmixed (u v : ℝ) (hu : 9/10 ≤ u) (hu1 : u ≤ 1) (hv : 9/10 ≤ v) (hv1 : v ≤ 1) :
      ∀ η : ℝ, 0 < η → ∀ᶠ X : ℕ in atTop,
        ∑ n ∈ range (X+1), |PSScratch.ExceptionalCount.convolution (compensation u) (compensation v) n| ≤ η*(X:ℝ)^2 :=
    MixedPS.conv_little_of_fourth (MixedPS.psError u) (MixedPS.psError v)
      (MixedPS.fourth_little_of_power _ (MixedPS.ps_fourth_all hu hu1))
      (MixedPS.fourth_little_of_power _ (MixedPS.ps_fourth_all hv hv1))
  refine Conjectures.Cuts.Cut218d855612afdaffe0ceaada
    Conjectures.Cuts.Task71799e0ede6b7191722a0363 ?_
  intro _ _ _ _ u v hu hu1 hv hv1
  have hlin (g : ℝ) (h0 : 9 / 10 ≤ g) (h1 : g ≤ 1) :
      psExceptional singularSeries (convolution (compensation g) primeWeight) :=
    Conjectures.Cuts.Task31e1f893f221331ee19710f3 g h0 h1
  have hright : psExceptional singularSeries (convolution primeWeight (compensation v)) := by
    rw [psConv_comm primeWeight (compensation v)]
    exact hlin v hv hv1
  exact psExceptional_add (psExceptional_add (hlin u hu hu1) hright)
    (psExceptional_of_first_moment singularSeries_uniform (hmixed u v hu hu1 hv hv1))
