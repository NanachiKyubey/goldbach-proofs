import Goldbach.Linnik4Defs
import Goldbach.LinnikAssemblyAuxCircle

/-!
# Module 4H, part 1: the signed expansion with parity-pattern counts

* `pat_split`: at every target `n` the weighted pair count splits as `gg + 2 fg + ff`
  (`Λ_W = g_W + f_W`, and `addCount` is symmetric for every target).
* `integral_mono`: circle inversion for one monomial `u^a v^b ū^c v̄^d`: the targets are
  `N + (added powers) - (subtracted powers)`; a negative target has an empty count on both sides.
* `lk4_expansion_of : lk4_expansion`.
-/

namespace Goldbach

open Finset MeasureTheory Linnik Linnik4

noncomputable section

namespace Linnik4Assembly

/-! ## Algebra of the counts -/

lemma addCount_comm' (a b : ℕ → ℂ) (N n : ℕ) : addCount a b N n = addCount b a N n := by
  unfold addCount
  refine sum_nbij' (fun j => n - j) (fun j => n - j) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [mem_filter, mem_Icc] at hj ⊢
    omega
  · intro j hj
    simp only [mem_filter, mem_Icc] at hj ⊢
    omega
  · intro j hj
    simp only [mem_filter, mem_Icc] at hj
    omega
  · intro j hj
    simp only [mem_filter, mem_Icc] at hj
    omega
  · intro j hj
    simp only [mem_filter, mem_Icc] at hj
    have h : n - (n - j) = j := by omega
    rw [h, mul_comm]

lemma vMW_eq (κ : ℝ) (X n : ℕ) : vMW κ n = gW κ X n + fW κ X n := by
  unfold vMW gW fW f₂
  ring

lemma pat_split (κ : ℝ) (X N n : ℕ) :
    pat (vMW κ) (vMW κ) N n = pat (gW κ X) (gW κ X) N n + 2 * pat (fW κ X) (gW κ X) N n +
      pat (fW κ X) (fW κ X) N n := by
  have hsplit : addCount (vMW κ) (vMW κ) N n = addCount (gW κ X) (gW κ X) N n +
      addCount (fW κ X) (gW κ X) N n + addCount (gW κ X) (fW κ X) N n +
      addCount (fW κ X) (fW κ X) N n := by
    simp only [addCount, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [vMW_eq κ X, vMW_eq κ X]
    ring
  rw [addCount_comm' (gW κ X) (fW κ X)] at hsplit
  unfold pat
  rw [hsplit]
  simp only [Complex.add_re]
  ring

lemma patCount_add (N : ℕ) (m : Mono) (u v : ℕ → ℝ) :
    patCount N m (fun n => u n + v n) = patCount N m u + patCount N m v := by
  unfold patCount
  simp only [← sum_add_distrib]

lemma patCount_smul (N : ℕ) (m : Mono) (c : ℝ) (u : ℕ → ℝ) :
    patCount N m (fun n => c * u n) = c * patCount N m u := by
  unfold patCount
  simp only [mul_sum]

lemma signedPat_add (D : Design) (N : ℕ) (u v : ℕ → ℝ) :
    signedPat D N (fun n => u n + v n) = signedPat D N u + signedPat D N v := by
  induction D with
  | nil => simp [signedPat]
  | cons mc D ih =>
    simp only [signedPat, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, patCount_add]
    ring

lemma signedPat_smul (D : Design) (N : ℕ) (c : ℝ) (u : ℕ → ℝ) :
    signedPat D N (fun n => c * u n) = c * signedPat D N u := by
  induction D with
  | nil => simp [signedPat]
  | cons mc D ih =>
    simp only [signedPat, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, patCount_smul]
    ring

lemma signedPat_congr (D : Design) (N : ℕ) {u v : ℕ → ℝ} (h : ∀ n, u n = v n) :
    signedPat D N u = signedPat D N v := by
  have : u = v := funext h
  rw [this]

/-! ## Circle inversion for one monomial -/

/-- The frequency-zero selection with an arbitrary integer target `T`. -/
lemma sum_sum_ite_eq_addCount' (a b : ℕ → ℂ) (N s T : ℕ) :
    ∑ m₁ ∈ Icc 1 N, ∑ m₂ ∈ Icc 1 N,
      (if (((m₁ + m₂ + s : ℕ) : ℤ) - (T : ℤ)) = 0 then a m₁ * b m₂ else 0) =
      addCount a b N (T - s) := by
  unfold addCount
  rw [sum_filter]
  refine sum_congr rfl fun m₁ hm₁ => ?_
  have hm₁' := mem_Icc.mp hm₁
  have hinner : ∀ m₂ ∈ Icc 1 N,
      (if (((m₁ + m₂ + s : ℕ) : ℤ) - (T : ℤ)) = 0 then a m₁ * b m₂ else 0) =
        if m₂ = T - s - m₁ then a m₁ * b m₂ else 0 := by
    intro m₂ hm₂
    have hm₂' := mem_Icc.mp hm₂
    have a1 := hm₁'.1
    have a2 := hm₂'.1
    have a3 := hm₂'.2
    by_cases h : m₂ = T - s - m₁
    · have h' : (((m₁ + m₂ + s : ℕ) : ℤ) - (T : ℤ)) = 0 := by push_cast; omega
      rw [if_pos h, if_pos h']
    · have h' : ¬ (((m₁ + m₂ + s : ℕ) : ℤ) - (T : ℤ)) = 0 := by push_cast; omega
      rw [if_neg h, if_neg h']
  rw [sum_congr rfl hinner, sum_ite_eq']
  by_cases hc : m₁ < T - s ∧ T - s - m₁ ≤ N
  · rw [if_pos hc, if_pos (mem_Icc.mpr ⟨by omega, by omega⟩)]
  · rw [if_neg hc, if_neg (fun h => hc ⟨by have := mem_Icc.mp h; omega, (mem_Icc.mp h).2⟩)]

lemma integral_sq_e' (a : ℕ → ℂ) (N s T : ℕ) :
    ∫ α, expSum a N α ^ 2 * e ((s : ℝ) * α) * e (-(T : ℝ) * α) ∂haar =
      addCount a a N (T - s) := by
  have hpt : ∀ α : ℝ, expSum a N α ^ 2 * e ((s : ℝ) * α) * e (-(T : ℝ) * α) =
      ∑ m₁ ∈ Icc 1 N, ∑ m₂ ∈ Icc 1 N, (a m₁ * a m₂) *
        e (((((m₁ + m₂ + s : ℕ) : ℤ) - (T : ℤ) : ℤ) : ℝ) * α) := by
    intro α
    rw [LinnikAssembly.expSum_sq, mul_assoc, sum_mul]
    refine sum_congr rfl fun m₁ _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun m₂ _ => ?_
    rw [mul_assoc, ← Fourier.e_add, ← Fourier.e_add]
    congr 2
    push_cast
    ring
  simp only [hpt]
  rw [LinnikAssembly.integral_sum_sum_e, sum_sum_ite_eq_addCount']

/-- `(Σ_{ν ∈ s} e(2^ν α))^k = Σ_{p : Fin k → s} e(powS p · α)`. -/
lemma pow_sum_two_pow (s : Finset ℕ) (k : ℕ) (α : ℝ) :
    (∑ ν ∈ s, e ((2 : ℝ) ^ ν * α)) ^ k = ∑ p : Fin k → s, e ((powS p : ℝ) * α) := by
  rw [← Finset.sum_coe_sort s, Finset.sum_pow', Fintype.piFinset_univ]
  refine sum_congr rfl fun p _ => ?_
  rw [← LinnikAssembly.e_sum]
  congr 1
  unfold powS
  push_cast
  rw [sum_mul]

lemma conj_sum_two_pow (s : Finset ℕ) (α : ℝ) :
    starRingEnd ℂ (∑ ν ∈ s, e ((2 : ℝ) ^ ν * α)) = ∑ ν ∈ s, e ((2 : ℝ) ^ ν * (-α)) := by
  rw [map_sum]
  refine sum_congr rfl fun ν _ => ?_
  rw [Fourier.conj_e]
  congr 1
  ring

lemma prod_four_sums {ι₁ ι₂ ι₃ ι₄ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype ι₄]
    (f₁ : ι₁ → ℂ) (f₂ : ι₂ → ℂ) (f₃ : ι₃ → ℂ) (f₄ : ι₄ → ℂ) :
    (∑ i, f₁ i) * (∑ j, f₂ j) * (∑ k, f₃ k) * (∑ m, f₄ m) =
      ∑ i, ∑ j, ∑ k, ∑ m, f₁ i * f₂ j * f₃ k * f₄ m := by
  rw [sum_mul_sum, sum_mul, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_mul, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum (s := (univ : Finset ι₃)), sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_sum]

/-- Product of the four parity sums as one sum of characters. -/
lemma four_sums (l : ℕ) (m : Mono) (α : ℝ) :
    Ge l α ^ m.a * Go l α ^ m.b * starRingEnd ℂ (Ge l α) ^ m.c * starRingEnd ℂ (Go l α) ^ m.d =
      ∑ pe : Fin m.a → evens l, ∑ po : Fin m.b → odds l, ∑ qe : Fin m.c → evens l,
        ∑ qo : Fin m.d → odds l,
          e (((powS pe + powS po : ℕ) : ℝ) * α) * e (-((powS qe + powS qo : ℕ) : ℝ) * α) := by
  unfold Ge Go
  rw [conj_sum_two_pow, conj_sum_two_pow, pow_sum_two_pow, pow_sum_two_pow, pow_sum_two_pow,
    pow_sum_two_pow]
  rw [prod_four_sums]
  refine sum_congr rfl fun pe _ => sum_congr rfl fun po _ => sum_congr rfl fun qe _ =>
    sum_congr rfl fun qo _ => ?_
  simp only [← Fourier.e_add]
  congr 1
  push_cast
  ring

lemma integral_sum_finset {ι : Type*} (S : Finset ι) (u : ι → ℝ → ℂ)
    (hu : ∀ i, Continuous (u i)) :
    ∫ α, ∑ i ∈ S, u i α ∂haar = ∑ i ∈ S, ∫ α, u i α ∂haar :=
  integral_finsetSum _ fun i _ => LinnikAssembly.integrable_haar (hu i)

/-- The complex pattern count of `a ∗ a`. -/
def cpat (N : ℕ) (m : Mono) (a : ℕ → ℂ) : ℂ :=
  ∑ pe : Fin m.a → evens (ell N), ∑ po : Fin m.b → odds (ell N),
    ∑ qe : Fin m.c → evens (ell N), ∑ qo : Fin m.d → odds (ell N),
      addCount a a N (N + powS qe + powS qo - (powS pe + powS po))

lemma re_cpat (N : ℕ) (m : Mono) (a : ℕ → ℂ) : (cpat N m a).re = patCount N m (pat a a N) := by
  unfold cpat patCount pat
  simp only [Complex.re_sum]

/-- Circle inversion for one monomial. -/
lemma integral_mono (a : ℕ → ℂ) (N : ℕ) (m : Mono) :
    ∫ α, expSum a N α ^ 2 * (Ge (ell N) α ^ m.a * Go (ell N) α ^ m.b *
      starRingEnd ℂ (Ge (ell N) α) ^ m.c * starRingEnd ℂ (Go (ell N) α) ^ m.d) *
        e (-(N : ℝ) * α) ∂haar = cpat N m a := by
  have hpt : ∀ α : ℝ, expSum a N α ^ 2 * (Ge (ell N) α ^ m.a * Go (ell N) α ^ m.b *
      starRingEnd ℂ (Ge (ell N) α) ^ m.c * starRingEnd ℂ (Go (ell N) α) ^ m.d) *
        e (-(N : ℝ) * α) =
      ∑ pe : Fin m.a → evens (ell N), ∑ po : Fin m.b → odds (ell N),
        ∑ qe : Fin m.c → evens (ell N), ∑ qo : Fin m.d → odds (ell N),
          expSum a N α ^ 2 * e (((powS pe + powS po : ℕ) : ℝ) * α) *
            e (-((N + powS qe + powS qo : ℕ) : ℝ) * α) := by
    intro α
    rw [four_sums, mul_sum, sum_mul]
    refine sum_congr rfl fun pe _ => ?_
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun po _ => ?_
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun qe _ => ?_
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun qo _ => ?_
    have h : e (-((N + powS qe + powS qo : ℕ) : ℝ) * α) =
        e (-((powS qe + powS qo : ℕ) : ℝ) * α) * e (-(N : ℝ) * α) := by
      rw [← Fourier.e_add]
      congr 1
      push_cast
      ring
    rw [h]
    ring
  have hc : ∀ (s T : ℕ), Continuous fun α : ℝ =>
      expSum a N α ^ 2 * e ((s : ℝ) * α) * e (-(T : ℝ) * α) := fun s T =>
    (((LinnikAssembly.continuous_expSum a N).pow 2).mul
      (LinnikAssembly.continuous_e_mul _)).mul (LinnikAssembly.continuous_e_mul _)
  simp only [hpt]
  unfold cpat
  rw [integral_sum_finset _ _ (fun pe => continuous_finsetSum _ fun po _ =>
    continuous_finsetSum _ fun qe _ => continuous_finsetSum _ fun qo _ => hc _ _)]
  refine sum_congr rfl fun pe _ => ?_
  rw [integral_sum_finset _ _ (fun po => continuous_finsetSum _ fun qe _ =>
    continuous_finsetSum _ fun qo _ => hc _ _)]
  refine sum_congr rfl fun po _ => ?_
  rw [integral_sum_finset _ _ (fun qe => continuous_finsetSum _ fun qo _ => hc _ _)]
  refine sum_congr rfl fun qe _ => ?_
  rw [integral_sum_finset _ _ (fun qo => hc _ _)]
  refine sum_congr rfl fun qo _ => ?_
  exact integral_sq_e' a N _ _

/-! ## The monomial in `(u, v)` -/

lemma continuous_Ge (l : ℕ) : Continuous (Ge l) := by
  unfold Ge
  exact continuous_finsetSum _ fun ν _ => LinnikAssembly.continuous_e_mul _

lemma continuous_Go (l : ℕ) : Continuous (Go l) := by
  unfold Go
  exact continuous_finsetSum _ fun ν _ => LinnikAssembly.continuous_e_mul _

lemma continuous_uv (l : ℕ) : Continuous (uv l) := by
  unfold uv
  exact ((continuous_Ge l).div_const _).prodMk ((continuous_Go l).div_const _)

lemma continuous_eval (m : Mono) : Continuous (m.eval) := by
  unfold Mono.eval
  fun_prop

lemma continuous_symbol (D : Design) : Continuous (symbol D) := by
  unfold symbol
  exact continuous_list_sum _ fun mc _ => continuous_const.mul (continuous_eval mc.1)

lemma pow_mul_eval {l : ℕ} (hl : 0 < l) (m : Mono) (hm : m.deg ≤ 4) (α : ℝ) :
    ((l : ℂ)) ^ 4 * m.eval (uv l α) = ((l : ℂ)) ^ (4 - m.deg) *
      (Ge l α ^ m.a * Go l α ^ m.b * starRingEnd ℂ (Ge l α) ^ m.c *
        starRingEnd ℂ (Go l α) ^ m.d) := by
  have hl' : ((l : ℂ)) ≠ 0 := by exact_mod_cast hl.ne'
  have h4 : (4 : ℕ) = (4 - m.deg) + m.a + m.b + m.c + m.d := by unfold Mono.deg at hm ⊢; omega
  unfold Mono.eval uv
  simp only [map_div₀, Complex.conj_natCast]
  rw [show ((l : ℂ)) ^ 4 = ((l : ℂ)) ^ ((4 - m.deg) + m.a + m.b + m.c + m.d) by rw [← h4]]
  simp only [pow_add, div_pow]
  field_simp

/-! ## The centered identity -/

lemma centered_list (κ : ℝ) (X : ℕ) (hl : 0 < ell (Y X)) (D : Design)
    (hD : ∀ mc ∈ D, mc.1.deg ≤ 4) :
    ((ell (Y X) : ℕ) : ℂ) ^ 4 * ∫ α, FW κ X α ^ 2 * symbol D (uv (ell (Y X)) α) *
        e (-((Y X : ℕ) : ℝ) * α) ∂haar =
      (D.map fun mc => (mc.2 : ℂ) * ((ell (Y X) : ℕ) : ℂ) ^ (4 - mc.1.deg) *
        cpat (Y X) mc.1 (fW κ X)).sum := by
  have hcF : Continuous (FW κ X) := LinnikAssembly.continuous_expSum _ _
  have hcu := continuous_uv (ell (Y X))
  induction D with
  | nil => simp [symbol]
  | cons mc D ih =>
    have hD' : ∀ mc ∈ D, mc.1.deg ≤ 4 := fun mc' h => hD mc' (List.mem_cons_of_mem _ h)
    have hmc : mc.1.deg ≤ 4 := hD mc List.mem_cons_self
    have hsym : ∀ p, symbol (mc :: D) p = (mc.2 : ℂ) * mc.1.eval p + symbol D p := by
      intro p
      simp [symbol]
    have hsplit : ∀ α : ℝ, FW κ X α ^ 2 * symbol (mc :: D) (uv (ell (Y X)) α) *
        e (-((Y X : ℕ) : ℝ) * α) =
        (mc.2 : ℂ) * (FW κ X α ^ 2 * mc.1.eval (uv (ell (Y X)) α) * e (-((Y X : ℕ) : ℝ) * α)) +
        FW κ X α ^ 2 * symbol D (uv (ell (Y X)) α) * e (-((Y X : ℕ) : ℝ) * α) := by
      intro α
      rw [hsym]
      ring
    simp only [hsplit]
    have hi1 : Integrable (fun α => (mc.2 : ℂ) * (FW κ X α ^ 2 * mc.1.eval (uv (ell (Y X)) α) *
        e (-((Y X : ℕ) : ℝ) * α))) haar :=
      LinnikAssembly.integrable_haar (continuous_const.mul (((hcF.pow 2).mul
        ((continuous_eval _).comp hcu)).mul (LinnikAssembly.continuous_e_mul _)))
    have hi2 : Integrable (fun α => FW κ X α ^ 2 * symbol D (uv (ell (Y X)) α) *
        e (-((Y X : ℕ) : ℝ) * α)) haar :=
      LinnikAssembly.integrable_haar (((hcF.pow 2).mul
        ((continuous_symbol _).comp hcu)).mul (LinnikAssembly.continuous_e_mul _))
    rw [integral_add hi1 hi2, mul_add, ih hD', List.map_cons, List.sum_cons]
    congr 1
    have hpt : ∀ α : ℝ, ((ell (Y X) : ℕ) : ℂ) ^ 4 * (FW κ X α ^ 2 *
        mc.1.eval (uv (ell (Y X)) α) * e (-((Y X : ℕ) : ℝ) * α)) =
        ((ell (Y X) : ℕ) : ℂ) ^ (4 - mc.1.deg) * (expSum (fW κ X) (Y X) α ^ 2 *
          (Ge (ell (Y X)) α ^ mc.1.a * Go (ell (Y X)) α ^ mc.1.b *
            starRingEnd ℂ (Ge (ell (Y X)) α) ^ mc.1.c *
              starRingEnd ℂ (Go (ell (Y X)) α) ^ mc.1.d) * e (-((Y X : ℕ) : ℝ) * α)) := by
      intro α
      have h := pow_mul_eval hl mc.1 hmc α
      unfold FW
      calc _ = (((ell (Y X) : ℕ) : ℂ) ^ 4 * mc.1.eval (uv (ell (Y X)) α)) *
            (expSum (fW κ X) (Y X) α ^ 2 * e (-((Y X : ℕ) : ℝ) * α)) := by ring
        _ = _ := by rw [h]; ring
    have hI : ((ell (Y X) : ℕ) : ℂ) ^ 4 * ∫ α, FW κ X α ^ 2 *
        mc.1.eval (uv (ell (Y X)) α) * e (-((Y X : ℕ) : ℝ) * α) ∂haar =
        ((ell (Y X) : ℕ) : ℂ) ^ (4 - mc.1.deg) * cpat (Y X) mc.1 (fW κ X) := by
      rw [← integral_const_mul]
      simp only [hpt]
      rw [integral_const_mul, integral_mono]
    rw [integral_const_mul]
    calc _ = (mc.2 : ℂ) * (((ell (Y X) : ℕ) : ℂ) ^ 4 * ∫ α, FW κ X α ^ 2 *
        mc.1.eval (uv (ell (Y X)) α) * e (-((Y X : ℕ) : ℝ) * α) ∂haar) := by ring
      _ = _ := by rw [hI]; ring

lemma patCount_split (N : ℕ) (m : Mono) (u v w : ℕ → ℝ) :
    patCount N m (fun n => u n + 2 * v n + w n) =
      patCount N m u + 2 * patCount N m v + patCount N m w := by
  unfold patCount
  simp only [sum_add_distrib, mul_sum]

lemma signedPat_split (D : Design) (N : ℕ) (u v w : ℕ → ℝ) :
    signedPat D N (fun n => u n + 2 * v n + w n) =
      signedPat D N u + 2 * signedPat D N v + signedPat D N w := by
  induction D with
  | nil => simp [signedPat]
  | cons mc D ih =>
    simp only [signedPat, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, patCount_split]
    ring

lemma signedPat_re (N : ℕ) (a : ℕ → ℂ) (D : Design) :
    signedPat D N (pat a a N) =
      ((D.map fun mc => (mc.2 : ℂ) * ((ell N : ℕ) : ℂ) ^ (4 - mc.1.deg) *
        cpat N mc.1 a).sum).re := by
  induction D with
  | nil => simp [signedPat]
  | cons mc D ih =>
    simp only [signedPat, List.map_cons, List.sum_cons, Complex.add_re] at ih ⊢
    rw [ih, ← re_cpat]
    congr 1
    rw [show (mc.2 : ℂ) * ((ell N : ℕ) : ℂ) ^ (4 - mc.1.deg) =
      (((mc.2 * ((ell N : ℕ) : ℝ) ^ (4 - mc.1.deg)) : ℝ) : ℂ) by push_cast; ring,
      Complex.re_ofReal_mul]

end Linnik4Assembly

open Linnik4Assembly

/-- The signed weighted count, its splitting `Λ_W = g_W + f_W`, and circle inversion of the
centred part. -/
theorem lk4_expansion_of : lk4_expansion := by
  intro X κ D hl hD
  show signedPat D (Y X) (pat (vMW κ) (vMW κ) (Y X)) =
    signedPat D (Y X) (pat (gW κ X) (gW κ X) (Y X)) +
      2 * signedPat D (Y X) (pat (fW κ X) (gW κ X) (Y X)) +
      ((ell (Y X) : ℕ) : ℝ) ^ 4 * (centeredIntegral4 κ D X).re
  have hfun : pat (vMW κ) (vMW κ) (Y X) = fun n => pat (gW κ X) (gW κ X) (Y X) n +
      2 * pat (fW κ X) (gW κ X) (Y X) n + pat (fW κ X) (fW κ X) (Y X) n :=
    funext (pat_split κ X (Y X))
  have hff : signedPat D (Y X) (pat (fW κ X) (fW κ X) (Y X)) =
      ((ell (Y X) : ℕ) : ℝ) ^ 4 * (centeredIntegral4 κ D X).re := by
    rw [signedPat_re, ← centered_list κ X hl D hD]
    unfold centeredIntegral4
    rw [show ((ell (Y X) : ℕ) : ℂ) ^ 4 = (((((ell (Y X) : ℕ) : ℝ) ^ 4) : ℝ) : ℂ) by
      push_cast; ring, Complex.re_ofReal_mul]
  rw [hfun, signedPat_split, hff]

end
end Goldbach
