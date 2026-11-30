import Mathlib
import Conjectures.Cuts.Task15427979739773da697a0459
import Conjectures.Cuts.Task7f8e9af21a4b2d0d31b4f289
import Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d

-- The verified Chen block estimate is due to chth1z, commit 49c9ae6f.
section
open Finset
namespace CubicChen
noncomputable section

def plainSum (A : Finset ℕ) (x : ℝ) := ∑ j : A, Complex.exp
  (2*(Real.pi:ℂ)*Complex.I*((((j.val:ℤ)^3:ℤ):ℂ))*(x:ℂ))

theorem fourth_plain (ε : ℝ) (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ X : ℕ, 2≤X →
    (∫ x in (0:ℝ)..1, ‖plainSum (Icc 1 X) x‖^4) ≤ C*(X:ℝ)^(2+ε) := by
  classical
  let P : Polynomial ℤ := Polynomial.X^3
  have hdeg : 2≤P.natDegree := by simp [P]
  obtain ⟨C,hC,hE⟩ := Conjectures.Cuts.Taskf7c18a375028fb1ff2783f5b P hdeg ε hε
  refine ⟨C,hC,fun X hX => ?_⟩
  have hh := Conjectures.Cuts.Task15427979739773da697a0459
    (fun t : ℕ => P.eval (t:ℤ)) (Icc 1 X) 2
  have hf := hE X hX (Icc 1 X) Subset.rfl
  change (∫ x in (0:ℝ)..1, ‖_‖^4) = _ at hh
  have hx : 0<(X:ℝ) := Nat.cast_pos.mpr (by omega)
  have he : C*(X:ℝ)^ε*(X:ℝ)^2 = C*(X:ℝ)^(2+ε) := by
    rw [Real.rpow_add hx,Real.rpow_two];ring
  simpa only [plainSum,P,Polynomial.eval_pow,Polynomial.eval_X,Nat.card_Icc,Nat.add_one_sub_one,
    he] using hh.le.trans hf

end
end CubicChen
end

section
/- Divisor estimates from goldbach-proofs, Taskaff37cc2582121318628cf4b, Apache-2.0 (racerace, 7a2ea728). -/
namespace CubicHuaDivisorTools

noncomputable section

private lemma divisor_factor_le {ε : ℝ} (hε : 0 < ε) {K : ℕ} (hK : (2 : ℝ) ^ (1 / ε) ≤ K)
    {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (a : ℝ) + 1 ≤
      (if p < K then max 1 (1 / ((2 : ℝ) ^ ε - 1)) else 1) * ((p : ℝ) ^ ε) ^ a := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  split_ifs with hpK
  · set b : ℝ := (2 : ℝ) ^ ε with hb
    have hb1 : 1 < b := Real.one_lt_rpow (by norm_num) hε
    have hbp : b ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by norm_num) hp2 hε.le
    set M := max 1 (1 / (b - 1)) with hM
    have hM1 : 1 ≤ M := le_max_left _ _
    have hb' : 0 < b - 1 := by linarith
    have hMb : 1 ≤ M * (b - 1) := by
      have h1 : 1 / (b - 1) ≤ M := le_max_right _ _
      calc (1 : ℝ) = 1 / (b - 1) * (b - 1) := by field_simp
        _ ≤ M * (b - 1) := by gcongr
    have hbern : 1 + (a : ℝ) * (b - 1) ≤ b ^ a := by
      have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ b - 1 by linarith) a
      simpa using h
    have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    calc (a : ℝ) + 1 ≤ M * (1 + a * (b - 1)) := by
          nlinarith [mul_nonneg ha (sub_nonneg.mpr hMb)]
      _ ≤ M * b ^ a := by gcongr
      _ ≤ M * ((p : ℝ) ^ ε) ^ a := by gcongr
  · have hpK' : K ≤ p := not_lt.mp hpK
    have h2 : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
      calc (2 : ℝ) = ((2 : ℝ) ^ (1 / ε)) ^ ε := by
            rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε.ne', Real.rpow_one]
        _ ≤ (p : ℝ) ^ ε := by
            apply Real.rpow_le_rpow (by positivity) _ hε.le
            exact hK.trans (by exact_mod_cast hpK')
    calc (a : ℝ) + 1 ≤ 2 ^ a := by
          have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 by norm_num) a
          norm_num at h
          linarith
      _ ≤ ((p : ℝ) ^ ε) ^ a := by gcongr
      _ = 1 * ((p : ℝ) ^ ε) ^ a := (one_mul _).symm

/-- The divisor bound `τ(n) ≪_ε n^ε`. -/
theorem card_divisors_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, n ≠ 0 → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  set K : ℕ := ⌈(2 : ℝ) ^ (1 / ε)⌉₊
  have hK : (2 : ℝ) ^ (1 / ε) ≤ K := Nat.le_ceil _
  set M : ℝ := max 1 (1 / ((2 : ℝ) ^ ε - 1)) with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  refine ⟨M ^ K, by positivity, fun n hn => ?_⟩
  set g : ℕ → ℝ := fun p => if p < K then M else 1 with hg
  have hτ : (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
    rw [Nat.card_divisors hn]
    push_cast
    rfl
  have hn' : (n : ℝ) ^ ε = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ ε) ^ (n.factorization p) := by
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn]
    push_cast
    rw [← Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [Real.rpow_pow_comm (by positivity)]
  have hgK : ∏ p ∈ n.primeFactors, g p ≤ M ^ K := by
    have h1 : ∏ p ∈ n.primeFactors, g p = M ^ (n.primeFactors.filter (· < K)).card := by
      simp only [hg]
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    rw [h1]
    apply pow_le_pow_right₀ hM1
    calc (n.primeFactors.filter (· < K)).card ≤ (Finset.range K).card := by
          apply Finset.card_le_card
          intro p hp
          simp only [Finset.mem_filter] at hp
          simpa using hp.2
      _ = K := Finset.card_range K
  calc (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := hτ
    _ ≤ ∏ p ∈ n.primeFactors, (g p * ((p : ℝ) ^ ε) ^ (n.factorization p)) := by
        apply Finset.prod_le_prod₀ (fun p _ => by positivity)
        intro p hp
        exact divisor_factor_le hε hK (Nat.prime_of_mem_primeFactors hp) _
    _ = (∏ p ∈ n.primeFactors, g p) * (n : ℝ) ^ ε := by rw [Finset.prod_mul_distrib, hn']
    _ ≤ M ^ K * (n : ℝ) ^ ε := by gcongr


lemma int_card (z : ℤ) : z.divisors.card = 2*z.natAbs.divisors.card := by
  unfold Int.divisors
  rw [Finset.card_disjUnion, Finset.card_map, Finset.card_map, two_mul]

end
end CubicHuaDivisorTools

namespace CubicHuaDivisor
open Finset

def rep (z : ℤ × ℤ × ℤ) : ℤ :=
  3*z.2.1*z.2.2*(2*z.1+z.2.1+z.2.2)

theorem second_difference (x h k : ℤ) :
    (x+h+k)^3-(x+h)^3-(x+k)^3+x^3 = rep (x,h,k) := by unfold rep; ring

/-- The two signed shifts determine the starting point of any nonzero fiber. -/
theorem fiber_count {m : ℤ} (hm : m ≠ 0) (Z : Finset (ℤ × ℤ × ℤ))
    (hZ : ∀ z ∈ Z, rep z = m) : Z.card ≤ (2*m.natAbs.divisors.card)^2 := by
  let D := m.divisors
  calc
    _ ≤ (D ×ˢ D).card := by
      apply card_le_card_of_injOn (fun z => (z.2.1,z.2.2))
      · rintro ⟨x,h,k⟩ hz
        have he := hZ _ hz
        change 3*h*k*(2*x+h+k)=m at he
        refine mem_product.mpr ⟨Int.mem_divisors.mpr ⟨⟨3*k*(2*x+h+k), ?_⟩,hm⟩,
          Int.mem_divisors.mpr ⟨⟨3*h*(2*x+h+k),?_⟩,hm⟩⟩ <;> rw [← he] <;> ring
      · rintro ⟨x,h,k⟩ hz ⟨x',h',k'⟩ hz' he
        have hs : h=h' ∧ k=k' := Prod.mk.inj he
        obtain ⟨rfl,rfl⟩ := hs
        have h₁ := hZ _ hz
        have h₂ := hZ _ hz'
        change 3*h*k*(2*x+h+k)=m at h₁
        change 3*h*k*(2*x'+h+k)=m at h₂
        have hcoef : 3*h*k ≠ 0 := by intro hn; rw [hn,zero_mul] at h₁; exact hm h₁.symm
        have hx := mul_left_cancel₀ hcoef (h₁.trans h₂.symm)
        have : x=x' := by omega
        subst x'; rfl
    _ = _ := by rw [card_product]; simp only [D,CubicHuaDivisorTools.int_card,pow_two]

/-- Uniformity in the signed target, including modes of either sign. -/
theorem fiber_rpow {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ (m : ℤ), m ≠ 0 → ∀ Z : Finset (ℤ × ℤ × ℤ),
      (∀ z ∈ Z, rep z=m) → (Z.card : ℝ) ≤ C*(m.natAbs : ℝ)^ε := by
  obtain ⟨A,hA,hdiv⟩ := CubicHuaDivisorTools.card_divisors_le_rpow (half_pos hε)
  refine ⟨4*A^2,by positivity,?_⟩
  intro m hm Z hZ
  have hn : m.natAbs ≠ 0 := by simpa using hm
  have hc : (Z.card : ℝ) ≤ (2*(m.natAbs.divisors.card:ℝ))^2 := by exact_mod_cast fiber_count hm Z hZ
  calc
    _ ≤ _ := hc
    _ ≤ (2*(A*(m.natAbs:ℝ)^(ε/2)))^2 := by gcongr; exact hdiv _ hn
    _ = _ := by
      rw [mul_pow,mul_pow,← Real.rpow_mul_natCast (Nat.cast_nonneg m.natAbs),
        show ε/2*(2:ℕ)=ε by push_cast; ring]
      ring

theorem uniform_fibers {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ (X:ℕ), 1≤X → ∀ (m:ℤ), m≠0 → m.natAbs ≤ 12*X^3 →
      ∀ Z : Finset (ℤ × ℤ × ℤ), (∀ z ∈ Z, rep z=m) → (Z.card:ℝ) ≤ C*(X:ℝ)^ε := by
  have hthird : 0 < ε/3 := by positivity
  obtain ⟨A,hA,ha⟩ := fiber_rpow hthird
  refine ⟨A*(12:ℝ)^(ε/3),by positivity,?_⟩
  intro X _ m hm hx Z hZ
  calc
    _ ≤ _ := ha m hm Z hZ
    _ ≤ A*((12:ℝ)*(X:ℝ)^3)^(ε/3) := by
      apply mul_le_mul_of_nonneg_left _ hA.le
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hx) hthird.le
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 12) (by positivity),← Real.rpow_natCast_mul (Nat.cast_nonneg X),
        show (3:ℕ)*(ε/3)=ε by push_cast; ring]
      ring

end CubicHuaDivisor
end

section
open Finset MeasureTheory GoldbachTripleMomentCharacter
open scoped ComplexConjugate

namespace CubicHuaFourier
noncomputable section

def corr (n : ℕ) (f : ℕ → ℂ) (h : ℕ) :=
  ∑ i ∈ range (n - (h + 1)), f (i + (h + 1)) * conj (f i)

lemma sum_corr_succ (n : ℕ) (f : ℕ → ℂ) :
    (∑ h ∈ range (n + 1), corr (n + 1) f h) =
      (∑ h ∈ range n, corr n f h) + ∑ i ∈ range n, f n * conj (f i) := by
  rw [sum_range_succ]
  simp only [show corr (n + 1) f n = 0 by simp [corr], add_zero]
  have step {h : ℕ} (hh : h ∈ range n) :
      corr (n + 1) f h = corr n f h + f n * conj (f (n - 1 - h)) := by
    have hlt := mem_range.mp hh
    unfold corr
    rw [show n + 1 - (h + 1) = n - (h + 1) + 1 by omega, sum_range_succ]
    rw [show n - (h + 1) + (h + 1) = n by omega, show n - (h + 1) = n - 1 - h by omega]
  rw [sum_congr rfl (fun _ hh => step hh), sum_add_distrib]
  congr 1
  exact sum_range_reflect (fun i => f n * conj (f i)) n

lemma norm_sum_sq (n : ℕ) (f : ℕ → ℂ) :
    ‖∑ i ∈ range n, f i‖ ^ 2 =
      (∑ i ∈ range n, ‖f i‖ ^ 2) + 2 * (∑ h ∈ range n, corr n f h).re := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, sum_corr_succ, Complex.add_re,
      ← mul_sum, ← map_sum]
    rw [Complex.sq_norm, Complex.normSq_add, ← Complex.sq_norm, ← Complex.sq_norm, ih]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring

def mode (m : ℤ) (t : ℝ) : ℂ := E ((m : ℝ) * t)

lemma mode_corr (a b : ℤ) (t : ℝ) : mode a t * conj (mode b t) = mode (a - b) t := by
  unfold mode
  rw [eneg, ← phase_add, Int.cast_sub]
  congr 1
  ring

lemma norm_mode (m : ℤ) (t : ℝ) : ‖mode m t‖ = 1 := by
  simp [mode, E, Complex.norm_exp, Complex.mul_re, Complex.I_re]

def cube (i : ℕ) : ℤ := ((i : ℤ) + 1) ^ 3

def S (X : ℕ) (t : ℝ) : ℂ := ∑ i ∈ range X, mode (cube i) t

def diff (h i : ℕ) := cube (i + (h + 1)) - cube i

def T (X h : ℕ) (t : ℝ) : ℂ := ∑ i ∈ range (X - (h + 1)), mode (diff h i) t

def triple (h k i : ℕ) : ℤ × ℤ × ℤ := ((i : ℤ) + 1, (h : ℤ) + 1, (k : ℤ) + 1)

lemma diff_diff (h k i : ℕ) : diff h (i + (k + 1)) - diff h i = CubicHuaDivisor.rep (triple h k i) := by
  simp only [diff, cube, triple, Nat.cast_add, Nat.cast_one, CubicHuaDivisor.rep]
  ring

def U (X : ℕ) (t : ℝ) : ℂ :=
  ∑ h ∈ range X, ∑ k ∈ range (X - (h+1)), ∑ i ∈ range (X - (h+1) - (k+1)),
    mode (CubicHuaDivisor.rep (triple h k i)) t

lemma sq_S (X : ℕ) (t : ℝ) : ‖S X t‖ ^ 2 = (X : ℝ) + 2 * (∑ h ∈ range X, T X h t).re := by
  unfold S
  rw [norm_sum_sq]
  simp only [norm_mode, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one, corr, mode_corr, diff, T]

lemma sq_T (X h : ℕ) (t : ℝ) : ‖T X h t‖ ^ 2 = ((X - (h+1) : ℕ) : ℝ) +
    2 * (∑ k ∈ range (X - (h+1)), ∑ i ∈ range (X - (h+1) - (k+1)),
      mode (CubicHuaDivisor.rep (triple h k i)) t).re := by
  unfold T
  rw [norm_sum_sq]
  simp only [norm_mode, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one, corr, mode_corr, diff_diff]

lemma pointwise {X : ℕ} (hX : 1 ≤ X) (t : ℝ) :
    ‖S X t‖^4 ≤ 10 * (X : ℝ)^3 + 16 * (X : ℝ) * (U X t).re := by
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (range X)
    (fun _ => (1 : ℝ)) (fun h => (T X h t).re)
  simp only [one_mul, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at hCS
  have hre : (∑ h ∈ range X, T X h t).re = ∑ h ∈ range X, (T X h t).re :=
    map_sum Complex.reAddGroupHom _ _
  have hterms : (∑ h ∈ range X, (T X h t).re ^ 2) ≤ ∑ h ∈ range X, ‖T X h t‖ ^ 2 := by
    refine sum_le_sum fun h _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [sq_nonneg (T X h t).im]
  have hdiag : (∑ h ∈ range X, ((X - (h + 1) : ℕ) : ℝ)) ≤ (X : ℝ)^2 := by
    calc
      _ ≤ ∑ _h ∈ range X, (X : ℝ) := sum_le_sum fun _ _ => by exact_mod_cast Nat.sub_le ..
      _ = _ := by simp [nsmul_eq_mul, pow_two]
  have hsum : (∑ h ∈ range X, ‖T X h t‖ ^ 2) =
      (∑ h ∈ range X, ((X - (h + 1) : ℕ) : ℝ)) + 2 * (U X t).re := by
    simp_rw [sq_T]
    rw [sum_add_distrib, ← mul_sum]
    congr 2
    exact (map_sum Complex.reAddGroupHom _ _).symm
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq_S, hre]
  have hb : (X : ℝ)^2 ≤ (X : ℝ)^3 := by
    have hx : 1 ≤ (X : ℝ) := by exact_mod_cast hX
    nlinarith [mul_nonneg (sq_nonneg (X : ℝ)) (sub_nonneg.mpr hx)]
  calc
    _ ≤ 2 * (X : ℝ)^2 + 8 * (∑ h ∈ range X, (T X h t).re)^2 := by
      nlinarith [sq_nonneg ((X : ℝ) - 2 * (∑ h ∈ range X, (T X h t).re))]
    _ ≤ 2 * (X : ℝ)^2 + 8 * ((X : ℝ) * (∑ h ∈ range X, ‖T X h t‖^2)) := by
      gcongr
      exact hCS.trans (mul_le_mul_of_nonneg_left hterms (by positivity))
    _ ≤ _ := by
      rw [hsum]
      nlinarith [mul_nonneg (show 0 ≤ (X : ℝ) by positivity) (sub_nonneg.mpr hdiag)]

def shiftedIndices (X : ℕ) : Finset ((ℕ × ℕ) × ℕ) :=
  (((range X) ×ˢ (range X)) ×ˢ (range X)).filter
    (fun z => z.2 + (z.1.2 + 1) + (z.1.1 + 1) < X)

def shifts (X : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (shiftedIndices X).image (fun z => triple z.1.1 z.1.2 z.2)

lemma sum_shifts (X : ℕ) (f : ℤ × ℤ × ℤ → ℂ) :
    (∑ z ∈ shifts X, f z) =
      ∑ h ∈ range X, ∑ k ∈ range (X - (h+1)), ∑ i ∈ range (X - (h+1) - (k+1)), f (triple h k i) := by
  unfold shifts
  rw [sum_image]
  · simp only [shiftedIndices, sum_filter, sum_product]
    apply sum_congr rfl
    intro h _
    let g : ℕ → ℂ := fun k => ∑ i ∈ range X,
      if i + (k+1) + (h+1) < X then f (triple h k i) else 0
    change ∑ k ∈ range X, g k = _
    have hcut : (∑ k ∈ range (X - (h+1)), g k) = ∑ k ∈ range X, g k := by
      apply sum_subset (range_mono (Nat.sub_le _ _))
      intro k _ hk
      apply sum_eq_zero
      intro i _
      apply ite_eq_right
      rw [mem_range] at hk
      omega
    rw [← hcut]
    apply sum_congr rfl
    intro k _
    unfold g
    rw [← sum_filter]
    congr 1
    ext i
    simp only [mem_filter, mem_range]
    omega
  · rintro ⟨⟨h,k⟩,i⟩ _ ⟨⟨h',k'⟩,i'⟩ _ heq
    simp only [triple, Prod.mk.injEq, add_left_inj, Nat.cast_inj] at heq
    rcases heq with ⟨rfl,rfl,rfl⟩
    rfl

lemma rep_bounds {X : ℕ} {z : ℤ × ℤ × ℤ} (hz : z ∈ shifts X) :
    0 < CubicHuaDivisor.rep z ∧ (CubicHuaDivisor.rep z).natAbs ≤ 12 * X^3 := by
  rcases mem_image.mp hz with ⟨⟨⟨h,k⟩,i⟩, hi, rfl⟩
  have hh := (mem_filter.mp hi).2
  dsimp at hh
  have hx : ((i : ℤ) + 1) + ((h : ℤ) + 1) + ((k : ℤ) + 1) ≤ (X : ℤ) := by omega
  have hpos : 0 < CubicHuaDivisor.rep (triple h k i) := by
    simp only [CubicHuaDivisor.rep, triple]
    positivity
  refine ⟨hpos, ?_⟩
  have hab := Int.natAbs_of_nonneg hpos.le
  have ht : CubicHuaDivisor.rep (triple h k i) ≤ 12 * (X : ℤ)^3 := by
    simp only [CubicHuaDivisor.rep, triple]
    calc
      _ ≤ 3 * (X : ℤ) * X * (2 * (X : ℤ)) := by
        gcongr <;> omega
      _ ≤ _ := by nlinarith [show 0 ≤ (X : ℤ)^3 by positivity]
  exact_mod_cast (hab.trans_le ht)

lemma continuousMode (m : ℤ) : Continuous (mode m) := by unfold mode E; fun_prop

lemma mode_add (a b : ℤ) (t : ℝ) : mode a t * mode b t = mode (a+b) t := by
  unfold mode
  rw [← phase_add, Int.cast_add, add_mul]

def pairs (X : ℕ) := (range X) ×ˢ (range X)
def quartets (X : ℕ) := (pairs X) ×ˢ (pairs X)
def pairFreq (p : ℕ × ℕ) := cube p.1 + cube p.2
def frequency (q : (ℕ × ℕ) × (ℕ × ℕ)) := pairFreq q.1 - pairFreq q.2

lemma quartic_modes (X : ℕ) (t : ℝ) :
    ((‖S X t‖ ^ 4 : ℝ) : ℂ) = ∑ q ∈ quartets X, mode (frequency q) t := by
  have hp : S X t ^ 2 = ∑ p ∈ pairs X, mode (pairFreq p) t := by
    rw [pow_two, S, sum_mul, pairs, sum_product]
    apply sum_congr rfl
    intro a _
    rw [mul_sum]
    apply sum_congr rfl
    intro b _
    exact mode_add (cube a) (cube b) t
  have hnorm : ((‖S X t‖^4 : ℝ) : ℂ) = S X t ^ 2 * conj (S X t ^ 2) := by
    rw [Complex.mul_conj', norm_pow]
    push_cast
    ring
  rw [hnorm, hp, map_sum, sum_mul, quartets, sum_product]
  apply sum_congr rfl
  intro p _
  rw [mul_sum]
  apply sum_congr rfl
  intro q _
  exact mode_corr (pairFreq p) (pairFreq q) t

lemma continuousS (X : ℕ) : Continuous (S X) :=
  continuous_finsetSum _ fun i _ => continuousMode (cube i)

lemma U_eq_shifts (X : ℕ) (t : ℝ) : U X t = ∑ z ∈ shifts X, mode (CubicHuaDivisor.rep z) t := by
  unfold U
  exact (sum_shifts X (fun z => mode (CubicHuaDivisor.rep z) t)).symm

lemma continuousU (X : ℕ) : Continuous (U X) := by
  have he : U X = fun t => ∑ z ∈ shifts X, mode (CubicHuaDivisor.rep z) t := funext (U_eq_shifts X)
  rw [he]
  exact continuous_finsetSum _ fun z _ => continuousMode (CubicHuaDivisor.rep z)

set_option maxHeartbeats 650000 in
lemma coupled (X : ℕ) :
    (∫ t in (0 : ℝ)..1, ‖S X t‖^4 * (U X t).re) =
      ∑ q ∈ quartets X, (((shifts X).filter (fun z => CubicHuaDivisor.rep z = -frequency q)).card : ℝ) := by
  let F : ℝ → ℂ := fun t => ((‖S X t‖^4 : ℝ) : ℂ) * U X t
  have hF : Continuous F := (Complex.continuous_ofReal.comp ((continuousS X).norm.pow 4)).mul (continuousU X)
  have hreal (t : ℝ) : ‖S X t‖^4 * (U X t).re = (F t).re := by
    unfold F
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hexp (t : ℝ) : F t = ∑ q ∈ quartets X, ∑ z ∈ shifts X,
      mode (frequency q + CubicHuaDivisor.rep z) t := by
    unfold F
    rw [quartic_modes, U_eq_shifts]
    simp only [sum_mul, mul_sum, mode_add]
    rw [sum_comm]
  simp_rw [hreal]
  rw [show (∫ t in (0 : ℝ)..1, (F t).re) = (∫ t in (0 : ℝ)..1, F t).re from
    intervalIntegral.intervalIntegral_re (𝕜 := ℂ) (hF.intervalIntegrable ..)]
  simp_rw [hexp]
  rw [intervalIntegral.integral_finsetSum (fun q _ =>
    (continuous_finsetSum _ fun z _ => continuousMode (frequency q + CubicHuaDivisor.rep z)).intervalIntegrable ..)]
  simp_rw [intervalIntegral.integral_finsetSum (fun z _ => (continuousMode _).intervalIntegrable ..),
    mode, fourier_mode]
  have hzero (q) (z) : frequency q + CubicHuaDivisor.rep z = 0 ↔ CubicHuaDivisor.rep z = -frequency q := by omega
  simp_rw [hzero]
  change Complex.reAddGroupHom (∑ q ∈ quartets X, ∑ z ∈ shifts X, _) = _
  simp only [map_sum]
  change (∑ q ∈ quartets X, ∑ z ∈ shifts X,
    (if CubicHuaDivisor.rep z = -frequency q then (1 : ℂ) else 0).re) = _
  apply sum_congr rfl
  intro q _
  simp only [apply_ite, Complex.one_re, Complex.zero_re, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]

lemma coupled_bound {X : ℕ} (hX : 1 ≤ X) {ε C : ℝ} (hC : 0 < C)
    (hf : ∀ (Y : ℕ), 1 ≤ Y → ∀ (m : ℤ), m ≠ 0 → m.natAbs ≤ 12 * Y ^ 3 →
      ∀ (Z : Finset (ℤ × ℤ × ℤ)), (∀ z ∈ Z, CubicHuaDivisor.rep z = m) →
        (Z.card : ℝ) ≤ C * (Y : ℝ)^ε) :
    (∫ t in (0 : ℝ)..1, ‖S X t‖^4 * (U X t).re) ≤ C * (X : ℝ)^ε * (X : ℝ)^4 := by
  rw [coupled]
  calc
    _ ≤ ∑ _q ∈ quartets X, C * (X : ℝ)^ε := by
      refine sum_le_sum fun q _ => ?_
      let Z := (shifts X).filter (fun z => CubicHuaDivisor.rep z = -frequency q)
      change (Z.card : ℝ) ≤ C * (X : ℝ)^ε
      rcases Z.eq_empty_or_nonempty with he | hn
      · rw [he, card_empty, Nat.cast_zero]
        exact mul_nonneg hC.le (Real.rpow_nonneg (by positivity) ε)
      obtain ⟨z,hz⟩ := hn
      obtain ⟨hz',he⟩ := mem_filter.mp hz
      obtain ⟨hpos,habs⟩ := rep_bounds hz'
      rw [he] at hpos habs
      exact hf X hX _ hpos.ne' habs Z (fun w hw => (mem_filter.mp hw).2)
    _ = _ := by simp [quartets, pairs, nsmul_eq_mul, pow_succ]; ring

lemma S_eq_plain (X : ℕ) (t : ℝ) : S X t = CubicChen.plainSum (Icc 1 X) t := by
  unfold S CubicChen.plainSum
  let f : ℕ → ℂ := fun j => Complex.exp (2*(Real.pi:ℂ)*Complex.I*((((j:ℤ)^3:ℤ):ℂ))*(t:ℂ))
  change (∑ i ∈ range X, mode (cube i) t) = ∑ j : ↥(Icc 1 X), f j
  rw [← Finset.sum_subtype (Icc 1 X) (fun j => Iff.rfl) f]
  refine sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
  · intro i hi; simp only [mem_range] at hi; simp only [mem_Icc]; omega
  · intro a _ b _ hab; omega
  · intro b hb; simp only [mem_Icc] at hb
    exact ⟨b-1, by simp only [mem_range]; omega, by omega⟩
  · intro i _
    unfold mode E cube f
    congr 1
    push_cast
    ring

lemma integrated_pointwise {X : ℕ} (hX : 1 ≤ X) :
    (∫ t in (0 : ℝ)..1, ‖S X t‖^8) ≤
      10 * (X : ℝ)^3 * (∫ t in (0 : ℝ)..1, ‖S X t‖^4) +
      16 * (X : ℝ) * (∫ t in (0 : ℝ)..1, ‖S X t‖^4 * (U X t).re) := by
  let f : ℝ → ℝ := fun t => ‖S X t‖^4
  let g : ℝ → ℝ := fun t => ‖S X t‖^4 * (U X t).re
  have hf : Continuous f := (continuousS X).norm.pow 4
  have hg : Continuous g := hf.mul (Complex.continuous_re.comp (continuousU X))
  have h1 : IntervalIntegrable (fun t => 10 * (X : ℝ)^3 * f t) volume 0 1 :=
    (continuous_const.mul hf).intervalIntegrable ..
  have h2 : IntervalIntegrable (fun t => 16 * (X : ℝ) * g t) volume 0 1 :=
    (continuous_const.mul hg).intervalIntegrable ..
  calc
    _ ≤ ∫ t in (0 : ℝ)..1, 10 * (X : ℝ)^3 * f t + 16 * (X : ℝ) * g t := by
      refine intervalIntegral.integral_mono_on zero_le_one (((continuousS X).norm.pow 8).intervalIntegrable ..)
        (h1.add h2) ?_
      intro t _
      have hp := mul_le_mul_of_nonneg_left (pointwise hX t) (pow_nonneg (norm_nonneg (S X t)) 4)
      unfold f g
      convert hp using 1 <;> ring
    _ = _ := by
      change _ = 10 * (X : ℝ)^3 * (∫ t in (0 : ℝ)..1, f t) +
        16 * (X : ℝ) * (∫ t in (0 : ℝ)..1, g t)
      rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]

theorem eighth_plain (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (∫ t in (0 : ℝ)..1, ‖CubicChen.plainSum (Icc 1 X) t‖^8) ≤ C * (X : ℝ)^(5 + ε) := by
  obtain ⟨C, hC, hf⟩ := CubicHuaDivisor.uniform_fibers hε
  obtain ⟨D, hD, hfour⟩ := CubicChen.fourth_plain ε hε
  refine ⟨10 * D + 16 * C, by positivity, fun X hX => ?_⟩
  have hX1 : 1 ≤ X := by omega
  have hXpos : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  simp_rw [← S_eq_plain] at hfour ⊢
  calc
    _ ≤ 10 * (X : ℝ)^3 * (∫ t in (0 : ℝ)..1, ‖S X t‖^4) +
          16 * (X : ℝ) * (∫ t in (0 : ℝ)..1, ‖S X t‖^4 * (U X t).re) := integrated_pointwise hX1
    _ ≤ 10 * (X : ℝ)^3 * (D * (X : ℝ)^(2 + ε)) +
          16 * (X : ℝ) * (C * (X : ℝ)^ε * (X : ℝ)^4) := by
      gcongr
      · exact hfour X hX
      · exact coupled_bound hX1 hC hf
    _ = _ := by
      rw [show (5 + ε : ℝ) = 5 + ε by rfl, Real.rpow_add hXpos, Real.rpow_add hXpos]
      norm_num
      ring


end
end CubicHuaFourier
end

section
namespace CubicHuaTransfer
open Finset CubicChen
noncomputable section

def cub (n : ℕ) : ℤ := (n:ℤ)^3
def aff (n : ℕ) : ℤ := 6*cub n+4
def wave (f : ℕ → ℤ) (A : Finset ℕ) (x : ℝ) : ℂ :=
  ∑ i : A, Complex.exp (2*(Real.pi:ℂ)*Complex.I*(f i:ℂ)*(x:ℂ))

def collisions (f : ℕ → ℤ) (A : Finset ℕ) :=
  (univ : Finset ((Fin 4 → A) × (Fin 4 → A))).filter fun z =>
    (∑ i : Fin 4, f (z.1 i)) = ∑ i : Fin 4, f (z.2 i)

theorem eighth_identity (f : ℕ → ℤ) (A : Finset ℕ) :
    (∫ x in (0:ℝ)..1, ‖wave f A x‖^8) = ((collisions f A).card:ℝ) := by
  classical
  exact Conjectures.Cuts.Task15427979739773da697a0459 f A 4

theorem collision_injection (A B : Finset ℕ) (hAB : A ⊆ B) :
    (collisions aff A).card ≤ (collisions cub B).card := by
  classical
  let e : A → B := fun j => ⟨j.val,hAB j.property⟩
  let lift (z : (Fin 4 → A) × (Fin 4 → A)) : (Fin 4 → B) × (Fin 4 → B) :=
    (fun i => e (z.1 i), fun i => e (z.2 i))
  apply card_le_card_of_injOn lift
  · intro z hz
    have h := (mem_filter.mp hz).2
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    change (∑ i : Fin 4, cub (z.1 i)) = ∑ i : Fin 4, cub (z.2 i)
    simp only [aff,sum_add_distrib,← mul_sum] at h
    omega
  · intro z _ w _ h
    apply Prod.ext
    · funext i
      apply Subtype.ext
      exact congrArg (fun v : (Fin 4 → B) × (Fin 4 → B) => (v.1 i).val) h
    · funext i
      apply Subtype.ext
      exact congrArg (fun v : (Fin 4 → B) × (Fin 4 → B) => (v.2 i).val) h

theorem affine_eighth_le (A B : Finset ℕ) (hAB : A ⊆ B) :
    (∫ x in (0:ℝ)..1, ‖wave aff A x‖^8) ≤ ∫ x in (0:ℝ)..1, ‖plainSum B x‖^8 := by
  change (∫ x in (0:ℝ)..1, ‖wave aff A x‖^8) ≤ ∫ x in (0:ℝ)..1, ‖wave cub B x‖^8
  rw [eighth_identity,eighth_identity]
  exact_mod_cast collision_injection A B hAB

def PlainHua : Prop := ∀ ε : ℝ, 0<ε → ∃ C : ℝ, 0<C ∧ ∀ X : ℕ, 2≤X →
  (∫ x in (0:ℝ)..1, ‖plainSum (Icc 1 X) x‖^8) ≤ C*(X:ℝ)^(5+ε)

theorem affine_subset_hua (h : PlainHua) :
    ∀ ε : ℝ, 0<ε → ∃ C : ℝ, 0<C ∧ ∀ X : ℕ, 2≤X → ∀ A ⊆ Icc 1 X,
      (∫ x in (0:ℝ)..1, ‖wave aff A x‖^8) ≤ C*(X:ℝ)^(5+ε) := by
  intro ε he
  obtain ⟨C,hC,hbound⟩ := h ε he
  exact ⟨C,hC,fun X hX A hA => (affine_eighth_le A _ hA).trans (hbound X hX)⟩

end
end CubicHuaTransfer
end

section
-- Fourier orthogonality and finite transforms adapted from the accepted Taskbce67d4a088a33fc40a0cd0d.
open Finset MeasureTheory
namespace CubicChen
noncomputable section
def target (t : ℕ) : ℤ := 6 * (t : ℤ)^3 + 4

noncomputable def phase (t : ℕ) (x : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (target t : ℂ) * (x : ℂ))

noncomputable def kernel (A : Finset ℕ) (x : ℝ) : ℂ := ∑ t : A, phase t.val x

def Hua : Prop := ∀ ε : ℝ, 0<ε → ∃ C : ℝ, 0<C ∧ ∀ X : ℕ, 2≤X → ∀ A⊆Icc 1 X, (∫ x in (0:ℝ)..1, ‖kernel A x‖^8) ≤ C*(X:ℝ)^(5+ε)
noncomputable def sampleCoefficient (F : ℝ → ℂ) (t : ℕ) : ℝ :=
  ∫ x in (0:ℝ)..1, (F x * phase t x).re

private noncomputable def mode (k : ℤ) (x : ℝ) : ℂ :=
  GoldbachTripleMomentCharacter.E ((k : ℝ)*x)

private theorem mode_continuous (k : ℤ) : Continuous (mode k) := by
  unfold mode GoldbachTripleMomentCharacter.E
  fun_prop

private theorem mode_add (k l : ℤ) (x : ℝ) : mode (k+l) x = mode k x * mode l x := by
  unfold mode
  rw [← GoldbachTripleMomentCharacter.phase_add]
  congr 1
  push_cast
  ring

private theorem mode_target (t : ℕ) (x : ℝ) : phase t x = mode (target t) x := by
  unfold phase mode GoldbachTripleMomentCharacter.E
  congr 1
  push_cast
  ring

private noncomputable def modes (S : Finset ℕ) (w : ℕ → ℝ) (k : ℕ → ℤ) (x : ℝ) : ℂ :=
  ∑ a ∈ S, (w a : ℂ)*mode (k a) x

private theorem modes_continuous (S : Finset ℕ) (w : ℕ → ℝ) (k : ℕ → ℤ) :
    Continuous (modes S w k) :=
  continuous_finsetSum S fun a _ => continuous_const.mul (mode_continuous (k a))

/-- The finite Fourier transform uses the negative exponential. -/
noncomputable def primeSum (S : Finset ℕ) (w : ℕ → ℝ) : ℝ → ℂ :=
  modes S w (fun a => -(a:ℤ))

private theorem integral_modes_product (S T : Finset ℕ) (u v : ℕ → ℝ)
    (k l : ℕ → ℤ) (m : ℤ) :
    (∫ x in (0:ℝ)..1, (modes S u k x * modes T v l x * mode m x).re) =
      ∑ a ∈ S, ∑ b ∈ T, if k a + l b + m = 0 then u a*v b else 0 := by
  classical
  let term (a b : ℕ) (x : ℝ) : ℝ :=
    (((u a*v b : ℝ):ℂ)*mode (k a+l b+m) x).re
  have hc (a b : ℕ) : Continuous (fun x => ((u a*v b : ℝ):ℂ)*mode (k a+l b+m) x) :=
    continuous_const.mul (mode_continuous _)
  have hreal (a b : ℕ) : Continuous (term a b) := Complex.continuous_re.comp (hc a b)
  have hterm (a b : ℕ) : (∫ x in (0:ℝ)..1, term a b x) =
      if k a+l b+m=0 then u a*v b else 0 := by
    have hre := Complex.reCLM.intervalIntegral_comp_comm ((hc a b).intervalIntegrable
      (μ := volume) (a := (0:ℝ)) (b := 1))
    change (∫ x in (0:ℝ)..1, term a b x) =
      (∫ x in (0:ℝ)..1, ((u a*v b : ℝ):ℂ)*mode (k a+l b+m) x).re at hre
    rw [hre, intervalIntegral.integral_const_mul]
    change (((u a*v b : ℝ):ℂ)*(∫ x in (0:ℝ)..1,
      GoldbachTripleMomentCharacter.E (((k a+l b+m:ℤ):ℝ)*x))).re = _
    rw [GoldbachTripleMomentCharacter.fourier_mode]
    split_ifs <;> simp
  have hp (x : ℝ) : (modes S u k x * modes T v l x * mode m x).re =
      ∑ a ∈ S, ∑ b ∈ T, term a b x := by
    unfold modes
    rw [sum_mul,sum_mul,Complex.re_sum]
    apply sum_congr rfl
    intro a _
    rw [mul_sum,sum_mul,Complex.re_sum]
    apply sum_congr rfl
    intro b _
    unfold term
    congr 1
    rw [mode_add,mode_add,Complex.ofReal_mul]
    ring
  simp_rw [hp]
  rw [intervalIntegral.integral_finsetSum (fun a _ =>
    (continuous_finsetSum T (fun b _ => hreal a b)).intervalIntegrable ..)]
  apply sum_congr rfl
  intro a _
  rw [intervalIntegral.integral_finsetSum (fun b _ => (hreal a b).intervalIntegrable ..)]
  exact sum_congr rfl (fun b _ => hterm a b)

/-- Fourier inversion gives the weighted number of pairs at the specified target. -/
theorem sample_prime_sums (S T : Finset ℕ) (u v : ℕ → ℝ) (t : ℕ) :
    sampleCoefficient (fun x => primeSum S u x * primeSum T v x) t =
      ∑ a ∈ S, ∑ b ∈ T, if a+b=6*t^3+4 then u a*v b else 0 := by
  unfold sampleCoefficient primeSum
  simp_rw [mode_target]
  rw [integral_modes_product]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  have h : -(a:ℤ) + -(b:ℤ) + target t = 0 ↔ a+b=6*t^3+4 := by
    unfold target
    zify
    omega
  simp only [h]

/-- Parseval in the same normalization gives the discrete energy of the weights. -/
theorem prime_sum_energy (S : Finset ℕ) (w : ℕ → ℝ) :
    (∫ x in (0:ℝ)..1, ‖primeSum S w x‖^2) = ∑ a ∈ S, w a^2 :=
  ChenSquareSample.prime_sum_energy S w

private theorem detect_sum {F : ℝ → ℂ} (hF : Continuous F) (A : Finset ℕ) {H : ℝ}
    (hdetect : ∀ t ∈ A, H ≤ sampleCoefficient F t) :
    H * (A.card:ℝ) ≤ ∫ x in (0:ℝ)..1, ‖F x‖ * ‖kernel A x‖ := by
  classical
  have hphase (t : ℕ) : Continuous (phase t) := by unfold phase; fun_prop
  have hK : Continuous (kernel A) := by unfold kernel; fun_prop
  have hint (t : A) : IntervalIntegrable (fun x => (F x * phase t.val x).re) volume 0 1 :=
    (Complex.continuous_re.comp (hF.mul (hphase t))).intervalIntegrable ..
  calc
    H * (A.card:ℝ) = ∑ _t : A, H := by simp [mul_comm]
    _ ≤ ∑ t : A, ∫ x in (0:ℝ)..1, (F x * phase t.val x).re :=
      sum_le_sum fun t _ => hdetect t t.property
    _ = ∫ x in (0:ℝ)..1, (F x * kernel A x).re := by
      rw [← intervalIntegral.integral_finsetSum (fun t _ => hint t)]
      apply intervalIntegral.integral_congr
      intro x _
      simp [kernel, Finset.mul_sum]
    _ ≤ _ := intervalIntegral.integral_mono zero_le_one
      ((Complex.continuous_re.comp (hF.mul hK)).intervalIntegrable ..)
      ((hF.norm.mul hK.norm).intervalIntegrable ..)
      fun x => (Complex.re_le_norm _).trans_eq (norm_mul _ _)

theorem detect_eighth_at {F : ℝ → ℂ} (hF : Continuous F) (A : Finset ℕ) {H : ℝ}
    (hH : 0 ≤ H) (hdetect : ∀ t ∈ A, H ≤ sampleCoefficient F t) :
    (H * (A.card:ℝ))^8 ≤ (∫ x in (0:ℝ)..1, ‖F x‖^(8/7:ℝ))^7 *
      (∫ x in (0:ℝ)..1, ‖kernel A x‖^8) := by
  classical
  let μ := volume.restrict (Set.Ioc (0:ℝ) 1)
  have hmem {f : ℝ → ℂ} (hf : Continuous f) {p : ℝ} (hp : 0 < p) :
      MemLp f (ENNReal.ofReal p) μ := by
    apply (integrable_norm_rpow_iff hf.aestronglyMeasurable (by simp [hp])
      ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal hp.le]
    exact ((hf.norm.rpow_const (fun _ => Or.inr hp.le)).intervalIntegrable 0 1).1
  have hK : Continuous (kernel A) := by unfold kernel phase; fun_prop
  have conjugate : Real.HolderConjugate (8/7:ℝ) 8 := by
    rw [Real.holderConjugate_iff]
    norm_num
  let U := ∫ x in (0:ℝ)..1, ‖F x‖^(8/7:ℝ)
  let V := ∫ x in (0:ℝ)..1, ‖kernel A x‖^8
  have hU : 0 ≤ U := intervalIntegral.integral_nonneg zero_le_one fun x _ => by positivity
  have hV : 0 ≤ V := intervalIntegral.integral_nonneg zero_le_one fun x _ => by positivity
  have hholder : (∫ x in (0:ℝ)..1, ‖F x‖ * ‖kernel A x‖) ≤
      U^(7/8:ℝ) * V^(1/8:ℝ) := by
    have h := integral_mul_norm_le_Lp_mul_Lq (μ := μ) conjugate
      (hmem hF (by norm_num)) (hmem hK (by norm_num))
    unfold U V
    simp only [intervalIntegral.integral_of_le zero_le_one]
    convert h using 1
    norm_num [μ]
  have h := pow_le_pow_left₀ (mul_nonneg hH (Nat.cast_nonneg A.card))
    ((detect_sum hF A hdetect).trans hholder) 8
  change (H * (A.card:ℝ))^8 ≤ U^7 * V
  calc
    _ ≤ (U^(7/8:ℝ) * V^(1/8:ℝ))^8 := h
    _ = _ := by
      rw [mul_pow, ← Real.rpow_mul_natCast hU, ← Real.rpow_mul_natCast hV]
      norm_num

set_option maxHeartbeats 800000 in
theorem product_cost {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    {M : ℝ} (hM : ∀ x ∈ Set.Icc (0:ℝ) 1, ‖f x‖ ≤ M) :
    (∫ x in (0:ℝ)..1, ‖f x * g x‖^(8/7:ℝ))^7 ≤
      M^2 * (∫ x in (0:ℝ)..1, ‖f x‖^2)^3 * (∫ x in (0:ℝ)..1, ‖g x‖^2)^4 := by
  let μ := volume.restrict (Set.Ioc (0:ℝ) 1)
  let u (x : ℝ) := ‖f x‖^(8/7:ℝ)
  let v (x : ℝ) := ‖g x‖^(8/7:ℝ)
  have hmem {w : ℝ → ℝ} (hw : Continuous w) {p : ℝ} (hp : 0 < p) :
      MemLp w (ENNReal.ofReal p) μ := by
    apply (integrable_norm_rpow_iff hw.aestronglyMeasurable (by simp [hp])
      ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal hp.le]
    exact ((hw.norm.rpow_const (fun _ => Or.inr hp.le)).intervalIntegrable 0 1).1
  have hu : Continuous u := hf.norm.rpow_const (fun _ => Or.inr (by norm_num))
  have hv : Continuous v := hg.norm.rpow_const (fun _ => Or.inr (by norm_num))
  have hu3 (x : ℝ) : u x ^ (7/3:ℝ) = ‖f x‖^(8/3:ℝ) := by
    unfold u
    rw [← Real.rpow_mul (norm_nonneg _)]
    norm_num
  have hv32 (x : ℝ) : v x ^ (7/4:ℝ) = ‖g x‖^2 := by
    unfold v
    rw [← Real.rpow_mul (norm_nonneg _)]
    norm_num
  have conjugate : Real.HolderConjugate (7/3:ℝ) (7/4:ℝ) := by
    rw [Real.holderConjugate_iff]
    norm_num
  let U := ∫ x in (0:ℝ)..1, ‖f x‖^(8/3:ℝ)
  let V := ∫ x in (0:ℝ)..1, ‖g x‖^2
  have hU : 0 ≤ U := intervalIntegral.integral_nonneg zero_le_one fun _ _ => by positivity
  have hV : 0 ≤ V := intervalIntegral.integral_nonneg zero_le_one fun _ _ => by positivity
  have hholder : (∫ x in (0:ℝ)..1, ‖f x * g x‖^(8/7:ℝ)) ≤
      U^(3/7:ℝ) * V^(4/7:ℝ) := by
    calc
      _ = ∫ x, u x * v x ∂μ := by
        simp only [u, v, μ, intervalIntegral.integral_of_le zero_le_one, norm_mul,
          Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
      _ ≤ (∫ x, u x ^ (7/3:ℝ) ∂μ)^(1/(7/3):ℝ) * (∫ x, v x ^ (7/4:ℝ) ∂μ)^(1/(7/4):ℝ) :=
        integral_mul_le_Lp_mul_Lq_of_nonneg conjugate
          (ae_of_all _ fun x => Real.rpow_nonneg (norm_nonneg _) _)
          (ae_of_all _ fun x => Real.rpow_nonneg (norm_nonneg _) _)
          (hmem hu (by norm_num)) (hmem hv (by norm_num))
      _ = _ := by
        simp only [hu3, hv32, U, V, μ, intervalIntegral.integral_of_le zero_le_one]
        norm_num
  have hp : 0≤M := (norm_nonneg _).trans (hM 0 (by simp))
  let Z := ∫ x in (0:ℝ)..1, ‖f x‖^2
  have hub : U ≤ M^(2/3:ℝ)*Z := by
    unfold Z
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on zero_le_one
      ((hf.norm.rpow_const (fun _ => Or.inr (by norm_num))).intervalIntegrable ..)
      ((continuous_const.mul (hf.norm.pow 2)).intervalIntegrable ..)
    intro x hx
    rw [show (8/3:ℝ)=2/3+2 by norm_num,Real.rpow_add' (norm_nonneg _) (by norm_num),Real.rpow_two]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) (hM x hx) (by norm_num)) (sq_nonneg _)
  calc
    _ ≤ (U^(3/7:ℝ) * V^(4/7:ℝ))^7 := pow_le_pow_left₀
      (intervalIntegral.integral_nonneg zero_le_one fun _ _ => by positivity) hholder 7
    _ = U^3 * V^4 := by
      rw [mul_pow, ← Real.rpow_mul_natCast hU, ← Real.rpow_mul_natCast hV]
      norm_num
    _ ≤ (M^(2/3:ℝ)*Z)^3*V^4 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hU hub 3) (by positivity)
    _ = _ := by rw [mul_pow,←Real.rpow_mul_natCast hp];norm_num [Z,V]

/-- Detecting the same sign on all exceptional indices costs the full eighth moment. -/
theorem negative_convolution (hHua : Hua) {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ X : ℕ, 2≤X → ∀ A⊆Icc 1 X, ∀ (S : Finset ℕ) (u w : ℕ → ℝ) (M H : ℝ),
    0≤H → (∀ x∈Set.Icc (0:ℝ) 1, ‖primeSum S u x‖≤M) →
    (∀ t∈A, H≤ -(∑ a∈S,∑ b∈S, if a+b=6*t^3+4 then u a*w b else 0)) →
    (H*(A.card:ℝ))^8 ≤ M^2*(∑ a∈S,u a^2)^3*(∑ b∈S,w b^2)^4*(C*(X:ℝ)^(5+ε)) := by
  classical
  obtain ⟨C,hC,hc⟩ := hHua ε hε
  refine ⟨C,hC,?_⟩
  intro X hX A hA S u w M H hH hM hh
  let F (x : ℝ) := -(primeSum S u x*primeSum S w x)
  have hF : Continuous F := ((modes_continuous ..).mul (modes_continuous ..)).neg
  have hd (t : ℕ) (ht : t∈A) : H ≤ sampleCoefficient F t := by
    have he : sampleCoefficient F t = -sampleCoefficient (fun x => primeSum S u x*primeSum S w x) t := by
      unfold sampleCoefficient F
      simp only [neg_mul,Complex.neg_re,intervalIntegral.integral_neg]
    rw [he,sample_prime_sums]
    exact hh t ht
  have h₁ := detect_eighth_at hF A hH hd
  have h₂ := product_cost (f:=primeSum S u) (g:=primeSum S w) (modes_continuous ..) (modes_continuous ..) hM
  simp only [F,norm_neg] at h₁
  simp only [prime_sum_energy] at h₂
  exact h₁.trans (mul_le_mul h₂ (hc X hX A hA)
    (intervalIntegral.integral_nonneg zero_le_one (fun _ _ => by positivity))
    (by positivity))

theorem primeSum_support (S T : Finset ℕ) (w : ℕ → ℝ) (h : S ⊆ T)
    (hw : ∀ a, a ∉ S → w a = 0) (x : ℝ) : primeSum T w x = primeSum S w x := by
  unfold primeSum modes
  exact (sum_subset h (fun a _ ha => by rw [hw a ha];simp)).symm

end
end CubicChen
end

section
namespace CubicChen
open Finset

def bad (t : ℕ) : Prop :=
  1 ≤ t ∧ ¬∃ p q : ℕ, (p.Prime ∧ (p+2).primeFactorsList.length ≤ 2) ∧
    (q.Prime ∧ (q+2).primeFactorsList.length ≤ 2) ∧ p+q=6*t^3+4

noncomputable def slice (X N : ℕ) := by
  classical
  exact (Icc X (2*X)).filter (fun t =>
    bad t ∧ 5*(2*N) ≤ 4*(6*t^3+4) ∧ 4*(6*t^3+4) ≤ 7*(2*N))

def SliceEstimate : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ,
    ∀ X ≥ T, ∀ N : ℕ, X^3 ≤ N → N ≤ 50*X^3 →
      ((slice X N).card:ℝ) ≤ C*(X:ℝ)^(1-δ)

end CubicChen
end

section
open Finset Filter
namespace CubicChen
noncomputable section
private theorem range_pair_sum {n L : ℕ} (hn : n < L) (u v : ℕ → ℝ) :
    (∑ a ∈ range L, ∑ b ∈ range L, if a+b=n then u a*v b else 0) =
      ∑ a ∈ range (n+1), u a*v (n-a) := by
  classical
  have row (a : ℕ) : (∑ b ∈ range L, if a+b=n then u a*v b else 0) =
      if a ≤ n then u a*v (n-a) else 0 := by
    by_cases ha : a ≤ n
    · have iff' (b : ℕ) : a+b=n ↔ b=n-a := by omega
      simp only [iff', ite_eq_left ha]
      simp [mem_range, show n-a < L by omega]
    · have hne (b : ℕ) : a+b ≠ n := by omega
      simp [ha,hne]
  simp_rw [row]
  rw [← sum_filter]
  congr 1
  ext a
  simp only [mem_filter,mem_range]
  omega

open ChenSquareSample (pairValue lower_sieve_pair)

abbrev BlockSaving := ChenSquareSample.ChenMinor.BlockSaving

private theorem square_energy (S : Finset ℕ) (N : ℕ) (f : ℕ → ℝ) {H : ℝ}
    (hout : ∀ n,n∉Ioc N (2*N) → f n=0) (hin : ∀ n ∈ Ioc N (2*N),|f n|≤H) :
    (∑ n ∈ S,(f n)^2)≤(N:ℝ)*H^2 := by
  let I := Ioc N (2*N)
  let A := S.filter (·∈I)
  have he : (∑ n ∈ A,(f n)^2)=∑ n ∈ S,(f n)^2 := sum_subset (filter_subset ..)
    (fun n hn h => by rw [hout n (fun hi => h (mem_filter.mpr ⟨hn,hi⟩))]; norm_num)
  rw [←he]
  have hh := sum_le_sum (s:=A) (fun n hn => (sq_abs (f n)).ge.trans (pow_le_pow_left₀ (abs_nonneg _) (hin n (mem_filter.mp hn).2) 2))
  simp only [sum_const,nsmul_eq_mul] at hh
  have hc : A.card≤N := by
    have h := card_le_card (show A⊆I from fun n hn => (mem_filter.mp hn).2)
    simpa only [I,Nat.card_Ioc,show 2*N-N=N by omega] using h
  exact hh.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (sq_nonneg H))

theorem target_zero (t : ℕ) (ht : bad t) (ν : ℕ → ℝ)
    (hs : ∀ a, ν a≠0 → 3<a ∧ (a.Prime ∧ (a+2).primeFactorsList.length≤2)) :
    pairValue (6*t^3+4) ν ν = 0 := by
  unfold pairValue
  apply sum_eq_zero
  intro a ha
  by_contra h
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp h
  have hr := mem_range.mp ha
  exact ht.2 ⟨a,6*t^3+4-a,(hs _ h₁).2,(hs _ h₂).2,by omega⟩

/-- Raising to the eighth power gives a uniform product of the Fourier supremum,
both L² energies, and the cubic Hua moment. The target loss is on every admissible integer. -/
theorem block_budget (hB : BlockSaving) (hHua : Hua) :
    ∃ κ : ℝ, 0<κ ∧ κ≤1/4 ∧ ∃ C : ℝ, 0<C ∧ ∃ T : ℕ,
    ∀ X≥T, ∀ N : ℕ, X^3≤N → N≤50*X^3 →
      let e := κ/32
      ((N:ℝ)^(1-e)*((slice X N).card:ℝ))^8 ≤
        ((N:ℝ)^(1-κ))^2*((N:ℝ)^(1+2*e))^7*(C*(2*(X:ℝ))^(5+e)) := by
  classical
  obtain ⟨k,hk,hk',hb⟩ := hB
  let e := k/32
  have he : 0<e := div_pos hk (by norm_num)
  obtain ⟨C,hC,hcost⟩ := negative_convolution hHua he
  obtain ⟨T,hT⟩ := eventually_atTop.mp (hb e he)
  refine ⟨k,hk,hk',C,hC,max 2 T,?_⟩
  intro X hX N hXN hNX
  have hx : 2≤X := by omega
  have hxx : X≤X^3 := by nlinarith [Nat.one_le_pow 2 X (by omega : 0<X),sq_nonneg (X:ℤ)]
  have hN : T≤N := by omega
  obtain ⟨ν,m,u,v,hpos,hsupp,hlower,hout,hin,hF,hmain⟩ := hT N hN
  let A := slice X N
  let S := range (200*X^3+10)
  let I := Ioc N (2*N)
  let w (a : ℕ) := ν a+m a
  have hI : I⊆S := by
    intro a ha
    have ha' := (mem_Ioc.mp ha).2
    apply mem_range.mpr;omega
  have hu : ∑ a∈S, (u a)^2 ≤ (N:ℝ)^(1+2*e) := by
    have hh := square_energy S N u (fun n hn => (hout n hn).1) (fun n hn => (hin n hn).1)
    refine hh.trans_eq ?_
    rw [Real.rpow_add (Nat.cast_pos.mpr (by omega : 0<N)),Real.rpow_one,←Real.rpow_mul_natCast (Nat.cast_nonneg N)]


    congr 2;push_cast;ring
  have hw : ∑ a∈S, (w a)^2 ≤ (N:ℝ)^(1+2*e) := by
    have hh := square_energy S N w (fun n hn => (hout n hn).2) (fun n hn => (hin n hn).2)
    refine hh.trans_eq ?_
    rw [Real.rpow_add (Nat.cast_pos.mpr (by omega : 0<N)),Real.rpow_one,←Real.rpow_mul_natCast (Nat.cast_nonneg N)]
    congr 2;push_cast;ring
  have hA : A⊆Icc 1 (2*X) := by
    intro t ht
    obtain ⟨ht,_⟩ := mem_filter.mp ht
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp ht
    exact mem_Icc.mpr ⟨by omega,h₂⟩
  have hm (x : ℝ) (_ : x∈Set.Icc (0:ℝ) 1) : ‖primeSum S u x‖ ≤ (N:ℝ)^(1-k) := by
    rw [primeSum_support I S u hI (fun n hn => (hout n hn).1)]
    exact hF x
  have hdet (t : ℕ) (ht : t∈A) :
      (N:ℝ)^(1-e) ≤ -(∑ a∈S, ∑ b∈S, if a+b=6*t^3+4 then u a*w b else 0) := by
    obtain ⟨htI,hbad,hlo,hhi⟩ := mem_filter.mp ht

    have hlen : 6*t^3+4<200*X^3+10 := by omega
    rw [range_pair_sum hlen]
    have hh := hmain (6*t^3+4) hlo hhi (show Nat.ModEq 6 (6*t^3+4) (0+4) from ((dvd_mul_right 6 (t^3)).modEq_zero_nat.add_right 4))
    have hl := lower_sieve_pair (6*t^3+4) ν m u v (fun n => (hpos n).1) (fun n => (hpos n).2) hlower
    rw [target_zero t hbad ν hsupp] at hl
    change (N:ℝ)^(1-e)+pairValue (6*t^3+4) v w ≤ pairValue (6*t^3+4) m m at hh
    change _ ≤ -pairValue (6*t^3+4) u w
    change pairValue (6*t^3+4) m m + pairValue (6*t^3+4) u w - pairValue (6*t^3+4) v w ≤ 0 at hl
    linarith only [hh,hl]
  have main := hcost (2*X) (by omega) A hA S u w _ _ (Real.rpow_nonneg (Nat.cast_nonneg N) _) hm hdet
  push_cast at main
  apply main.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [show ((N:ℝ)^(1+2*e))^7 = ((N:ℝ)^(1+2*e))^3*((N:ℝ)^(1+2*e))^4 by ring,←mul_assoc]
  gcongr

end
end CubicChen
end

section
namespace CubicChen

/-- Absorb the finite block costs at cubic scale with a fixed exponent saving. -/
theorem scalar {x n m C k : ℝ} (hx : 1 ≤ x) (hn : 1 ≤ n) (hscale : n ≤ 50*x^3)
    (_hm : 0 ≤ m) (hC : 0 ≤ C) (hk : 0 < k) (hk1 : k ≤ 1/4) :
    let e := k/32
    (n^(1-e)*m)^8 ≤ n^(2*(1-k))*(n^(1+2*e))^7*C*(2*x)^(5+e) →
      m ≤ max (3200*C) 1 * x^(1-k/3) := by
  intro e h
  let E := 1-2*k+22*e
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hE : 0 ≤ E := by dsimp [E,e]; linarith
  have hE1 : E ≤ 1 := by dsimp [E,e]; linarith
  have hxp := zero_lt_one.trans_le hx
  have hnp := zero_lt_one.trans_le hn
  have hn9 : n^(2*(1-k))*(n^(1+2*e))^7 = (n^(1-e))^8 * n^E := by
    rw [← Real.rpow_mul_natCast hnp.le,←Real.rpow_mul_natCast hnp.le,
      ←Real.rpow_add hnp,←Real.rpow_add hnp]
    congr 1; dsimp [E]; ring
  have hbase : m^8 ≤ n^E*C*(2*x)^(5+e) := by
    apply le_of_mul_le_mul_left (a:=(n^(1-e))^(8:ℕ)) _ (by positivity)
    rw [mul_pow] at h
    rw [hn9] at h
    linarith only [h]
  have hnx : n^E ≤ 50*x^(3*E) := by
    refine (Real.rpow_le_rpow hnp.le hscale hE).trans ?_
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤50) (by positivity : 0≤x^3),
      ←Real.rpow_natCast_mul hxp.le]
    have h50 := (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤50) hE1).trans_eq (Real.rpow_one _)
    simpa using mul_le_mul_of_nonneg_right h50 (Real.rpow_nonneg hxp.le (3*E))
  have htwo : (2*x)^(5+e) ≤ 64*x^(5+e) := by
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hxp.le]
    have hh : (2:ℝ)^(5+e) ≤ 64 := by
      refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (y:=5+e) (z:=6) ?_).trans_eq ?_
      · dsimp [e];linarith
      · norm_num
    exact mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hxp.le _)
  let D := max (3200*C) 1
  have hD1 : 1 ≤ D := le_max_right ..
  have hD : 3200*C ≤ D^8 := (le_max_left ..).trans (le_self_pow₀ hD1 (by decide))
  have hex : 3*E+(5+e) ≤ (1-k/3)*8 := by dsimp [E,e]; linarith
  have hm8 : m^8 ≤ (D*x^(1-k/3))^8 := by
    calc
      _ ≤ n^E*C*(2*x)^(5+e) := hbase
      _ ≤ (50*x^(3*E))*C*(64*x^(5+e)) := mul_le_mul (mul_le_mul_of_nonneg_right hnx hC)
        htwo (by positivity) (by positivity)
      _ = (3200*C)*x^(3*E+(5+e)) := by rw [Real.rpow_add hxp (3*E) (5+e)];ring
      _ ≤ D^8*x^((1-k/3)*8) := mul_le_mul hD (Real.rpow_le_rpow_of_exponent_le hx hex)
        (Real.rpow_nonneg hxp.le _) (by positivity)
      _ = _ := by rw [mul_pow,←Real.rpow_mul_natCast hxp.le]; norm_num
  exact le_of_pow_le_pow_left₀ (by decide : (8:ℕ)≠0)
    (mul_nonneg (zero_le_one.trans hD1) (Real.rpow_nonneg hxp.le _)) hm8

end CubicChen
end

section
namespace CubicChen
open Finset

/-- A fixed collection of windows covers every index of the frozen dyadic interval. -/
theorem choose_window (X t : ℕ) (hX : 2 ≤ X) (ht : t ∈ Icc X (2*X)) :
    let Y := X^3/2
    ∃ j ∈ Icc 3 64, X^3 ≤ j*Y ∧ j*Y ≤ 50*X^3 ∧
      5*(2*(j*Y)) ≤ 4*(6*t^3+4) ∧ 4*(6*t^3+4) ≤ 7*(2*(j*Y)) := by
  intro Y
  let T := 6*t^3+4
  let j := (2*T)/(5*Y)
  have hsmall : 8 ≤ X^3 := by simpa using Nat.pow_le_pow_left hX 3
  have hY : 0 < Y := by dsimp [Y];omega
  have hpair : 2*Y ≤ X^3 ∧ X^3 ≤ 2*Y+1 := by dsimp [Y]; omega
  obtain ⟨htl,hth⟩ := mem_Icc.mp ht
  have hlo := Nat.pow_le_pow_left htl 3
  have hhi := Nat.pow_le_pow_left hth 3
  have hTw : 12*Y ≤ T ∧ T ≤ 96*Y+52 := by
    dsimp [T]; constructor <;> nlinarith only [hlo,hhi,hpair.1,hpair.2]
  have h5 : 0 < 5*Y := by positivity
  have hjlo : 3 ≤ j := (Nat.le_div_iff_mul_le h5).mpr (by omega)
  have hjhi : j ≤ 64 := by
    have hh : j < 65 := (Nat.div_lt_iff_lt_mul h5).mpr (by omega)
    omega
  have hjfloor : j*(5*Y) ≤ 2*T := Nat.div_mul_le_self ..
  have hjnext : 2*T < (j+1)*(5*Y) := (Nat.div_lt_iff_lt_mul h5).mp (Nat.lt_succ_self _)
  have hNlo := Nat.mul_le_mul_right Y hjlo
  have hNhi := Nat.mul_le_mul_right Y hjhi
  refine ⟨j, mem_Icc.mpr ⟨hjlo,hjhi⟩, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · change 5*(2*(j*Y)) ≤ 4*T
    nlinarith only [hjfloor]
  · change 4*T ≤ 7*(2*(j*Y))
    nlinarith only [hjnext,hNlo]

theorem parent_of_slices (h : SliceEstimate) :
    (by
      classical
      exact let ch := fun p : ℕ => Nat.Prime p ∧ (p+2).primeFactorsList.length≤2; ∃ δ C : ℝ, 0<δ ∧ δ<1 ∧ 0<C ∧ ∃ T : ℕ, ∀ X : ℕ, T≤X → (((Finset.Icc X (2*X)).filter (fun n : ℕ => 1≤n ∧ ¬ (∃ p q : ℕ, ch p ∧ ch q ∧ p+q=6*n^3+4))).card:ℝ)≤C*(X:ℝ)^(1-δ)) := by
  classical
  obtain ⟨δ,hδ,hδ₁,C,hC,T,hT⟩ := h
  refine ⟨δ,62*C,hδ,hδ₁,by positivity,max T 2,?_⟩
  intro X hXT
  let Y := X^3/2
  let A := (Icc X (2*X)).filter bad
  let J := (Icc 3 64).filter (fun j => X^3 ≤ j*Y ∧ j*Y ≤ 50*X^3)
  have hsub : A ⊆ J.biUnion (fun j => slice X (j*Y)) := by
    intro t ht
    obtain ⟨htX,htbad⟩ := mem_filter.mp ht
    obtain ⟨j,hj,hlo,hhi,hleft,hright⟩ := choose_window X t (by omega) htX
    exact mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨hj,hlo,hhi⟩,
      mem_filter.mpr ⟨htX,htbad,hleft,hright⟩⟩
  have hjc : J.card ≤ 62 := (card_le_card (filter_subset _ _)).trans_eq (by decide)
  have hsum := (card_le_card hsub).trans (card_biUnion_le ..)
  have hA : ((Icc X (2*X)).filter (fun n => 1≤n ∧ ¬∃ p q : ℕ,
      (p.Prime ∧ (p+2).primeFactorsList.length≤2) ∧
        (q.Prime ∧ (q+2).primeFactorsList.length≤2) ∧ p+q=6*n^3+4)) = A := by
    ext n; simp only [mem_filter,A,bad]
  rw [hA]
  calc
    _ ≤ ∑ j ∈ J, ((slice X (j*Y)).card:ℝ) := by exact_mod_cast hsum
    _ ≤ ∑ _j ∈ J, C*(X:ℝ)^(1-δ) := by
      apply sum_le_sum
      intro j hj
      obtain ⟨_,hlo,hhi⟩ := mem_filter.mp hj
      exact hT X (by omega) (j*Y) hlo hhi
    _ = (J.card:ℝ)*(C*(X:ℝ)^(1-δ)) := by simp
    _ ≤ 62*C*(X:ℝ)^(1-δ) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hjc) (by positivity)

end CubicChen
end

section
namespace CubicChen
noncomputable section

theorem actual_blocks : BlockSaving := ChenSquareSample.ChenMinor.block_saving

theorem slices_from_hua (h : Hua) : SliceEstimate := by
  obtain ⟨k,hk,hk1,C,hC,T,hT⟩ := block_budget actual_blocks h
  refine ⟨k/3,by positivity,by linarith,max (3200*C) 1,by positivity,max T 1,?_⟩
  intro X hX N hXN hNX
  have hx : 1≤X := by omega
  have hn : 1≤N := (Nat.one_le_pow 3 X (by omega)).trans hXN
  apply scalar (Nat.one_le_cast.mpr hx) (Nat.one_le_cast.mpr hn) (by exact_mod_cast hNX)
    (Nat.cast_nonneg _) hC.le hk hk1
  have hh := hT X (by omega) N hXN hNX
  dsimp only at hh ⊢
  rw [←Real.rpow_mul_natCast (Nat.cast_nonneg N)] at hh
  convert hh using 1 <;> ring

theorem cubic_from_hua (h : Hua) : (by
  classical
  exact let ch := fun p : ℕ => Nat.Prime p ∧ (p+2).primeFactorsList.length≤2; ∃ δ C : ℝ, 0<δ ∧ δ<1 ∧ 0<C ∧ ∃ T : ℕ, ∀ X : ℕ, T≤X → (((Finset.Icc X (2*X)).filter (fun n : ℕ => 1≤n ∧ ¬ (∃ p q : ℕ, ch p ∧ ch q ∧ p+q=6*n^3+4))).card:ℝ)≤C*(X:ℝ)^(1-δ)) := parent_of_slices (slices_from_hua h)

end
end CubicChen
end

section
theorem Conjectures.Goldbach.ChenSparseCubicTargets : (by
  classical
  exact let ch := fun p : ℕ => Nat.Prime p ∧ (p+2).primeFactorsList.length≤2; ∃ δ C : ℝ, 0<δ ∧ δ<1 ∧ 0<C ∧ ∃ T : ℕ, ∀ X : ℕ, T≤X → (((Finset.Icc X (2*X)).filter (fun n : ℕ => 1≤n ∧ ¬ (∃ p q : ℕ, ch p ∧ ch q ∧ p+q=6*n^3+4))).card:ℝ)≤C*(X:ℝ)^(1-δ)) := CubicChen.cubic_from_hua (CubicHuaTransfer.affine_subset_hua CubicHuaFourier.eighth_plain)
end
