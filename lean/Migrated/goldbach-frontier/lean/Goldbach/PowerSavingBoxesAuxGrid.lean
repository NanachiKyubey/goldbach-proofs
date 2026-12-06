import Goldbach.PowerSavingDefs
import Goldbach.ModelMajorAux2

/-! Reindexing a Dirichlet convolution on rectangles and absorbing the cutoff into the modes. -/

namespace Goldbach.Boxes
open Finset
open scoped Classical
noncomputable section

def clip (Y : ℕ) (s : ℂ) (f : ArithmeticFunction ℝ) (q : ℕ) : ℂ :=
  if q ∈ Icc 1 Y then s * (f q : ℂ) else 0

def term (Y : ℕ) (f g : ℕ → ℂ) (α : ℝ) (m n : ℕ) : ℂ :=
  if m*n ≤ Y then f m * g n * e ((m:ℝ)*n*α) else 0

/-- Expand the convolution at each product, then sum that product out. -/
theorem convolution_grid (Y : ℕ) (s : ℂ) (f g : ArithmeticFunction ℝ)
    (M N : Finset ℕ) (hf : ∀ m, f m ≠ 0 → m ∈ M) (hg : ∀ n, g n ≠ 0 → n ∈ N)
    (hM : ∀ m ∈ M, 0 < m) (hN : ∀ n ∈ N, 0 < n) (α : ℝ) :
    s * (∑ q ∈ Icc 1 Y, (((f*g) q : ℝ) : ℂ) * e ((q:ℝ)*α)) =
      ∑ m ∈ M, ∑ n ∈ N, term Y (clip Y s f) (clip Y 1 g) α m n := by
  let W := fun m n => clip Y s f m * clip Y 1 g n * e ((m:ℝ)*n*α)
  have single (q : ℕ) (hq : q ∈ Icc 1 Y) :
      s * ((((f*g) q : ℝ) : ℂ) * e ((q:ℝ)*α)) =
        ∑ m ∈ M, ∑ n ∈ N, if m*n=q then W m n else 0 := by
    rw [ArithmeticFunction.mul_apply, Complex.ofReal_sum, sum_mul, mul_sum, ← sum_product']
    refine sum_congr_of_eq_on_inter ?_ ?_ ?_
    · rintro ⟨m,n⟩ hp hmn
      by_cases hfm : f m = 0
      · simp [hfm]
      · have hgn : g n = 0 := by
          by_contra hgn
          exact hmn (mem_product.mpr ⟨hf m hfm, hg n hgn⟩)
        simp [hgn]
    · rintro ⟨m,n⟩ _ hp
      have hq0 := (mem_Icc.mp hq).1
      have hmn : m*n ≠ q := fun he => hp (Nat.mem_divisorsAntidiagonal.mpr ⟨he, by omega⟩)
      exact if_neg hmn
    · rintro ⟨m,n⟩ hp _
      have hmn : m*n=q := (Nat.mem_divisorsAntidiagonal.mp hp).1
      have hm := Nat.fst_mem_divisors_of_mem_antidiagonal hp
      have hn := Nat.snd_mem_divisors_of_mem_antidiagonal hp
      have hmy := mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hm, (Nat.divisor_le hm).trans (mem_Icc.mp hq).2⟩
      have hny := mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hn, (Nat.divisor_le hn).trans (mem_Icc.mp hq).2⟩
      simp only [hmn, if_true, W, clip, hmy, hny, one_mul, Complex.ofReal_mul]
      rw [← hmn, Nat.cast_mul]
      ring
  rw [mul_sum, sum_congr rfl single, sum_comm]
  apply sum_congr rfl
  intro m hm
  rw [sum_comm]
  apply sum_congr rfl
  intro n hn
  have hpos : 1 ≤ m*n := Nat.mul_pos (hM m hm) (hN n hn)
  simp [term, W, mem_Icc, hpos]

theorem dyadic_sum {R : Type*} [AddCommMonoid R] (f : ℕ → R) (d k : ℕ) :
    (∑ i ∈ Ico d (2^k*d), f i) = ∑ j ∈ range k, ∑ i ∈ J_N (2^j*d), f i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hd : d ≤ 2^k*d := Nat.le_mul_of_pos_left _ (by positivity)
    have ht : 2^k*d ≤ 2*(2^k*d) := by omega
    rw [sum_range_succ, ← ih, J_N, sum_Ico_consecutive _ hd ht]
    congr 2
    ring

def rectangleSet (Y M N : ℕ) : Finset (ℕ × ℕ) :=
  ((range 8) ×ˢ (range 8)).filter fun j => (2^j.1*M)*(2^j.2*N) ≤ Y

theorem rectangle_count (Y M N : ℕ) : (rectangleSet Y M N).card ≤ 64 := by
  exact (card_filter_le _ _).trans_eq (by simp)

theorem rect_sum (Y M N : ℕ) (f g : ℕ → ℂ) (α : ℝ) :
    (∑ m ∈ Ico M (2^8*M), ∑ n ∈ Ico N (2^8*N), term Y f g α m n) =
      ∑ j ∈ rectangleSet Y M N,
        ∑ m ∈ J_N (2^j.1*M), ∑ n ∈ J_N (2^j.2*N), term Y f g α m n := by
  rw [dyadic_sum]
  simp_rw [dyadic_sum (fun n => term Y f g α _ n) N 8]
  have hswap (a : ℕ) : (∑ m ∈ J_N (2^a*M), ∑ b ∈ range 8, ∑ n ∈ J_N (2^b*N),
      term Y f g α m n) = _ := sum_comm
  simp_rw [hswap]
  rw [← sum_product']
  symm
  apply sum_subset (filter_subset _ _)
  rintro ⟨i,j⟩ hij hmem
  have hbad : ¬ (2^i*M)*(2^j*N) ≤ Y := fun h => hmem (mem_filter.mpr ⟨hij,h⟩)
  apply sum_eq_zero
  intro m hm
  apply sum_eq_zero
  intro n hn
  exact if_neg fun hmn => hbad ((Nat.mul_le_mul (mem_Ico.mp hm).1 (mem_Ico.mp hn).1).trans hmn)

def makePiece (M N : ℕ) (f g : ℕ → ℂ) (coeff : ℕ → ℕ → ℂ) : Piece where
  M := M
  N := N
  a h i := if h < U_N N ∧ 1 ≤ i then f i * (coeff i h / (modeWeight N h : ℂ)) else 0
  b h i := g i * e ((h:ℝ)*i/U_N N)

private theorem weight_pos (N h : ℕ) (hh : h < U_N N) : 0 < modeWeight N h := by
  have hd : (0 : ℝ) ≤ (U_N N : ℝ) - h := sub_nonneg.mpr (by exact_mod_cast hh.le)
  unfold modeWeight
  positivity

theorem makePiece_bounds (M N : ℕ) (f g : ℕ → ℂ) (coeff : ℕ → ℕ → ℂ) (B : ℝ)
    (hf : ∀ i, ‖f i‖ ≤ B) (hg : ∀ i, ‖g i‖ ≤ B)
    (hc : ∀ i h, 1 ≤ i → h < U_N N → ‖coeff i h‖ ≤ modeWeight N h) (h i : ℕ) :
    ‖(makePiece M N f g coeff).a h i‖ ≤ B ∧ ‖(makePiece M N f g coeff).b h i‖ ≤ B := by
  constructor
  · change ‖if h < U_N N ∧ 1 ≤ i then _ else (0:ℂ)‖ ≤ _
    split_ifs with hi
    · rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (weight_pos N h hi.1)]
      calc
        _ ≤ ‖f i‖ * 1 := mul_le_mul_of_nonneg_left
          ((div_le_one (weight_pos N h hi.1)).2 (hc i h hi.2 hi.1)) (norm_nonneg _)
        _ ≤ B := by simpa using hf i
    · simpa using (norm_nonneg (f i)).trans (hf i)
  · simpa [makePiece, norm_mul, ModelMajor.norm_e] using hg i

theorem makePiece_val (Y M N : ℕ) (f g : ℕ → ℂ) (coeff : ℕ → ℕ → ℂ) (hM : 1 ≤ M)
    (hcut : ∀ i n, 1 ≤ i → n ∈ J_N N →
      (if i*n ≤ Y then (1:ℂ) else 0) =
        ∑ h ∈ range (U_N N), coeff i h * e ((h:ℝ)*n/U_N N)) (α : ℝ) :
    (makePiece M N f g coeff).val α = ∑ m ∈ J_N M, ∑ n ∈ J_N N, term Y f g α m n := by
  unfold Piece.val bilinSum
  change (∑ h ∈ range (U_N N), (modeWeight N h : ℂ) *
    ∑ m ∈ J_N M, ∑ n ∈ J_N N, _) = _
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro m hm
  have hm1 := hM.trans (mem_Ico.mp hm).1
  rw [sum_comm]
  apply sum_congr rfl
  intro n hn
  let Z := f m * g n * e ((m:ℝ)*n*α)
  calc
    _ = ∑ h ∈ range (U_N N), (coeff m h * e ((h:ℝ)*n/U_N N)) * Z := by
      apply sum_congr rfl
      intro h hh
      have hw : (modeWeight N h : ℂ) ≠ 0 := by exact_mod_cast (weight_pos N h (mem_range.mp hh)).ne'
      simp only [makePiece, mem_range.mp hh, hm1, and_self, if_true, Z]
      field_simp
    _ = (if m*n ≤ Y then (1:ℂ) else 0) * Z := by rw [← sum_mul, ← hcut m n hm1 hn]
    _ = _ := by by_cases h : m*n ≤ Y <;> simp [term,Z,h]

end
end Goldbach.Boxes
