import Goldbach.ProgressionAuxResidues
import Goldbach.ProgressionAuxReduction
import Goldbach.ExceptionalAuxArith

namespace Goldbach.Progression

open Finset
open scoped Classical

inductive PairKind
  | sum
  | difference

noncomputable def failures (kind : PairKind) (X : ℕ) : Finset ℕ :=
  match kind with
  | .sum => sumFailures X
  | .difference => diffFailuresAt X

lemma failures_subset (kind : PairKind) (X : ℕ) : failures kind X ⊆ Icc X (2 * X) := by
  cases kind <;> exact filter_subset _ _

lemma even_of_failure {kind : PairKind} {X n : ℕ} (hn : n ∈ failures kind X) : Even n := by
  cases kind
  · exact (mem_filter.mp hn).2.1
  · exact (mem_filter.mp hn).2.1

def origins (X : ℕ) : Finset ℕ := Icc (X / 4) (X / 2)

def rows (X d : ℕ) : Finset (ℕ × ℕ) := origins X ×ˢ range d

def partner (kind : PairKind) (n₀ d H : ℕ) (i : ℕ × ℕ) : ℕ × ℕ :=
  match kind with
  | .sum => (n₀ - (i.1 + 2 * (d * H) + d + 1), d - 1 - i.2)
  | .difference => (i.1 + n₀, i.2)

def degree (kind : PairKind) (H j : ℕ) : ℕ :=
  match kind with
  | .sum => 2 * H + j
  | .difference => 4 * H - 1 + j

def overlap (kind : PairKind) (H j : ℕ) : ℕ :=
  match kind with
  | .sum => 2 * H + j + 1
  | .difference => 4 * H - j

def secondAt (kind : PairKind) (n x : ℕ) : ℕ :=
  match kind with
  | .sum => n - x
  | .difference => x + n

lemma overlap_bounds (kind : PairKind) {H j : ℕ} (hj : j < H) :
    H ≤ overlap kind H j ∧ overlap kind H j ≤ 4 * H := by
  cases kind <;> simp only [overlap] <;> omega

lemma degree_lt (kind : PairKind) {H j : ℕ} (hj : j < H) :
    degree kind H j ∈ range (2 * (4 * H)) := by
  cases kind <;> simp only [degree, mem_range] <;> omega

lemma degree_injective (kind : PairKind) (H : ℕ) : Function.Injective (degree kind H) := by
  intro j k h
  cases kind <;> simp only [degree] at h <;> omega

lemma origins_subset (X : ℕ) : origins X ⊆ Icc (X / 8) (3 * X) := by
  intro s hs
  rw [origins, mem_Icc] at hs
  exact mem_Icc.mpr ⟨by omega, by omega⟩

lemma short_facts {X d H : ℕ} (hd : 0 < d) (hH : 0 < H) (hshort : 32 * (d * H) ≤ X) :
    32 ≤ X ∧ d ≤ d * H ∧ d * (4 * H) ≤ X := by
  have hdh : 0 < d * H := Nat.mul_pos hd hH
  have hd' : d ≤ d * H := Nat.le_mul_of_pos_right d hH
  have h : d * (4 * H) = 4 * (d * H) := by ring
  omega

private lemma sum_partner_sub {X n₀ d H s : ℕ} (hd : 0 < d) (hH : 0 < H)
    (hshort : 32 * (d * H) ≤ X) (hn : X ≤ n₀) (hs : s ∈ origins X) :
    s + 2 * (d * H) + d + 1 ≤ n₀ := by
  obtain ⟨hX, hdd, _⟩ := short_facts hd hH hshort
  have hs' := (mem_Icc.mp hs).2
  omega

lemma partner_mem {X n₀ d H : ℕ} (kind : PairKind) (hd : 0 < d) (hH : 0 < H)
    (hshort : 32 * (d * H) ≤ X) (hn : X ≤ n₀) (hn' : n₀ ≤ 2 * X)
    {i : ℕ × ℕ} (hi : i ∈ rows X d) :
    partner kind n₀ d H i ∈ Icc (X / 8) (3 * X) ×ˢ range d := by
  obtain ⟨hs, hb⟩ := mem_product.mp hi
  have hs' := (mem_Icc.mp hs).2
  have hb' := mem_range.mp hb
  obtain ⟨hX, hdd, _⟩ := short_facts hd hH hshort
  apply mem_product.mpr
  cases kind
  · simp only [partner, mem_Icc, mem_range]
    omega
  · simp only [partner, mem_Icc, mem_range]
    omega

lemma partner_injOn {X n₀ d H : ℕ} (kind : PairKind) (hd : 0 < d) (hH : 0 < H)
    (hshort : 32 * (d * H) ≤ X) (hn : X ≤ n₀) :
    Set.InjOn (partner kind n₀ d H) (rows X d : Set (ℕ × ℕ)) := by
  rintro ⟨s,b⟩ hi ⟨s',b'⟩ hi' h
  obtain ⟨hs, hb⟩ := mem_product.mp (mem_coe.mp hi)
  obtain ⟨hs', hb'⟩ := mem_product.mp (mem_coe.mp hi')
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  have hb0 := mem_range.mp hb
  have hb0' := mem_range.mp hb'
  cases kind
  · have ha := sum_partner_sub hd hH hshort hn hs
    have ha' := sum_partner_sub hd hH hshort hn hs'
    simp only [partner] at h₁ h₂
    exact Prod.ext (by omega) (by omega)
  · simp only [partner] at h₁ h₂
    exact Prod.ext (by omega) h₂

def rowIndex (kind : PairKind) (T t : ℕ) : ℕ :=
  match kind with
  | .sum => t
  | .difference => T - 1 - t

noncomputable def firstRow (kind : PairKind) (W : ℕ → ℝ) (d T : ℕ)
    (i : ℕ × ℕ) (t : ℕ) : ℂ := (W (point i.1 d i.2 (rowIndex kind T t)) : ℂ)

noncomputable def secondRow (kind : PairKind) (W : ℕ → ℝ) (n₀ d H : ℕ)
    (i : ℕ × ℕ) (t : ℕ) : ℂ :=
  let p := partner kind n₀ d H i
  (W (point p.1 d p.2 t) : ℂ)

noncomputable def coefficients (kind : PairKind) (W : ℕ → ℝ) (X n₀ d H n : ℕ) : ℂ :=
  ∑ i ∈ rows X d, convolution (firstRow kind W d (4 * H) i)
    (secondRow kind W n₀ d H i) (4 * H) n

lemma sum_point_relation {X n₀ d H j t : ℕ} {i : ℕ × ℕ} (hd : 0 < d) (hH : 0 < H)
    (hshort : 32 * (d * H) ≤ X) (hn : X ≤ n₀) (hi : i ∈ rows X d)
    (ht : t < overlap .sum H j) :
    point i.1 d i.2 t + point (partner .sum n₀ d H i).1 d (partner .sum n₀ d H i).2
      (degree .sum H j - t) = n₀ + d * j := by
  obtain ⟨hs, hb⟩ := mem_product.mp hi
  have hb' := mem_range.mp hb
  have hsub := sum_partner_sub hd hH hshort hn hs
  have htm : d * t + d * (2 * H + j - t) = 2 * (d * H) + d * j := by
    rw [← Nat.mul_add, Nat.add_sub_of_le (show t ≤ 2 * H + j by simp only [overlap] at ht; omega)]
    ring
  simp only [point, partner, degree]
  omega

lemma diff_point_relation {n₀ d H j t : ℕ} (i : ℕ × ℕ) :
    point (partner .difference n₀ d H i).1 d (partner .difference n₀ d H i).2 (t + j) =
      point i.1 d i.2 t + (n₀ + d * j) := by
  simp only [point, partner, Nat.mul_add]
  omega

lemma points_bounded {X n₀ d H j t : ℕ} {i : ℕ × ℕ} (kind : PairKind)
    (hd : 0 < d) (hshort : 32 * (d * H) ≤ X) (hn : X ≤ n₀) (hn' : n₀ ≤ 2 * X)
    (hj : j < H) (hi : i ∈ rows X d) (ht : t < overlap kind H j) :
    (0 < point i.1 d i.2 t ∧ point i.1 d i.2 t ≤ 4 * X) ∧
      (0 < secondAt kind (n₀ + d * j) (point i.1 d i.2 t) ∧
        secondAt kind (n₀ + d * j) (point i.1 d i.2 t) ≤ 4 * X) := by
  have hH : 0 < H := by omega
  have hphys := (short_facts hd hH hshort).2.2
  obtain ⟨hs, hb⟩ := mem_product.mp hi
  have hi' := partner_mem kind hd hH hshort hn hn' hi
  obtain ⟨hs', hb'⟩ := mem_product.mp hi'
  have hs0 := (mem_Icc.mp (origins_subset X hs)).2
  have hs1 := (mem_Icc.mp hs').2
  have hb0 := mem_range.mp hb
  have hb1 := mem_range.mp hb'
  have h₁ := point_lt_in_window (s := i.1) hb0 (ht.trans_le (overlap_bounds kind hj).2)
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  cases kind
  · have ht' : degree .sum H j - t < 4 * H := by simp only [degree]; omega
    have h₂ := point_lt_in_window (s := (partner .sum n₀ d H i).1) (T := 4 * H) hb1 ht'
    have he := sum_point_relation hd hH hshort hn hi ht
    simp only [secondAt]
    constructor <;> omega
  · have ht' : t + j < 4 * H := by simp only [overlap] at ht; omega
    have h₂ := point_lt_in_window (s := (partner .difference n₀ d H i).1) (T := 4 * H) hb1 ht'
    rw [secondAt, ← diff_point_relation i (H := H)]
    exact ⟨by omega, by omega⟩

/-- The selected coefficient of a folded polynomial is a weighted prime-pair count. -/
lemma coefficient_pairs {X n₀ d H j : ℕ} (kind : PairKind) (W : ℕ → ℝ) (hd : 0 < d)
    (hshort : 32 * (d * H) ≤ X) (hn : X ≤ n₀) (hj : j < H) :
    (coefficients kind W X n₀ d H (degree kind H j)).re =
      ∑ i ∈ rows X d, ∑ t ∈ range (overlap kind H j),
        W (point i.1 d i.2 t) * W (secondAt kind (n₀ + d * j) (point i.1 d i.2 t)) := by
  unfold coefficients
  rw [Complex.re_sum]
  refine sum_congr rfl fun i hi => ?_
  unfold convolution
  rw [Complex.re_sum]
  cases kind
  · have hset :
        (range (4 * H)).filter (fun t => t ≤ degree .sum H j ∧ degree .sum H j - t < 4 * H) =
          range (overlap .sum H j) := by
      ext t
      rw [mem_filter]
      simp only [mem_range, degree, overlap]
      omega
    rw [hset]
    refine sum_congr rfl fun t ht => ?_
    have he := sum_point_relation hd (by omega) hshort hn hi (mem_range.mp ht)
    have hsub : secondAt .sum (n₀ + d * j) (point i.1 d i.2 t) =
        point (partner .sum n₀ d H i).1 d (partner .sum n₀ d H i).2 (degree .sum H j - t) := by
      simp only [secondAt]
      omega
    rw [hsub]
    simp [firstRow, secondRow, rowIndex]
  · refine sum_bij (fun t _ => 4 * H - 1 - t) ?_ ?_ ?_ ?_
    · intro t ht
      rw [mem_filter, mem_range] at ht
      simp only [degree] at ht
      simp only [overlap, mem_range]
      omega
    · intro t ht u hu he
      have ht' := mem_range.mp (mem_filter.mp ht).1
      have hu' := mem_range.mp (mem_filter.mp hu).1
      omega
    · intro u hu
      have hu' := mem_range.mp hu
      simp only [overlap] at hu'
      refine ⟨4 * H - 1 - u, ?_, by omega⟩
      rw [mem_filter, mem_range]
      simp only [degree]
      omega
    · intro t ht
      have ht' := mem_range.mp (mem_filter.mp ht).1
      have he : degree .difference H j - t = (4 * H - 1 - t) + j := by
        simp only [degree]
        omega
      rw [he, secondAt]
      simp only [secondRow, firstRow, rowIndex, ← diff_point_relation i (H := H)]
      simp

/-- At an exception, the genuine-prime contribution vanishes. For each fixed pair of row
indices, the first physical integer determines the origin, so proper powers cost at most
one global pair bound per choice of residue and row index. -/
theorem genuine_failure_coefficient {X n₀ d H j : ℕ} (kind : PairKind) (hd : 0 < d)
    (hshort : 32 * (d * H) ≤ X) (hn : X ≤ n₀) (hn' : n₀ ≤ 2 * X) (hj : j < H)
    (hf : n₀ + d * j ∈ failures kind X) :
    (coefficients kind ArithmeticFunction.vonMangoldt X n₀ d H (degree kind H j)).re ≤
      (d : ℝ) * (4 * (H : ℝ)) * (4 * Real.sqrt (4 * (X : ℝ)) * (Real.log (4 * (X : ℝ))) ^ 2) := by
  rw [coefficient_pairs kind _ hd hshort hn hj]
  let Q := 4 * Real.sqrt (4 * (X : ℝ)) * (Real.log (4 * (X : ℝ))) ^ 2
  let w (s b t : ℕ) := ArithmeticFunction.vonMangoldt (point s d b t) *
    ArithmeticFunction.vonMangoldt (secondAt kind (n₀ + d * j) (point s d b t))
  have hpair (b t : ℕ) (hb : b ∈ range d) (ht : t ∈ range (overlap kind H j)) :
      ∑ s ∈ origins X, w s b t ≤ Q := by
    let f := fun s => point s d b t
    let φ := secondAt kind (n₀ + d * j)
    have hinj : Set.InjOn f (origins X : Set ℕ) := by
      intro a _ b' _ h
      dsimp [f, point] at h
      omega
    have hs (s : ℕ) (hs : s ∈ origins X) :
        (0 < f s ∧ f s ≤ 4 * X) ∧ (0 < φ (f s) ∧ φ (f s) ≤ 4 * X) :=
      points_bounded (i := (s, b)) kind hd hshort hn hn' hj (mem_product.mpr ⟨hs, hb⟩) (mem_range.mp ht)
    let F := (origins X).image f
    calc
      _ = ∑ x ∈ F, ArithmeticFunction.vonMangoldt x * ArithmeticFunction.vonMangoldt (φ x) :=
        (sum_image hinj).symm
      _ ≤ _ := by
        have hX : 1 ≤ 4 * X := by have := (short_facts hd (by omega : 0 < H) hshort).1; omega
        have ⟨hd₁, hd₂⟩ : (∀ x ∈ F, 0 < x ∧ x ≤ 4 * X) ∧
            (∀ x ∈ F, 0 < φ x ∧ φ x ≤ 4 * X) := by
          constructor
          · intro x hx
            obtain ⟨s, hs', rfl⟩ := mem_image.mp hx
            exact (hs s hs').1
          · intro x hx
            obtain ⟨s, hs', rfl⟩ := mem_image.mp hx
            exact (hs s hs').2
        have hinj' : Set.InjOn φ (F : Set ℕ) := by
          intro x hx y hy hxy
          have hxp := (hd₂ x (mem_coe.mp hx)).1
          have hyp := (hd₂ y (mem_coe.mp hy)).1
          cases kind <;> simp only [φ, secondAt] at * <;> omega
        have hnp : ∀ x ∈ F, ¬ (x.Prime ∧ (φ x).Prime) := by
          rintro x hx ⟨hp, hq⟩
          obtain ⟨hq0, hqle⟩ := hd₂ x hx
          cases kind
          · exact (mem_filter.mp hf).2.2 ⟨x, φ x, hp, hq, by simp only [φ, secondAt] at *; omega⟩
          · exact (mem_filter.mp hf).2.2 ⟨x, φ x, hp, hq, hqle, rfl⟩
        simpa only [Q, Nat.cast_mul, Nat.cast_ofNat] using
          Exc.pair_sum_le hX F φ hd₁ hd₂ hinj' hnp
  rw [rows, sum_product]
  change ∑ s ∈ origins X, ∑ b ∈ range d, ∑ t ∈ range (overlap kind H j), w s b t ≤ _
  rw [sum_comm]
  simp_rw [sum_comm (s := origins X)]
  calc
    _ ≤ ∑ b ∈ range d, ∑ t ∈ range (overlap kind H j), Q :=
      sum_le_sum fun b hb => sum_le_sum fun t ht => hpair b t hb ht
    _ ≤ _ := by
      simp only [sum_const, card_range, nsmul_eq_mul]
      have hO : (overlap kind H j : ℝ) ≤ 4 * (H : ℝ) := by
        exact_mod_cast (overlap_bounds kind hj).2
      change (d : ℝ) * ((overlap kind H j : ℝ) * Q) ≤ (d : ℝ) * (4 * (H : ℝ)) * Q
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hO (by positivity)) (by positivity)

end Goldbach.Progression
