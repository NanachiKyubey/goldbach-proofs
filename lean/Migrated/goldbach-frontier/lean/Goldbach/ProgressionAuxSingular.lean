import Goldbach.ProgressionAuxWeights

namespace Goldbach.Progression

open Finset
open scoped Classical

noncomputable def progressionSingular (R d n : ℕ) : ℝ :=
  ∑ q ∈ modelDivisors R d, (muR q / (q.totient : ℝ)) ^ 2 * ModelCount.ram q n

theorem progression_singular_eq (R d n : ℕ) :
    ∑ l ∈ modelDivisors R d, ∑ m ∈ modelDivisors R d,
      progressionWeight R d l * progressionWeight R d m * ModelCount.gterm l m n =
        progressionSingular R d n := by
  let D := modelDivisors R d
  let w := progressionWeight R d
  let b := fun q l => if q ∣ l then w l / (l : ℝ) else 0
  have hterm (l : ℕ) (hl : l ∈ D) (m : ℕ) (hm : m ∈ D) :
      w l * w m * ModelCount.gterm l m n =
        ∑ q ∈ D, ModelCount.ram q n * (b q l * b q m) := by
    have hl0 := (mem_modelDivisors.mp hl).1
    have hg : 0 < l.gcd m := Nat.gcd_pos_of_pos_left m hl0
    have hset : (l.gcd m).divisors = D.filter (fun q => q ∣ l ∧ q ∣ m) := by
      ext q
      rw [mem_filter]
      simp only [Nat.mem_divisors, Nat.dvd_gcd_iff, D, mem_modelDivisors]
      refine ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hl0,
        (Nat.le_of_dvd hl0 h.1.1).trans (mem_modelDivisors.mp hl).2.1,
        Nat.Coprime.coprime_dvd_left h.1.1 (mem_modelDivisors.mp hl).2.2⟩, h.1⟩,
        fun h => ⟨h.2, hg.ne'⟩⟩
    unfold ModelCount.gterm
    rw [← ModelCount.sum_ram_divisors n _ hg, hset, sum_filter, sum_div, mul_sum]
    refine sum_congr rfl fun q _ => ?_
    by_cases hq₁ : q ∣ l <;> by_cases hq₂ : q ∣ m <;> simp [b, hq₁, hq₂] <;> ring
  change ∑ l ∈ D, ∑ m ∈ D, w l * w m * ModelCount.gterm l m n = _
  calc
    _ = ∑ l ∈ D, ∑ m ∈ D, ∑ q ∈ D, ModelCount.ram q n * (b q l * b q m) :=
      sum_congr rfl fun l hl => sum_congr rfl fun m hm => hterm l hl m hm
    _ = ∑ q ∈ D, ∑ l ∈ D, ∑ m ∈ D, ModelCount.ram q n * (b q l * b q m) := by
      simp_rw [sum_comm (s := D) (t := D)
        (f := fun m q => ModelCount.ram q n * (b q _ * b q m))]
      exact sum_comm
    _ = _ := by
      unfold progressionSingular
      refine sum_congr rfl fun q hq => ?_
      have hkey : ∑ l ∈ D, b q l = muR q / (q.totient : ℝ) := by
        rw [← sum_filter]
        exact (progression_weight_key R d q (mem_modelDivisors.mp hq).1).trans (if_pos hq)
      rw [← hkey, pow_two, sum_mul_sum, mul_comm _ (ModelCount.ram q n), mul_sum]
      exact sum_congr rfl fun l _ => (mul_sum ..).symm

lemma singular_zero_le (R d : ℕ) :
    progressionSingular R d 0 ≤ selbergG R := by
  unfold progressionSingular selbergG
  have hterm (q : ℕ) (hq : q ∈ modelDivisors R d) :
      (muR q / (q.totient : ℝ)) ^ 2 * ModelCount.ram q 0 = muR q ^ 2 / q.totient := by
    rw [ModelCount.ram_zero q (mem_modelDivisors.mp hq).1]
    have hqφ : (q.totient : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
      (Nat.totient_pos.mpr (mem_modelDivisors.mp hq).1).ne'
    field_simp
  rw [sum_congr rfl hterm]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun q _ _ => by positivity

/-- The lower bound for one of the coprime inner sums in the singular series. -/
private lemma inner_ge_half {n d R : ℕ} (hn : Even n) (hR : 1 ≤ R) :
    (1 : ℝ) / 2 ≤
      ∑ b ∈ (Icc 1 R).filter (fun b => Squarefree b ∧ b.Coprime n ∧ b.Coprime d),
        muR b * (((b.totient : ℝ)) ^ 2)⁻¹ := by
  have hdvd : 2 ∣ n * d := (even_iff_two_dvd.mp hn).mul_right d
  simpa only [Nat.coprime_mul_iff_right, muR] using ModelCount.inner_sum_ge_half (n * d) R hdvd hR

/-- The truncated singular series restricted to moduli coprime to the step is
at least one half for every positive even target. -/
theorem progression_singular_ge_half {R d n : ℕ} (hR : 1 ≤ R) (hn : 0 < n) (hne : Even n) :
    (1 : ℝ) / 2 ≤ progressionSingular R d n := by
  let D := modelDivisors R d
  let U := D.filter (fun u => u ∣ n ∧ Squarefree u)
  let V := fun u => (Icc 1 (R / u)).filter (fun v => Squarefree v ∧ v.Coprime n ∧ v.Coprime d)
  let w := fun v => muR v * (((v.totient : ℝ)) ^ 2)⁻¹
  have hregroup :
      progressionSingular R d n =
        ∑ u ∈ U, ((u.totient : ℝ))⁻¹ * ∑ v ∈ V u, w v := by
    have hnon (q : ℕ) (_hq : q ∈ D) (h : ¬ Squarefree q) :
        (muR q / (q.totient : ℝ)) ^ 2 * ModelCount.ram q n = 0 := by
      have hμ := ArithmeticFunction.moebius_eq_zero_of_not_squarefree h
      simp [muR, hμ]
    unfold progressionSingular
    rw [← sum_filter_of_ne (p := Squarefree) (fun q hq hz => by
      by_contra h
      exact hz (hnon q hq h))]
    simp_rw [mul_sum]
    rw [sum_sigma' U V (fun u v => ((u.totient : ℝ))⁻¹ * w v)]
    refine sum_nbij' (fun q => (⟨q.gcd n, q / q.gcd n⟩ : (_ : ℕ) × ℕ))
      (fun uv => uv.1 * uv.2) ?_ ?_ ?_ ?_ ?_
    · intro q hq
      obtain ⟨hqd, hsq⟩ := mem_filter.mp hq
      obtain ⟨hq0, hqR, hqc⟩ := mem_modelDivisors.mp hqd
      have hu := Nat.gcd_pos_of_pos_left n hq0
      have huq := Nat.gcd_dvd_left q n
      have hvq := Nat.div_dvd_of_dvd huq
      have hle := Nat.le_of_dvd hq0 huq
      exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_modelDivisors.mpr
        ⟨hu, hle.trans hqR, hqc.coprime_dvd_left huq⟩,
        Nat.gcd_dvd_right q n, hsq.squarefree_of_dvd huq⟩,
        mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos hle hu, Nat.div_le_div_right hqR⟩,
          hsq.squarefree_of_dvd hvq, Nat.coprime_div_gcd_of_squarefree hsq hn.ne',
          hqc.coprime_dvd_left hvq⟩⟩
    · rintro ⟨u,v⟩ huv
      obtain ⟨hu, hv⟩ := mem_sigma.mp huv
      obtain ⟨hud, hun, husq⟩ := mem_filter.mp hu
      obtain ⟨hu0, huR, huc⟩ := mem_modelDivisors.mp hud
      obtain ⟨hvi, hvsq, hvn, hvc⟩ := mem_filter.mp hv
      obtain ⟨hv0, hvR⟩ := mem_Icc.mp hvi
      exact mem_filter.mpr ⟨mem_modelDivisors.mpr ⟨Nat.mul_pos hu0 hv0,
        (Nat.mul_le_mul_left u hvR).trans (Nat.mul_div_le _ _),
        (Nat.coprime_mul_iff_left).mpr ⟨huc,hvc⟩⟩,
        (ModelCount.mul_mem_facts n u v hun husq hvsq hvn).1⟩
    · intro q _
      exact Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    · rintro ⟨u,v⟩ huv
      obtain ⟨hu, hv⟩ := mem_sigma.mp huv
      obtain ⟨hud, hun, husq⟩ := mem_filter.mp hu
      obtain ⟨_, hvsq, hvn, _⟩ := mem_filter.mp hv
      have hu0 := (mem_modelDivisors.mp hud).1
      have hg := (ModelCount.mul_mem_facts n u v hun husq hvsq hvn).2
      change (⟨(u * v).gcd n, (u * v) / (u * v).gcd n⟩ : (_ : ℕ) × ℕ) = ⟨u, v⟩
      rw [hg, Nat.mul_div_cancel_left _ hu0]
    · intro q hq
      have hsq := (mem_filter.mp hq).2
      have hq' := Nat.mul_div_cancel' (Nat.gcd_dvd_left q n)
      have he := ModelCount.term_mul (q.gcd n) (q / q.gcd n) n
        (by rwa [hq']) (by rw [hq'])
      rw [hq'] at he
      exact he
  rw [hregroup]
  have hnon (u : ℕ) (hu : u ∈ U) : 0 ≤ ((u.totient : ℝ))⁻¹ * ∑ v ∈ V u, w v := by
    have hu' := (mem_modelDivisors.mp (mem_filter.mp hu).1).2.1
    have hh := inner_ge_half (d := d) (R := R / u) hne
      (Nat.div_pos hu' (mem_modelDivisors.mp (mem_filter.mp hu).1).1)
    exact mul_nonneg (by positivity) ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans hh)
  have h1 : 1 ∈ U := mem_filter.mpr ⟨mem_modelDivisors.mpr
    ⟨le_rfl, hR, Nat.coprime_one_left _⟩, one_dvd n, squarefree_one⟩
  have hterm : (1 : ℝ) / 2 ≤ ((Nat.totient 1 : ℝ))⁻¹ * ∑ v ∈ V 1, w v := by
    simpa [V, w] using (inner_ge_half (d := d) hne hR)
  exact hterm.trans (single_le_sum hnon h1)

end Goldbach.Progression
