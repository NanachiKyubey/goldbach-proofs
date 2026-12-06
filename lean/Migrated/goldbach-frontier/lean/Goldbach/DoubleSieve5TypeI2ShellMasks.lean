import Goldbach.DoubleSieve5Poisson
import Goldbach.ModelCountAux2

namespace Goldbach.DoubleSieve5TypeI2Shell

open Finset DS5Plan DoubleSieve5Poisson
open scoped Classical

noncomputable section

abbrev DivisorTriple := ℕ × ℕ × ℕ

def divisorTriples (q : ℕ) : Finset DivisorTriple :=
  q.divisors ×ˢ (q.divisors ×ˢ q.divisors)

def tripleProduct (d : DivisorTriple) : ℕ := d.1 * d.2.1 * d.2.2

def quotientMask (q : ℕ) (d : DivisorTriple) : DivisorTriple :=
  (q / d.1, q / d.2.1, q / d.2.2)

def exactBox (X : ℕ) (b : TwoSmoothBox) (q : ℕ) (d : DivisorTriple) : ℝ → ℂ :=
  maskedBox X b d (quotientMask q d)

theorem mem_divisorTriples {q : ℕ} [NeZero q] {d : DivisorTriple} :
    d ∈ divisorTriples q ↔ d.1 ∣ q ∧ d.2.1 ∣ q ∧ d.2.2 ∣ q := by
  simp [divisorTriples, NeZero.ne q]

theorem card_divisorTriples (q : ℕ) :
    (divisorTriples q).card = q.divisors.card ^ 3 := by
  simp only [divisorTriples, card_product]
  ring

theorem gcd_eq_iff_divided_coprime {q n d : ℕ} [NeZero q] (hdq : d ∣ q) :
    n.gcd q = d ↔ d ∣ n ∧ (n / d).Coprime (q / d) := by
  constructor
  · rintro rfl
    exact ⟨Nat.gcd_dvd_left _ _, ds5_exact_gcd_coprime rfl⟩
  · rintro ⟨hdn, hcop⟩
    calc
      n.gcd q = (d * (n / d)).gcd (d * (q / d)) := by
        rw [Nat.mul_div_cancel_left' hdn, Nat.mul_div_cancel_left' hdq]
      _ = d := by rw [Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]

theorem sum_exact_gcd {q : ℕ} [NeZero q] (n u v : ℕ) (z : ℂ) :
    (∑ d ∈ divisorTriples q,
      if n.gcd q = d.1 ∧ u.gcd q = d.2.1 ∧ v.gcd q = d.2.2 then z else 0) = z := by
  let d : DivisorTriple := (n.gcd q, u.gcd q, v.gcd q)
  have hd : d ∈ divisorTriples q :=
    mem_divisorTriples.mpr ⟨Nat.gcd_dvd_right .., Nat.gcd_dvd_right .., Nat.gcd_dvd_right ..⟩
  rw [sum_eq_single_of_mem d hd]
  · simp [d]
  · rintro ⟨i, j, k⟩ _ h
    apply if_neg
    rintro ⟨rfl, rfl, rfl⟩
    exact h rfl

theorem boxSum_eq_sum_exact (X : ℕ) (b : TwoSmoothBox) (q : ℕ) [NeZero q] (α : ℝ) :
    boxSum X b α = ∑ d ∈ divisorTriples q, exactBox X b q d α := by
  unfold exactBox maskedBox boxSum boxSumWith
  simp only [quotientMask, and_true]
  rw [sum_comm (s := divisorTriples q) (t := dyad X b.short)]
  refine sum_congr rfl fun n _ => ?_
  rw [sum_comm (s := divisorTriples q) (t := dyad X b.left)]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm (s := divisorTriples q) (t := dyad X b.right)]
  refine sum_congr rfl fun v _ => ?_
  let P₀ := (n : ℝ) ∈ b.nCut ∧ (u : ℝ) ∈ b.vCut ∧ (v : ℝ) ∈ b.wCut ∧
    ((n * u * v : ℕ) : ℝ) ∈ b.productCut ∧ n * u * v ≤ Y X
  let z := b.c n * smooth b.leftLog u * smooth b.rightLog v * e ((n * u * v : ℕ) * α)
  change (if P₀ then z else 0) = _
  by_cases h : P₀
  · rw [if_pos h, ← sum_exact_gcd (q := q) n u v z]
    refine sum_congr rfl fun d hd => ?_
    obtain ⟨h₀, h₁, h₂⟩ := mem_divisorTriples.mp hd
    have hcut := h.2.2.2.1
    simp only [Nat.cast_mul] at hcut
    simp [P₀, z, and_assoc, h, hcut, gcd_eq_iff_divided_coprime h₀, gcd_eq_iff_divided_coprime h₁,
      gcd_eq_iff_divided_coprime h₂, and_left_comm]
  · rw [if_neg h]
    symm
    apply sum_eq_zero
    intro d _
    exact if_neg (fun hh => h ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1, hh.2.2.2.2.1⟩)

/-- Factor the divided variable after increasing its prescribed divisor. -/
theorem divided_factor {d f n : ℕ} (hd : 0 < d) (hdf : d ∣ f) (hfn : f ∣ n) :
    n / d = (f / d) * (n / f) := by
  calc
    _ = (f * (n / f)) / d := by rw [Nat.mul_div_cancel_left' hfn]
    _ = (d * (f / d) * (n / f)) / d := by rw [Nat.mul_div_cancel_left' hdf]
    _ = _ := by rw [mul_assoc, Nat.mul_div_cancel_left _ hd]

/-- Intersect a prescribed divisor and coprimality mask with an exact gcd stratum. -/
theorem refine_mask {q n d v t : ℕ} [NeZero q] (ht : t ∣ q) (hd : d ∣ q) :
    let f := d.lcm t
    (d ∣ n ∧ (n / d).Coprime v ∧ n.gcd q = t) ↔
      f ∣ n ∧ (f / d).Coprime v ∧ (f / t).Coprime (q / t) ∧
        (n / f).Coprime v ∧ (n / f).Coprime (q / t) := by
  let f := d.lcm t
  have hdf : d ∣ f := Nat.dvd_lcm_left _ _
  have htf : t ∣ f := Nat.dvd_lcm_right _ _
  have hdp := Nat.pos_of_dvd_of_pos hd (NeZero.pos q)
  have htp := Nat.pos_of_dvd_of_pos ht (NeZero.pos q)
  change (d ∣ n ∧ (n / d).Coprime v ∧ n.gcd q = t) ↔
    f ∣ n ∧ (f / d).Coprime v ∧ (f / t).Coprime (q / t) ∧
      (n / f).Coprime v ∧ (n / f).Coprime (q / t)
  rw [gcd_eq_iff_divided_coprime ht]
  constructor
  · rintro ⟨hdn, hdv, htn, htq⟩
    have hfn : f ∣ n := Nat.lcm_dvd hdn htn
    rw [divided_factor hdp hdf hfn, Nat.coprime_mul_iff_left] at hdv
    rw [divided_factor htp htf hfn, Nat.coprime_mul_iff_left] at htq
    exact ⟨hfn, hdv.1, htq.1, hdv.2, htq.2⟩
  · rintro ⟨hfn, hdv, htq, hdv', htq'⟩
    refine ⟨hdf.trans hfn, ?_, htf.trans hfn, ?_⟩
    · rw [divided_factor hdp hdf hfn]; exact hdv.mul_left hdv'
    · rw [divided_factor htp htf hfn]; exact htq.mul_left htq'

/-- Möbius expansion of the coprimality mask on one divided smooth coordinate. -/
theorem sum_smooth_mask {d n z : ℕ} (hd : d ∣ n) (hz : z ≠ 0) :
    (∑ t ∈ z.divisors, if d * t ∣ n then (srMu t : ℂ) else 0) =
      if (n / d).Coprime z then 1 else 0 := by
  have hg : (n / d).gcd z ≠ 0 := (Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hz)).ne'
  have hset : z.divisors.filter (fun t => d * t ∣ n) = ((n / d).gcd z).divisors := by
    ext t
    rw [mem_filter, Nat.mem_divisors, Nat.mem_divisors, ← Nat.dvd_div_iff_mul_dvd hd]
    simp [hz, hg, Nat.dvd_gcd_iff, and_comm]
  have hμ := congrArg (fun x : ℝ => (x : ℂ)) (ModelCount.sum_moebius_divisors_real ((n / d).gcd z))
  rw [← sum_filter, hset]
  rw [Complex.ofReal_sum] at hμ
  change _ = if (n / d).gcd z = 1 then 1 else 0
  simpa [srMu, apply_ite] using hμ

end

end Goldbach.DoubleSieve5TypeI2Shell
