import Goldbach.Linnik5SelbergAuxBasic

/-!
# 5S · Selberg's optimal Λ² weights (no GRH)

With `D = sieveSupport h z`, `H = H_h(z) = Σ_{n ∈ D} h(n)` and `T(d) = Σ_{n ∈ D, d ∣ n} h(n)`:

* `x_d = μ(d) T(d) / H` and `ξ_d = φ(d) x_d` on `D` (`ξ_d = μ(d)h(d)/(g(d)H) Σ h(k)`);
* `ξ_1 = 1`, and `|ξ_d| ≤ 1` by the injection `(n, a) ↦ a · n/d` into `D`;
* `1/φ([d₁,d₂]) = φ((d₁,d₂))/(φ(d₁)φ(d₂))` and `φ(m) = Σ_{l ∣ m} g(l)` diagonalize the form as
  `Σ_{l ∈ D} g(l) y_l²` with `y_l = Σ_{d ∈ D, l ∣ d} x_d = μ(l) h(l) / H` (divisor inversion);
* hence the form equals `Σ_l h(l)/H² = 1/H`.
-/

namespace Goldbach.Linnik5Sel

open Finset Linnik Linnik5
open scoped Classical ArithmeticFunction.Moebius

noncomputable section

/-- `T(d) = Σ_{n ∈ D, d ∣ n} h(n)`. -/
def multMass (h z d : ℕ) : ℝ := ∑ n ∈ sieveSupport h z, if d ∣ n then hWeight n else 0

/-- `x_d = μ(d) T(d) / H_h(z)`. -/
def xw (h z d : ℕ) : ℝ := (μ d : ℝ) * multMass h z d / sieveMass h z

/-- Selberg's weights `ξ_d = φ(d) x_d` on the support, zero elsewhere. -/
def selbergXi (h z d : ℕ) : ℝ :=
  if d ∈ sieveSupport h z then (d.totient : ℝ) * xw h z d else 0

/-- `g(l) = ∏_{p ∣ l} (p - 2) = 1/h(l)`. -/
def gP (l : ℕ) : ℝ := ∏ p ∈ l.primeFactors, ((p : ℝ) - 2)

lemma xi_one {h z : ℕ} (hz : 1 ≤ z) : selbergXi h z 1 = 1 := by
  have hH := sieveMass_pos (h := h) hz
  have hT : multMass h z 1 = sieveMass h z := by
    unfold multMass sieveMass
    exact sum_congr rfl fun n _ => if_pos (one_dvd n)
  unfold selbergXi xw
  rw [if_pos (one_mem_support hz), hT, ArithmeticFunction.moebius_apply_one]
  simp only [Nat.totient_one, Nat.cast_one, Int.cast_one, one_mul]
  exact div_self hH.ne'

lemma xi_support {h z : ℕ} : ∀ d, selbergXi h z d ≠ 0 → d ∈ sieveSupport h z := by
  intro d hd
  by_contra hmem
  exact hd (by unfold selbergXi; rw [if_neg hmem])

lemma multMass_nonneg (h z d : ℕ) : 0 ≤ multMass h z d := by
  unfold multMass
  refine sum_nonneg fun n _ => ?_
  split_ifs
  · exact hWeight_nonneg n
  · exact le_rfl

/-- The injection `(n, a) ↦ a · (n/d)` into the support gives `φ(d) T(d) ≤ H_h(z)`. -/
lemma totient_mul_multMass_le {h z d : ℕ} (hd : d ∈ sieveSupport h z) :
    (d.totient : ℝ) * multMass h z d ≤ sieveMass h z := by
  have hd0 : 0 < d := pos_of_mem hd
  have hdel : eligible d := eligible_of_mem hd
  have h1 : multMass h z d = ∑ n ∈ (sieveSupport h z).filter (d ∣ ·), hWeight n := by
    unfold multMass
    rw [sum_filter]
  have h2 : ∀ n ∈ (sieveSupport h z).filter (d ∣ ·), (d.totient : ℝ) * hWeight n =
      ∑ a ∈ d.divisors, hWeight (a * (n / d)) := by
    intro n hn
    obtain ⟨hnS, hdn⟩ := mem_filter.mp hn
    have hn_eq : d * (n / d) = n := Nat.mul_div_cancel' hdn
    have hsq : Squarefree (d * (n / d)) := by rw [hn_eq]; exact (eligible_of_mem hnS).2
    have hcop : Nat.Coprime d (n / d) := Nat.coprime_of_squarefree_mul hsq
    calc (d.totient : ℝ) * hWeight n = (d.totient : ℝ) * (hWeight d * hWeight (n / d)) := by
          rw [← hWeight_mul hcop, hn_eq]
      _ = ((d.totient : ℝ) * hWeight d) * hWeight (n / d) := by ring
      _ = (∑ a ∈ d.divisors, hWeight a) * hWeight (n / d) := by rw [totient_mul_hWeight hdel]
      _ = ∑ a ∈ d.divisors, hWeight (a * (n / d)) := by
          rw [sum_mul]
          refine sum_congr rfl fun a ha => ?_
          rw [hWeight_mul (Nat.Coprime.coprime_dvd_left (Nat.dvd_of_mem_divisors ha) hcop)]
  have h3 : (∑ n ∈ (sieveSupport h z).filter (d ∣ ·), ∑ a ∈ d.divisors, hWeight (a * (n / d))) =
      ∑ x ∈ ((sieveSupport h z).filter (d ∣ ·)) ×ˢ d.divisors, hWeight (x.2 * (x.1 / d)) :=
    (sum_product' ((sieveSupport h z).filter (d ∣ ·)) d.divisors
      (fun n a => hWeight (a * (n / d)))).symm
  have hinj : Set.InjOn (fun x : ℕ × ℕ => x.2 * (x.1 / d))
      ↑(((sieveSupport h z).filter (d ∣ ·)) ×ˢ d.divisors) := by
    rintro ⟨n, a⟩ hx ⟨n', a'⟩ hx' heq
    simp only [coe_product, Set.mem_prod, mem_coe, mem_filter, Nat.mem_divisors] at hx hx'
    simp only at heq
    obtain ⟨⟨hnS, hdn⟩, had, -⟩ := hx
    obtain ⟨⟨hnS', hdn'⟩, had', -⟩ := hx'
    have hsq : Squarefree (d * (n / d)) := by
      rw [Nat.mul_div_cancel' hdn]; exact (eligible_of_mem hnS).2
    have hsq' : Squarefree (d * (n' / d)) := by
      rw [Nat.mul_div_cancel' hdn']; exact (eligible_of_mem hnS').2
    have hcop : Nat.Coprime (n / d) d := (Nat.coprime_of_squarefree_mul hsq).symm
    have hcop' : Nat.Coprime (n' / d) d := (Nat.coprime_of_squarefree_mul hsq').symm
    have hga : Nat.gcd (a * (n / d)) d = a := by
      rw [Nat.Coprime.gcd_mul_right_cancel a hcop]
      exact Nat.gcd_eq_left had
    have hga' : Nat.gcd (a' * (n' / d)) d = a' := by
      rw [Nat.Coprime.gcd_mul_right_cancel a' hcop']
      exact Nat.gcd_eq_left had'
    have haa : a = a' := by rw [← hga, ← hga', heq]
    subst haa
    have ha0 : 0 < a := Nat.pos_of_dvd_of_pos had hd0
    have hk : n / d = n' / d := Nat.eq_of_mul_eq_mul_left ha0 heq
    have hnn : n = n' := by rw [← Nat.mul_div_cancel' hdn, ← Nat.mul_div_cancel' hdn', hk]
    rw [hnn]
  have himg : (((sieveSupport h z).filter (d ∣ ·)) ×ˢ d.divisors).image
      (fun x : ℕ × ℕ => x.2 * (x.1 / d)) ⊆ sieveSupport h z := by
    intro m hm
    obtain ⟨⟨n, a⟩, hx, rfl⟩ := mem_image.mp hm
    simp only [mem_product, mem_filter, Nat.mem_divisors] at hx
    obtain ⟨⟨hnS, hdn⟩, had, -⟩ := hx
    apply mem_support_of_dvd hnS
    calc a * (n / d) ∣ d * (n / d) := Nat.mul_dvd_mul_right had _
      _ = n := Nat.mul_div_cancel' hdn
  calc (d.totient : ℝ) * multMass h z d
      = ∑ x ∈ ((sieveSupport h z).filter (d ∣ ·)) ×ˢ d.divisors, hWeight (x.2 * (x.1 / d)) := by
        rw [h1, mul_sum, sum_congr rfl h2, h3]
    _ = ∑ m ∈ (((sieveSupport h z).filter (d ∣ ·)) ×ˢ d.divisors).image
          (fun x : ℕ × ℕ => x.2 * (x.1 / d)), hWeight m := (sum_image hinj).symm
    _ ≤ ∑ m ∈ sieveSupport h z, hWeight m :=
        sum_le_sum_of_subset_of_nonneg himg (fun m _ _ => hWeight_nonneg m)
    _ = sieveMass h z := rfl

lemma xi_abs_le {h z : ℕ} (hz : 1 ≤ z) : ∀ d, |selbergXi h z d| ≤ 1 := by
  intro d
  unfold selbergXi
  split_ifs with hd
  · have hH := sieveMass_pos (h := h) hz
    have hT := multMass_nonneg h z d
    have hφ : (0 : ℝ) ≤ d.totient := Nat.cast_nonneg _
    have hμ : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    have hle := totient_mul_multMass_le hd
    have key : |(d.totient : ℝ) * xw h z d| =
        (d.totient : ℝ) * |(μ d : ℝ)| * multMass h z d / sieveMass h z := by
      unfold xw
      rw [abs_mul, abs_div, abs_mul, abs_of_nonneg hφ, abs_of_nonneg hT, abs_of_pos hH]
      ring
    rw [key, div_le_one hH]
    calc (d.totient : ℝ) * |(μ d : ℝ)| * multMass h z d
        ≤ (d.totient : ℝ) * 1 * multMass h z d :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hμ hφ) hT
      _ = (d.totient : ℝ) * multMass h z d := by ring
      _ ≤ sieveMass h z := hle
  · simp

/-- `Σ_{d ∈ D, l ∣ d ∣ n} μ(d) = μ(l) [n = l]` for `n ∈ D`. -/
lemma inner_moebius {h z l n : ℕ} (hn : n ∈ sieveSupport h z) :
    ∑ d ∈ sieveSupport h z, (if l ∣ d ∧ d ∣ n then (μ d : ℝ) else 0) =
      if n = l then (μ l : ℝ) else 0 := by
  rw [← sum_filter, ← sum_moebius_multiples (eligible_of_mem hn).2]
  congr 1
  ext d
  simp only [mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨-, hld, hdn⟩
    exact ⟨⟨hdn, (pos_of_mem hn).ne'⟩, hld⟩
  · rintro ⟨⟨hdn, -⟩, hld⟩
    exact ⟨mem_support_of_dvd hn hdn, hld, hdn⟩

/-- Divisor inversion: `y_l = Σ_{d ∈ D, l ∣ d} x_d = μ(l) h(l) / H`. -/
lemma y_eq {h z l : ℕ} (hl : l ∈ sieveSupport h z) :
    ∑ d ∈ sieveSupport h z, (if l ∣ d then xw h z d else 0) =
      (μ l : ℝ) * hWeight l / sieveMass h z := by
  have step1 : ∀ d ∈ sieveSupport h z, (if l ∣ d then xw h z d else 0) =
      ∑ n ∈ sieveSupport h z, (if l ∣ d ∧ d ∣ n then (μ d : ℝ) else 0) *
        (hWeight n / sieveMass h z) := by
    intro d _
    unfold xw multMass
    by_cases hld : l ∣ d
    · rw [if_pos hld, mul_sum, sum_div]
      refine sum_congr rfl fun n _ => ?_
      by_cases hdn : d ∣ n
      · rw [if_pos hdn, if_pos ⟨hld, hdn⟩]
        ring
      · rw [if_neg hdn, if_neg (fun h' => hdn h'.2)]
        ring
    · rw [if_neg hld]
      symm
      exact sum_eq_zero fun n _ => by rw [if_neg (fun h' => hld h'.1), zero_mul]
  have step2 : ∀ n ∈ sieveSupport h z,
      (∑ d ∈ sieveSupport h z, (if l ∣ d ∧ d ∣ n then (μ d : ℝ) else 0)) *
        (hWeight n / sieveMass h z) =
      if n = l then (μ l : ℝ) * (hWeight l / sieveMass h z) else 0 := by
    intro n hn
    rw [inner_moebius hn]
    split_ifs with hnl
    · rw [hnl]
    · rw [zero_mul]
  rw [sum_congr rfl step1, sum_comm]
  simp_rw [← sum_mul]
  rw [sum_congr rfl step2,
    sum_eq_single l (fun n _ hnl => if_neg hnl) (fun hl' => absurd hl hl'), if_pos rfl]
  ring

/-- The pair term in diagonal form. -/
lemma pair_eq {h z d₁ d₂ : ℕ} (hd₁ : d₁ ∈ sieveSupport h z) (hd₂ : d₂ ∈ sieveSupport h z) :
    selbergXi h z d₁ * selbergXi h z d₂ / ((Nat.lcm d₁ d₂).totient : ℝ) =
      ∑ l ∈ sieveSupport h z, (if l ∣ d₁ then xw h z d₁ else 0) *
        (if l ∣ d₂ then xw h z d₂ else 0) * gP l := by
  have hg : (Nat.gcd d₁ d₂).divisors =
      (sieveSupport h z).filter (fun l => l ∣ d₁ ∧ l ∣ d₂) := by
    ext l
    simp only [Nat.mem_divisors, mem_filter, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, -⟩
      exact ⟨mem_support_of_dvd hd₁ h1, h1, h2⟩
    · rintro ⟨-, h1, h2⟩
      exact ⟨⟨h1, h2⟩, (Nat.gcd_pos_of_pos_left _ (pos_of_mem hd₁)).ne'⟩
  have hsq : Squarefree (Nat.gcd d₁ d₂) :=
    Squarefree.squarefree_of_dvd (Nat.gcd_dvd_left _ _) (eligible_of_mem hd₁).2
  have hφl : (0 : ℝ) < ((Nat.lcm d₁ d₂).totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr
      (Nat.pos_of_ne_zero (Nat.lcm_ne_zero (pos_of_mem hd₁).ne' (pos_of_mem hd₂).ne'))
  have hlg := totient_lcm_mul_gcd d₁ d₂
  have lhs : selbergXi h z d₁ * selbergXi h z d₂ / ((Nat.lcm d₁ d₂).totient : ℝ) =
      ((Nat.gcd d₁ d₂).totient : ℝ) * (xw h z d₁ * xw h z d₂) := by
    unfold selbergXi
    rw [if_pos hd₁, if_pos hd₂, div_eq_iff hφl.ne']
    calc (d₁.totient : ℝ) * xw h z d₁ * ((d₂.totient : ℝ) * xw h z d₂)
        = ((d₁.totient : ℝ) * (d₂.totient : ℝ)) * (xw h z d₁ * xw h z d₂) := by ring
      _ = (((Nat.lcm d₁ d₂).totient : ℝ) * ((Nat.gcd d₁ d₂).totient : ℝ)) *
          (xw h z d₁ * xw h z d₂) := by rw [hlg]
      _ = _ := by ring
  rw [lhs, totient_eq_sum_divisors hsq, hg, sum_filter, sum_mul]
  refine sum_congr rfl fun l _ => ?_
  unfold gP
  by_cases h1 : l ∣ d₁
  · by_cases h2 : l ∣ d₂
    · rw [if_pos ⟨h1, h2⟩, if_pos h1, if_pos h2]
      ring
    · rw [if_neg (fun h' => h2 h'.2), if_neg h2]
      ring
  · rw [if_neg (fun h' => h1 h'.1), if_neg h1]
    ring

/-- Selberg's identity: the main form of the optimal weights is `1 / H_h(z)`. -/
lemma form_eq {h z : ℕ} (hz : 1 ≤ z) :
    selbergForm h z (selbergXi h z) = 1 / sieveMass h z := by
  have hH : 0 < sieveMass h z := sieveMass_pos hz
  unfold selbergForm
  rw [sum_congr rfl fun d₁ hd₁ => sum_congr rfl fun d₂ hd₂ => pair_eq hd₁ hd₂]
  calc ∑ d₁ ∈ sieveSupport h z, ∑ d₂ ∈ sieveSupport h z, ∑ l ∈ sieveSupport h z,
        (if l ∣ d₁ then xw h z d₁ else 0) * (if l ∣ d₂ then xw h z d₂ else 0) * gP l
      = ∑ d₁ ∈ sieveSupport h z, ∑ l ∈ sieveSupport h z, ∑ d₂ ∈ sieveSupport h z,
        (if l ∣ d₁ then xw h z d₁ else 0) * (if l ∣ d₂ then xw h z d₂ else 0) * gP l :=
        sum_congr rfl fun d₁ _ => sum_comm
    _ = ∑ l ∈ sieveSupport h z, ∑ d₁ ∈ sieveSupport h z, ∑ d₂ ∈ sieveSupport h z,
        (if l ∣ d₁ then xw h z d₁ else 0) * (if l ∣ d₂ then xw h z d₂ else 0) * gP l :=
        sum_comm
    _ = ∑ l ∈ sieveSupport h z,
        gP l * (∑ d ∈ sieveSupport h z, (if l ∣ d then xw h z d else 0)) ^ 2 := by
        refine sum_congr rfl fun l _ => ?_
        rw [sq, sum_mul_sum, mul_sum]
        refine sum_congr rfl fun d₁ _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun d₂ _ => ?_
        ring
    _ = ∑ l ∈ sieveSupport h z, gP l * ((μ l : ℝ) * hWeight l / sieveMass h z) ^ 2 :=
        sum_congr rfl fun l hl => by rw [y_eq hl]
    _ = ∑ l ∈ sieveSupport h z, hWeight l / sieveMass h z ^ 2 := by
        refine sum_congr rfl fun l hl => ?_
        have hμ2 : ((μ l : ℝ)) ^ 2 = 1 := by
          exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree
            (eligible_of_mem hl).2
        have hgh : gP l * hWeight l = 1 := gProd_mul_hWeight (eligible_of_mem hl)
        calc gP l * ((μ l : ℝ) * hWeight l / sieveMass h z) ^ 2
            = ((μ l : ℝ) ^ 2) * (gP l * hWeight l) * hWeight l / sieveMass h z ^ 2 := by ring
          _ = hWeight l / sieveMass h z ^ 2 := by rw [hμ2, hgh]; ring
    _ = 1 / sieveMass h z := by
        rw [← sum_div, show (∑ l ∈ sieveSupport h z, hWeight l) = sieveMass h z from rfl, sq]
        field_simp

end

end Goldbach.Linnik5Sel

namespace Goldbach

open Linnik5

/-- 5S · Selberg's Λ² weights: normalized, supported on the sifting moduli, bounded by one,
with main quadratic form exactly `1 / H_h(z)`. -/
theorem lk5_selberg_weights_of : lk5_selberg_weights := by
  intro h z _ hz
  exact ⟨Linnik5Sel.selbergXi h z, Linnik5Sel.xi_one hz, Linnik5Sel.xi_support,
    Linnik5Sel.xi_abs_le hz, (Linnik5Sel.form_eq hz).le⟩

end Goldbach
