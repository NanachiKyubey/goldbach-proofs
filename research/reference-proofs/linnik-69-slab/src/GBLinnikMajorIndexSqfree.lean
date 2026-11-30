import LinnikMajorIndex
import Mathlib.Data.Nat.Squarefree

namespace LinnikMajorIndex

lemma twin_involution {r : ℚ} (h : 0≤r ∧ r<1) : twin (twin r)=r := by
  unfold twin
  by_cases hr : r < 1/2
  · rw [if_pos hr, if_neg (by linarith [h.1] : ¬r+1/2<1/2)]
    ring
  · rw [if_neg hr, if_pos (by linarith [h.2] : r-1/2<1/2)]
    ring

private theorem num_natCast {r : ℚ} (h : 0≤r) :
    (r.num.natAbs : ℤ)=r.num :=
  Int.natAbs_of_nonneg (Rat.num_nonneg.mpr h)

theorem exists_base_index {Q : ℕ} {r : ℚ} (h : 0≤r ∧ r<1) (hodd : Odd r.den)
    (hQ : r.den≤Q) (b : Bool) :
    ∃ i ∈ indices Q, i.2=b ∧ base i.1=r := by
  let a := r.num.natAbs
  let q := r.den
  have he : base (q,a)=r := by
    unfold base a q
    rw [← Rat.intCast_natCast, num_natCast h.1, Rat.num_div_den]
  have ha : a<q := by
    have hpr : (0:ℚ)<q := by exact_mod_cast r.pos
    have he' : (a:ℚ)/(q:ℚ) < 1 := by rw [← he] at h; exact h.2
    exact_mod_cast (div_lt_one hpr).mp he'
  exact ⟨((q,a),b),mem_indices.mpr ⟨hQ,hodd,ha,r.reduced⟩,rfl,he⟩

private lemma twin_den_dvd_half {r : ℚ} (hR : 0≤r) {d : ℕ}
    (hd : Odd d) (he : r.den=2*d) : (twin r).den ∣ d := by
  have hd₀ : 0<(d:ℚ) := by exact_mod_cast hd.pos
  have hn : ¬ (2:ℕ) ∣ r.num.natAbs := by
    intro h
    exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) h
      (he ▸ (dvd_mul_right 2 d)) r.reduced
  have ha : Odd r.num.natAbs := (Nat.not_even_iff_odd).mp (fun h => hn (even_iff_two_dvd.mp h))
  obtain ⟨a,hA⟩ := ha
  obtain ⟨b,hB⟩ := hd
  have hNum : r.num=2*(a:ℤ)+1 := by
    rw [←num_natCast hR,hA]
    push_cast
    ring
  have hD : (d:ℤ)=2*(b:ℤ)+1 := by rw [hB]; push_cast; ring
  have hrepr (m : ℤ) (hm : twin r=((m:ℤ):ℚ)/(d:ℚ)) : (twin r).den ∣ d := by
    rw [hm]
    have hh := Rat.den_dvd m (d:ℤ)
    rw [Rat.divInt_eq_div] at hh
    exact_mod_cast hh
  by_cases hr : r < 1/2
  · apply hrepr ((a:ℤ)+(b:ℤ)+1)
    unfold twin
    rw [if_pos hr]
    nth_rw 1 [← Rat.num_div_den r]
    rw [he,hNum]
    push_cast
    have hc : (d:ℚ)=2*(b:ℚ)+1 := by exact_mod_cast hD
    field_simp
    linarith [hc]
  · apply hrepr ((a:ℤ)-(b:ℤ))
    unfold twin
    rw [if_neg hr]
    nth_rw 1 [← Rat.num_div_den r]
    rw [he,hNum]
    push_cast
    have hc : (d:ℚ)=2*(b:ℚ)+1 := by exact_mod_cast hD
    field_simp
    linarith [hc]

/-- All squarefree denominators at most Q are represented among the odd
major fractions and their half-period twins. -/
theorem sqfree_center_exists {Q : ℕ} {r : ℚ} (h : 0≤r ∧ r<1)
    (hs : Squarefree r.den) (hQ : r.den≤Q) :
    ∃ i ∈ indices Q, center i = r := by
  by_cases hOdd : Odd r.den
  · obtain ⟨i,hi,hb,he⟩ := exists_base_index h hOdd hQ false
    exact ⟨i,hi,by simp [center,hb,he]⟩
  · have hEven := Nat.not_odd_iff_even.mp hOdd
    obtain ⟨d,hd⟩ := even_iff_two_dvd.mp hEven
    have hdo : Odd d := by
      apply Nat.not_even_iff_odd.mp
      intro he
      have hh : 2^2 ∣ r.den := by
        rw [hd,pow_two]
        exact mul_dvd_mul_left 2 (even_iff_two_dvd.mp he)
      exact Nat.squarefree_iff_prime_squarefree.mp hs 2 Nat.prime_two hh
    have hdiv := twin_den_dvd_half h.1 hdo hd
    have hq := (Nat.le_of_dvd hdo.pos hdiv).trans
      ((show d≤r.den by rw [hd]; omega).trans hQ)
    have hodd' : Odd (twin r).den := by
      apply Nat.not_even_iff_odd.mp
      intro he
      exact (Nat.not_even_iff_odd.mpr hdo) (even_iff_two_dvd.mpr
        ((even_iff_two_dvd.mp he).trans hdiv))
    obtain ⟨i,hi,hb,he⟩ := exists_base_index (twin_bounds h) hodd' hq true
    exact ⟨i,hi,by simpa [center,hb,he] using twin_involution h⟩

#print axioms sqfree_center_exists
end LinnikMajorIndex
