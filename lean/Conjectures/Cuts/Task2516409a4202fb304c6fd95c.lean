import Conjectures.Goldbach.ArcMajorFloor
import Conjectures.Goldbach.DeepThreeQuartersExceptionalZeroCriterion

open Finset Filter MeasureTheory GoldbachMajorArc
open scoped Topology

namespace DyadicMixedMajor
noncomputable section

def central (n : ℕ) : Finset ℕ :=
  (range (n+1)).filter (fun p => n ≤ 3*p ∧ 3*p ≤ 2*n)

theorem central_eq_Icc (n : ℕ) :
    central n = Icc ((n+2)/3) ((2*n)/3) := by
  ext p
  simp only [central, mem_filter, mem_range, mem_Icc]
  omega

theorem central_card_ge (n : ℕ) (hn : 12 ≤ n) :
    (n : ℝ)/4 ≤ (central n).card := by
  rw [central_eq_Icc, Nat.card_Icc]
  have hm : n ≤ 4 * ((2*n)/3 + 1 - (n+2)/3) := by omega
  have hm' : (n : ℝ) ≤ 4 * (((2*n)/3 + 1 - (n+2)/3 : ℕ) : ℝ) := by exact_mod_cast hm
  linarith

def finiteKernel (s : Finset ℕ) (t : ℝ) : ℂ :=
  ∑ j ∈ s, phase ((j : ℝ)*t)

def mixedKernel (n : ℕ) (s : Finset ℕ) (t : ℝ) : ℂ :=
  finiteKernel s t * kernel n t * phase (-(n : ℝ)*t)

theorem phase_add' (x y : ℝ) : phase (x+y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

theorem integral_phase_one (u : ℝ) (m : ℤ) :
    (∫ t in u..u+1, phase ((m : ℝ)*t)) = if m = 0 then (1 : ℂ) else 0 := by
  by_cases hm : m = 0
  · simp [hm, phase, intervalIntegral.integral_const]
  · let c : ℂ := (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)
    have hc : c ≠ 0 := by
      dsimp [c]
      exact mul_ne_zero (by exact_mod_cast hm)
        (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
    have hfun : (fun t : ℝ => phase ((m : ℝ)*t)) = fun t : ℝ => Complex.exp (c*t) := by
      funext t
      unfold phase
      congr 1
      dsimp only [c]
      push_cast
      ring
    rw [hfun, integral_exp_mul_complex hc, ite_eq_right hm]
    have hexp : Complex.exp (c * ↑(u+1)) = Complex.exp (c * (u : ℂ)) := by
      push_cast
      rw [mul_add, mul_one, Complex.exp_add, show Complex.exp c = 1 from
        Complex.exp_int_mul_two_pi_mul_I m, mul_one]
    rw [hexp, sub_self, zero_div]

theorem integral_mixedKernel_one (u : ℝ) (n : ℕ) (s : Finset ℕ)
    (hs : s ⊆ range (n+1)) :
    (∫ t in u..u+1, mixedKernel n s t) = (s.card : ℂ) := by
  have hExp (t : ℝ) :
    mixedKernel n s t = ∑ a ∈ s, ∑ b ∈ range (n+1),
      phase (((a:ℤ)+b-n : ℤ) * t) := by
    unfold mixedKernel finiteKernel kernel
    rw [sum_mul, sum_mul]
    apply sum_congr rfl
    intro a _
    rw [mul_sum, sum_mul]
    apply sum_congr rfl
    intro b _
    rw [← phase_add', ← phase_add']
    congr 1
    push_cast
    ring
  simp_rw [hExp]
  have hi (a b : ℕ) : IntervalIntegrable
      (fun t : ℝ => phase (((a:ℤ)+b-n : ℤ) * t)) volume u (u+1) := by
    apply Continuous.intervalIntegrable
    unfold phase
    fun_prop
  rw [intervalIntegral.integral_finsetSum (fun a _ =>
    ⟨integrable_finsetSum _ (fun b _ => (hi a b).1), integrable_finsetSum _ (fun b _ => (hi a b).2)⟩)]
  calc
    _ = ∑ a ∈ s, ∑ b ∈ range (n+1), if (a:ℤ)+b-n = 0 then (1:ℂ) else 0 := by
      apply sum_congr rfl
      intro a _
      rw [intervalIntegral.integral_finsetSum (fun b _ => hi a b)]
      exact sum_congr rfl fun b _ => integral_phase_one u ((a:ℤ)+b-n)
    _ = _ := by
      have hone (a : ℕ) (ha : a ∈ s) :
          (∑ b ∈ range (n+1), if (a:ℤ)+b-n = 0 then (1:ℂ) else 0) = 1 := by
        have hle : a ≤ n := Nat.lt_succ_iff.mp (mem_range.mp (hs ha))
        rw [sum_eq_single_of_mem (n-a) (mem_range.mpr (by omega))]
        · simp [show (a:ℤ)+(n-a : ℕ)-n = 0 by omega]
        · intro b _ hneq
          simp [show (a:ℤ)+b-n ≠ 0 by omega]
      rw [sum_congr rfl hone]
      simp


/-- Separation of reduced rational arcs, using the spacing argument of wzhxzkk,
goldbach-proofs PR 153 (93d33090fdfc93fb272dde08cb463f3bff3c64ce). -/
private theorem cross_eq_of_overlap {n q r a b : ℕ} {t : ℝ} (hn : 2 * (cutoff n)^2 < n)
    (hq : q ∈ Icc 1 (cutoff n)) (hr : r ∈ Icc 1 (cutoff n))
    (ha : t ∈ window n q a) (hb : t ∈ window n r b) : a*r=b*q := by
  obtain ⟨hq₁,hqQ⟩ := mem_Icc.mp hq
  obtain ⟨hr₁,hrQ⟩ := mem_Icc.mp hr
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq₁
  have hrr : 0 < (r : ℝ) := by exact_mod_cast hr₁
  have hnr : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let Q := cutoff n
  have hsmall : Q * r + Q * q < n := by nlinarith only [hn, Nat.mul_le_mul_left Q hrQ, Nat.mul_le_mul_left Q hqQ]
  have hradii : (Q : ℝ) / (q*n) + Q/(r*n) < 1/(q*r) := calc
    _ = ((Q : ℝ)*r+Q*q)/(q*r*n) := by field_simp
    _ < (n : ℝ)/(q*r*n) := (div_lt_div_iff_of_pos_right (by positivity)).mpr (by exact_mod_cast hsmall)
    _ = _ := by field_simp
  by_contra hne
  have hsep : 1 / ((q : ℝ)*r) ≤ |(a : ℝ)/q - b/r| := by
    rw [show (a:ℝ)/q - b/r = (a*r-b*q)/(q*r) by field_simp, abs_div, abs_of_pos (mul_pos hqr hrr)]
    apply (div_le_div_iff_of_pos_right (mul_pos hqr hrr)).mpr
    rcases lt_or_gt_of_ne hne with hab | hba
    · have hgap : (a:ℝ)*r + 1 ≤ b*q := by exact_mod_cast Nat.succ_le_of_lt hab
      linarith [neg_le_abs ((a:ℝ)*r - b*q)]
    · have hgap : (b:ℝ)*q + 1 ≤ a*r := by exact_mod_cast Nat.succ_le_of_lt hba
      linarith [le_abs_self ((a:ℝ)*r - b*q)]
  have ht := abs_sub_le ((a:ℝ)/q) t ((b:ℝ)/r)
  rw [abs_sub_comm ((a:ℝ)/q) t] at ht
  have h₁ := (mem_window n q a t).mp ha
  have h₂ := (mem_window n r b t).mp hb
  change |t-(a:ℝ)/q| ≤ (Q:ℝ)/(q*n) at h₁
  change |t-(b:ℝ)/r| ≤ (Q:ℝ)/(r*n) at h₂
  linarith

private theorem center_unique {n q r a b : ℕ} {t : ℝ} (hn : 2*(cutoff n)^2<n)
    (hq : q ∈ Icc 1 (cutoff n)) (hr : r ∈ Icc 1 (cutoff n))
    (ha : a ∈ numerators q) (hb : b ∈ numerators r)
    (hta : t ∈ window n q a) (htb : t ∈ window n r b) : q=r ∧ a=b := by
  have he := cross_eq_of_overlap hn hq hr hta htb
  have hc := (mem_filter.mp ha).2
  have hc' := (mem_filter.mp hb).2
  have hqr : q ∣ r := hc.symm.dvd_of_dvd_mul_left (he ▸ dvd_mul_left q b)
  have hrq : r ∣ q := hc'.symm.dvd_of_dvd_mul_left (he.symm ▸ dvd_mul_left r a)
  obtain rfl := Nat.dvd_antisymm hqr hrq
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_right (mem_Icc.mp hq).1 he⟩

theorem mixed_arc_indicator_sum {n : ℕ} (hn : 2*(cutoff n)^2<n) (F : ℝ → ℂ) (t : ℝ) :
    (arcs n).indicator F t =
    ∑ q ∈ Icc 1 (cutoff n), ∑ a ∈ numerators q, (window n q a).indicator F t := by
  classical
  by_cases ht : t ∈ arcs n
  · rw [Set.indicator_of_mem ht]
    obtain ⟨q,a,hq₁,hqQ,ha,hc,habs⟩ := ht
    have hq := mem_Icc.mpr ⟨hq₁,hqQ⟩
    have ha' : a ∈ numerators q := mem_filter.mpr ⟨mem_range.mpr (by omega),hc⟩
    have hw := (mem_window n q a t).mpr habs
    symm
    calc
      _ = ∑ b ∈ numerators q, (window n q b).indicator F t := by
        apply sum_eq_single_of_mem q hq
        intro r hr hrq
        exact sum_eq_zero fun b hb => Set.indicator_of_notMem (fun ht' => hrq (center_unique hn hr hq hb ha' ht' hw).1) _
      _ = (window n q a).indicator F t := by
        exact sum_eq_single_of_mem a ha' fun b hb hba =>
          Set.indicator_of_notMem (fun ht' => hba (center_unique hn hq hq hb ha' ht' hw).2) _
      _ = _ := Set.indicator_of_mem hw _
  · rw [Set.indicator_of_notMem ht]
    symm
    apply sum_eq_zero
    intro q hq
    apply sum_eq_zero
    intro a ha
    exact Set.indicator_of_notMem (fun hw => ht ⟨q,a,(mem_Icc.mp hq).1,(mem_Icc.mp hq).2,
      Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp ha).1),(mem_filter.mp ha).2,(mem_window n q a t).mp hw⟩) _

theorem mixed_major_split {n : ℕ} (hn : 2*(cutoff n)^2<n)
    (F : ℝ → ℂ) (hcont : Continuous F) :
    (∫ t in (0:ℝ)..1, (arcs n).indicator F t) =
      ∑ q ∈ Icc 1 (cutoff n), ∑ a ∈ numerators q,
        ∫ β in leftEnd n q a..rightEnd n q a, F (center q a + β) := by
  have hInt (q a : ℕ) : IntervalIntegrable ((window n q a).indicator F) volume 0 1 :=
    ⟨(hcont.intervalIntegrable 0 1).1.indicator measurableSet_Icc,
      (hcont.intervalIntegrable 0 1).2.indicator measurableSet_Icc⟩
  simp_rw [mixed_arc_indicator_sum hn F]
  rw [intervalIntegral.integral_finsetSum]
  · apply sum_congr rfl
    intro q hq
    rw [intervalIntegral.integral_finsetSum (fun a _ => hInt q a)]
    exact sum_congr rfl fun a ha => indicator_clipped (mem_Icc.mp hq).1
      (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp ha).1)) _
  · intro q _
    exact ⟨integrable_finsetSum _ (fun a _ => (hInt q a).1),
      integrable_finsetSum _ (fun a _ => (hInt q a).2)⟩


def finitePrime (s : Finset ℕ) (t : ℝ) : ℂ :=
  ∑ j ∈ s, (primeWeight j : ℂ) * phase ((j : ℝ)*t)

def mixedActual (n : ℕ) (t : ℝ) : ℂ :=
  finitePrime (central n) t * primeSum n t * phase (-(n : ℝ)*t)

def mixedModel (n q a : ℕ) (β : ℝ) : ℂ :=
  unitMean q a ^ 2 * phase (-(n : ℝ)*center q a) * mixedKernel n (central n) β

theorem norm_phase' (x : ℝ) : ‖phase x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem continuous_mixedActual (n : ℕ) : Continuous (mixedActual n) := by
  unfold mixedActual finitePrime primeSum phase
  fun_prop

theorem continuous_mixedModel (n q a : ℕ) : Continuous (mixedModel n q a) := by
  unfold mixedModel mixedKernel finiteKernel kernel phase
  fun_prop

theorem central_prefix_difference {M : Type*} [AddCommGroup M]
    (n : ℕ) (hn : 2 ≤ n) (f : ℕ → M) :
    ∑ j ∈ central n, f j =
      (∑ j ∈ range (2*n/3+1), f j) - ∑ j ∈ range ((n+2)/3-1+1), f j := by
  have hLo : 1 ≤ (n+2)/3 := by omega
  have hHi : (n+2)/3 ≤ 2*n/3+1 := by omega
  rw [central_eq_Icc, Nat.sub_add_cancel hLo]
  rw [← Ico_add_one_right_eq_Icc, ← sum_range_add_sum_Ico _ hHi, add_sub_cancel_left]

theorem prefix_mono {m n : ℕ} (hm : m ≤ n) (r : ℝ) (A : ℂ) :
    prefixError m r A ≤ prefixError n r A := by
  unfold prefixError
  apply sup'_le
  intro j hj
  apply le_sup' (fun k => ‖∑ l ∈ range k, centerErrorTerm r A l‖)
  exact mem_range.mpr (by have := mem_range.mp hj; omega)

theorem norm_unitMean' {q : ℕ} (hq : 0 < q) (a : ℕ) : ‖unitMean q a‖ ≤ 1 := by
  have hφ : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  unfold unitMean
  rw [norm_div, Complex.norm_natCast, div_le_one hφ]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_phase', sum_const, nsmul_eq_mul, mul_one, Nat.cast_le]
  rw [Nat.totient_eq_card_coprime]
  have h : (range q).filter (fun r => r.Coprime q) =
      (range q).filter (fun r => q.Coprime r) := by
    ext j
    simp [Nat.coprime_comm]
  rw [h]

theorem mixed_point_error {n q : ℕ} (hn : 2 ≤ n) (hq : 0 < q) (a : ℕ)
    (β : ℝ) (hL : 1 ≤ Real.log n) :
    ‖mixedActual n (center q a+β) - mixedModel n q a β‖ ≤
      6 * (n : ℝ) * Real.log n *
      (prefixError n (center q a) (unitMean q a) * (1 + 2*Real.pi*(n : ℝ)*|β|)) := by
  let r := center q a
  let A := unitMean q a
  let c := finitePrime (central n) (r+β)
  let C := A * finiteKernel (central n) β
  let s := primeSum n (r+β)
  let S := A * kernel n β
  let E := prefixError n r A * (1 + 2*Real.pi*(n : ℝ)*|β|)
  have hE0 : 0 ≤ E := (norm_nonneg _).trans (shifted_sum_error n r β A)
  have hs : ‖s-S‖ ≤ E := shifted_sum_error n r β A
  have hshort : ‖c-C‖ ≤ 2*E := by
    let hi := 2*n/3
    let lo := (n+2)/3-1
    have hhi : hi ≤ n := by dsimp [hi]; omega
    have hlo : lo ≤ n := by dsimp [lo]; omega
    have hp (m : ℕ) (hm : m ≤ n) :
        ‖primeSum m (r+β) - A * kernel m β‖ ≤ E := by
      refine (shifted_sum_error m r β A).trans ?_
      apply mul_le_mul (prefix_mono hm r A)
      · gcongr
      · positivity
      · exact (norm_nonneg _).trans (le_sup' (fun k => ‖∑ l ∈ range k,
          centerErrorTerm r A l‖) (mem_range.mpr (show 0 < n+2 by omega)))
    dsimp only [c,C,finitePrime,finiteKernel]
    rw [central_prefix_difference n hn, central_prefix_difference n hn]
    change ‖primeSum hi (r+β) - primeSum lo (r+β) -
        A * (kernel hi β - kernel lo β)‖ ≤ _
    rw [show primeSum hi (r+β) - primeSum lo (r+β) - A * (kernel hi β - kernel lo β) =
      (primeSum hi (r+β) - A * kernel hi β) - (primeSum lo (r+β) - A * kernel lo β) by ring]
    exact (norm_sub_le _ _).trans ((add_le_add (hp hi hhi) (hp lo hlo)).trans_eq (by ring))
  have hNR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hLong : ‖s‖ ≤ 2*(n : ℝ)*Real.log n := by
    unfold s primeSum
    calc
      _ ≤ ∑ k ∈ range (n+1), Real.log n := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun k hk => ?_)
        rw [norm_mul, norm_phase', mul_one, Complex.norm_real, Real.norm_eq_abs]
        unfold primeWeight
        split
        · rename_i hp
          have hk₁ : (1 : ℝ) < k := by exact_mod_cast hp.one_lt
          rw [abs_of_nonneg (Real.log_nonneg hk₁.le)]
          exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hk))
        · rw [abs_zero]; linarith
      _ ≤ _ := by
        simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hModel : ‖C‖ ≤ 2*(n : ℝ)*Real.log n := by
    unfold C finiteKernel
    rw [norm_mul]
    have hcard : (central n).card ≤ n+1 := by
      exact (card_le_card (filter_subset _ _)).trans_eq (card_range _)
    have hc : ‖∑ j ∈ central n, phase ((j:ℝ)*β)‖ ≤ (n+1 : ℕ) := by
      refine (norm_sum_le _ _).trans ?_
      simpa only [norm_phase', sum_const, nsmul_eq_mul, mul_one, Nat.cast_le] using hcard
    calc
      _ ≤ 1 * ((n+1 : ℕ) : ℝ) := mul_le_mul (norm_unitMean' hq a) hc (norm_nonneg _) (by norm_num)
      _ ≤ _ := by
        push_cast
        have h := mul_le_mul_of_nonneg_left hL (show 0 ≤ 2*(n : ℝ) by positivity)
        linarith
  have hReveal : mixedActual n (r+β) - mixedModel n q a β =
      (c*s-C*S) * phase (-(n : ℝ)*(r+β)) := by
    unfold mixedActual mixedModel mixedKernel c s C S r A
    rw [show -(n : ℝ)*(center q a+β) = -(n : ℝ)*center q a + -(n : ℝ)*β by ring, phase_add']
    ring
  rw [hReveal, norm_mul, norm_phase', mul_one,
    show c*s-C*S = (c-C)*s + C*(s-S) by ring]
  calc
    _ ≤ ‖(c-C)*s‖ + ‖C*(s-S)‖ := norm_add_le _ _
    _ ≤ (2*E) * (2*n*Real.log n) + (2*n*Real.log n)*E := by
      rw [norm_mul, norm_mul]
      exact add_le_add (mul_le_mul hshort hLong (norm_nonneg _) (by positivity))
        (mul_le_mul hModel hs (norm_nonneg _) (by positivity))
    _ = _ := by ring

def actualMajor (n : ℕ) : ℂ := ∫ t in (0:ℝ)..1, (arcs n).indicator (mixedActual n) t

def clippedModelMajor (n : ℕ) : ℂ :=
  ∑ q ∈ Icc 1 (cutoff n), ∑ a ∈ numerators q,
    ∫ β in leftEnd n q a..rightEnd n q a, mixedModel n q a β

theorem clipped_piece_error {n q a : ℕ} (hn : 2 ≤ n)
    (hq : q ∈ Icc 1 (cutoff n)) (ha : a ∈ numerators q) (hL : 1 ≤ Real.log n)
    (E : ℝ) (hE : 0 ≤ E) (hp : prefixError n (center q a) (unitMean q a) ≤ q * E) :
    ‖(∫ β in leftEnd n q a..rightEnd n q a, mixedActual n (center q a+β)) -
      (∫ β in leftEnd n q a..rightEnd n q a, mixedModel n q a β)‖ ≤
    12*(1+2*Real.pi)*(cutoff n : ℝ)^2*Real.log n*E := by
  have hq1 : 0 < q := (mem_Icc.mp hq).1
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hQR : (1 : ℝ) ≤ cutoff n := by exact_mod_cast cutoff_positive n
  have haQ : a ≤ q := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp ha).1)
  obtain ⟨hl, hm, hr⟩ := clipped_order (n := n) hq1 haQ
  let B := 6 * (n : ℝ) * Real.log n * ((q : ℝ) * E * ((1+2*Real.pi)*cutoff n))
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hpoint (β : ℝ) (hβ : β ∈ Set.Icc (leftEnd n q a) (rightEnd n q a)) :
      ‖mixedActual n (center q a+β) - mixedModel n q a β‖ ≤ B := by
    have hb : |β| ≤ width n q := abs_le.mpr ⟨hl.trans hβ.1,hβ.2.trans hr⟩
    have hs : (n : ℝ)*|β| ≤ cutoff n := by
      have hb' := (le_div_iff₀ (mul_pos (by linarith : (0:ℝ)<q) hnR)).mp hb
      have hb'' := mul_le_mul_of_nonneg_right hqR
        (show 0 ≤ (n : ℝ)*|β| by positivity)
      nlinarith only [hb',hb'']
    have hscale : 1 + 2*Real.pi*(n : ℝ)*|β| ≤ (1+2*Real.pi)*cutoff n := by
      nlinarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ 2*Real.pi by positivity), hQR]
    refine (mixed_point_error hn hq1 a β hL).trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul hp hscale (by positivity) (by positivity))
      (by positivity)
  have hcont : Continuous (fun β : ℝ => mixedActual n (center q a + β) - mixedModel n q a β) :=
    ((continuous_mixedActual n).comp (continuous_const.add continuous_id)).sub (continuous_mixedModel n q a)
  have hF : Continuous (fun β : ℝ => mixedActual n (center q a+β)) :=
    (continuous_mixedActual n).comp (continuous_const.add continuous_id)
  rw [← intervalIntegral.integral_sub (hF.intervalIntegrable _ _)
    ((continuous_mixedModel n q a).intervalIntegrable _ _)]
  calc
    _ ≤ ∫ β in leftEnd n q a..rightEnd n q a,
        ‖mixedActual n (center q a+β) - mixedModel n q a β‖ :=
      intervalIntegral.norm_integral_le_integral_norm hm
    _ ≤ ∫ _β in leftEnd n q a..rightEnd n q a, B :=
      intervalIntegral.integral_mono_on hm (hcont.norm.intervalIntegrable _ _) intervalIntegrable_const hpoint
    _ = (rightEnd n q a - leftEnd n q a)*B := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    _ ≤ (2*width n q)*B := mul_le_mul_of_nonneg_right (by linarith) hB
    _ = _ := by
      unfold width
      dsimp [B]
      field_simp
      ring

theorem actual_major_error_eventually (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ‖actualMajor n - clippedModelMajor n‖ ≤ ε * n := by
  obtain ⟨M,hM,hpre⟩ := uniform_prefix_error
  let C : ℝ := 24*(1+2*Real.pi)*16^4
  have hC : 0 < C := by dsimp [C]; positivity
  have hsmall := (envelope_saving M).eventually_lt_const (show 0 < ε/C by positivity)
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hpre, cutoff_separated, eventually_ge_atTop (2 : ℕ),
    hlog.eventually_ge_atTop (1 : ℝ), hsmall] with n hp hsep hn hL hsmallN
  have hnR : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hE : 0 ≤ errorEnvelope M n := by unfold errorEnvelope; positivity
  have hQ : (1 : ℝ) ≤ cutoff n := by exact_mod_cast cutoff_positive n
  let B := 12*(1+2*Real.pi)*(cutoff n : ℝ)^2*Real.log n*errorEnvelope M n
  have hB : 0 ≤ B := by dsimp [B]; positivity
  unfold actualMajor clippedModelMajor
  rw [mixed_major_split hsep (mixedActual n) (continuous_mixedActual n), ← sum_sub_distrib]
  calc
    _ ≤ ∑ q ∈ Icc 1 (cutoff n), ((cutoff n : ℝ)+1)*B := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun q hq => ?_)
      rw [← sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _a ∈ numerators q, B := sum_le_sum fun a ha =>
          clipped_piece_error hn hq ha hL _ hE (hp q a (mem_Icc.mp hq).1 (mem_Icc.mp hq).2)
        _ ≤ ∑ _a ∈ range (cutoff n+1), B := by
          apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => hB)
          exact (filter_subset _ _).trans (range_mono (Nat.add_le_add_right (mem_Icc.mp hq).2 1))
        _ = _ := by simp [nsmul_eq_mul]
    _ ≤ (cutoff n : ℝ) * (2*(cutoff n : ℝ)*B) := by
      simp only [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hB) (by positivity)
    _ ≤ ε * n := by
      have hQpow := pow_le_pow_left₀ (Nat.cast_nonneg (cutoff n) (α := ℝ))
        (cutoff_le_log_sq hn) 4
      have hLpow : Real.log n ^ 9 ≤ Real.log n ^ 10 := pow_le_pow_right₀ hL (by decide)
      have hK : (cutoff n : ℝ)^4 * Real.log n ≤ 16^4 * Real.log n ^ 10 := by
        calc
          _ ≤ (16 * Real.log n ^ 2)^4 * Real.log n :=
            mul_le_mul_of_nonneg_right hQpow (by positivity)
          _ = 16^4 * Real.log n ^ 9 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hLpow (by positivity)
      have he : Real.log n ^ 10 * errorEnvelope M n ≤ (ε/C) * n :=
        ((div_lt_iff₀ hnR).mp hsmallN).le
      calc
        _ = (24*(1+2*Real.pi))*((cutoff n : ℝ)^4 * Real.log n)*errorEnvelope M n := by
          dsimp [B]; ring
        _ ≤ C * (Real.log n ^ 10 * errorEnvelope M n) := by
          dsimp [C]
          nlinarith only [mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hK (show 0 ≤ 24*(1+2*Real.pi) by positivity)) hE]
        _ ≤ C * ((ε/C)*n) := mul_le_mul_of_nonneg_left he hC.le
        _ = _ := by field_simp

def scale (n : ℕ) : ℝ := (central n).card / ((n : ℝ)+1)

theorem scale_mem_Icc (n : ℕ) : scale n ∈ Set.Icc (0:ℝ) 1 := by
  unfold scale
  constructor
  · positivity
  · apply (div_le_one (by positivity)).mpr
    exact_mod_cast (card_le_card (filter_subset (fun p => n ≤ 3*p ∧ 3*p ≤ 2*n) (range (n+1)))).trans_eq
      (card_range (n+1))

theorem scale_ge (n : ℕ) (hn : 12 ≤ n) : 1/8 ≤ scale n := by
  unfold scale
  apply (le_div_iff₀ (by positivity)).mpr
  have hnR : (12 : ℝ) ≤ n := by exact_mod_cast hn
  linarith [central_card_ge n hn]

def kernelDiff (n : ℕ) (β : ℝ) : ℂ :=
  mixedKernel n (central n) β - (scale n : ℂ) * (‖kernel n β‖^2 : ℝ)

theorem continuous_kernelDiff (n : ℕ) : Continuous (kernelDiff n) := by
  unfold kernelDiff mixedKernel finiteKernel kernel phase
  fun_prop

theorem integral_kernelDiff_one (u : ℝ) (n : ℕ) :
    (∫ β in u..u+1, kernelDiff n β) = 0 := by
  have hc (s : Finset ℕ) : Continuous (mixedKernel n s) := by
    unfold mixedKernel finiteKernel kernel phase
    fun_prop
  have hcast (β : ℝ) : mixedKernel n (range (n+1)) β = (‖kernel n β‖^2 : ℝ) := by
    unfold mixedKernel finiteKernel
    change kernel n β * kernel n β * phase (-(n : ℝ)*β) = _
    rw [← pow_two]
    exact kernel_square_twist n β
  have hs : (∫ β in u..u+1, ((‖kernel n β‖^2 : ℝ) : ℂ)) = (n+1 : ℕ) := by
    simp_rw [← hcast]
    simpa only [card_range] using integral_mixedKernel_one u n (range (n+1)) Subset.rfl
  have hK : Continuous (fun β => ((‖kernel n β‖^2 : ℝ) : ℂ)) := by
    unfold kernel phase
    fun_prop
  unfold kernelDiff
  rw [intervalIntegral.integral_sub ((hc _).intervalIntegrable _ _) (hK.const_mul _ |>.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,
    integral_mixedKernel_one u n (central n) (filter_subset _ _), hs]
  unfold scale
  push_cast
  field_simp
  ring

theorem phase_mul_nat' (x : ℝ) (j : ℕ) : phase ((j : ℝ)*x) = phase x ^ j := by
  induction j with
  | zero => simp [phase]
  | succ j ih =>
    rw [show ((j.succ : ℕ):ℝ)*x = (j : ℝ)*x+x by push_cast; ring, phase_add', ih, pow_succ]

theorem norm_kernel_near {x : ℝ} (hx : 0 < |x|) (hx' : |x| ≤ 1/2) (n : ℕ) :
    ‖kernel n x‖ ≤ 1/(2*|x|) := by
  have harg : Real.pi * |x| ≤ Real.pi / 2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hx' Real.pi_pos.le]
  have hsin : 2*|x| ≤ |Real.sin (Real.pi*x)| := by
    rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi (by rw [abs_mul, abs_of_pos Real.pi_pos]; linarith [Real.pi_pos]),
      abs_mul, abs_of_pos Real.pi_pos]
    have h := Real.mul_le_sin (mul_nonneg Real.pi_pos.le (abs_nonneg x)) harg
    calc
      _ = 2/Real.pi*(Real.pi*|x|) := by field_simp
      _ ≤ _ := h
  have hchord : ‖phase x-1‖ = 2*|Real.sin (Real.pi*x)| := by
    unfold phase
    rw [mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one,
      show 2*Real.pi*x/2 = Real.pi*x by ring, Real.norm_eq_abs, abs_mul]
    norm_num
  have hne : phase x ≠ 1 := by
    intro h
    rw [h,sub_self,norm_zero] at hchord
    linarith
  unfold kernel
  simp_rw [phase_mul_nat']
  rw [geom_sum_eq hne,norm_div]
  have htop : ‖phase x ^ (n+1) - 1‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans_eq ?_
    norm_num [norm_pow,norm_phase']
  calc
    _ ≤ 2/‖phase x-1‖ := div_le_div_of_nonneg_right htop (norm_nonneg _)
    _ ≤ _ := by
      rw [hchord]
      apply (div_le_div_iff₀ (by linarith : 0 < 2*|Real.sin (Real.pi*x)|)
        (by positivity : 0 < 2*|x|)).mpr
      linarith

theorem norm_kernelDiff_near (n : ℕ) (hn : 2 ≤ n)
    {x : ℝ} (hx : 0 < |x|) (hx' : |x| ≤ 1/2) :
    ‖kernelDiff n x‖ ≤ x^(-2 : ℤ) := by
  have hK := norm_kernel_near hx hx' n
  have hc : ‖finiteKernel (central n) x‖ ≤ 1/|x| := by
    unfold finiteKernel
    rw [central_prefix_difference n hn]
    change ‖kernel (2*n/3) x - kernel ((n+2)/3-1) x‖ ≤ _
    refine (norm_sub_le _ _).trans ((add_le_add (norm_kernel_near hx hx' _)
      (norm_kernel_near hx hx' _)).trans_eq ?_)
    ring
  let K := 1/(2*|x|)
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  unfold kernelDiff
  refine (norm_sub_le _ _).trans ?_
  unfold mixedKernel
  simp only [norm_mul,norm_phase',mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (scale_mem_Icc n).1,abs_of_nonneg (sq_nonneg ‖kernel n x‖)]
  have h1 := mul_le_mul hc hK (norm_nonneg _) (by positivity : 0 ≤ 1/|x|)
  have h2 : scale n * ‖kernel n x‖^2 ≤ 1*K^2 :=
    mul_le_mul (scale_mem_Icc n).2 (pow_le_pow_left₀ (norm_nonneg _) hK 2)
      (sq_nonneg _) (by norm_num)
  refine (add_le_add h1 h2).trans ?_
  rw [zpow_neg, zpow_ofNat]
  dsimp [K] at *
  have habs : |x| ^ 2 = x ^ 2 := sq_abs x
  have hh : (1 / |x|)*(1/(2*|x|)) + 1*(1/(2*|x|))^2 = (3/4 : ℝ) / x^2 := by
    rw [← habs]; ring
  rw [hh]
  exact (div_le_div_of_nonneg_right (by norm_num : (3/4:ℝ) ≤ 1) (sq_nonneg x)).trans_eq (one_div _)


theorem integral_kernelDiff_tail_le {n : ℕ} (hn : 2 ≤ n)
    {a b : ℝ} (hab : a ≤ b) (hzero : (0:ℝ) ∉ Set.uIcc a b)
    (hsize : ∀ x ∈ Set.Icc a b, |x| ≤ 1/2) :
    ‖∫ x in a..b, kernelDiff n x‖ ≤ a⁻¹ - b⁻¹ := by
  have he : (∫ x in a..b, x^(-2 : ℤ)) = a⁻¹-b⁻¹ := by
    rw [integral_zpow (n := (-2 : ℤ)) (Or.inr ⟨by decide,hzero⟩)]
    norm_num
    ring
  rw [← he]
  refine (intervalIntegral.norm_integral_le_integral_norm hab).trans ?_
  apply intervalIntegral.integral_mono_on hab ((continuous_kernelDiff n).norm.intervalIntegrable _ _)
    (intervalIntegral.intervalIntegrable_zpow (Or.inr hzero))
  intro x hx
  apply norm_kernelDiff_near n hn _ (hsize x hx)
  apply abs_pos.mpr
  intro heq
  apply hzero
  rw [Set.uIcc_of_le hab, ← heq]
  exact hx

theorem integral_kernelDiff_small {n : ℕ} (hn : 2 ≤ n) {b : ℝ} (hb : 0 < b)
    (hb' : b ≤ 1/2) :
    ‖∫ x in -b..b, kernelDiff n x‖ ≤ 2/b := by
  have hzero := integral_kernelDiff_one (-1/2 : ℝ) n
  rw [show (-1/2:ℝ)+1=1/2 by ring] at hzero
  have hp : ‖∫ x in b..(1/2:ℝ), kernelDiff n x‖ ≤ b⁻¹ := by
    refine (integral_kernelDiff_tail_le hn hb' ?_ ?_).trans ?_
    · rw [Set.uIcc_of_le hb']; exact fun h => (not_le_of_gt hb) h.1
    · intro x hx
      simpa only [abs_of_nonneg (hb.le.trans hx.1)] using hx.2
    · norm_num
  have hneg : (-1/2 : ℝ) ≤ -b := by linarith
  have hm : ‖∫ x in (-1/2:ℝ)..-b, kernelDiff n x‖ ≤ b⁻¹ := by
    refine (integral_kernelDiff_tail_le hn hneg ?_ ?_).trans ?_
    · rw [Set.uIcc_of_le hneg]; exact fun h => (not_le_of_gt (neg_lt_zero.mpr hb)) h.2
    · intro x hx
      rw [abs_of_nonpos (hx.2.trans (neg_nonpos.mpr hb.le))]
      linarith [hx.1]
    · rw [inv_neg]
      norm_num
  have hi (a b : ℝ) : IntervalIntegrable (kernelDiff n) volume a b :=
    (continuous_kernelDiff n).intervalIntegrable a b
  have hfirst := intervalIntegral.integral_add_adjacent_intervals (hi (-1/2) (-b)) (hi (-b) b)
  have hsecond := intervalIntegral.integral_add_adjacent_intervals (hi (-1/2) b) (hi b (1/2))
  have hMid : (∫ x in -b..b, kernelDiff n x) =
      - (∫ x in (-1/2:ℝ)..-b, kernelDiff n x) - ∫ x in b..(1/2:ℝ), kernelDiff n x := by
    rw [← hsecond, ← hfirst] at hzero
    linear_combination hzero
  rw [hMid]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg]
  exact (add_le_add hm hp).trans_eq (by ring)


private theorem interior_order {q a : ℕ} (hq : 1<q) (ha : a ∈ numerators q) : 0<a ∧ a<q := by
  obtain ⟨h,hc⟩ := mem_filter.mp ha
  have hle : a≤q := Nat.le_of_lt_succ (mem_range.mp h)
  have ha0 : a ≠ 0 := by rintro rfl; simp [Nat.Coprime] at hc; omega
  have hne : a ≠ q := by rintro rfl; simp [Nat.Coprime] at hc; omega
  omega

private theorem uncut {n q a : ℕ} (hn : 2*(cutoff n)^2<n) (hq : 1<q) (ha : a∈numerators q) :
    leftEnd n q a = -(width n q) ∧ rightEnd n q a = width n q := by
  obtain ⟨ha₁,haq⟩ := interior_order hq ha
  have hq' : (0:ℝ)<q := by exact_mod_cast (by omega : 0<q)
  have hw := width_le_unit hn (by omega : 0<q)
  have hc₁ : 1/(q:ℝ) ≤ center q a :=
    div_le_div_of_nonneg_right (by exact_mod_cast ha₁) hq'.le
  have hc₂ : center q a + 1/q ≤ 1 := by
    rw [center, ← add_div, div_le_one hq']
    exact_mod_cast (Nat.succ_le_of_lt haq)
  unfold leftEnd rightEnd
  rw [max_eq_left (by linarith), min_eq_left (by linarith)]
  constructor <;> ring

private theorem denom_one_phase (n : ℕ) : phase (-(n:ℝ)) = 1 := by
  unfold phase
  convert Complex.exp_int_mul_two_pi_mul_I (-(n:ℤ)) using 2
  push_cast
  ring

theorem mixed_model_by_denominator {n q : ℕ} (hn : 2*(cutoff n)^2<n) (hq : 0<q) :
    (∑ a ∈ numerators q, ∫ β in leftEnd n q a..rightEnd n q a, mixedModel n q a β) =
      coefficient q n * (∫ β in -(width n q)..width n q, mixedKernel n (central n) β) := by
  have hker : Continuous (mixedKernel n (central n)) := by
    unfold mixedKernel finiteKernel kernel phase
    fun_prop
  rcases eq_or_lt_of_le (show 1 ≤ q by omega) with h | h
  · subst q
    let w := width n 1
    have hw : 0≤w := width_nonneg _ _
    have hw1 : w≤1 := by simpa [w] using width_le_unit hn (by decide : 0<1)
    have h0 : leftEnd n 1 0 = 0 ∧ rightEnd n 1 0 = w := by
      change max (0/(1:ℝ)-w) 0 - 0/1 = 0 ∧ min (0/1+w) 1 - 0/1 = w
      simp [hw,hw1]
    have h1 : leftEnd n 1 1 = -w ∧ rightEnd n 1 1 = 0 := by
      change max (1/(1:ℝ)-w) 0 - 1/1 = -w ∧ min (1/1+w) 1 - 1/1 = 0
      rw [one_div_one, max_eq_left (by linarith), min_eq_right (by linarith)]
      constructor <;> ring
    have hu (a : ℕ) : unitMean 1 a=1 := by rw [unitMean_eq_ram (by simp), ram_one]; simp
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hker.intervalIntegrable (μ := volume) (-w) 0) (hker.intervalIntegrable 0 w)
    have hz : phase 0=1 := by simp [phase]
    rw [coefficient_one,one_mul,show numerators 1 = {0,1} by decide]
    simp only [sum_insert (by decide : (0:ℕ) ∉ {1}),sum_singleton,mixedModel,h0.1,h0.2,h1.1,h1.2,hu,
      center, Nat.cast_zero,Nat.cast_one,div_one,mul_zero,mul_one,one_pow,one_mul,denom_one_phase,hz]
    rw [add_comm, hadd]
  · have hs : numerators q = (range q).filter (fun a => a.Coprime q) := by
      ext a
      constructor
      · intro ha
        exact mem_filter.mpr ⟨mem_range.mpr (interior_order h ha).2, (mem_filter.mp ha).2⟩
      · intro ha
        exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp (mem_filter.mp ha).1; omega),(mem_filter.mp ha).2⟩
    rw [← sum_centers_eq_coefficient, ← hs, sum_mul]
    apply sum_congr rfl
    intro a ha
    obtain ⟨hl,hr⟩ := uncut hn h ha
    simp only [mixedModel,hl,hr,intervalIntegral.integral_const_mul,center]

theorem clipped_model_difference {n : ℕ} (hn : 2*(cutoff n)^2<n) :
    clippedModelMajor n - (scale n : ℂ)*modeledContribution n =
      ∑ q ∈ Icc 1 (cutoff n), coefficient q n *
        ∫ β in -(width n q)..width n q, kernelDiff n β := by
  unfold clippedModelMajor modeledContribution
  rw [mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro q hq
  have hi : Continuous (mixedKernel n (central n)) := by
    unfold mixedKernel finiteKernel kernel phase
    fun_prop
  have hk : Continuous (fun β => ((‖kernel n β‖^2 : ℝ) : ℂ)) := by
    unfold kernel phase
    fun_prop
  rw [mixed_model_by_denominator hn (mem_Icc.mp hq).1]
  unfold kernelDiff
  rw [intervalIntegral.integral_sub (hi.intervalIntegrable _ _) ((hk.const_mul _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
  unfold kernelMass
  ring

theorem coefficient_pow_two_bound (q k : ℕ) (hq : 0 < q) :
    ‖coefficient q (2^k)‖ ≤ 1 / (q.totient : ℝ)^2 := by
  induction q using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p j hp =>
    cases j with
    | zero => simp [coefficient_one]
    | succ j =>
      cases j with
      | zero =>
        simp only [Nat.zero_add, pow_one, coefficient_prime hp, Complex.norm_real, Real.norm_eq_abs,
          Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one]
        by_cases hd : p ∣ 2^k
        · have hp2 : p = 2 := (Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow hd) |>.resolve_left hp.ne_one
          subst p
          norm_num [localCoefficient,hd]
        · simp [localCoefficient,hd]
      | succ j =>
        rw [show j + 1 + 1 = j + 2 by omega, coefficient_higher_power hp, norm_zero]
        positivity
  | coprime p q hp hq' hcop ihp ihq =>
    have hp₀ : 0 < p := by omega
    have hq₀ : 0 < q := by omega
    rw [coefficient_mul hp₀ hq₀ hcop, norm_mul, Nat.totient_mul hcop, Nat.cast_mul, mul_pow]
    exact (mul_le_mul (ihp hp₀) (ihq hq₀) (norm_nonneg _) (by positivity)).trans_eq
      (by rw [div_mul_div_comm, one_mul])

theorem coefficient_weighted_sum_le (k Q : ℕ) :
    (∑ q ∈ Icc 1 Q, ‖coefficient q (2^k)‖ * (q : ℝ)) ≤
      576 * Real.sqrt Q * (1+Real.log Q) := by
  have hterm (q : ℕ) (hq : q ∈ Icc 1 Q) :
      ‖coefficient q (2^k)‖ * q ≤ (576*Real.sqrt Q) * (q : ℝ)⁻¹ := by
    obtain ⟨hq₁,hqQ⟩ := mem_Icc.mp hq
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq₁
    have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq₁
    have hr := DeepThreeQuarters.totient_ratio_le_rpow (show (0:ℝ) < 1/4 by norm_num) q hq₁
    have hroot : ((q : ℝ)^(1/4:ℝ))^2 = Real.sqrt q := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hqR.le, Real.sqrt_eq_rpow]
      norm_num
    have hs := pow_le_pow_left₀ (div_nonneg hqR.le hφ.le) hr 2
    norm_num at hs
    rw [mul_pow, hroot] at hs
    have hg : Real.sqrt (q : ℝ) ≤ Real.sqrt Q :=
      Real.sqrt_le_sqrt (by exact_mod_cast hqQ)
    calc
      _ ≤ (1/(q.totient : ℝ)^2) * q := mul_le_mul_of_nonneg_right
        (coefficient_pow_two_bound q k hq₁) hqR.le
      _ = ((q : ℝ)/q.totient)^2 * (q : ℝ)⁻¹ := by field_simp
      _ ≤ (576*Real.sqrt (q : ℝ)) * (q : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_right (by norm_num at hs ⊢; exact hs) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg (by norm_num)) (by positivity)
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, (576*Real.sqrt Q) * (q : ℝ)⁻¹ := sum_le_sum hterm
    _ = 576*Real.sqrt Q * (harmonic Q : ℝ) := by
      rw [← mul_sum]
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log Q) (by positivity)

theorem cutoff_tendsto_atTop : Tendsto cutoff atTop atTop := by
  apply tendsto_atTop.mpr
  intro B
  apply eventually_atTop.mpr
  refine ⟨(2:ℕ)^B,?_⟩
  intro n hn
  have hb : B ≤ Nat.log 2 (n+2) := Nat.le_log_of_pow_le (by decide) (by omega)
  unfold cutoff
  nlinarith

theorem model_difference_eventually (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, n = 2^k →
      ‖clippedModelMajor n - (scale n : ℂ)*modeledContribution n‖ ≤ ε*n := by
  have hlimit : Tendsto (fun x : ℝ => (1+Real.log x)/Real.sqrt x) atTop (𝓝 0) := by
    have h₁ := tendsto_const_nhds.div_atTop (a := (1 : ℝ)) Real.tendsto_sqrt_atTop
    have h₂ := (isLittleO_log_rpow_atTop (show (0:ℝ)<1/2 by norm_num)).tendsto_div_nhds_zero
    simpa only [Real.sqrt_eq_rpow, ← add_div, zero_add] using h₁.add h₂
  have hQlim := hlimit.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp cutoff_tendsto_atTop)
  have hsmall := hQlim.eventually_lt_const (show 0 < ε/1152 by positivity)
  filter_upwards [cutoff_separated, eventually_ge_atTop (2:ℕ), hsmall] with n hsep hn hsmallN
  intro k hk
  have hQR : (0:ℝ) < cutoff n := by exact_mod_cast cutoff_positive n
  have hnR : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have hQn : (2:ℝ)*(cutoff n : ℝ) ≤ n := by
    exact_mod_cast (show 2*cutoff n ≤ n by nlinarith [cutoff_positive n])
  rw [clipped_model_difference hsep]
  calc
    _ ≤ ∑ q ∈ Icc 1 (cutoff n), (2*(n : ℝ)/(cutoff n : ℝ)) *
        (‖coefficient q n‖*(q : ℝ)) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun q hq => ?_)
      have hqR : (1:ℝ) ≤ q := by exact_mod_cast (mem_Icc.mp hq).1
      have hw : 0 < width n q := by unfold width; positivity
      have hw' : width n q ≤ 1/2 := by
        unfold width
        apply (div_le_iff₀ (by positivity : 0 < (q:ℝ)*n)).mpr
        nlinarith only [hQn, mul_le_mul_of_nonneg_right hqR hnR.le]
      rw [norm_mul]
      refine (mul_le_mul_of_nonneg_left (integral_kernelDiff_small hn hw hw') (norm_nonneg _)).trans_eq ?_
      unfold width
      field_simp
    _ = (2*(n : ℝ)/(cutoff n : ℝ)) * ∑ q ∈ Icc 1 (cutoff n), ‖coefficient q n‖*(q : ℝ) := by rw [mul_sum]
    _ ≤ (2*(n : ℝ)/(cutoff n : ℝ)) * (576 * Real.sqrt (cutoff n) * (1+Real.log (cutoff n))) :=
      mul_le_mul_of_nonneg_left (by simp only [hk] ; exact coefficient_weighted_sum_le k _) (by positivity)
    _ = (1152 * (n:ℝ)) * ((1+Real.log (cutoff n))/Real.sqrt (cutoff n)) := by
      have he := Real.sq_sqrt hQR.le
      field_simp
      nlinarith only [he]
    _ ≤ _ := by
      change (1+Real.log (cutoff n))/Real.sqrt (cutoff n) < ε/1152 at hsmallN
      nlinarith only [mul_le_mul_of_nonneg_left hsmallN.le (show 0 ≤ 1152*(n:ℝ) by positivity)]


theorem actual_major_floor_pow_two :
    ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ, ∀ k ≥ K, c * ((2^k : ℕ) : ℝ) ≤ (actualMajor (2^k)).re := by
  have ha := actual_major_error_eventually (1/2304) (by norm_num)
  have hm := model_difference_eventually (1/2304) (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ha.and (hm.and (eventually_ge_atTop (12:ℕ))))
  refine ⟨1/1152,by norm_num,max N 1,?_⟩
  intro k hk
  let n := (2 : ℕ)^k
  have hn : N ≤ n := (le_max_left _ _).trans (hk.trans Nat.lt_two_pow_self.le)
  have hk₁ : 1 ≤ k := (le_max_right _ _).trans hk
  have hEven : Even n := by
    cases k with
    | zero => omega
    | succ j =>
      dsimp only [n]
      rw [pow_succ, mul_two]
      exact ⟨_,rfl⟩
  obtain ⟨hactual,hmodel,hlarge⟩ := hN n hn
  have he := hmodel k rfl
  have hbase := model_linear_floor (by omega : 0 < n) hEven
  have hscale := scale_ge n hlarge
  have hmod₀ : (n : ℝ)/576 ≤ ((scale n : ℂ)*modeledContribution n).re := by
    rw [Complex.re_ofReal_mul]
    have h := mul_le_mul hscale hbase (by positivity : 0 ≤ (n:ℝ)/72) (scale_mem_Icc n).1
    linarith
  have hd₁ := Complex.re_le_norm (clippedModelMajor n - actualMajor n)
  have hd₂ := Complex.re_le_norm ((scale n : ℂ)*modeledContribution n - clippedModelMajor n)
  rw [Complex.sub_re, norm_sub_rev] at hd₁ hd₂
  linarith only [hmod₀,hd₁,hd₂,hactual,he]


end
end DyadicMixedMajor

set_option maxHeartbeats 1000000 in
theorem Conjectures.Cuts.Task2516409a4202fb304c6fd95c : (have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x1) * Complex.I); have x2 : Finset ℕ → ℝ → ℂ := fun (x2 : Finset ℕ) (x3 : ℝ) => ∑ x4 ∈ x2, (if Nat.Prime x4 then ↑(Real.log ↑x4) else (0 : ℂ)) * x1 (↑x4 * x3); have x3 : ℕ → ℕ := fun (x3 : ℕ) => Nat.log (2 : ℕ) (x3 + (2 : ℕ)) ^ (2 : ℕ); have x4 : ℕ → Set ℝ := fun (x4 : ℕ) => {x5 : ℝ | ∃ (x6 : ℕ) (x7 : ℕ), (1 : ℕ) ≤ x6 ∧ x6 ≤ x3 x4 ∧ x7 ≤ x6 ∧ x7.Coprime x6 ∧ |x5 - ↑x7 / ↑x6| ≤ ↑(x3 x4) / (↑x6 * ↑x4)}; ∃ (x5 : ℝ),   (0 : ℝ) < x5 ∧     ∃ (x6 : ℕ),       ∀ (x7 : ℕ),         x6 ≤ x7 →           have x9 : ℕ := (2 : ℕ) ^ x7;           have x10 : Finset ℕ := {x10 ∈ Finset.range (x9 + (1 : ℕ)) | x9 ≤ (3 : ℕ) * x10 ∧ (3 : ℕ) * x10 ≤ (2 : ℕ) * x9};           x5 * ↑x9 ≤ (∫ (x11 : ℝ) in (0 : ℝ)..(1 : ℝ), (x4 x9).indicator (fun (x12 : ℝ) => x2 x10 x12 * x2 (Finset.range (x9 + (1 : ℕ))) x12 * x1 (-↑x9 * x12)) x11).re) := by
  intro E S Q A
  have hS (I : Finset ℕ) (t : ℝ) : S I t = DyadicMixedMajor.finitePrime I t := by
    unfold DyadicMixedMajor.finitePrime
    change (∑ j ∈ I, (if j.Prime then (Real.log j : ℂ) else 0) * E ((j : ℝ)*t)) = _
    apply sum_congr rfl
    intro j _
    have hE : E ((j : ℝ)*t) = GoldbachMajorArc.phase ((j : ℝ)*t) := rfl
    rw [hE]
    unfold GoldbachMajorArc.primeWeight
    by_cases hp : j.Prime <;> simp [hp]
  obtain ⟨c,hc,K,hK⟩ := DyadicMixedMajor.actual_major_floor_pow_two
  refine ⟨c,hc,K,?_⟩
  intro k hk n I
  have hA : A n = GoldbachMajorArc.arcs n := rfl
  have hF :
      (fun t : ℝ => S I t * S (range (n+1)) t * E (-(n : ℝ)*t)) =
        DyadicMixedMajor.mixedActual n := by
    funext t
    rw [hS,hS]
    rfl
  rw [hA,hF]
  exact hK k hk
