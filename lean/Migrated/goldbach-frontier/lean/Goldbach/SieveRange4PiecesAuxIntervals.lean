import Goldbach.SieveRange4Defs

/-! Interval expansions for the coefficients of a fixed divisor.

Stage 4 (`θ = 1/7`, `H = 1001`): a squarefree divisor `d` carries its table value iff
`d ^ 1001 ≤ n ^ 572` (exact eligibility). For fixed `k` and `d ∣ k` the map `u ↦ sr4Coeff X (k u) d`
is therefore constant on the level sets of the antitone score
`Σ_{q ∈ qs} sr4Cell (k u) q + [¬ d ^ 1001 ≤ (k u) ^ 572]`, whose values are `< 4006`
(plan §3.1, lemma E3). -/

namespace Goldbach
open Finset
open scoped Classical
noncomputable section

namespace SieveRange4Pieces

abbrev IntervalPart := (ℕ × ℕ) × ℝ

def partValue (u : ℕ) (v : IntervalPart) : ℝ :=
  if v.1.1 < u ∧ u ≤ v.1.2 then v.2 else 0

def partSum (parts : List IntervalPart) (u : ℕ) : ℝ := (parts.map (partValue u)).sum

def partMass (parts : List IntervalPart) : ℝ := (parts.map fun v => |v.2|).sum

/-- At most `4006` level sets (four cells below `1001` plus one eligibility bit), each carrying
a coefficient of size at most `4096`. -/
def coeffBudget : ℝ := 4006 * 4096

theorem coeffBudget_pos : 0 < coeffBudget := by norm_num [coeffBudget]

private theorem sort_length (b : List ℕ) : (sr3Sort b).length = b.length := by
  rcases b with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, ds⟩⟩⟩⟩ <;> rfl

/-- A nonzero table value comes from a list of at most three cells. -/
theorem num_eligible {b : List ℕ} (hn : sr4Num b ≠ 0) : b.length ≤ 3 := by
  have he : sr4Eligible (sr3Sort b) = true := by
    by_contra h
    exact hn (by simp only [sr4Num, if_neg h])
  simp only [sr4Eligible, Bool.and_eq_true, decide_eq_true_eq, sort_length] at he
  tauto

private theorem num_abs (b : List ℕ) : |(sr4Num b : ℝ) / 10000| ≤ 2048 := by
  rw [sr4Num]
  split
  · let digit := (sr4Tile ((sr3Sort b).map fun i => (i - 143) / 8) >>>
        (24 * sr4Lane (sr3Sort b))) % 2 ^ 24
    have hd : digit < 16777216 := Nat.mod_lt _ (by decide)
    have hdr : (digit : ℝ) ≤ 16777216 := by exact_mod_cast hd.le
    change |(((digit : ℤ) - 80000 : ℤ) : ℝ) / 10000| ≤ 2048
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_ofNat]
    exact abs_le.mpr ⟨by linarith only [Nat.cast_nonneg (α := ℝ) digit],
      by linarith only [hdr]⟩
  · norm_num

private theorem coeff_abs (X n d : ℕ) : |sr4Coeff X n d| ≤ 4096 := by
  rw [sr4Coeff]
  split
  · norm_num
  split
  · norm_num
  let mark := if Squarefree d ∧ d ^ 1001 ≤ n ^ 572 then
    (sr4Num (d.primeFactorsList.map (sr4Cell n)) : ℝ) / 10000 else 0
  let root : ℝ := if d.Prime ∧ sr3Root X d then 1024 else 0
  let square : ℝ :=
    if d.sqrt.Prime ∧ d.sqrt ^ 2 = d ∧ 2 * (sr4Cell n d.sqrt + 1) ≤ 572 then 1024 else 0
  change |mark - root - square| ≤ 4096
  have hm : |mark| ≤ 2048 := by dsimp only [mark]; split_ifs <;> first | apply num_abs | norm_num
  have hr : |root| ≤ 1024 := by dsimp only [root]; split_ifs <;> norm_num
  have hs : |square| ≤ 1024 := by dsimp only [square]; split_ifs <;> norm_num
  calc
    _ ≤ (2048 + 1024) + 1024 :=
      (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hm hr)) hs)
    _ = 4096 := by norm_num

private theorem cell_antitone {n m : ℕ} (hn : 1 < n) (hnm : n ≤ m) (q : ℕ) :
    sr4Cell m q ≤ sr4Cell n q := by
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  apply Nat.floor_mono
  exact div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (Real.log_natCast_nonneg q))
    (Real.log_pos hn') (Real.log_le_log (zero_lt_one.trans hn') (Nat.cast_le.mpr hnm))

private theorem cell_le_1001 {n q : ℕ} (hn : 1 < n) (hq : q ≤ n) :
    sr4Cell n q ≤ 1001 := by
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hlog : Real.log q ≤ Real.log n := by
    by_cases hq0 : q = 0
    · simpa [hq0] using (Real.log_pos hn').le
    · exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq0)) (Nat.cast_le.mpr hq)
  calc
    _ ≤ ⌊(1001 : ℝ)⌋₊ := Nat.floor_mono
      ((div_le_iff₀ (Real.log_pos hn')).mpr (mul_le_mul_of_nonneg_left hlog (by norm_num)))
    _ = _ := Nat.floor_natCast _

private theorem score_le {l : List ℕ} {f g : ℕ → ℕ} (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simpa only [List.map_cons, List.sum_cons] using
      Nat.add_le_add (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

private theorem cells_eq_of_score_eq {l : List ℕ} {f g : ℕ → ℕ}
    (h : ∀ a ∈ l, f a ≤ g a) (he : (l.map f).sum = (l.map g).sum) :
    l.map f = l.map g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have hhead := h a (by simp)
    have htail : ∀ b ∈ l, f b ≤ g b := fun b hb => h b (by simp [hb])
    have hle := score_le htail
    simp only [List.map_cons, List.sum_cons] at he
    rw [List.map_cons, List.map_cons, show f a = g a by omega, ih htail (by omega)]

private def partOn (S : Finset ℕ) (f : ℕ → ℝ) : IntervalPart :=
  if h : S.Nonempty then ((S.min' h - 1, S.max' h), f (S.min' h)) else ((0, 0), 0)

private theorem partOn_mass {S : Finset ℕ} {f : ℕ → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hbound : ∀ u ∈ S, |f u| ≤ C) :
    |(partOn S f).2| ≤ C := by
  unfold partOn
  split_ifs with h
  · exact hbound _ (min'_mem S h)
  · simpa using hC

private theorem partOn_value {S : Finset ℕ} {f : ℕ → ℝ} (hpos : ∀ u ∈ S, 0 < u)
    (hinterval : ∀ {a b c}, a ∈ S → c ∈ S → a ≤ b → b ≤ c → b ∈ S)
    (hconst : ∀ a ∈ S, ∀ b ∈ S, f a = f b) (u : ℕ) :
    partValue u (partOn S f) = if u ∈ S then f u else 0 := by
  by_cases h : S.Nonempty
  · have ha := min'_mem S h
    have hc := max'_mem S h
    have hu : S.min' h - 1 < u ∧ u ≤ S.max' h ↔ u ∈ S := by
      constructor
      · intro hu
        exact hinterval ha hc (by omega) hu.2
      · intro hu
        have hmin := min'_le S u hu
        exact ⟨by have := hpos _ ha; omega, le_max' S u hu⟩
    simp only [partOn, dif_pos h, partValue, hu]
    split_ifs with hu'
    · exact hconst _ ha _ hu'
    · rfl
  · have hS : S = ∅ := not_nonempty_iff_eq_empty.mp h
    simp [hS, partOn, partValue]

/-- A bounded antitone score partitions the physical interval into its level sets. -/
private theorem level_intervals {lo hi B : ℕ} {C : ℝ} {score : ℕ → ℕ} {f : ℕ → ℝ}
    (hC : 0 ≤ C)
    (hanti : ∀ a ∈ Ioc lo hi, ∀ b ∈ Ioc lo hi, a ≤ b → score b ≤ score a)
    (hscore : ∀ a ∈ Ioc lo hi, score a < B)
    (hconst : ∀ a ∈ Ioc lo hi, ∀ b ∈ Ioc lo hi, score a = score b → f a = f b)
    (hbound : ∀ a ∈ Ioc lo hi, |f a| ≤ C) :
    ∃ parts : List IntervalPart, partMass parts ≤ B * C ∧
      ∀ u, partSum parts u = if u ∈ Ioc lo hi then f u else 0 := by
  let U := Ioc lo hi
  let S := fun b => U.filter (fun u => score u = b)
  have hpart (b u : ℕ) : partValue u (partOn (S b) f) = if u ∈ S b then f u else 0 := by
    apply partOn_value
    · intro a ha
      exact (Nat.zero_le lo).trans_lt (mem_Ioc.mp (mem_filter.mp ha).1).1
    · intro a j c ha hc haj hjc
      obtain ⟨haU, ha⟩ := mem_filter.mp ha
      obtain ⟨hcU, hc⟩ := mem_filter.mp hc
      have hj : j ∈ U := mem_Ioc.mpr
        ⟨(mem_Ioc.mp haU).1.trans_le haj, hjc.trans (mem_Ioc.mp hcU).2⟩
      refine mem_filter.mpr ⟨hj, ?_⟩
      exact le_antisymm ((hanti a haU j hj haj).trans_eq ha)
        (hc.ge.trans (hanti j hj c hcU hjc))
    · intro a ha c hc
      obtain ⟨haU, ha⟩ := mem_filter.mp ha
      obtain ⟨hcU, hc⟩ := mem_filter.mp hc
      exact hconst a haU c hcU (ha.trans hc.symm)
  let parts := (range B).toList.map fun b => partOn (S b) f
  refine ⟨parts, ?_, fun u => ?_⟩
  · simp only [partMass, parts, List.map_map, Function.comp_apply, sum_map_toList]
    calc
      _ ≤ ∑ _b ∈ range B, C :=
        sum_le_sum fun b _ => partOn_mass hC fun a ha => hbound a (mem_filter.mp ha).1
      _ = _ := by simp
  · simp only [partSum, parts, List.map_map, Function.comp_apply, sum_map_toList, hpart]
    by_cases hu : u ∈ U
    · rw [if_pos hu, sum_eq_single (score u)]
      · rw [if_pos (mem_filter.mpr ⟨hu, rfl⟩ : u ∈ S (score u))]
      · intro b _ hb
        exact if_neg fun h => hb (mem_filter.mp h).2.symm
      · exact fun h => (h (mem_range.mpr (hscore u hu))).elim
    · rw [if_neg hu]
      exact sum_eq_zero fun b _ => if_neg fun h => hu (mem_filter.mp h).1

set_option exponentiation.threshold 1100 in
/-- At most four cells and one eligibility bit matter for a fixed divisor: three cells for the
table, one for the square deduction, and the exact eligibility test `d ^ 1001 ≤ (k u) ^ 572`.
The root-band test is fixed on the fibre. -/
theorem coeff_intervals {X k d : ℕ} (hX : 4 ≤ X) (hk : 0 < k) (hd : d ∣ k) :
    ∃ parts : List IntervalPart, partMass parts ≤ coeffBudget ∧
      ∀ u, partSum parts u = if k * u ∈ srI X then sr4Coeff X (k * u) d else 0 := by
  let U := Ioc (X / 4 / k) (X / 2 / k)
  let ps := if d.primeFactorsList.length ≤ 3 then d.primeFactorsList else []
  let qs := d.sqrt :: ps
  let ind : ℕ → ℕ := fun u => if d ^ 1001 ≤ (k * u) ^ 572 then 0 else 1
  let score := fun u => (qs.map (sr4Cell (k * u))).sum + ind u
  have hU {u : ℕ} (hu : u ∈ U) : 1 < k * u := by
    have hh := (mem_Ioc.mp ((SieveRangePieces.mem_prod_I hk).mpr hu)).1
    omega
  have hanti {u v : ℕ} (hu : u ∈ U) (huv : u ≤ v) (q : ℕ) :
      sr4Cell (k * v) q ≤ sr4Cell (k * u) q :=
    cell_antitone (hU hu) (Nat.mul_le_mul_left k huv) q
  have hind {u v : ℕ} (huv : u ≤ v) : ind v ≤ ind u := by
    have hmono : (k * u) ^ 572 ≤ (k * v) ^ 572 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_left k huv) 572
    by_cases h : d ^ 1001 ≤ (k * u) ^ 572
    · have h' : d ^ 1001 ≤ (k * v) ^ 572 := h.trans hmono
      change (if d ^ 1001 ≤ (k * v) ^ 572 then 0 else 1) ≤
        (if d ^ 1001 ≤ (k * u) ^ 572 then 0 else 1)
      rw [if_pos h, if_pos h']
    · change (if d ^ 1001 ≤ (k * v) ^ 572 then 0 else 1) ≤
        (if d ^ 1001 ≤ (k * u) ^ 572 then 0 else 1)
      rw [if_neg h]
      split_ifs <;> omega
  have hind1 (u : ℕ) : ind u ≤ 1 := by
    change (if d ^ 1001 ≤ (k * u) ^ 572 then 0 else 1) ≤ 1
    split_ifs <;> omega
  have hlen : qs.length ≤ 4 := by
    dsimp only [qs, ps, List.length_cons]
    split_ifs
    · omega
    · simp
  have hlabel {q : ℕ} (hq : q ∈ qs) : q ≤ k := by
    rcases List.mem_cons.mp hq with rfl | hq
    · exact (Nat.sqrt_le_self _).trans (Nat.le_of_dvd hk hd)
    · dsimp only [ps] at hq
      split_ifs at hq
      · exact (Nat.le_of_mem_primeFactorsList hq).trans (Nat.le_of_dvd hk hd)
      · simp at hq
  have hscore (u : ℕ) (hu : u ∈ U) : score u < 4006 := by
    have h := score_le (l := qs) (g := fun _ => 1001) (f := sr4Cell (k * u)) fun q hq =>
      cell_le_1001 (hU hu) ((hlabel hq).trans (Nat.le_mul_of_pos_right k
        ((Nat.zero_le _).trans_lt (mem_Ioc.mp hu).1)))
    have h' : (qs.map (sr4Cell (k * u))).sum ≤ qs.length * 1001 := by
      simpa [List.map_const] using h
    have hi := hind1 u
    change (qs.map (sr4Cell (k * u))).sum + ind u < 4006
    omega
  have key {u v : ℕ} (hu : u ∈ U) (hv : v ∈ U) (huv : u ≤ v) (he : score u = score v) :
      sr4Coeff X (k * u) d = sr4Coeff X (k * v) d := by
    have hsum : (qs.map (sr4Cell (k * v))).sum ≤ (qs.map (sr4Cell (k * u))).sum :=
      score_le fun q _ => hanti hu huv q
    have hi := hind huv
    have he' : (qs.map (sr4Cell (k * u))).sum + ind u =
        (qs.map (sr4Cell (k * v))).sum + ind v := he
    have hsum_eq : (qs.map (sr4Cell (k * v))).sum = (qs.map (sr4Cell (k * u))).sum := by omega
    have hind_eq : ind u = ind v := by omega
    have hc : qs.map (sr4Cell (k * v)) = qs.map (sr4Cell (k * u)) :=
      cells_eq_of_score_eq (fun q _ => hanti hu huv q) hsum_eq
    obtain ⟨hsqrt, hps⟩ := List.cons.inj hc
    have hP : (d ^ 1001 ≤ (k * u) ^ 572) ↔ (d ^ 1001 ≤ (k * v) ^ 572) := by
      change (if d ^ 1001 ≤ (k * u) ^ 572 then 0 else 1) =
        (if d ^ 1001 ≤ (k * v) ^ 572 then 0 else 1) at hind_eq
      by_cases h1 : d ^ 1001 ≤ (k * u) ^ 572
      · by_cases h2 : d ^ 1001 ≤ (k * v) ^ 572
        · exact ⟨fun _ => h2, fun _ => h1⟩
        · rw [if_pos h1, if_neg h2] at hind_eq
          omega
      · by_cases h2 : d ^ 1001 ≤ (k * v) ^ 572
        · rw [if_neg h1, if_pos h2] at hind_eq
          omega
        · exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩
    have hnum :
        sr4Num (d.primeFactorsList.map (sr4Cell (k * u))) =
        sr4Num (d.primeFactorsList.map (sr4Cell (k * v))) := by
      by_cases h : d.primeFactorsList.length ≤ 3
      · simp only [ps, if_pos h] at hps
        rw [hps]
      · have hzero (w : ℕ) : sr4Num (d.primeFactorsList.map (sr4Cell w)) = 0 := by
          by_contra hn
          exact h (by simpa only [List.length_map] using num_eligible hn)
        rw [hzero, hzero]
    simp only [sr4Coeff, (not_le_of_gt (hU hu)), (not_le_of_gt (hU hv)), false_or, hnum,
      ← hsqrt, hP]
  have hcoeff (u : ℕ) (hu : u ∈ U) (v : ℕ) (hv : v ∈ U) (he : score u = score v) :
      sr4Coeff X (k * u) d = sr4Coeff X (k * v) d := by
    rcases le_total u v with huv | hvu
    · exact key hu hv huv he
    · exact (key hv hu hvu he.symm).symm
  obtain ⟨parts, hm, hf⟩ := level_intervals (lo := X / 4 / k) (hi := X / 2 / k)
    (score := score) (f := fun u => sr4Coeff X (k * u) d) (C := 4096) (by norm_num)
    (fun _ hu _ _ huv => Nat.add_le_add (score_le fun q _ => hanti hu huv q) (hind huv))
    hscore hcoeff (fun u _ => coeff_abs X (k * u) d)
  exact ⟨parts, by simpa only [coeffBudget, Nat.cast_ofNat] using hm, fun u => by
    simp only [hf, SieveRangePieces.mem_prod_I hk]⟩

end SieveRange4Pieces
end
end Goldbach
