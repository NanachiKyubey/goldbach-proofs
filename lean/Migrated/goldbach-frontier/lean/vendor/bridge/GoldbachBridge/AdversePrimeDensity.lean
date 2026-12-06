import GoldbachBridge.AdverseTargetMultiplicity
import GoldbachBridge.PrimeIntervalCount
import Mathlib.Data.Fin.VecNotation

namespace GoldbachBridge.RoughReflection

open Finset
open scoped Classical

private def exponents : Fin 7 → ℕ := ![27,29,31,33,400,500,820]

private theorem exponents_mono : StrictMono exponents := by
  exact (by decide : ∀ i j : Fin 7, i < j → exponents i < exponents j)

private theorem exponents_range : ∀ i, 1 ≤ exponents i ∧ exponents i ≤ 820 := by decide

private theorem exponents_sum : ∑ i, (exponents i : ℝ) = 1840 := by
  exact_mod_cast (by decide : ∑ i, exponents i = 1840)

/-- The first six prime intervals can move independently. The seventh movement
compensates their sum so that every box starts at the same product scale. -/
private noncomputable def offset {n : ℕ} (t : ℝ) (j : Fin 6 → Fin n) : Fin 7 → ℝ :=
  Fin.lastCases (t/2 - ∑ i, 2*((j i).val:ℝ)) (fun i => 2*((j i).val:ℝ))

private theorem offset_sum {n : ℕ} (t : ℝ) (j : Fin 6 → Fin n) :
    ∑ i, offset t j i = t/2 := by
  rw [Fin.sum_univ_castSucc]
  simp only [offset, Fin.lastCases_castSucc, Fin.lastCases_last]
  ring

private theorem offset_range {n : ℕ} {t : ℝ} (ht : 0 ≤ t) (hn : (n:ℝ) ≤ t/48)
    (j : Fin 6 → Fin n) (i : Fin 7) : 0 ≤ offset t j i ∧ offset t j i ≤ t/2 := by
  have individual (v : Fin 6) : 2*((j v).val:ℝ) ≤ t/24 := by
    have hj : ((j v).val:ℝ) ≤ n := Nat.cast_le.mpr (j v).isLt.le
    linarith
  have hs : ∑ v, 2*((j v).val:ℝ) ≤ 6*(t/24) := by
    simpa using sum_le_sum (s := (univ : Finset (Fin 6))) (fun v _ => individual v)
  refine Fin.lastCases ?_ (fun v => ?_) i
  · simp only [offset, Fin.lastCases_last]
    constructor
    · linarith
    · have hpos : 0 ≤ ∑ v, 2*((j v).val:ℝ) := sum_nonneg (fun _ _ => by positivity)
      linarith
  · simp only [offset, Fin.lastCases_castSucc]
    exact ⟨by positivity,by linarith [individual v]⟩

private theorem list_factors (s : Fin 7 → ℕ) :
    (∏ i, s i) = [s 0,s 1,s 2,s 3,s 4,s 5,s 6].prod := by
  rw [← Fin.prod_ofFn]
  rfl

private theorem ordered_products_unique {s r : Fin 7 → ℕ} (hs : StrictMono s)
    (hr : StrictMono r) (hsp : ∀ i, Nat.Prime (s i)) (hrp : ∀ i, Nat.Prime (r i))
    (he : ∏ i, s i = ∏ i, r i) : s = r := by
  apply List.ofFn_injective
  have perms (f : Fin 7 → ℕ) (hf : ∀ i, Nat.Prime (f i)) :=
    Nat.primeFactorsList_unique (Fin.prod_ofFn f) (by
      intro n hn
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hn
      exact hf i)
  have h := (perms s hsp).trans (he ▸ (perms r hrp).symm)
  exact h.eq_of_pairwise'
    (show (List.ofFn s).Pairwise (· ≤ ·) from List.pairwise_ofFn.mpr (fun {_ _} hij => (hs hij).le))
    (show (List.ofFn r).Pairwise (· ≤ ·) from List.pairwise_ofFn.mpr (fun {_ _} hij => (hr hij).le))

/-- Total number of qualifying prime summands on the even targets of each large scale. -/
theorem adverse_summands_aggregate :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (X:ℝ)^2 ≤ (∑ Y ∈ (Ioc X (49152*X)).filter Even, ((adversePrimeSummands Y).card:ℝ)) *
        (4*176688^6*(Real.log X)^2) := by
  obtain ⟨L₀, hinterval⟩ := prime_interval_count_lower
  let T₀ := max 96 (2*L₀+2)
  refine ⟨⌈Real.exp (3681*T₀/2)⌉₊, ?_⟩
  intro X hX
  have hT₀ : 96 ≤ T₀ := le_max_left _ _
  have hlim : 2*L₀+2 ≤ T₀ := le_max_right _ _
  have hXexp := (Nat.le_ceil (Real.exp (3681*T₀/2))).trans (Nat.cast_le.mpr hX)
  have hXp : (0:ℝ) < X := (Real.exp_pos _).trans_le hXexp
  let L := Real.log X
  let t := 2*L/3681
  have ht₀ : T₀ ≤ t := by
    have h := (Real.le_log_iff_exp_le hXp).mpr hXexp
    dsimp [t,L]; linarith
  have ht : 24 ≤ t := by linarith
  have hL : 0 < L := by dsimp [t] at ht; linarith
  have htL : 1840*t+t/2 = L := by dsimp [t]; ring
  have hlog4 : Real.log 4 ≤ 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num; linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  let n := ⌊t/48⌋₊
  have hn : (n:ℝ) ≤ t/48 := Nat.floor_le (by linarith)
  have hsteps : L ≤ 176688*(n:ℝ) := by
    have h : t/48 < (n:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  let base (j : Fin 6 → Fin n) (i : Fin 7) := Real.exp ((exponents i:ℝ)*t + offset t j i)
  let cell (j : Fin 6 → Fin n) (i : Fin 7) := primesInQuadInterval (base j i)
  let box (j : Fin 6 → Fin n) := Fintype.piFinset (cell j)
  let boxes := univ.biUnion box
  let parent (s : Fin 7 → ℕ) := ∏ i, s i
  let parents := boxes.image parent
  have logbase (j i) : Real.log (base j i) = (exponents i:ℝ)*t + offset t j i := Real.log_exp _
  have baseBounds (j i) : t ≤ Real.log (base j i) ∧ Real.log (base j i) ≤ L := by
    obtain ⟨hlo,hhi⟩ := exponents_range i
    have a : (1:ℝ) ≤ exponents i := by exact_mod_cast hlo
    have b : (exponents i:ℝ) ≤ 1840 := by exact_mod_cast (show exponents i ≤ 1840 by omega)
    rw [logbase]
    have ho := offset_range (by linarith) hn j i
    constructor <;> linarith [mul_le_mul_of_nonneg_right a (by linarith : 0 ≤ t),
      mul_le_mul_of_nonneg_right b (by linarith : 0 ≤ t)]
  have baseProd (j) : ∏ i, base j i = X := by
    change ∏ i, Real.exp ((exponents i:ℝ)*t + offset t j i) = _
    rw [← Real.exp_sum, sum_add_distrib, ← sum_mul, exponents_sum, offset_sum, htL, Real.exp_log hXp]
  have cellCount (j i) : base j i ≤ (cell j i).card * L := by
    have hb := baseBounds j i
    have hexp := Real.add_one_le_exp ((exponents i:ℝ)*t + offset t j i)
    have hbase : L₀ ≤ base j i := by
      dsimp [base]; simp only [logbase] at hb; linarith
    have h := (div_le_iff₀ (by linarith : 0 < Real.log (base j i))).mp
      (hinterval (base j i) hbase)
    exact h.trans (mul_le_mul_of_nonneg_left hb.2 (Nat.cast_nonneg _))
  have bounds {j s} (hs : s ∈ box j) (i : Fin 7) :
      base j i < (s i:ℝ) ∧ (s i:ℝ) ≤ 4*base j i ∧ Nat.Prime (s i) :=
    (mem_primesInQuadInterval (Real.exp_pos _).le).mp (Fintype.mem_piFinset.mp hs i)
  have window {j s} (hs : s ∈ box j) (i : Fin 7) :
      (exponents i:ℝ)*t+offset t j i < Real.log (s i) ∧
      Real.log (s i) ≤ (exponents i:ℝ)*t+offset t j i+Real.log 4 := by
    obtain ⟨lo,hi,prime⟩ := bounds hs i
    refine ⟨(Real.lt_log_iff_exp_lt (Nat.cast_pos.mpr prime.pos)).mpr lo, ?_⟩
    have h := Real.log_le_log (Nat.cast_pos.mpr prime.pos) hi
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', logbase] at h
    linarith
  have separated {j k s} (hs : s ∈ box j) (hr : s ∈ box k) : j = k := by
    funext i
    have disallow {a b : Fin 6 → Fin n} (h₁ : s ∈ box a) (h₂ : s ∈ box b)
        (hlt : a i < b i) : False := by
      have hgap : ((a i).val:ℝ)+1 ≤ ((b i).val:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      have hleft := (window h₁ i.castSucc).2
      have hright := (window h₂ i.castSucc).1
      simp only [offset, Fin.lastCases_castSucc] at hleft hright
      linarith
    exact le_antisymm (le_of_not_gt (disallow hr hs)) (le_of_not_gt (disallow hs hr))
  have band {s : Fin 7 → ℕ} (hs : s ∈ boxes) (i) : PrimeInBand (s i) (exponents i) t := by
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hs
    have h := window hj i
    have ho := offset_range (by linarith) hn j i
    exact ⟨(bounds hj i).2.2,by linarith,by linarith⟩
  have increasing {s : Fin 7 → ℕ} (hs : s ∈ boxes) : StrictMono s := by
    intro i j hij
    have hk : (exponents i:ℝ)+1 ≤ exponents j := by exact_mod_cast Nat.succ_le_of_lt (exponents_mono hij)
    have bi := band hs i
    have bj := band hs j
    have hlog := lt_of_le_of_lt bi.upper ((mul_le_mul_of_nonneg_right hk (by linarith : 0 ≤ t)).trans_lt bj.lower)
    exact_mod_cast (Real.log_lt_log_iff (Nat.cast_pos.mpr bi.prime.pos) (Nat.cast_pos.mpr bj.prime.pos)).mp hlog
  have unique : Set.InjOn parent (boxes : Set (Fin 7 → ℕ)) := by
    intro s hs r hr he
    exact ordered_products_unique (increasing hs) (increasing hr) (fun i => (band hs i).prime)
      (fun i => (band hr i).prime) he
  let D := (176688:ℝ)^6
  have parentCount : (X:ℝ) ≤ parents.card * (D*L) := by
    have oneBox (j) : (X:ℝ) ≤ (box j).card * L^7 := by
      have h := prod_le_prod (fun i (_ : i ∈ (univ : Finset (Fin 7))) => (Real.exp_pos _).le)
        (fun i _ => cellCount j i)
      change (∏ i, base j i) ≤ ∏ i, ((cell j i).card:ℝ)*L at h
      rw [baseProd] at h
      simpa [box, Fintype.card_piFinset, Nat.cast_prod, prod_mul_distrib] using h
    have hdis : ((univ : Finset (Fin 6 → Fin n)) : Set _).PairwiseDisjoint box := by
      intro j _ k _ hjk
      exact disjoint_left.mpr fun _ hs hr => hjk (separated hs hr)
    have hcard : parents.card = ∑ j, (box j).card := by
      exact (card_image_of_injOn unique).trans (card_biUnion hdis)
    have hsum := sum_le_sum (s := (univ : Finset (Fin 6 → Fin n))) (fun j _ => oneBox j)
    have summed : (n:ℝ)^6*X ≤ (parents.card:ℝ)*L^7 := by
      simpa [hcard, Nat.cast_sum, ← sum_mul] using hsum
    have hpow := pow_le_pow_left₀ hL.le hsteps 6
    rw [mul_pow] at hpow
    apply le_of_mul_le_mul_left (a := L^6) _ (by positivity)
    calc
      L^6*X ≤ (D*(n:ℝ)^6)*X := mul_le_mul_of_nonneg_right hpow hXp.le
      _ = D*((n:ℝ)^6*X) := by ring
      _ ≤ D*(parents.card*L^7) := mul_le_mul_of_nonneg_left summed (by dsimp [D]; positivity)
      _ = _ := by ring
  have parentBounds {m : ℕ} (hm : m ∈ parents) : X ≤ m ∧ m ≤ 16384*X := by
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hm
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hs
    have low := prod_le_prod (fun i (_ : i ∈ (univ : Finset (Fin 7))) => (Real.exp_pos _).le)
      (fun i _ => (bounds hj i).1.le)
    have high := prod_le_prod (fun i (_ : i ∈ (univ : Finset (Fin 7))) => Nat.cast_nonneg (α := ℝ) (s i))
      (fun i _ => (bounds hj i).2.1)
    rw [baseProd, ← Nat.cast_prod] at low
    rw [prod_mul_distrib, baseProd, ← Nat.cast_prod] at high
    norm_num at high
    exact ⟨by exact_mod_cast low, by exact_mod_cast high⟩
  let choices (m : ℕ) := primesInQuadInterval ((m:ℝ)/2)
  have choicesSpec {p m : ℕ} (hm : m ∈ parents) (hp : p ∈ choices m) :
      AdverseSeventhPair p m ∧ p ≤ 2*m := by
    obtain ⟨lo, hi, prime⟩ := (mem_primesInQuadInterval (by positivity : 0 ≤ (m:ℝ)/2)).mp hp
    have p2 : p ≤ 2*m := by exact_mod_cast (show (p:ℝ) ≤ 2*m by linarith)
    have m2 : m ≤ 2*p := by exact_mod_cast (show (m:ℝ) ≤ 2*p by linarith)
    refine ⟨?_,p2⟩
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hm
    rw [show parent s = _ from list_factors s] at p2 m2 ⊢
    exact (seven_prime_profile ht (band hs 0) (band hs 1) (band hs 2) (band hs 3)
      (band hs 4) (band hs 5) (band hs 6) prime p2 m2).2
  have choiceCount {m : ℕ} (hm : m ∈ parents) : (X:ℝ) ≤ (choices m).card * (4*L) := by
    obtain ⟨lo,hi⟩ := parentBounds hm
    have lx : (X:ℝ) ≤ m := by exact_mod_cast lo
    have ux : (m:ℝ) ≤ 16384*X := by exact_mod_cast hi
    have he := Real.add_one_le_exp (3681*T₀/2)
    have hx : L₀ ≤ (m:ℝ)/2 := by linarith
    have hbig : 8192 ≤ (X:ℝ) := by linarith
    have hhalf : 1 < (m:ℝ)/2 := by linarith
    have h := (div_le_iff₀ (Real.log_pos hhalf)).mp (hinterval _ hx)
    have hlog : Real.log ((m:ℝ)/2) ≤ 2*L := by
      have hlim' : (m:ℝ)/2 ≤ (X:ℝ)^2 := by nlinarith [mul_le_mul_of_nonneg_right hbig hXp.le]
      have h' := Real.log_le_log (by linarith : 0 < (m:ℝ)/2) hlim'
      simpa [L, Real.log_pow] using h'
    have h' := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) (choices m).card)
    change (m:ℝ)/2 ≤ (choices m).card * Real.log ((m:ℝ)/2) at h
    linarith
  let edges := parents.sigma choices
  have edgesTotal : (X:ℝ)^2 ≤ edges.card * (4*D*L^2) := by
    have hsum := sum_le_sum fun m (hm : m ∈ parents) => choiceCount hm
    have hcount : (parents.card:ℝ)*X ≤ (edges.card:ℝ)*(4*L) := by
      simpa [edges, card_sigma, Nat.cast_sum, ← sum_mul] using hsum
    calc
      (X:ℝ)^2 = X*X := by ring
      _ ≤ (parents.card*(D*L))*X := mul_le_mul_of_nonneg_right parentCount hXp.le
      _ = (parents.card*X)*(D*L) := by ring
      _ ≤ (edges.card*(4*L))*(D*L) := mul_le_mul_of_nonneg_right hcount (by dsimp [D]; positivity)
      _ = _ := by ring
  let target (e : Σ _ : ℕ, ℕ) := e.1+e.2
  let outputs := (Ioc X (49152*X)).filter Even
  have maps (e) (he : e ∈ edges) : target e ∈ outputs := by
    obtain ⟨hm,hp⟩ := mem_sigma.mp he
    have hb := parentBounds hm
    have spec := choicesSpec hm hp
    have hprime := spec.1.1.pos
    refine mem_filter.mpr ⟨mem_Ioc.mpr ?_, ?_⟩
    swap
    · simpa only [target, add_comm e.1] using spec.1.2.1
    dsimp [target]; omega
  have inj (Y : ℕ) : (edges.filter (fun e => target e = Y)).card ≤ (adversePrimeSummands Y).card := by
    apply card_le_card_of_injOn Sigma.snd
    · intro e he
      obtain ⟨hE,hy⟩ := mem_filter.mp he
      obtain ⟨hm,hp⟩ := mem_sigma.mp hE
      have h := (choicesSpec hm hp).1
      rw [← hy]
      simpa [adversePrimeSummands, target, Nat.add_comm e.1 e.2] using
        (show e.2 ∈ central (e.2+e.1) ∧ AdverseSeventhPair e.2 e.1 from ⟨h.2.2.1,h⟩)
    · rintro ⟨m,p⟩ h₁ ⟨n,q⟩ h₂ he
      obtain ⟨_,h₁'⟩ := mem_filter.mp h₁
      obtain ⟨_,h₂'⟩ := mem_filter.mp h₂
      change p = q at he
      change m+p = Y at h₁'
      change n+q = Y at h₂'
      congr 1; omega
  have hcard : (edges.card:ℝ) ≤ ∑ Y ∈ outputs, ((adversePrimeSummands Y).card:ℝ) := by
    rw [card_eq_sum_card_fiberwise maps, Nat.cast_sum]
    exact sum_le_sum fun Y _ => Nat.cast_le.mpr (inj Y)
  exact edgesTotal.trans (mul_le_mul_of_nonneg_right hcard (by dsimp [D]; positivity))

/-- A positive target weight with bounded mean can be retained in the averaging
step. All prime and factor gates are imposed before selecting the target. -/
theorem adverse_summands_with_target_weight (w : ℕ → ℝ) {K : ℝ} (hK : 0 < K)
    (hw : ∀ n, 0 < w n)
    (hmean : ∀ N : ℕ, ∑ y ∈ Icc 1 N, w y ≤ K*N) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      ∃ Y : ℕ, X < Y ∧ Y ≤ 49152*X ∧ Even Y ∧
        w Y * ((X:ℝ)/(196608*K*176688^6*(Real.log X)^2)) ≤ (adversePrimeSummands Y).card := by
  obtain ⟨T,ht⟩ := adverse_summands_aggregate
  refine ⟨max T 2, fun X hX => ?_⟩
  have htotal := ht X ((le_max_left _ _).trans hX)
  have htwo : 2 ≤ X := (le_max_right _ _).trans hX
  have hL := Real.log_pos (by exact_mod_cast (show 1 < X by omega) : (1:ℝ) < X)
  let S := (Ioc X (49152*X)).filter Even
  have hsum : ∑ y ∈ S, w y ≤ K*(49152*X) := by
    calc
      _ ≤ ∑ y ∈ Icc 1 (49152*X), w y := sum_le_sum_of_subset_of_nonneg (by
        intro y hy
        obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp hy).1
        exact mem_Icc.mpr ⟨by omega,hu⟩) (fun y _ _ => (hw y).le)
      _ ≤ _ := by simpa using hmean (49152*X)
  have hne : S.Nonempty := ⟨2*X, mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,even_two_mul X⟩⟩
  have enough : ∑ y ∈ S, w y*((X:ℝ)/(196608*K*176688^6*(Real.log X)^2)) ≤
      ∑ y ∈ S, ((adversePrimeSummands y).card:ℝ) := by
    rw [← sum_mul, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    change (X:ℝ)^2 ≤ (∑ y ∈ S, ((adversePrimeSummands y).card:ℝ)) * _ at htotal
    nlinarith only [mul_le_mul_of_nonneg_right hsum (Nat.cast_nonneg X : (0:ℝ) ≤ X),
      mul_le_mul_of_nonneg_left htotal hK.le]
  obtain ⟨Y,hY,hs⟩ := exists_le_of_sum_le hne enough
  exact ⟨Y,(mem_Ioc.mp (mem_filter.mp hY).1).1,(mem_Ioc.mp (mem_filter.mp hY).1).2,
    (mem_filter.mp hY).2,hs⟩

/-- At every sufficiently large scale one even target has a positive constant
times X/(log X)^2 distinct central prime summands passing the rank-seven test. -/
theorem many_adverse_summands_every_scale :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      ∃ Y : ℕ, X < Y ∧ Y ≤ 49152*X ∧ Even Y ∧
        (X:ℝ)/(196608*176688^6*(Real.log X)^2) ≤ (adversePrimeSummands Y).card := by
  simpa using adverse_summands_with_target_weight (fun _ => 1) (K := 1) zero_lt_one
    (fun _ => zero_lt_one) (fun N => by simp)

/-- The positive part of the seventh-rank contribution, evaluated using the
project's growing primorial at the given target. -/
noncomputable def rankSevenPositiveMass (Y : ℕ) : ℝ :=
  let L := Real.log Y
  let W := primorial ⌊L/(Real.log L)^2⌋₊
  reflectedSum Y primeIndicator (fun m =>
    if m.primeFactors.card = 7 then max (squareRootCompositeTest Y W m) 0 else 0)

theorem adverse_summands_le_positive_mass {Y : ℕ} (hL : 4 ≤ Real.log Y) :
    ((adversePrimeSummands Y).card:ℝ)/1250 ≤ rankSevenPositiveMass Y := by
  let W := primorial ⌊Real.log Y/(Real.log (Real.log Y))^2⌋₊
  let g (m : ℕ) := if m.primeFactors.card = 7 then max (squareRootCompositeTest Y W m) 0 else 0
  change _ ≤ ∑ p ∈ central Y, primeIndicator p * g (Y-p)
  calc
    _ = ∑ _p ∈ adversePrimeSummands Y, (1:ℝ)/1250 := by simp; ring
    _ ≤ ∑ p ∈ adversePrimeSummands Y, primeIndicator p * g (Y-p) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hc,hpair⟩ := mem_filter.mp hp
      have heq : p+(Y-p) = Y := Nat.add_sub_of_le (central_reflect Y p hc).1
      have hl : 4 ≤ Real.log (p+(Y-p):ℕ) := by rw [heq]; exact hL
      have hw := adverse_pair_project_wheel hpair hl
      rw [heq] at hw
      have hr := hpair.2.2.2.2.2.1
      simpa [g,hr,primeIndicator,hpair.1] using
        hw.le.trans (le_max_left (squareRootCompositeTest Y W (Y-p)) 0)
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro p _ _
      apply mul_nonneg (by simp [primeIndicator]; split <;> norm_num)
      dsimp [g]
      split <;> simp

/-- The same-scale lower bound for the positive part of the signed statistic
itself, with the actual prime indicator and growing project wheel. -/
theorem rank_seven_positive_mass_every_scale :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      ∃ Y : ℕ, X < Y ∧ Y ≤ 49152*X ∧ Even Y ∧
        (X:ℝ)/(245760000*176688^6*(Real.log X)^2) ≤ rankSevenPositiveMass Y := by
  obtain ⟨X₀,h⟩ := many_adverse_summands_every_scale
  refine ⟨max X₀ ⌈Real.exp 4⌉₊, ?_⟩
  intro X hX
  obtain ⟨Y,hXY,hmax,heven,hcount⟩ := h X ((le_max_left _ _).trans hX)
  have hy : (0:ℝ) < Y := Nat.cast_pos.mpr (Nat.zero_le _ |>.trans_lt hXY)
  have hlog : 4 ≤ Real.log Y := (Real.le_log_iff_exp_le hy).mpr
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr (((le_max_right _ _).trans hX).trans hXY.le)))
  refine ⟨Y,hXY,hmax,heven,?_⟩
  calc
    (X:ℝ)/(245760000*176688^6*(Real.log X)^2) =
      ((X:ℝ)/(196608*176688^6*(Real.log X)^2))/1250 := by ring
    _ ≤ ((adversePrimeSummands Y).card:ℝ)/1250 := by gcongr
    _ ≤ _ := adverse_summands_le_positive_mass hlog

/-- On the ordinary binary-prime scale the physical positive part cannot tend
uniformly to zero over even targets. The target-dependent singular series is
not part of this normalization. -/
theorem positive_mass_exceeds_fixed_fraction :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, ∃ Y : ℕ, N < Y ∧ Even Y ∧
      c*Y ≤ (Real.log Y)^2 * rankSevenPositiveMass Y := by
  let C := (245760000:ℝ)*176688^6
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨1/(49152*C),by positivity,?_⟩
  intro N
  obtain ⟨X₀,ht⟩ := rank_seven_positive_mass_every_scale
  let X := max X₀ (N+2)
  have hX : 1 < X := by dsimp [X]; omega
  have hlX : 0 < Real.log X := Real.log_pos (by exact_mod_cast hX)
  obtain ⟨Y,hXY,hYX,he,hM⟩ := ht X (le_max_left _ _)
  change (X:ℝ)/(C*(Real.log X)^2) ≤ rankSevenPositiveMass Y at hM
  have hpos : 0 ≤ rankSevenPositiveMass Y :=
    (div_nonneg (Nat.cast_nonneg _) (mul_nonneg hC.le (sq_nonneg _))).trans hM
  have hlY := Real.log_le_log (Nat.cast_pos.mpr (show 0 < X by omega))
    (Nat.cast_le.mpr hXY.le : (X:ℝ) ≤ Y)
  have hsq := pow_le_pow_left₀ hlX.le hlY 2
  have h₁ := (div_le_iff₀ (by positivity : 0 < C*(Real.log X)^2)).mp hM
  have h₂ : (Y:ℝ) ≤ 49152*X := by exact_mod_cast hYX
  refine ⟨Y,by dsimp [X] at hXY; omega,he,?_⟩
  rw [one_div, ← div_eq_inv_mul, div_le_iff₀ (by positivity)]
  nlinarith only [h₂, h₁, mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hsq hpos) hC.le]

end GoldbachBridge.RoughReflection
