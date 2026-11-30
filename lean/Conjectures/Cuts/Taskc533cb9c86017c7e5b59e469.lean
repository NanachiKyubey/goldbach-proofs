import Conjectures.Goldbach.UnconditionalMinorFiveSixths
import Conjectures.Goldbach.FareyHyperbolaRectangles
open Finset

namespace RoadSpacing

noncomputable def nearCount (L X x : ℝ) : Finset ℕ := by
  classical
  exact (Icc 1 ⌊L⌋₊).filter (fun m => ∃ z : ℤ, |(m:ℝ)*x-z| ≤ L/X)

theorem count_bound (L X x : ℝ) (hL : 0 ≤ L) (hX : 0 < X) (a : ℤ) (q : ℕ)
    (hq : 0 < q) (hcop : a.natAbs.Coprime q)
    (hap : |x-(a:ℝ)/q| ≤ 1/(q:ℝ)^2) :
    ((nearCount L X x).card:ℝ)  ≤  10*(L/q+(q:ℝ)*L/X+L^2/X) := by
  classical
  let F := nearCount L X x
  let E := L/X
  let b := q / 2 + 1
  let w (m : ℕ) : ℤ := if h : ∃ z : ℤ, |(m:ℝ)*x-z| ≤ E then Classical.choose h else 0
  let v (m : ℕ) : ℝ := (m:ℝ)*x-w m
  let code (m : ℕ) := ⌊2*(q:ℝ)*(v m+E)⌋₊
  let pair (m : ℕ) := (m / b,code m)
  have hqR : (0:ℝ)<q := by exact_mod_cast hq
  have hb : 0 < b := by dsimp [b]; omega
  have hE : 0  ≤  E := div_nonneg hL hX.le
  have hinfo {m : ℕ} (hm : m ∈ F) : 1 ≤ m ∧ (m:ℝ) ≤ L ∧ |v m| ≤ E := by
    obtain ⟨hI,hex⟩ := mem_filter.mp hm
    have hI' : m ∈ Icc 1 ⌊L⌋₊ := hI
    have hex' : ∃ z : ℤ, |(m:ℝ)*x-z| ≤ E := hex
    refine ⟨(mem_Icc.mp hI').1,(Nat.le_floor_iff hL).mp (mem_Icc.mp hI').2,?_⟩
    simpa [v,w,hex'] using Classical.choose_spec hex'
  have hc : IsCoprime a (q:ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop)
  have dsep := OAI.Problem337.RationalPhaseSpacing.separation_of_rational_approximation x a q hq hc hap
  have hinj : Set.InjOn pair (F : Set ℕ) := by
    intro m hm n hn hp
    by_contra hne
    have hz : (m:ℤ)-(n:ℤ) ≠ 0 := by exact_mod_cast (sub_ne_zero.mpr (by exact_mod_cast hne : (m:ℤ) ≠ n))
    have hblock : m/b = n/b := congrArg Prod.fst hp
    have hnmod := Nat.mod_lt n hb
    have hmmod := Nat.mod_lt m hb
    have heM := Nat.mod_add_div m b
    have heN := Nat.mod_add_div n b
    rw [hblock] at heM
    have hspan : 2 * |(m:ℤ)-(n:ℤ)|  ≤  (q:ℤ) := by
      obtain hlt | hge := lt_or_ge m n
      · rw [abs_of_nonpos (by exact_mod_cast (sub_nonpos.mpr (by exact_mod_cast hlt.le : (m:ℤ) ≤ n)))]
        dsimp [b] at *
        omega
      · rw [abs_of_nonneg (by exact_mod_cast (sub_nonneg.mpr (by exact_mod_cast hge : (n:ℤ) ≤ m)))]
        dsimp [b] at *
        omega
    have hsep := dsep _ hz hspan (w m-w n)
    have heq : x*(((m:ℤ)-(n:ℤ):ℤ):ℝ) - ((w m-w n:ℤ):ℝ) = v m-v n := by
      push_cast
      dsimp only [v]
      ring
    rw [heq] at hsep
    have hsame : code m = code n := congrArg Prod.snd hp
    have hlo (i : ℕ) (hi : i ∈ F) : (code i:ℝ)  ≤  2*(q:ℝ)*(v i+E) := by
      apply Nat.floor_le
      have hh := (abs_le.mp (hinfo hi).2.2).1
      exact mul_nonneg (by positivity) (by linarith)
    have hhi (i : ℕ) : 2*(q:ℝ)*(v i+E) < (code i:ℝ)+1 := Nat.lt_floor_add_one _
    have him := hlo m hm; have hin := hlo n hn
    have hmi := hhi m; have hni := hhi n
    rw [hsame] at him hmi
    apply (not_lt_of_ge hsep)
    rw [abs_sub_lt_iff]
    constructor <;> apply (lt_div_iff₀ (by positivity : (0:ℝ)<2*q)).mpr <;> linarith
  have himage : F.image pair ⊆ ((range (⌊L⌋₊ / b + 1)) ×ˢ (range (⌊4*(q:ℝ)*E⌋₊ + 1))) := by
    intro y hy
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hy
    obtain ⟨hm1,hmL,hmv⟩ := hinfo hm
    apply mem_product.mpr
    refine ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right ((Nat.le_floor_iff hL).mpr hmL))),?_⟩
    apply mem_range.mpr
    apply Nat.lt_succ_of_le
    apply Nat.floor_le_floor
    have hl := (abs_le.mp hmv).2
    nlinarith [mul_le_mul_of_nonneg_left hl hqR.le]
  have hcards := (Finset.card_le_card himage)
  rw [Finset.card_image_of_injOn hinj,card_product,card_range,card_range] at hcards
  have hbR : (q:ℝ)  ≤  2*(b:ℝ) := by exact_mod_cast (show q  ≤  2*b by dsimp [b]; omega)
  have hblocknum : ((⌊L⌋₊/b:ℕ):ℝ)  ≤  2*L/q := by
    have hm : ((⌊L⌋₊/b:ℕ):ℝ)*b  ≤  L := (show ((⌊L⌋₊/b:ℕ):ℝ)*b  ≤  ⌊L⌋₊ by
      exact_mod_cast Nat.div_mul_le_self ⌊L⌋₊ b).trans (Nat.floor_le hL)
    apply (le_div_iff₀ hqR).mpr
    nlinarith [mul_le_mul_of_nonneg_left hbR (Nat.cast_nonneg (α := ℝ) (⌊L⌋₊/b))]
  have hfull : (F.card:ℝ)  ≤  (2*L/q+1)*(4*(q:ℝ)*E+1) := by
    have hh : (F.card:ℝ)  ≤  ((⌊L⌋₊/b:ℕ)+1:ℕ)*(⌊4*(q:ℝ)*E⌋₊+1:ℕ) := by exact_mod_cast hcards
    push_cast at hh
    refine hh.trans ?_
    gcongr
    exact Nat.floor_le (by positivity)
  by_cases hempty : F.Nonempty
  · obtain ⟨m,hm⟩ := hempty
    obtain ⟨hm1,hmL,hmv⟩ := hinfo hm
    have one : 1  ≤  2*(L/q+(q:ℝ)*E) := by
      by_cases hspan : 2*m ≤ q
      · have hs := dsep (m:ℤ) (by exact_mod_cast (show m≠0 by omega)) (by
          rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact_mod_cast hspan) (w m)
        have hu : 1/(2*(q:ℝ))  ≤  E := by
          apply hs.trans
          simpa [v,mul_comm] using hmv
        have hd := (div_le_iff₀ (by positivity : (0:ℝ)<2*q)).mp hu
        linarith [div_nonneg hL hqR.le]
      · have hle : (q:ℝ)  ≤  2*(m:ℝ) := by exact_mod_cast (show q  ≤  2*m by omega)
        have hu : 1  ≤  2*L/(q:ℝ) := by rw [le_div_iff₀ hqR]; linarith
        rw [mul_div_assoc] at hu
        linarith [mul_nonneg hqR.le hE]
    change (F.card:ℝ)  ≤  _
    calc
      _ ≤ (2*L/q+1)*(4*(q:ℝ)*E+1) := hfull
      _ = 8*(L*E)+2*(L/q)+4*((q:ℝ)*E)+1 := by field_simp; ring
      _ ≤ 10*(L/q+(q:ℝ)*E+L*E) := by
        linarith only [one,div_nonneg hL hqR.le,mul_nonneg hqR.le hE,mul_nonneg hL hE]
      _ = _ := by dsimp only [E]; ring
  · rw [show nearCount L X x = ∅ from not_nonempty_iff_eq_empty.mp hempty]
    simp only [card_empty,Nat.cast_zero]
    positivity

end RoadSpacing
open Finset

namespace RoadDyadic

theorem sum_bound {ι : Type*} [DecidableEq ι] (F : Finset ι) (f : ι → ℝ)
    (K : ℕ) (A B : ℝ) (hA : 0 ≤ A) (bad : ℕ → Finset ι)
    (hbase : ∀ s ∈ F, f s ≤ A)
    (hgood : ∀ j < K, ∀ s ∈ F, s ∉ bad (j+1) → f s ≤ A/(2:ℝ)^(j+1))
    (hcard : ∀ j < K, ((bad (j+1)).card:ℝ) ≤ B*(2:ℝ)^(j+1)) :
    (∑ s ∈ F, f s) ≤ (F.card:ℝ)*(A/(2:ℝ)^K)+(K:ℝ)*(2*A*B) := by
  let toll := fun (j : ℕ) (s : ι) => if s ∈ bad (j+1) then A/(2:ℝ)^j else 0
  have ht (j : ℕ) (s : ι) : 0 ≤ toll j s := by dsimp [toll]; split_ifs <;> positivity
  have hpoint (s : ι) (hs : s ∈ F) : ∀ k ≤ K,
      f s ≤ A/(2:ℝ)^k+∑ j ∈ range k, toll j s := by
    intro k hk
    induction k with
    | zero => simpa using hbase s hs
    | succ k ih =>
      rw [sum_range_succ]
      by_cases hb : s ∈ bad (k+1)
      · have ih' := ih (by omega)
        have he : toll k s = A/(2:ℝ)^k := by simp [toll,hb]
        rw [he]
        linarith [div_nonneg hA (by positivity : (0:ℝ) ≤ 2^(k+1))]
      · exact (hgood k (by omega) s hs hb).trans (by
          have hp := sum_nonneg (fun j (_hj : j ∈ range k) => ht j s)
          linarith [ht k s])
  have htoll (j : ℕ) (hj : j < K) : (∑ s ∈ F, toll j s) ≤ 2*A*B := by
    have heq : (∑ s ∈ F, toll j s) = ((F.filter (fun s => s ∈ bad (j+1))).card:ℝ) * (A/(2:ℝ)^j) := by
      simp only [toll, ←sum_filter, sum_const, nsmul_eq_mul]
    have hsub : F.filter (fun s => s ∈ bad (j+1)) ⊆ bad (j+1) := by
      intro s hs
      exact (mem_filter.mp hs).2
    rw [heq]
    calc
      _ ≤ (B*(2:ℝ)^(j+1))*(A/(2:ℝ)^j) :=
        mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card hsub)).trans (hcard j hj))
          (by positivity)
      _ = _ := by rw [pow_succ]; field_simp
  calc
    _ ≤ ∑ s ∈ F, (A/(2:ℝ)^K + ∑ j ∈ range K, toll j s) :=
      sum_le_sum fun s hs => hpoint s hs K le_rfl
    _ = (F.card:ℝ)*(A/(2:ℝ)^K) + ∑ j ∈ range K, ∑ s ∈ F, toll j s := by
      rw [sum_add_distrib,sum_comm (s := F) (t := range K)]
      simp only [sum_const,nsmul_eq_mul]
    _ ≤ (F.card:ℝ)*(A/(2:ℝ)^K) + ∑ _j ∈ range K, 2*A*B := by
      exact add_le_add le_rfl (sum_le_sum fun j hj => htoll j (mem_range.mp hj))
    _ = _ := by simp

theorem sum_bound_at_height {ι : Type*} [DecidableEq ι] (F : Finset ι) (f : ι → ℝ)
    (T A B : ℝ) (hT : 1 ≤ T) (hA : 0 ≤ A) (hB : 0 ≤ B) (bad : ℕ → Finset ι)
    (hbase : ∀ s ∈ F, f s ≤ A)
    (hgood : ∀ j : ℕ, (2:ℝ)^j ≤ T → ∀ s ∈ F, s ∉ bad j → f s ≤ A/(2:ℝ)^j)
    (hcard : ∀ j : ℕ, (2:ℝ)^j ≤ T → ((bad j).card:ℝ) ≤ B*(2:ℝ)^j) :
    (∑ s ∈ F, f s) ≤ 2*(F.card:ℝ)*A/T + 4*Real.log T*A*B := by
  let M := ⌊T⌋₊
  let K := Nat.log 2 M
  have hM : 1 ≤ M := (Nat.le_floor_iff (by linarith)).mpr (by simpa using hT)
  have hloN : 2^K ≤ M := Nat.pow_log_le_self 2 (by omega)
  have hhiN : M < 2^(K+1) := Nat.lt_pow_succ_log_self (by norm_num) M
  have hlo : (2:ℝ)^K ≤ T := (calc
    (2:ℝ)^K ≤ (M:ℝ) := by exact_mod_cast hloN
    _ ≤ T := Nat.floor_le (by linarith))
  have hhi : T ≤ 2*(2:ℝ)^K := by
    have hhi' : (M:ℝ)+1 ≤ (2:ℝ)^(K+1) := by exact_mod_cast hhiN
    have hf : T < (M:ℝ)+1 := Nat.lt_floor_add_one T
    rw [pow_succ] at hhi'
    linarith
  have hlog2 : (1/2:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hklog : (K:ℝ) ≤ 2*Real.log T := by
    have h := Real.log_le_log (by positivity : 0<(2:ℝ)^K) hlo
    rw [Real.log_pow] at h
    linarith [mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg (α:=ℝ) K)]
  have hr {j : ℕ} (hj : j < K) : (2:ℝ)^(j+1) ≤ T :=
    (pow_le_pow_right₀ (by norm_num) (show j+1≤K by omega)).trans hlo
  refine (sum_bound F f K A B hA bad hbase
    (fun j hj => hgood (j+1) (hr hj)) (fun j hj => hcard (j+1) (hr hj))).trans ?_
  have hdiv : A/(2:ℝ)^K ≤ 2*A/T := by
    rw [div_le_div_iff₀ (by positivity) (by linarith : 0<T)]
    linarith [mul_le_mul_of_nonneg_left hhi hA]
  calc
    _ ≤ (F.card:ℝ)*(2*A/T) + (2*Real.log T)*(2*A*B) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hdiv (by positivity))
        (mul_le_mul_of_nonneg_right hklog (by positivity))
    _ = _ := by ring

theorem log_power_absorb (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X → (1+Real.log X)^12 ≤ C*X^ε := by
  let d := ε/12
  have hd : 0 < d := by dsimp [d]; positivity
  refine ⟨(1+d⁻¹)^12,by positivity,?_⟩
  intro X hX
  have hx : 1 ≤ X := by linarith
  have hx0 : 0 ≤ X := by linarith
  have hu := Real.log_le_rpow_div hx0 hd
  have h1 := Real.one_le_rpow hx hd.le
  have hb : 1+Real.log X ≤ (1+d⁻¹)*X^d := by
    rw [div_eq_mul_inv] at hu
    linarith
  calc
    _ ≤ ((1+d⁻¹)*X^d)^12 := pow_le_pow_left₀ (by linarith [Real.log_nonneg hx]) hb _
    _ = (1+d⁻¹)^12 * X^ε := by
      rw [mul_pow,←Real.rpow_mul_natCast hx0]
      congr 2
      dsimp [d]
      ring

theorem vaughan_sum_bound {ι : Type*} [DecidableEq ι] (ε V Cb : ℝ)
    (hε : 0 < ε) (hV : 0 < V) (hCb : 0 < Cb) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X D : ℝ) (q : ℕ), 2 ≤ X → 0 ≤ D → 0 < q →
      ∀ (F : Finset ι) (f : ι → ℝ) (bad : ℕ → Finset ι),
      let T := X^(3/8:ℝ)
      let B := D/(q:ℝ)+(q:ℝ)*D/X+D^2/T
      let A := V*(1+Real.log X)^8*X^2
      (F.card:ℝ) ≤ 8*D^2 →
      (∀ s ∈ F, f s ≤ A) →
      (∀ j : ℕ, (2:ℝ)^j ≤ T → ∀ s ∈ F, s ∉ bad j → f s ≤ A/(2:ℝ)^j) →
      (∀ j : ℕ, (2:ℝ)^j ≤ T → ((bad j).card:ℝ) ≤ Cb*X^(ε/2)*(2:ℝ)^j*B) →
      (∑ s ∈ F, f s) ≤ C*X^(2+ε)*B := by
  obtain ⟨Cl,hCl,hlog⟩ := log_power_absorb (ε/2) (by linarith)
  refine ⟨(16+4*Cb)*V*Cl,by positivity,?_⟩
  intro X D q hX hD hq F f bad T B A hF hbase hgood hcard
  let H := 1+Real.log X
  let P := X^(ε/2)
  have hx1 : 1 ≤ X := by linarith
  have hx : 0 < X := by linarith
  have hH : 1 ≤ H := by dsimp [H]; linarith [Real.log_nonneg hx1]
  have hP : 1 ≤ P := Real.one_le_rpow hx1 (by linarith)
  have hT : 1 ≤ T := Real.one_le_rpow hx1 (by norm_num)
  have hTP : 0 < T := by linarith
  have hH0 : 0 ≤ H := by linarith
  have hP0 : 0 ≤ P := by linarith
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hA : 0 ≤ A := by change 0 ≤ V*H^8*X^2; positivity
  have hTX : T ≤ X := by
    simpa [T] using Real.rpow_le_rpow_of_exponent_le hx1 (show (3/8:ℝ) ≤ 1 by norm_num)
  have hlogT : Real.log T ≤ H := by
    have ht := Real.log_le_log hTP hTX
    change Real.log T ≤ 1+Real.log X
    linarith
  have hb' (j : ℕ) (hj : (2:ℝ)^j ≤ T) :
      ((bad j).card:ℝ) ≤ (Cb*P*B)*(2:ℝ)^j := by
    apply (hcard j hj).trans
    dsimp only [P]
    apply le_of_eq
    ring
  have htotal := sum_bound_at_height F f T A (Cb*P*B) hT hA (by positivity) bad hbase hgood hb'
  have hterm : D^2/T ≤ B := by
    change D^2/T ≤ D/(q:ℝ)+(q:ℝ)*D/X+D^2/T
    linarith [div_nonneg hD (Nat.cast_nonneg (α:=ℝ) q), div_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) q) hD) hx.le]
  have h8 : H^8 ≤ H^12 := pow_le_pow_right₀ hH (by norm_num)
  have h9 : H^9 ≤ H^12 := pow_le_pow_right₀ hH (by norm_num)
  have first : 2*(F.card:ℝ)*A/T ≤ 16*V*(H^12*X^2)*B*P := by
    calc
      _ ≤ 2*(8*D^2)*A/T := by gcongr
      _ = 16*V*(H^8*X^2)*(D^2/T) := by dsimp only [A,H]; ring
      _ ≤ 16*V*(H^12*X^2)*B := by gcongr
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hP
  have second : 4*Real.log T*A*(Cb*P*B) ≤ 4*Cb*V*(H^12*X^2)*B*P := by
    calc
      _ ≤ 4*H*A*(Cb*P*B) := by gcongr
      _ = 4*Cb*V*(H^9*X^2)*B*P := by dsimp only [A,H]; ring
      _ ≤ _ := by gcongr
  have hPP : P*P = X^ε := by
    dsimp only [P]
    rw [←Real.rpow_add hx]
    congr 1
    ring
  have hXP : X^(2+ε) = X^2*X^ε := by rw [Real.rpow_add hx,Real.rpow_two]
  calc
    _ ≤ (16+4*Cb)*V*H^12*X^2*B*P := by linarith
    _ ≤ (16+4*Cb)*V*(Cl*P)*X^2*B*P := by
      gcongr
      exact hlog X hX
    _ = _ := by rw [hXP,←hPP]; ring

theorem separation_at_height {X D R : ℝ} (hX : 65536 ≤ X)
    (hD : D ≤ X^(3/8:ℝ)) (hR : R ≤ X^(3/8:ℝ)) (hR₀ : 0 ≤ R) :
    8*D*R < X := by
  have hx : 0 < X := by linarith
  have hn : (16:ℝ) ≤ X^(1/4:ℝ) := by
    have h := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ 16^4) (show (16:ℝ)^4 ≤ X by norm_num at hX ⊢; linarith)
      (show (0:ℝ)≤1/4 by norm_num)
    rw [←Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤16)] at h
    norm_num at h
    exact h
  have hp := Real.rpow_pos_of_pos hx (3/8:ℝ)
  calc
    8*D*R ≤ 8*X^(3/8:ℝ)*X^(3/8:ℝ) := by gcongr
    _ < X^(1/4:ℝ)*X^(3/8:ℝ)*X^(3/8:ℝ) := by gcongr; linarith
    _ = X := by rw [←Real.rpow_add hx,←Real.rpow_add hx]; norm_num

theorem bad_card_absorb (ε V : ℝ) (hε : 0 < ε) (hV : 0 < V) :
    ∃ Cb : ℝ, 0 < Cb ∧ ∀ (X D R y : ℝ) (q : ℕ), 2 ≤ X → 0 ≤ D → 0 ≤ R → 0 < q →
      R ≤ X^(3/8:ℝ) →
      y ≤ 960*(1+Real.log X)*(V*X^(ε/8))^2*R*(D/q+(q:ℝ)*D/X+D^2*R/X) →
      y ≤ Cb*X^(ε/2)*R*(D/q+(q:ℝ)*D/X+D^2/X^(3/8:ℝ)) := by
  obtain ⟨Cl,hCl,hlog⟩ := log_power_absorb (ε/4) (by linarith)
  refine ⟨960*Cl*V^2,by positivity,?_⟩
  intro X D R y q hX hD hR hq hRT hold
  have hx : 0 < X := by linarith
  have hx1 : 1 ≤ X := by linarith
  let T := X^(3/8:ℝ)
  have hp : 0 < T := Real.rpow_pos_of_pos hx _
  have hTT : T*T ≤ X := by
    dsimp only [T]
    rw [←Real.rpow_add hx]
    simpa using Real.rpow_le_rpow_of_exponent_le hx1 (show (3/8:ℝ)+3/8 ≤ 1 by norm_num)
  have hrx : R*T ≤ X := (mul_le_mul_of_nonneg_right hRT hp.le).trans hTT
  have hlast : D^2*R/X ≤ D^2/T := by
    rw [div_le_div_iff₀ hx hp]
    linarith [mul_le_mul_of_nonneg_left hrx (sq_nonneg D)]
  have hh : 1+Real.log X ≤ Cl*X^(ε/4) := by
    have hh1 : 1 ≤ 1+Real.log X := by linarith [Real.log_nonneg hx1]
    exact (le_self_pow₀ hh1 (by norm_num : (12:ℕ) ≠ 0)).trans (hlog X hX)
  have hpow : X^(ε/4)*(X^(ε/8))^2 = X^(ε/2) := by
    rw [←Real.rpow_mul_natCast hx.le,←Real.rpow_add hx]
    congr 1
    push_cast
    ring
  calc
    _ ≤ 960*(1+Real.log X)*(V*X^(ε/8))^2*R*(D/q+(q:ℝ)*D/X+D^2*R/X) := hold
    _ ≤ 960*(Cl*X^(ε/4))*(V*X^(ε/8))^2*R*(D/q+(q:ℝ)*D/X+D^2/T) := by gcongr
    _ = (960*Cl*V^2)*X^(ε/2)*R*(D/q+(q:ℝ)*D/X+D^2/T) := by rw [←hpow]; ring
end RoadDyadic

open Finset OAI.Problem337

namespace FractionShiftAbel

noncomputable def z (y : ℝ) (n : ℕ) : ℂ :=
  (ArithmeticFunction.vonMangoldt n : ℂ) *
  Complex.exp (↑(2 * Real.pi * (n:ℝ) * y) * Complex.I)

theorem prefix_bound (X y : ℝ) (hX : 2 ≤ X) (q : ℕ) (a : ℤ)
    (hq : 0 < q) (hcop : IsCoprime a (q:ℤ))
    (ha : |y - (a:ℝ)/q| ≤ 1/(q:ℝ)^2)
    (k : ℕ) (hk : (k:ℝ) ≤ X) :
    ‖∑ j ∈ range (k+1), z y j‖ ≤
      3200 * (1+Real.log X)^4 * Vaughan.approximationEnvelope X q := by
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hX0 : 0 < X := by linarith
  have hlog : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have hL : 1 ≤ (1+Real.log X)^4 := one_le_pow₀ (by linarith)
  have hE := Vaughan.approximationEnvelope_nonneg X q hX0.le
  have hset : range (k+1) = insert 0 (Ioc 0 k) := by ext j; simp
  have hzero : z y 0 = 0 := by simp [z]
  have hz : ‖∑ j ∈ range (k+1), z y j‖ = ‖∑ j ∈ Ioc 0 k, z y j‖ := by
    rw [hset, sum_insert (by simp), hzero, zero_add]
  rw [hz]
  by_cases hgood : q ≤ k ∧ 32 ≤ k
  · have h32 : (32:ℝ) ^ (2/5:ℝ) = 4 := by
      rw [show (32:ℝ) = 2^5 by norm_num, ←Real.rpow_natCast_mul (by norm_num)]
      norm_num
    have hk32 : (32:ℝ) ≤ k := by exact_mod_cast hgood.2
    have hp : 2 ≤ (k:ℝ)^(2/5:ℝ) := by
      have h := Real.rpow_le_rpow (by norm_num : (0:ℝ)≤32) hk32 (by norm_num : (0:ℝ)≤2/5)
      rw [h32] at h
      linarith
    have hv := Vaughan.vonMangoldt_sum_bound y a q hq hcop ha k hgood.1 hp
    have hEq : (∑ j ∈ Ioc 0 k, z y j) =
        Vaughan.weightedSum (Ioc 0 k) (fun j => VaughanBilinear.phase (y*j)) ArithmeticFunction.vonMangoldt := by
      unfold Vaughan.weightedSum z
      apply sum_congr rfl
      intro j hj
      dsimp only
      rw [VaughanBilinear.phase_eq_geometric_phase]
      push_cast
      ring_nf
    have hs : Vaughan.typeIILogScale k ≤ 2*(1+Real.log X) := by
      unfold Vaughan.typeIILogScale
      have hkpos : 0 < (k:ℝ) := by linarith
      have hlog' := Real.log_le_log hkpos hk
      rw [Real.log_mul (by norm_num) hkpos.ne']
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    have hen : Vaughan.approximationEnvelope k q ≤ Vaughan.approximationEnvelope X q := by
      unfold Vaughan.approximationEnvelope
      gcongr
    rw [hEq]
    apply hv.trans
    calc
      200 * Vaughan.typeIILogScale k^4 * Vaughan.approximationEnvelope k q ≤
          200 * (2*(1+Real.log X))^4 * Vaughan.approximationEnvelope X q := by
            have hn := zero_le_one.trans (Vaughan.one_le_typeIILogScale k)
            exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hs 4) (by norm_num))
              hen (Vaughan.approximationEnvelope_nonneg k q (by positivity)) (by positivity)
      _ = _ := by ring
  · have hsqrt : 1 ≤ Real.sqrt (X*q) := Real.le_sqrt_of_sq_le (by nlinarith)
    have hs : (k:ℝ) ≤ 32 * Real.sqrt (X*q) := by
      by_cases hqk : q ≤ k
      · have hsmall : k < 32 := by omega
        have hsmall' : (k:ℝ) ≤ 32 := by exact_mod_cast hsmall.le
        linarith
      · have hkq : (k:ℝ) ≤ q := Nat.cast_le.mpr (by omega)
        have hs' : (k:ℝ) ≤ Real.sqrt (X*q) := Real.le_sqrt_of_sq_le (by
          rw [sq]; exact mul_le_mul hk hkq (by positivity) hX0.le)
        linarith
    have henv : Real.sqrt (X*q) ≤ Vaughan.approximationEnvelope X q := by
      unfold Vaughan.approximationEnvelope
      have hr := Real.rpow_nonneg hX0.le (4/5:ℝ)
      have hd : 0 ≤ X / Real.sqrt q := by positivity
      linarith
    have hnorm (j : ℕ) (hj : j ∈ Ioc 0 k) : ‖z y j‖ ≤ Real.log X := by
      obtain ⟨hj0,hjk⟩ := mem_Ioc.mp hj
      have hj' : (0:ℝ) < j := by exact_mod_cast hj0
      have hjX : (j:ℝ) ≤ X := (Nat.cast_le.mpr hjk).trans hk
      simp [z, Complex.norm_exp, Complex.mul_re, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log hj' hjX)
    have hpow : Real.log X ≤ (1+Real.log X)^4 := by
      exact (show Real.log X ≤ 1+Real.log X by linarith).trans
        (le_self_pow₀ (by linarith) (by decide))
    calc
      _ ≤ ∑ j ∈ Ioc 0 k, ‖z y j‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Ioc 0 k, Real.log X := sum_le_sum hnorm
      _ = (k:ℝ) * Real.log X := by simp
      _ ≤ (32 * Vaughan.approximationEnvelope X q) * (1+Real.log X)^4 := by
        exact mul_le_mul (hs.trans (by gcongr)) hpow hlog (by positivity)
      _ ≤ _ := by nlinarith [mul_nonneg hE (pow_nonneg (show 0≤1+Real.log X by linarith) 4)]

end FractionShiftAbel


open Finset

namespace FractionShiftAbel

theorem smooth_prefix_bound (w : ℝ → ℝ) (hw : ContDiff ℝ ⊤ w) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℝ), 2 ≤ X → ∀ (b : ℕ → ℂ) (B : ℝ), 0 ≤ B →
      (∀ k ≤ ⌊X⌋₊, ‖∑ j ∈ range (k+1), b j‖ ≤ B) →
      ‖∑ j ∈ range (⌊X⌋₊+1), w ((j:ℝ)/X) • b j‖ ≤ C * B := by
  obtain ⟨U, hU⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0:ℝ) 1) hw.continuous.continuousOn
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0:ℝ) 1) (hw.continuous_deriv (by decide)).continuousOn
  refine ⟨|U|+|D|+1, by positivity, ?_⟩
  intro X hX b B hB hprefix
  let N := ⌊X⌋₊
  let f (j : ℕ) := w ((j:ℝ)/X)
  have hXpos : 0 < X := by linarith
  have hNX : (N:ℝ) ≤ X := Nat.floor_le hXpos.le
  have hmem (j : ℕ) (hj : j ≤ N) : (j:ℝ)/X ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨by positivity, (div_le_one hXpos).mpr ?_⟩
    exact (Nat.cast_le.mpr hj).trans hNX
  have hstep (i : ℕ) (hi : i < N) : ‖f (i+1)-f i‖ ≤ |D| / X := by
    have h := (convex_Icc (𝕜:=ℝ) 0 1).norm_image_sub_le_of_norm_deriv_le
      (fun x _ => (hw.differentiable (by decide)) x)
      (fun x hx => (hD x hx).trans (le_abs_self D))
      (hmem i hi.le) (hmem (i+1) hi)
    have hd : (((i+1:ℕ):ℝ)/X - (i:ℝ)/X) = 1/X := by push_cast; ring
    simpa only [f, hd, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hXpos), mul_one_div] using h
  have hvariation :
      ‖∑ i ∈ range N, (f (i+1)-f i) • (∑ j ∈ range (i+1), b j)‖ ≤ |D| *B := by
    calc
      _ ≤ ∑ i ∈ range N, ‖(f (i+1)-f i) • (∑ j ∈ range (i+1), b j)‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ range N, (|D|/X)*B := by
        apply sum_le_sum
        intro i hi
        rw [norm_smul]
        exact mul_le_mul (hstep i (mem_range.mp hi)) (hprefix i (mem_range.mp hi).le)
          (norm_nonneg _) (by positivity)
      _ = (|D| *B)/X * (N:ℝ) := by simp; ring
      _ ≤ (|D| *B)/X * X := mul_le_mul_of_nonneg_left hNX (by positivity)
      _ = _ := div_mul_cancel₀ _ hXpos.ne'
  change ‖∑ j ∈ range (N+1), f j • b j‖ ≤ _
  rw [Finset.sum_range_by_parts]
  simp only [Nat.add_sub_cancel]
  have hterm : ‖f N • (∑ j ∈ range (N+1), b j)‖ ≤ |U| * B := by
    rw [norm_smul]
    exact mul_le_mul ((hU _ (hmem N le_rfl)).trans (le_abs_self _)) (hprefix N le_rfl)
      (norm_nonneg _) (abs_nonneg _)
  exact (norm_sub_le ..).trans ((add_le_add hterm hvariation).trans (by nlinarith))

end FractionShiftAbel

namespace FractionShiftAbel

theorem smoothed_vaughan (w : ℝ → ℝ) (hw : ContDiff ℝ ⊤ w) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X y : ℝ), 2 ≤ X → ∀ (q : ℕ) (a : ℤ), 0 < q →
      IsCoprime a (q:ℤ) → |y-(a:ℝ)/q| ≤ 1/(q:ℝ)^2 →
      ‖∑ j ∈ Finset.range (⌊X⌋₊+1),
        (↑(ArithmeticFunction.vonMangoldt j * w ((j:ℝ)/X)) : ℂ) *
          Complex.exp (↑(2*Real.pi*(j:ℝ)*y)*Complex.I)‖ ≤
        C * (1+Real.log X)^4 * (X/Real.sqrt q + X^(4/5:ℝ) + Real.sqrt (X*q)) := by
  obtain ⟨D,hD,h⟩ := smooth_prefix_bound w hw
  refine ⟨D*3200, by positivity, ?_⟩
  intro X y hX q a hq hc ha
  let E := OAI.Problem337.Vaughan.approximationEnvelope X q
  let B := 3200*(1+Real.log X)^4*E
  have hE : 0 ≤ E := OAI.Problem337.Vaughan.approximationEnvelope_nonneg X q (by linarith)
  have hpre (k : ℕ) (hk : k ≤ ⌊X⌋₊) : ‖∑ j ∈ Finset.range (k+1), z y j‖ ≤ B :=
    prefix_bound X y hX q a hq hc ha k ((Nat.cast_le.mpr hk).trans (Nat.floor_le (by linarith)))
  have hh := h X hX (z y) B (by dsimp [B]; positivity) hpre
  calc
    _ = ‖∑ j ∈ Finset.range (⌊X⌋₊+1), w ((j:ℝ)/X) • z y j‖ := by
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      simp only [z, Complex.real_smul, Complex.ofReal_mul]
      ring
    _ ≤ D*B := hh
    _ = _ := by
      dsimp [B,E,OAI.Problem337.Vaughan.approximationEnvelope]
      ring

end FractionShiftAbel

namespace FractionShiftAbel

theorem denominator_dichotomy (X R y : ℝ) (hX : 2 ≤ X) (hR : 1 ≤ R)
    (hRX : R ≤ X^(3/8:ℝ)) :
    (∃ r : ℕ, 0 < r ∧ (r:ℝ) ≤ R ∧ ∃ b : ℤ, |(r:ℝ)*y-b| ≤ R/X) ∨
    ∃ (q : ℕ) (a : ℤ), 0 < q ∧ IsCoprime a (q:ℤ) ∧
      |y-(a:ℝ)/q| ≤ 1/(q:ℝ)^2 ∧ R ≤ (q:ℝ) ∧ (q:ℝ) ≤ X/R := by
  have hX0 : 0<X := by linarith
  have hR0 : 0<R := by linarith
  have hRX' : R ≤ X := hRX.trans ((Real.rpow_le_rpow_of_exponent_le (by linarith : 1≤X)
    (by norm_num : (3/8:ℝ)≤1)).trans_eq (Real.rpow_one X))
  let n := ⌊X/R⌋₊
  have hn : 0 < n := Nat.floor_pos.mpr ((one_le_div hR0).mpr hRX')
  obtain ⟨u,hu,hun⟩ := Real.exists_rat_abs_sub_le_and_den_le y hn
  have hq : (0:ℝ) < u.den := by exact_mod_cast u.pos
  have hqN : (u.den:ℝ) ≤ n := by exact_mod_cast hun
  have hn0 : (0:ℝ)<n := by exact_mod_cast hn
  have hsize : (u.den:ℝ) ≤ X/R := hqN.trans (Nat.floor_le (by positivity))
  have hden : (u.den:ℝ) ≤ n+1 := by linarith
  have hsharp : |y-(u.num:ℝ)/u.den| ≤ 1/(((n:ℝ)+1)*u.den) := by
    simpa only [Rat.cast_def] using hu
  by_cases hsmall : (u.den:ℝ) ≤ R
  · left
    refine ⟨u.den, u.pos, hsmall, u.num, ?_⟩
    have hfl : X/R < (n:ℝ)+1 := Nat.lt_floor_add_one (X/R)
    have hr : 1/((n:ℝ)+1) ≤ R/X := by
      apply (div_le_div_iff₀ (by positivity) hX0).mpr
      linarith only [(div_lt_iff₀ hR0).mp hfl]
    calc
      |(u.den:ℝ)*y-u.num| = |(y-(u.num:ℝ)/u.den)*(u.den:ℝ)| := by
        congr 1
        field_simp
      _ = |y-(u.num:ℝ)/u.den| * (u.den:ℝ) := by rw [abs_mul, abs_of_pos hq]
      _ ≤ (1/(((n:ℝ)+1)*u.den))*(u.den:ℝ) := mul_le_mul_of_nonneg_right hsharp hq.le
      _ = 1/((n:ℝ)+1) := by field_simp
      _ ≤ _ := hr
  · right
    refine ⟨u.den,u.num,u.pos,u.isCoprime_num_den, hsharp.trans ?_,le_of_not_ge hsmall,hsize⟩
    exact one_div_le_one_div_of_le (by positivity) (by rw [sq]; gcongr)

theorem middle_envelope (X R q : ℝ) (hX : 2 ≤ X) (hR : 1 ≤ R)
    (hRX : R ≤ X^(3/8:ℝ)) (hqlo : R ≤ q) (hqhi : q ≤ X/R) :
    X/Real.sqrt q + X^(4/5:ℝ) + Real.sqrt (X*q) ≤ 3*X/Real.sqrt R := by
  have hR0 : 0<R := by linarith
  have hX0 : 0<X := by linarith
  have hq0 : 0 ≤ q := hR0.le.trans hqlo
  have hS := Real.sqrt_pos.mpr hR0
  have h1 : X/Real.sqrt q ≤ X/Real.sqrt R :=
    div_le_div_of_nonneg_left hX0.le hS (Real.sqrt_le_sqrt hqlo)
  have hsR : Real.sqrt R ≤ X^(1/5:ℝ) := by
    rw [Real.sqrt_eq_rpow]
    calc
      _ ≤ (X^(3/8:ℝ))^(1/2:ℝ) := Real.rpow_le_rpow hR0.le hRX (by norm_num)
      _ = X^((3/8:ℝ)*(1/2)) := (Real.rpow_mul hX0.le ..).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h2 : X^(4/5:ℝ) ≤ X/Real.sqrt R := by
    apply (le_div_iff₀ hS).mpr
    calc
      _ ≤ X^(4/5:ℝ)*X^(1/5:ℝ) := mul_le_mul_of_nonneg_left hsR (Real.rpow_nonneg hX0.le _)
      _ = X:= by rw [←Real.rpow_add hX0]; norm_num
  have h3 : Real.sqrt (X*q) ≤ X/Real.sqrt R := by
    apply (le_div_iff₀ hS).mpr
    rw [← Real.sqrt_mul (by positivity : 0≤X*q)]
    apply (Real.sqrt_le_iff).mpr
    exact ⟨hX0.le,by nlinarith only [mul_le_mul_of_nonneg_left ((le_div_iff₀ hR0).mp hqhi) hX0.le]⟩
  rw [mul_div_assoc]
  linarith

theorem pointwise_dichotomy (w : ℝ → ℝ) (hw : ContDiff ℝ ⊤ w) :
    ∃ K : ℝ, 0 < K ∧ ∀ X R y : ℝ, 2 ≤ X → 1 ≤ R → R ≤ X^(3/8:ℝ) →
    (∃ r : ℕ, 0 < r ∧ (r:ℝ) ≤ R ∧ ∃ b : ℤ, |(r:ℝ)*y-b| ≤ R/X) ∨
    ‖∑ j ∈ Finset.range (⌊X⌋₊+1),
        (↑(ArithmeticFunction.vonMangoldt j * w ((j:ℝ)/X)) : ℂ) *
          Complex.exp (↑(2*Real.pi*(j:ℝ)*y)*Complex.I)‖ ^ 2 ≤
      K*(1+Real.log X)^8*X^2/R := by
  obtain ⟨C,hC,h⟩ := smoothed_vaughan w hw
  refine ⟨9*C^2,by positivity,?_⟩
  intro X R y hX hR hRX
  rcases denominator_dichotomy X R y hX hR hRX with hnear | ⟨q,a,hq,hcop,ha,hlo,hhi⟩
  · exact Or.inl hnear
  · right
    have he := middle_envelope X R q hX hR hRX hlo hhi
    have h0 := (h X y hX q a hq hcop ha).trans (mul_le_mul_of_nonneg_left he (by positivity))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h0 2
    have hr0 : 0<R := by linarith
    apply hsq.trans_eq
    rw [mul_pow, div_pow, Real.sq_sqrt hr0.le]
    ring

end FractionShiftAbel

namespace FractionShiftAbel

noncomputable def S (w : ℝ → ℝ) (X y : ℝ) : ℂ :=
  ∑ j ∈ Finset.range (⌊X⌋₊+1),
    (↑(ArithmeticFunction.vonMangoldt j * w ((j:ℝ)/X)) : ℂ) *
      Complex.exp (↑(2*Real.pi*(j:ℝ)*y)*Complex.I)

theorem pointwise_trivial (w : ℝ → ℝ) (hw : ContDiff ℝ ⊤ w) :
    ∃ K : ℝ, 0 < K ∧ ∀ (X y : ℝ), 2 ≤ X →
      ‖S w X y‖^2 ≤ K*(1+Real.log X)^8*X^2 := by
  obtain ⟨C,hC,h⟩ := smoothed_vaughan w hw
  refine ⟨9*C^2,by positivity,?_⟩
  intro X y hX
  have hX1 : 1 ≤ X := by linarith
  have ha : |y-(⌊y⌋:ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le y))]
    linarith [Int.lt_floor_add_one y]
  have hb := h X y hX 1 ⌊y⌋ (by decide) (by simpa only [Nat.cast_one] using (isCoprime_one_right (x:=⌊y⌋))) (by simpa using ha)
  have henv := middle_envelope X 1 1 hX le_rfl
    (Real.one_le_rpow hX1 (by norm_num)) le_rfl (by simpa using hX1)
  have he : X / Real.sqrt (1:ℝ) + X^(4/5:ℝ) + Real.sqrt (X*1) ≤ 3*X := by
    simpa using henv
  have hb' : ‖S w X y‖ ≤ C*(1+Real.log X)^4*(3*X) := by
    apply (show ‖S w X y‖ ≤ _ from hb).trans
    push_cast
    exact mul_le_mul_of_nonneg_left he (by positivity)
  exact (pow_le_pow_left₀ (norm_nonneg _) hb' 2).trans_eq (by ring)

theorem sum_over_shifts (F : ℕ → ℕ → ℝ) (D B : ℝ) (hD : 1 ≤ D) (hB : 0 ≤ B)
    (hF : ∀ d c, F d c ≤ B) :
    ∑ d ∈ Finset.Icc ⌈D⌉₊ ⌊2*D⌋₊, ∑ c ∈ Finset.range d, F d c ≤ 6 * D^2 * B := by
  have hD0 : 0 ≤ D := by linarith
  have hf : (⌊2*D⌋₊:ℝ) ≤ 2*D := Nat.floor_le (by positivity)
  have hcardN : (Finset.Icc ⌈D⌉₊ ⌊2*D⌋₊).card ≤ ⌊2*D⌋₊+1 := by
    rw [Nat.card_Icc]
    omega
  have hcard : ((Finset.Icc ⌈D⌉₊ ⌊2*D⌋₊).card:ℝ) ≤ 3*D := by
    have hh : ((Finset.Icc ⌈D⌉₊ ⌊2*D⌋₊).card : ℝ) ≤ ((⌊2*D⌋₊+1:ℕ):ℝ) := by exact_mod_cast hcardN
    push_cast at hh
    linarith
  calc
    _ ≤ ∑ _d ∈ Finset.Icc ⌈D⌉₊ ⌊2*D⌋₊, (2*D)*B := by
      apply Finset.sum_le_sum
      intro d hd
      calc
        _ ≤ ∑ _c ∈ Finset.range d, B := Finset.sum_le_sum (fun c _ => hF d c)
        _ = (d:ℝ)*B := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (Finset.mem_Icc.mp hd).2).trans hf) hB
    _ = ((Finset.Icc ⌈D⌉₊ ⌊2*D⌋₊).card:ℝ)*((2*D)*B) := by simp
    _ ≤ (3*D)*((2*D)*B) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by ring

theorem small_X_bound (w : ℝ → ℝ) (hw : ContDiff ℝ ⊤ w) :
    ∃ K : ℝ, 0 < K ∧ ∀ (X D y ε : ℝ) (q : ℕ),
      2 ≤ X → X ≤ 65536 → 1 ≤ D → 0 ≤ ε →
      ∑ d ∈ Finset.Icc ⌈D⌉₊ ⌊2*D⌋₊, ∑ c ∈ Finset.range d, ‖S w X (y+c/d)‖^2 ≤
        K * X^(2+ε) * (D/q + (q:ℝ)*D/X + D^2/X^(3/8:ℝ)) := by
  obtain ⟨C,hC,h⟩ := pointwise_trivial w hw
  let L := 1 + Real.log (65536:ℝ)
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨6 * C * L^8 * 65536, by positivity, ?_⟩
  intro X D y ε q hX hXhi hD hε
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  have hD0 : 0 ≤ D := by linarith
  have hXL : 1 + Real.log X ≤ L := by dsimp [L]; linarith [Real.log_le_log hX0 hXhi]
  have hD2 : D^2 ≤ 65536 * (D^2 / X^(3/8:ℝ)) := by
    have hp := (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (3/8:ℝ) ≤ 1)).trans_eq (Real.rpow_one X)
    calc
      _ = X^(3/8:ℝ)*(D^2/X^(3/8:ℝ)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (hp.trans hXhi) (by positivity)
  have hsum := sum_over_shifts (fun d c => ‖S w X (y+c/d)‖^2) D (C*L^8*X^2) hD (by positivity) (by
    intro d c
    apply (h X (y+c/d) hX).trans
    gcongr
    exact Real.log_nonneg hX1 |> fun hh => by linarith
    )
  have hpow : X^(2:ℕ) ≤ X^(2+ε) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hX1
    push_cast
    linarith
  apply hsum.trans
  calc
    6 * D^2 * (C*L^8*X^2) = (6*C*L^8)*X^2 * D^2 := by ring
    _ ≤ (6*C*L^8)*X^(2+ε) * (65536*(D^2/X^(3/8:ℝ))) := by gcongr
    _ = (6*C*L^8*65536)*X^(2+ε)*(D^2/X^(3/8:ℝ)) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h1 : 0 ≤ D/(q:ℝ) := by positivity
      have h2 : 0 ≤ (q:ℝ)*D/X := by positivity
      linarith

end FractionShiftAbel

open Finset

namespace ShiftedMangoldt

noncomputable section

abbrev Shift := ℕ × ℕ × ℕ

-- `d` is the shift denominator, `r` is the approximating denominator, and `b` is the shift numerator.
def denominator (t : Shift) := t.1

def approxDen (t : Shift) := t.2.1

def numerator (t : Shift) := t.2.2

def close (x δ : ℝ) (d r b : ℕ) : Prop :=
  ∃ h : ℤ, |(r : ℝ) * (x + (b : ℝ) / d) - h| ≤ δ

lemma modulo_of_close (x δ : ℝ) {d r b b' : ℕ} (hd : 0 < d)
    (hsmall : 2 * d * δ < 1) (hb : close x δ d r b) (hb' : close x δ d r b') :
    b ≡ b' [MOD d / d.gcd r] := by
  obtain ⟨h, hh⟩ := hb
  obtain ⟨h', hh'⟩ := hb'
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hnorm (b : ℕ) (h : ℤ) (hc : |(r : ℝ) * (x + (b : ℝ) / d) - h| ≤ δ) :
      |(d : ℝ) * r * x + r * b - d * h| ≤ d * δ := by
    have he : (d : ℝ) * r * x + r * b - d * h = d * (r * (x + (b : ℝ) / d) - h) := by
      field_simp
    rw [he, abs_mul, abs_of_pos hdR]
    exact mul_le_mul_of_nonneg_left hc hdR.le
  have h1 := abs_le.mp (hnorm b h hh)
  have h2 := abs_le.mp (hnorm b' h' hh')
  have hz : (r : ℤ) * b' - r * b = d * (h' - h) := by
    by_contra hn
    have hint := Int.one_le_abs (sub_ne_zero.mpr hn)
    have hreal : (1 : ℝ) ≤ |(r : ℝ) * b' - r * b - d * ((h' : ℝ) - h)| := by exact_mod_cast hint
    rw [le_abs] at hreal
    rcases hreal with hreal | hreal <;> linarith
  apply Nat.ModEq.cancel_left_div_gcd hd
  apply Nat.modEq_iff_dvd.mpr
  refine ⟨h' - h, ?_⟩
  simpa using hz

lemma near_lcm_of_close (x δ : ℝ) {d r b : ℕ} (hd : 0 < d)
    (hclose : close x δ d r b) :
    ∃ z : ℤ, |(d.lcm r : ℝ) * x - z| ≤ (d / d.gcd r : ℕ) * δ := by
  obtain ⟨h, hh⟩ := hclose
  let g := d.gcd r
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hd
  have hD : d / g * g = d := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  have hR : r / g * g = r := Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
  have hL : d.lcm r = d / g * r := by
    apply Nat.eq_of_mul_eq_mul_left hg
    calc g * d.lcm r = d * r := Nat.gcd_mul_lcm ..
         _ = g * (d / g * r) := by rw [← Nat.mul_assoc, Nat.mul_comm g, hD]
  refine ⟨(d / g : ℕ) * h - (r / g : ℕ) * (b : ℤ), ?_⟩
  have hdR : (d : ℝ) ≠ 0 := by positivity
  have hdg : ((d / g : ℕ) : ℝ) * g = d := by exact_mod_cast hD
  have hrg : ((r / g : ℕ) : ℝ) * g = r := by exact_mod_cast hR
  have hcross : ((d / g : ℕ) : ℝ) * r = (r / g : ℕ) * (d : ℝ) := by
    nth_rw 1 [← hrg]; rw [← hdg]; ring
  have he : ((d.lcm r : ℕ) : ℝ) * x - ((d / g : ℕ) * (h : ℝ) - (r / g : ℕ) * (b : ℝ)) =
      (d / g : ℕ) * ((r : ℝ) * (x + (b : ℝ) / d) - h) := by
    rw [hL]; push_cast; field_simp; linear_combination -(b : ℝ) * hcross
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast]
  rw [he, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (d/g:ℕ))]
  exact mul_le_mul_of_nonneg_left hh (by positivity)


/-- At fixed least common multiple the shift numerator has only `gcd d r` possible lifts. -/
lemma fiber_card (s : Finset Shift) (m G : ℕ) (x δ : ℝ)
    (hs : ∀ t ∈ s, 0 < t.1 ∧ 0 < t.2.1 ∧ t.2.2 < t.1 ∧
      t.1.lcm t.2.1 = m ∧ t.1.gcd t.2.1 < 2*G ∧ 2*t.1*δ < 1 ∧ close x δ t.1 t.2.1 t.2.2) :
    s.card ≤ m.divisors.card ^ 2 * (2 * G) := by
  classical
  let code : Shift → ℕ × ℕ × ℕ := fun (d,r,b) => (d,r,b / (d / d.gcd r))
  have hmap : Set.MapsTo code (s : Set Shift)
      (m.divisors ×ˢ (m.divisors ×ˢ Finset.range (2*G)) : Finset (ℕ × ℕ × ℕ)) := by
    rintro ⟨d,r,b⟩ ht
    obtain ⟨hd,hr,hb,hm,hg,-,-⟩ := hs _ ht
    change d.lcm r = m at hm
    subst m
    have hpos : 0 < d / d.gcd r := Nat.div_pos (Nat.gcd_le_left _ hd) (Nat.gcd_pos_of_pos_left _ hd)
    have hb' : b / (d / d.gcd r) < d.gcd r := by
      apply (Nat.div_lt_iff_lt_mul hpos).mpr
      simpa [Nat.mul_comm (d.gcd r), Nat.div_mul_cancel (Nat.gcd_dvd_left d r)] using hb
    exact Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.dvd_lcm_left ..,(Nat.lcm_pos hd hr).ne'⟩,
      Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.dvd_lcm_right ..,(Nat.lcm_pos hd hr).ne'⟩,
      Finset.mem_range.mpr (hb'.trans hg)⟩⟩
  have hinj : Set.InjOn code (s : Set Shift) := by
    rintro ⟨d,r,b⟩ h ⟨d',r',b'⟩ h' he
    change (d,r,b / (d/d.gcd r)) = (d',r',b' / (d'/d'.gcd r')) at he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl,rfl,hdiv⟩ := he
    obtain ⟨hd,-,-,-,-,hsmall,hc⟩ := hs _ h
    have hmod := modulo_of_close x δ hd hsmall hc (hs _ h').2.2.2.2.2.2
    change b % (d / d.gcd r) = b' % (d / d.gcd r) at hmod
    have hb : b = b' := by
      rw [← Nat.div_add_mod b (d / d.gcd r), ← Nat.div_add_mod b' (d / d.gcd r), hmod, hdiv]
    simp [hb]
  simpa [Finset.card_product, pow_two, Nat.mul_assoc] using Finset.card_le_card_of_injOn code hmap hinj

lemma count_lcm_block (s : Finset Shift) (near : Finset ℕ) (G : ℕ) (x δ : ℝ)
    (hs : ∀ t ∈ s, 0 < t.1 ∧ 0 < t.2.1 ∧ t.2.2 < t.1 ∧
      t.1.lcm t.2.1 ∈ near ∧ t.1.gcd t.2.1 < 2*G ∧ 2*t.1*δ < 1 ∧ close x δ t.1 t.2.1 t.2.2) :
    s.card ≤ ∑ m ∈ near, m.divisors.card ^ 2 * (2 * G) := by
  classical
  let f : Shift → ℕ := fun t => t.1.lcm t.2.1
  have hf : Set.MapsTo f s near := fun t ht => (hs t ht).2.2.2.1
  rw [Finset.card_eq_sum_card_fiberwise hf]
  apply Finset.sum_le_sum
  intro m _
  apply fiber_card _ m G x δ
  intro t ht
  obtain ⟨ht,hm⟩ := Finset.mem_filter.mp ht
  obtain ⟨hd,hr,hb,-,hg,hsmall,hclose⟩ := hs t ht
  exact ⟨hd,hr,hb,hm,hg,hsmall,hclose⟩

end
end ShiftedMangoldt
namespace ShiftedMangoldt
open Finset

noncomputable section

lemma block_real (s : Finset Shift) (G : ℕ) (D R X x : ℝ) (a : ℤ) (q : ℕ)
    (hG : 0 < G) (hD : 0 < D) (hR : 0 < R) (hX : 0 < X) (hsep : 8*D*R < X)
    (hq : 0 < q) (haq : a.natAbs.Coprime q) (hap : |x-(a:ℝ)/q| ≤ 1/(q:ℝ)^2)
    (A : ℝ) (_hA : 0 ≤ A) (hdiv : ∀ m : ℕ, 0 < m → (m:ℝ) ≤ X → (m.divisors.card:ℝ) ≤ A)
    (hs : ∀ t ∈ s, 0 < t.1 ∧ 0 < t.2.1 ∧ t.2.2 < t.1 ∧
      (t.1:ℝ) ≤ 2*D ∧ (t.2.1:ℝ) ≤ R ∧ G ≤ t.1.gcd t.2.1 ∧ t.1.gcd t.2.1 < 2*G ∧
      close x (2*R/X) t.1 t.2.1 t.2.2) :
    (s.card:ℝ) ≤ 320*A^2*R*(D/q + q*D/X + D^2*R/X) := by
  classical
  let L := 4*D*R/G
  have hg : (0:ℝ)<G := by exact_mod_cast hG
  have hg1 : (1:ℝ) ≤ G := by exact_mod_cast hG
  have hq' : (0:ℝ)<q := by exact_mod_cast hq
  have hLG : L*G = 4*D*R := by dsimp [L]; field_simp
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hLx : L ≤ X := by
    apply (div_le_iff₀ hg).mpr
    nlinarith [mul_nonneg hX.le (sub_nonneg.mpr hg1),mul_pos hD hR]
  let nset := RoadSpacing.nearCount L X x
  have hcount := count_lcm_block s nset G x (2*R/X) (by
    rintro ⟨d,r,b⟩ ht
    obtain ⟨hd,hr,hb,hmax,hrmax,hgmin,hgmax,hcl⟩ := hs _ ht
    change (d:ℝ) ≤ 2*D at hmax
    change (r:ℝ) ≤ R at hrmax
    change G ≤ d.gcd r at hgmin
    have hg' : (G:ℝ) ≤ d.gcd r := by exact_mod_cast hgmin
    have hdr : (d:ℝ)*r ≤ 2*D*R := mul_le_mul hmax hrmax (by positivity) (by positivity)
    have hdl : (d.lcm r : ℝ)*(d.gcd r) = (d:ℝ)*r := by exact_mod_cast (Nat.mul_comm (d.lcm r) (d.gcd r)).trans (Nat.gcd_mul_lcm d r)
    have hgm : ((d.lcm r:ℕ):ℝ)*G ≤ 2*D*R := (mul_le_mul_of_nonneg_left hg' (by positivity)).trans (hdl.le.trans hdr)
    have hmL : ((d.lcm r:ℕ):ℝ) ≤ L := by
      apply (le_div_iff₀ hg).mpr
      nlinarith [mul_pos hD hR]
    obtain ⟨z,hz⟩ := near_lcm_of_close x (2*R/X) hd hcl
    have hgcd : ((d / d.gcd r : ℕ):ℝ)*(d.gcd r) = d := by exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left d r)
    have hred : ((d / d.gcd r : ℕ):ℝ)*G ≤ 2*D :=
      (mul_le_mul_of_nonneg_left hg' (by positivity)).trans (hgcd.le.trans hmax)
    have hz' : ((d / d.gcd r : ℕ):ℝ)*(2*R/X) ≤ L/X := by
      apply (le_div_iff₀ hX).mpr
      rw [mul_assoc, div_mul_cancel₀ _ hX.ne']
      apply (le_div_iff₀ hg).mpr
      nlinarith [mul_le_mul_of_nonneg_right hred hR.le]
    have hsmall : 2*(d:ℝ)*(2*R/X) < 1 := by
      rw [← mul_div_assoc, div_lt_one hX]; nlinarith [mul_le_mul_of_nonneg_right hmax hR.le]
    have hnear : d.lcm r ∈ nset := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.lcm_pos hd hr,(Nat.le_floor hmL)⟩,z,hz.trans hz'⟩
    exact ⟨hd,hr,hb,hnear,hgmax,hsmall,hcl⟩)
  have hsum : (s.card:ℝ) ≤ ∑ m ∈ nset, (m.divisors.card:ℝ)^2 * (2*G) := by exact_mod_cast hcount
  have hbound : (s.card:ℝ) ≤ (nset.card:ℝ)*(A^2*(2*G)) := calc
    _ ≤ _ := hsum
    _ ≤ ∑ _m ∈ nset, A^2*(2*G) := by
      apply Finset.sum_le_sum
      intro m hm
      have hmm := Finset.mem_Icc.mp (Finset.mem_filter.mp (show m ∈ RoadSpacing.nearCount L X x from hm)).1
      have hmx := ((Nat.le_floor_iff hL).mp hmm.2).trans hLx
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (hdiv _ hmm.1 hmx) _) (by positivity)
    _ = _ := by simp
  have hnear := RoadSpacing.count_bound L X x hL hX a q hq haq hap
  have hgup : G*L^2 ≤ (4*D*R)^2 := by
    rw [← hLG]
    nlinarith [mul_nonneg (sq_nonneg L) (mul_nonneg hg.le (sub_nonneg.mpr hg1))]
  have hh : (nset.card:ℝ)*(A^2*(2*G)) ≤
      (10*(L/q+q*L/X+L^2/X)) * (A^2*(2*G)) := mul_le_mul_of_nonneg_right hnear (by positivity)
  apply hbound.trans (hh.trans ?_)
  have hmoment : (10*(L/q+q*L/X+L^2/X)) * (2*(G:ℝ)) ≤ 320*R*(D/q+q*D/X+D^2*R/X) := by
    field_simp
    nlinarith [mul_nonneg hq'.le (sub_nonneg.mpr hgup),mul_nonneg (mul_nonneg (sq_nonneg (q:ℝ)) hD.le) hR.le,
      mul_nonneg (mul_nonneg hX.le hD.le) hR.le, mul_nonneg (mul_nonneg hq'.le (sq_nonneg D)) (sq_nonneg R),
      congrArg (fun t : ℝ => t*X) hLG, congrArg (fun t : ℝ => t*(q:ℝ)^2) hLG]
  nlinarith [mul_le_mul_of_nonneg_left hmoment (sq_nonneg A)]

end
end ShiftedMangoldt

namespace ShiftedMangoldt
open Finset
noncomputable section

lemma divisor_subpower {η : ℝ} (hη : 0 < η) : ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 0 < m →
    (m.divisors.card : ℝ) ≤ C * (m:ℝ)^η := by
  obtain ⟨C,hC,h⟩ := MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry.divisors_completion_loss hη
  refine ⟨C,hC,fun m hm => ?_⟩
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hh : 1 ≤ 3 + 2*Real.log (m:ℝ) := by linarith [Real.log_nonneg hm']
  exact (le_mul_of_one_le_right (by positivity) hh).trans (h m hm)

lemma log_layers_le (n : ℕ) (X : ℝ) (hn : n ≠ 0) (hx : 1 ≤ X) (hnx : (n:ℝ) ≤ X) :
    ((Nat.log 2 n + 1 : ℕ):ℝ) ≤ 3 * (1+Real.log X) := by
  have hp : (2:ℝ)^(Nat.log 2 n) ≤ X := by
    exact le_trans (by exact_mod_cast Nat.pow_log_le_self 2 hn) hnx
  have hl := Real.log_le_log (by positivity) hp
  rw [Real.log_pow] at hl
  push_cast
  nlinarith [Real.log_two_gt_d9, Real.log_nonneg hx, Nat.cast_nonneg (α:=ℝ) (Nat.log 2 n),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 n)) (show 0 ≤ 2*Real.log 2-1 by linarith [Real.log_two_gt_d9])]

lemma triple_count (s : Finset Shift) (D R X x : ℝ) (a : ℤ) (q : ℕ)
    (hD : 1 ≤ D) (hR : 1 ≤ R) (hX : 2 ≤ X) (hsep : 8*D*R < X)
    (hq : 0 < q) (haq : a.natAbs.Coprime q) (hap : |x-(a:ℝ)/q| ≤ 1/(q:ℝ)^2)
    (A : ℝ) (hA : 0 ≤ A) (hdiv : ∀ m : ℕ, 0 < m → (m:ℝ) ≤ X → (m.divisors.card:ℝ) ≤ A)
    (hs : ∀ t ∈ s, 0 < t.1 ∧ 0 < t.2.1 ∧ t.2.2 < t.1 ∧
      (t.1:ℝ) ≤ 2*D ∧ (t.2.1:ℝ) ≤ R ∧ close x (2*R/X) t.1 t.2.1 t.2.2) :
    (s.card:ℝ) ≤ 960*(1+Real.log X)*A^2*R*(D/q+q*D/X+D^2*R/X) := by
  classical
  let gcdLog : Shift → ℕ := fun t => Nat.log 2 (t.1.gcd t.2.1)
  let N := ⌊2*D⌋₊
  let layers := range (Nat.log 2 N + 1)
  have hDx : 2*D ≤ X := by nlinarith [mul_nonneg (show 0 ≤ D by linarith) (sub_nonneg.mpr hR)]
  have hNpos : 0 < N := (Nat.one_le_floor_iff _).mpr (by linarith)
  have hNmax : (N:ℝ) ≤ X := (Nat.floor_le (by linarith : 0≤2*D)).trans hDx
  have hmap : Set.MapsTo gcdLog s layers := by
    intro t ht
    have h := hs t ht
    have hd : t.1 ≤ N := Nat.le_floor h.2.2.2.1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right ((Nat.gcd_le_left _ h.1).trans hd)))
  have heq : (s.card:ℝ) = ∑ j ∈ layers, ((s.filter (fun t => gcdLog t = j)).card:ℝ) := by
    exact_mod_cast (Finset.card_eq_sum_card_fiberwise hmap)
  rw [heq]
  let B := D/q + q*D/X + D^2*R/X
  have hb : 0 ≤ B := by dsimp [B]; positivity
  have hsum : (∑ j ∈ layers, ((s.filter (fun t => gcdLog t = j)).card:ℝ)) ≤
      ∑ _j ∈ layers, 320*A^2*R*B := by
    apply Finset.sum_le_sum
    intro j _
    apply block_real _ (2^j) D R X x a q (by positivity) (by linarith) (by linarith) (by linarith) hsep hq haq hap A hA hdiv
    intro t ht
    obtain ⟨ht,hlog⟩ := Finset.mem_filter.mp ht
    obtain ⟨hd,hr,hb',hd',hr',hc⟩ := hs t ht
    change Nat.log 2 (t.1.gcd t.2.1) = j at hlog
    have hg := Nat.gcd_pos_of_pos_left t.2.1 hd
    have hl := Nat.pow_log_le_self 2 hg.ne'
    have hu := Nat.lt_pow_succ_log_self (by decide : 1<2) (t.1.gcd t.2.1)
    rw [hlog] at hl hu
    exact ⟨hd,hr,hb',hd',hr',hl,by simpa [pow_succ,Nat.mul_comm] using hu,hc⟩
  have hn := log_layers_le N X hNpos.ne' (by linarith) hNmax
  have h' := mul_le_mul_of_nonneg_right hn (show 0≤320*A^2*R*B by positivity)
  calc
    _ ≤ _ := hsum
    _ ≤ 3*(1+Real.log X)*(320*A^2*R*B) := by simpa [layers,Finset.sum_const,nsmul_eq_mul] using h'
    _ = _ := by dsimp [B]; ring


end
end ShiftedMangoldt

namespace ShiftedMangoldt
open Finset
noncomputable section

def frequencyPairs (D : ℝ) : Finset (ℕ × ℕ) := ((Icc ⌈D⌉₊ ⌊2*D⌋₊) ×ˢ (range ⌊2*D⌋₊)).filter
    (fun p => p.2 < p.1)

lemma mem_frequencyPairs {D : ℝ} {d b : ℕ} :
    (d,b) ∈ frequencyPairs D ↔ (⌈D⌉₊ ≤ d ∧ d ≤ ⌊2*D⌋₊) ∧ b < d := by
  simp [frequencyPairs]; omega

lemma sum_frequencyPairs (D : ℝ) (f : ℕ × ℕ → ℝ) :
    ∑ p ∈ frequencyPairs D, f p = ∑ d ∈ Icc ⌈D⌉₊ ⌊2*D⌋₊, ∑ b ∈ range d, f (d,b) := by
  classical
  rw [frequencyPairs, Finset.sum_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro d hd
  rw [← Finset.sum_filter]
  congr 1
  ext b
  simp only [Finset.mem_filter, Finset.mem_range]
  have := (Finset.mem_Icc.mp hd).2
  omega

lemma card_frequencyPairs (D : ℝ) (hD : 1 ≤ D) : ((frequencyPairs D).card : ℝ) ≤ 8*D^2 := by
  have h := Finset.card_filter_le ((Icc ⌈D⌉₊ ⌊2*D⌋₊) ×ˢ (range ⌊2*D⌋₊))
    (fun p : ℕ × ℕ => p.2 < p.1)
  have hc : (frequencyPairs D).card ≤ (⌊2*D⌋₊+1)*⌊2*D⌋₊ := by
    apply h.trans
    rw [Finset.card_product, Finset.card_range, Nat.card_Icc]
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have hh : ((frequencyPairs D).card : ℝ) ≤ ((⌊2*D⌋₊:ℝ)+1)*⌊2*D⌋₊ := by exact_mod_cast hc
  have hf := Nat.floor_le (by linarith : 0≤2*D)
  have he : ((⌊2*D⌋₊:ℝ)+1)*⌊2*D⌋₊ ≤ (2*D+1)*(2*D) := by gcongr
  exact hh.trans (he.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hD) (by linarith : 0 ≤ D)]))

noncomputable def badPairs (x X D R : ℝ) : Finset (ℕ × ℕ) := by
  classical
  exact (frequencyPairs D).filter (fun t => ∃ r : ℕ, 0 < r ∧ (r:ℝ) ≤ R ∧ close x (2*R/X) t.1 r t.2)

lemma bad_card_aux (x X D R : ℝ) (a : ℤ) (q : ℕ)
    (hD : 1 ≤ D) (hR : 1 ≤ R) (hX : 2 ≤ X) (hsep : 8*D*R < X)
    (hq : 0 < q) (haq : a.natAbs.Coprime q) (hap : |x-(a:ℝ)/q| ≤ 1/(q:ℝ)^2)
    (A : ℝ) (hA : 0 ≤ A) (hdiv : ∀ m : ℕ, 0 < m → (m:ℝ) ≤ X → (m.divisors.card:ℝ) ≤ A) :
    ((badPairs x X D R).card:ℝ) ≤ 960*(1+Real.log X)*A^2*R*(D/q+q*D/X+D^2*R/X) := by
  classical
  let F := badPairs x X D R
  have he (t : ℕ × ℕ) (ht : t ∈ F) := (Finset.mem_filter.mp (show t ∈ badPairs x X D R from ht)).2
  let sel (t : ℕ × ℕ) : ℕ := if ht : t ∈ F then (he t ht).choose else 0
  let f : ℕ × ℕ → Shift := fun t => (t.1,sel t,t.2)
  have hf : Function.Injective f := by
    intro t u h
    apply Prod.ext
    · exact congrArg (fun v : Shift => v.1) h
    · exact congrArg (fun v : Shift => v.2.2) h
  have h := triple_count (F.image f) D R X x a q hD hR hX hsep hq haq hap A hA hdiv (by
    intro u hu
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hd,hb⟩ := mem_frequencyPairs.mp (Finset.mem_filter.mp (show t∈badPairs x X D R from ht)).1
    have hg := (he t ht).choose_spec
    have hpos : 1 ≤ t.1 := (Nat.one_le_ceil_iff.mpr (show 0<D by linarith)).trans hd.1
    have hd' := (Nat.le_floor_iff (show 0≤2*D by linarith)).mp hd.2
    simpa [f,sel,ht] using And.intro (show 0 < t.1 from hpos) (And.intro hg.1 (And.intro hb (And.intro hd' hg.2))))
  simpa [Finset.card_image_of_injective F hf, F] using h

end
end ShiftedMangoldt
namespace ShiftedMangoldt

open Finset

/-- Average the smoothed Vaughan estimate over shifted fractions with small denominators. -/
theorem small_denominator_moment (w : ℝ → ℝ) (hw : ContDiff ℝ ⊤ w) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X D x : ℝ) (q : ℕ) (a : ℤ), 2 ≤ X → 1 ≤ D → D ≤ X^(3/8:ℝ) →
      0 < q → a.natAbs.Coprime q → |x-(a:ℝ)/q| ≤ 1/(q:ℝ)^2 →
      ∑ d ∈ Icc ⌈D⌉₊ ⌊2*D⌋₊, ∑ b ∈ range d, ‖FractionShiftAbel.S w X (x+(b:ℝ)/d)‖^2 ≤
        C*X^(2+ε)*(D/q+(q:ℝ)*D/X+D^2/X^(3/8:ℝ)) := by
  classical
  obtain ⟨Cv,hCv,hv⟩ := FractionShiftAbel.pointwise_dichotomy w hw
  obtain ⟨Ct,hCt,ht⟩ := FractionShiftAbel.pointwise_trivial w hw
  obtain ⟨Cd,hCd,hd⟩ := divisor_subpower (show 0 < ε/8 by linarith)
  obtain ⟨Cb,hCb,hb⟩ := RoadDyadic.bad_card_absorb ε Cd hε hCd
  obtain ⟨Cg,hCg,hg⟩ := RoadDyadic.vaughan_sum_bound (ι:=ℕ×ℕ) ε (max Cv Ct) Cb hε (lt_max_of_lt_left hCv) hCb
  obtain ⟨Cs,hCs,hs⟩ := FractionShiftAbel.small_X_bound w hw
  refine ⟨max Cg Cs, lt_max_of_lt_left hCg, ?_⟩
  intro X D x q a hX hD hDT hq haq hap
  have hx : 0 < X := by linarith
  have hd' : 0 < D := by linarith
  let B := D/q+(q:ℝ)*D/X+D^2/X^(3/8:ℝ)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hup (c : ℝ) (hc : c ≤ max Cg Cs) : c * X^(2+ε) * B ≤ (max Cg Cs)*X^(2+ε)*B := by gcongr
  by_cases hsmall : X ≤ 65536
  · exact (hs X D x ε q hX hsmall hD hε.le).trans (hup _ (le_max_right ..))
  have hbig : 65536 ≤ X := le_of_not_ge hsmall
  let f (s : ℕ × ℕ) := ‖FractionShiftAbel.S w X (x+(s.2:ℝ)/s.1)‖^2
  let bad (j : ℕ) := badPairs x X D ((2:ℝ)^j)
  have hg' := hg X D q hX hd'.le hq (frequencyPairs D) f bad (card_frequencyPairs D hD)
  have hbase (s : ℕ × ℕ) (_hs : s ∈ frequencyPairs D) :
      f s ≤ (max Cv Ct)*(1+Real.log X)^8*X^2 := by
    exact (ht X (x+(s.2:ℝ)/s.1) hX).trans (by gcongr; exact le_max_right ..)
  have hgood (j : ℕ) (hj : (2:ℝ)^j ≤ X^(3/8:ℝ)) (s : ℕ × ℕ) (hs' : s ∈ frequencyPairs D)
      (hn : s ∉ bad j) : f s ≤ (max Cv Ct)*(1+Real.log X)^8*X^2/(2:ℝ)^j := by
    have hr : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
    rcases hv X (2^j) (x+(s.2:ℝ)/s.1) hX hr hj with ⟨r,hr0,hrr,z,hz⟩ | hpoint
    · exfalso
      apply hn
      change s ∈ (frequencyPairs D).filter _
      apply Finset.mem_filter.mpr
      refine ⟨hs',r,hr0,hrr,z,hz.trans ?_⟩
      gcongr
      nlinarith [pow_pos (by norm_num : (0:ℝ)<2) j]
    · exact hpoint.trans (by gcongr; exact le_max_left ..)
  have hcard (j : ℕ) (hj : (2:ℝ)^j ≤ X^(3/8:ℝ)) :
      ((bad j).card:ℝ) ≤ Cb*X^(ε/2)*(2:ℝ)^j*B := by
    have hr1 : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
    have hsep := RoadDyadic.separation_at_height hbig hDT hj (by positivity)
    apply hb X D (2^j) _ q hX hd'.le (by positivity) hq hj
    apply bad_card_aux x X D (2^j) a q hD hr1 hX hsep hq haq hap (Cd*X^(ε/8)) (by positivity)
    intro m hm hmx
    exact (hd m hm).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hmx (by linarith)) hCd.le)
  have hsum := hg' hbase hgood hcard
  rw [sum_frequencyPairs] at hsum
  exact hsum.trans (hup _ (le_max_left ..))

end ShiftedMangoldt
theorem Conjectures.Cuts.Taskc533cb9c86017c7e5b59e469 : (have x1 : (ℝ → ℝ) → ℝ → ℝ → ℂ := fun (x1 : ℝ → ℝ) (x2 x3 : ℝ) => ∑ x4 ∈ Finset.range (⌊x2⌋₊ + (1 : ℕ)), ↑(ArithmeticFunction.vonMangoldt x4 * x1 (↑x4 / x2)) * Complex.exp (↑((2 : ℝ) * Real.pi * ↑x4 * x3) * Complex.I); ∀ (x2 : ℝ → ℝ), ContDiff ℝ ⊤ x2 → Function.support x2 ⊆ Set.Icc (0 : ℝ) (1 : ℝ) → ∀ (x5 : ℝ), (0 : ℝ) < x5 → ∃ (x7 : ℝ), (0 : ℝ) < x7 ∧ ∀ (x8 x9 x10 : ℝ), (2 : ℝ) ≤ x8 → (1 : ℝ) ≤ x9 → x9 ≤ x8 → x10 ∈ Set.Icc (0 : ℝ) (1 : ℝ) → ∀ (x15 : ℕ), (0 : ℕ) < x15 → ∀ (x17 : ℤ), x17.natAbs.Coprime x15 → |x10 - ↑x17 / ↑x15| ≤ (1 : ℝ) / ↑x15 ^ (2 : ℕ) → x8 ^ (x5 / (2 : ℝ)) < ↑x15 → ↑x15 * x8 ^ (x5 / (2 : ℝ)) < x8 → x9 * x8 ^ (x5 / (2 : ℝ)) < x8 ^ (3 / 8 : ℝ) → ∑ x23 ∈ Finset.Icc ⌈x9⌉₊ ⌊(2 : ℝ) * x9⌋₊, ∑ x24 ∈ Finset.range x23, ‖x1 x2 x8 (x10 + ↑x24 / ↑x23)‖ ^ (2 : ℕ) ≤ x7 * x8 ^ ((2 : ℝ) + x5) * (x9 / ↑x15 + ↑x15 * x9 / x8 + x9 ^ (2 : ℕ) / x8 ^ (3 / 8 : ℝ))) := by
  intro S w hw _ ε hε
  obtain ⟨C,hC,h⟩ := ShiftedMangoldt.small_denominator_moment w hw ε hε
  refine ⟨C,hC,?_⟩
  intro X D x hX hD _ _ q hq a ha hap _ _ hcap
  have hx1 : 1 ≤ X := by linarith
  have hpow : 1 ≤ X^(ε/2) := Real.one_le_rpow hx1 (by linarith)
  have hDpow : D ≤ D * X^(ε/2) := le_mul_of_one_le_right (by linarith) hpow
  exact h X D x q a hX hD (hDpow.trans hcap.le) hq ha hap
