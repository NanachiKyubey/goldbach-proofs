import Conjectures.Goldbach.CubicFixedLinearDefect

namespace TripleMomentFiber

theorem norm_identity (a b c : ℤ) :
    (2*a-b-c)^2 + 3*(b-c)^2 = 6*(a^2+b^2+c^2)-2*(a+b+c)^2 := by ring

theorem recover (a b c p q r : ℤ) (hs : a+b+c=p+q+r)
    (hx : 2*a-b-c=2*p-q-r) (hy : b-c=q-r) : a=p ∧ b=q ∧ c=r := by omega

theorem same_line {x y u v n : ℤ} (hn : 0 < n)
    (h₁ : x^2+3*y^2=n) (h₂ : u^2+3*v^2=n) (hd : n ∣ x*v-u*y) :
    x*v-u*y=0 := by
  obtain ⟨k,hk⟩ := hd
  have hnorm : (x*u+3*y*v)^2 + 3*(x*v-u*y)^2 = n^2 := by
    calc
      _ = (x^2+3*y^2)*(u^2+3*v^2) := by ring
      _ = n^2 := by rw [h₁,h₂]; ring
  rw [hk] at hnorm
  by_contra h
  have hkn : k ≠ 0 := by intro hk0; simp [hk0] at hk; exact h hk
  have hk1 : 1 ≤ k^2 := by have := sq_pos_of_ne_zero hkn; omega
  have hn1 : 0 < n^2 := by positivity
  nlinarith only [hnorm, sq_nonneg (x*u+3*y*v), mul_le_mul_of_nonneg_left hk1 hn1.le, hn1]

private theorem gcd_mul_dvd {N a v : ℤ} (hp : N ∣ a * v) :
    N ∣ (a.gcd N : ℤ) * v := by
  rw [Int.gcd_eq_gcd_ab]
  obtain ⟨k,hk⟩ := hp
  use k*a.gcdA N + a.gcdB N*v
  linear_combination a.gcdA N * hk

private theorem root_difference {N b r s : ℤ} (hb : N ∣ b^2+3)
    (hr : N ∣ r^2+3) (hs : N ∣ s^2+3)
    (hg : (r-b).gcd N = (s-b).gcd N) : N ∣ 6*(r-s) := by
  let d : ℤ := (r-b).gcd N
  have calcDiff (t : ℤ) (ht : N ∣ t^2+3) : N ∣ (t-b)*(t+b) := by
    convert dvd_sub ht hb using 1; ring
  have h₁ : N ∣ d*(r+b) := gcd_mul_dvd (calcDiff r hr)
  have h₂ : N ∣ d*(s+b) := by
    change N ∣ ((r-b).gcd N : ℤ)*(s+b)
    rw [hg]
    exact gcd_mul_dvd (calcDiff s hs)
  have dr : d ∣ r-b := Int.gcd_dvd_left _ _
  have ds : d ∣ s-b := by change ((r-b).gcd N : ℤ) ∣ s-b; rw [hg]; exact Int.gcd_dvd_left _ _
  have dsub : d ∣ r-s := by convert dvd_sub dr ds using 1; ring
  have h₃ : N ∣ d*(r-s) := by convert dvd_sub h₁ h₂ using 1; ring
  obtain ⟨v,hv⟩ := dr
  obtain ⟨w,hw⟩ := dsub
  have hp : N ∣ (r-s)*(r+b) := by
    rw [hw]; convert dvd_mul_of_dvd_left h₁ w using 1; ring
  have hm : N ∣ (r-s)*(r-b) := by
    rw [hv]; convert dvd_mul_of_dvd_left h₃ v using 1; ring
  obtain ⟨i,hi⟩ := hp
  obtain ⟨j,hj⟩ := hm
  obtain ⟨l,hl⟩ := hb
  use 2*(r-s)*l-b*(i-j)
  linear_combination 2*(r-s)*hl-b*(hi-hj)

def roots (n : ℕ) := (Finset.range n).filter (fun r : ℕ => (n : ℤ) ∣ (r:ℤ)^2+3)

theorem roots_card (n : ℕ) (hn : 0<n) : (roots n).card ≤ 6*n.divisors.card := by
  classical
  by_cases hempty : (roots n).Nonempty
  · obtain ⟨b,hb⟩ := hempty
    let tag (r : ℕ) := (((r:ℤ)-b).gcd n,6*r/n)
    have h := Finset.card_le_card_of_injOn (s := roots n)
      (t := n.divisors ×ˢ Finset.range 6) tag (by
        intro r hr
        exact Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr
          ⟨Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right _ _),hn.ne'⟩,
          Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hn).mpr
            (Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp (Finset.mem_filter.mp hr).1) (by decide : 0 < 6)))⟩)
      (by
        intro r hr s hs he
        have hd := root_difference (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp hr).2
          (Finset.mem_filter.mp hs).2 (congrArg Prod.fst he)
        have hemod : 6*s ≡ 6*r [MOD n] := by
          apply Nat.modEq_iff_dvd.mpr
          convert hd using 1; push_cast; ring
        have hediv : 6*r/n = 6*s/n := congrArg Prod.snd he
        have hmul := Nat.div_add_mod (6*r) n
        rw [hediv,← show (6*s)%n = (6*r)%n from hemod,Nat.div_add_mod] at hmul
        omega)
    simpa [Nat.mul_comm] using h
  · simp [Finset.not_nonempty_iff_eq_empty.mp hempty]

private def invCoeff (x y : ℤ) : ℤ :=
  2*(x.gcdA y)*(x.gcdB y)*x + ((x.gcdB y)^2-3*(x.gcdA y)^2)*y

def slope (n : ℕ) (x y : ℤ) : ℕ := ((x * invCoeff x y : ℤ) : ZMod n).val

theorem slope_spec (n : ℕ) (hn : 0<n) (x y : ℤ)
    (h : x^2+3*y^2=n) (hc : x.gcd y=1) :
    slope n x y ∈ roots n ∧ (n:ℤ) ∣ x-(slope n x y:ℤ)*y := by
  have : NeZero n := ⟨hn.ne'⟩
  have hb := Int.gcd_eq_gcd_ab x y
  rw [hc] at hb
  have hb' : x*x.gcdA y + y*x.gcdB y = 1 := hb.symm
  have hi : y*invCoeff x y = 1 - (x.gcdA y)^2*n := by
    unfold invCoeff
    linear_combination (x*x.gcdA y + y*x.gcdB y + 1)*hb' - (x.gcdA y)^2*h
  have castHi : (y : ZMod n)*(invCoeff x y : ZMod n) = 1 := by
    simpa using congrArg (fun t : ℤ => (t : ZMod n)) hi
  have castNorm : (x : ZMod n)^2+3*(y : ZMod n)^2=0 := by
    simpa using congrArg (fun t : ℤ => (t : ZMod n)) h
  have hs : (slope n x y : ZMod n) = (x:ZMod n)*(invCoeff x y : ZMod n) := by
    simp [slope]
  constructor
  · apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (ZMod.val_lt _), (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_⟩
    push_cast
    rw [hs]
    calc
      _ = ((x:ZMod n)*(invCoeff x y : ZMod n))^2 +
          3*((y:ZMod n)*(invCoeff x y : ZMod n))^2 := by rw [castHi]; ring
      _ = ((x:ZMod n)^2+3*(y:ZMod n)^2)*(invCoeff x y : ZMod n)^2 := by ring
      _ = 0 := by rw [castNorm,zero_mul]
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [hs]
    linear_combination -(x:ZMod n)*castHi

theorem equal_or_neg_of_slope (n : ℕ) (hn : 0<n) (x y u v : ℤ)
    (h₁ : x^2+3*y^2=n) (h₂ : u^2+3*v^2=n)
    (hc₁ : x.gcd y=1) (hc₂ : u.gcd v=1) (ht : slope n x y = slope n u v) :
    (x=u ∧ y=v) ∨ (x= -u ∧ y= -v) := by
  obtain ⟨_,k,hk⟩ := slope_spec n hn x y h₁ hc₁
  obtain ⟨_,j,hj⟩ := slope_spec n hn u v h₂ hc₂
  rw [←ht] at hj
  have hdet := same_line (by exact_mod_cast hn) h₁ h₂
    (show (n:ℤ) ∣ x*v-u*y from ⟨v*k-y*j, by linear_combination v*hk-y*hj⟩)
  have hdot : (x*u+3*y*v)^2=(n:ℤ)^2 := by
    calc
      _ = (x^2+3*y^2)*(u^2+3*v^2)-3*(x*v-u*y)^2 := by ring
      _ = _ := by rw [h₁,h₂,hdet]; ring
  have cond (s : ℤ) (hs : x*u+3*y*v=s*n) : x=s*u ∧ y=s*v := by
    have hn' : (n:ℤ) ≠ 0 := by exact_mod_cast hn.ne'
    constructor
    · apply mul_left_cancel₀ hn'
      linear_combination u*hs+3*v*hdet-x*h₂
    · apply mul_left_cancel₀ hn'
      linear_combination v*hs-u*hdet-y*h₂
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hdot with hpos | hneg
  · left; simpa using cond 1 (by simpa using hpos)
  · right; simpa using cond (-1) (by simpa using hneg)

private theorem primitive_count {α : Type*} [DecidableEq α] (A : Finset α)
    (x y : α → ℤ) (m : ℕ) (hm : 0 < m)
    (hnorm : ∀ a ∈ A, (x a)^2+3*(y a)^2=m)
    (hcop : ∀ a ∈ A, (x a).gcd (y a)=1)
    (hinj : ∀ a ∈ A, ∀ b ∈ A, x a=x b → y a=y b → a=b) :
    A.card ≤ 2*(roots m).card := by
  classical
  let sign (a : α) := decide (0<x a ∨ (x a=0 ∧ 0≤y a))
  let tag (a : α) := (slope m (x a) (y a), sign a)
  have hb := Finset.card_le_card_of_injOn (s := A) (t := roots m ×ˢ (Finset.univ : Finset Bool))
    tag (fun a ha => Finset.mem_product.mpr
      ⟨(slope_spec m hm _ _ (hnorm a ha) (hcop a ha)).1,Finset.mem_univ _⟩) (by
        intro a ha b hb he
        have hr := equal_or_neg_of_slope m hm _ _ _ _ (hnorm a ha) (hnorm b hb)
          (hcop a ha) (hcop b hb) (congrArg Prod.fst he)
        have hs : sign a=sign b := congrArg Prod.snd he
        rcases hr with ⟨hx,hy⟩ | ⟨hx,hy⟩
        · exact hinj a ha b hb hx hy
        · have eqsign : (0<x a ∨ x a=0 ∧ 0≤y a) ↔ (0<x b ∨ x b=0 ∧ 0≤y b) := by
            exact decide_eq_decide.mp hs
          exact hinj a ha b hb (by omega) (by omega))
  simpa [Nat.mul_comm] using hb

theorem points_bound {α : Type*} [DecidableEq α] (A : Finset α)
    (x y : α → ℤ) (n : ℕ) (hn : 0<n)
    (hnorm : ∀ a ∈ A, (x a)^2+3*(y a)^2=n)
    (hinj : ∀ a ∈ A, ∀ b ∈ A, x a=x b → y a=y b → a=b) :
    A.card ≤ 12*n.divisors.card^2 := by
  classical
  let g (a : α) := (x a).gcd (y a)
  have hmaps (a : α) (ha : a∈A) : g a ∈ n.divisors := by
    apply Nat.mem_divisors.mpr
    refine ⟨Int.natCast_dvd_natCast.mp ?_,hn.ne'⟩
    rw [← hnorm a ha]
    have hx := Int.gcd_dvd_left (x a) (y a)
    have hy := Int.gcd_dvd_right (x a) (y a)
    exact dvd_add (dvd_pow hx (by decide : 2≠0)) (dvd_mul_of_dvd_right (dvd_pow hy (by decide : 2≠0)) 3)
  have hgroup (d : ℕ) (hd : d∈n.divisors) : (A.filter (fun a => g a=d)).card ≤ 12*n.divisors.card := by
    let B := A.filter (fun a => g a=d)
    change B.card ≤ _
    by_cases hB : B.Nonempty
    swap
    · simp [Finset.not_nonempty_iff_eq_empty.mp hB]
    obtain ⟨a₀,ha₀⟩ := hB
    have hd0 : 0<d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hn
    let X (a : α) := x a/(d:ℤ)
    let Y (a : α) := y a/(d:ℤ)
    have reco (a : α) (ha : a∈B) : X a*d=x a ∧ Y a*d=y a := by
      have eq := (Finset.mem_filter.mp ha).2
      dsimp [X,Y]
      rw [← eq]
      exact ⟨Int.ediv_mul_cancel (Int.gcd_dvd_left _ _),Int.ediv_mul_cancel (Int.gcd_dvd_right _ _)⟩
    have scaled (a : α) (ha : a∈B) : (d:ℤ)^2*((X a)^2+3*(Y a)^2)=n := by
      obtain ⟨hx,hy⟩ := reco a ha
      calc
        _ = (X a*d)^2+3*(Y a*d)^2 := by ring
        _ = n := by rw [hx,hy]; exact hnorm a (Finset.mem_filter.mp ha).1
    let m := ((X a₀)^2+3*(Y a₀)^2).toNat
    have hmcoe : (m:ℤ)=(X a₀)^2+3*(Y a₀)^2 := Int.toNat_of_nonneg (by positivity)
    have hdn : (d:ℤ)^2*m=n := by rw [hmcoe]; exact scaled a₀ ha₀
    have hmnat : d^2*m=n := by exact_mod_cast hdn
    have hm : 0 < m := Nat.pos_of_ne_zero fun hz =>
      hn.ne' (hmnat.symm.trans (by rw [hz,Nat.mul_zero]))
    have hmn : m ∣ n := ⟨d^2,by rw [← hmnat]; exact Nat.mul_comm ..⟩
    have hc := primitive_count B X Y m hm (by
      intro a ha
      exact mul_left_cancel₀ (by positivity : (d:ℤ)^2≠0) ((scaled a ha).trans hdn.symm)) (by
      intro a ha
      have eq := (Finset.mem_filter.mp ha).2
      dsimp [X,Y]
      rw [←eq]
      apply Int.gcd_div_gcd_div_gcd
      change 0 < g a
      rwa [eq]) (by
      intro a ha b hb hx hy
      apply hinj a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
      · rw [←(reco a ha).1, ←(reco b hb).1, hx]
      · rw [←(reco a ha).2, ←(reco b hb).2, hy])
    have hmcard := Finset.card_le_card (Nat.divisors_subset_of_dvd hn.ne' hmn)
    have hroots := roots_card m hm
    omega
  have ht := Finset.card_le_mul_card_image_of_maps_to hmaps (12*n.divisors.card) hgroup
  calc
    _ ≤ _ := ht
    _ = 12*n.divisors.card^2 := by ring

end TripleMomentFiber

-- The subpolynomial divisor estimate is from the verified cubic linear-defect theorem.
theorem Conjectures.Cuts.Taske8504fd34302454a4ec5c63d :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ S Q : ℕ,
      let B := Fintype.piFinset fun _ : Fin 3 => Finset.Icc 1 M
      (((B.filter fun a => (∑ i, a i) = S ∧ (∑ i, (a i)^2) = Q).card : ℕ) : ℝ) ≤
        C*(M:ℝ)^ε := by
  classical
  intro ε hε
  obtain ⟨C,hC,hτ⟩ := CubicDivisor.uniform 18 ε hε
  refine ⟨max 1 (3*C),by positivity,?_⟩
  intro M hM S Q B
  let A := B.filter fun a => (∑ i, a i) = S ∧ (∑ i, (a i)^2) = Q
  change (A.card:ℝ) ≤ _
  have hpow : 1 ≤ (M:ℝ)^ε := Real.one_le_rpow (by exact_mod_cast (show 1≤M by omega)) hε.le
  have hone : 1 ≤ (max 1 (3*C))*(M:ℝ)^ε :=
    one_le_mul_of_one_le_of_one_le (le_max_left ..) hpow
  by_cases ha : A.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp ha]
    simpa using (zero_le_one.trans hone)
  obtain ⟨a₀,ha₀⟩ := ha
  let X (a : Fin 3 → ℕ) : ℤ := 2*(a 0:ℤ)-a 1-a 2
  let Y (a : Fin 3 → ℕ) : ℤ := (a 1:ℤ)-a 2
  have stats (a : Fin 3 → ℕ) (ha : a∈A) :
      ((a 0:ℤ)+a 1+a 2=S) ∧ ((a 0:ℤ)^2+(a 1:ℤ)^2+(a 2:ℤ)^2=Q) := by
    have h := (Finset.mem_filter.mp ha).2
    simp only [Fin.sum_univ_three] at h
    exact_mod_cast h
  have norm (a : Fin 3 → ℕ) (ha : a∈A) : (X a)^2+3*(Y a)^2=6*(Q:ℤ)-2*(S:ℤ)^2 := by
    obtain ⟨hs,hq⟩ := stats a ha
    exact (TripleMomentFiber.norm_identity _ _ _).trans (by rw [hs,hq])
  have hinj (a : Fin 3 → ℕ) (ha : a∈A) (b : Fin 3 → ℕ) (hb : b∈A)
      (hx : X a=X b) (hy : Y a=Y b) : a=b := by
    obtain ⟨h0,h1,h2⟩ := TripleMomentFiber.recover _ _ _ _ _ _
      ((stats a ha).1.trans (stats b hb).1.symm) hx hy
    funext i
    fin_cases i
    · exact_mod_cast h0
    · exact_mod_cast h1
    · exact_mod_cast h2
  let n := (6*(Q:ℤ)-2*(S:ℤ)^2).toNat
  have hncoe : (n:ℤ)=6*(Q:ℤ)-2*(S:ℤ)^2 := by
    apply Int.toNat_of_nonneg
    rw [← norm a₀ ha₀]
    positivity
  have hnA (a : Fin 3 → ℕ) (ha : a∈A) : (X a)^2+3*(Y a)^2=n := (norm a ha).trans hncoe.symm
  by_cases hn : n=0
  · have hzero (a : Fin 3 → ℕ) (ha : a∈A) : X a=0 ∧ Y a=0 := by
      have ht := hnA a ha
      rw [hn,Nat.cast_zero] at ht
      constructor <;> nlinarith [sq_nonneg (X a),sq_nonneg (Y a)]
    have hc : A.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb =>
      hinj a ha b hb ((hzero a ha).1.trans (hzero b hb).1.symm) ((hzero a ha).2.trans (hzero b hb).2.symm)
    exact (by exact_mod_cast hc : (A.card:ℝ) ≤ 1).trans hone
  have hM₀ (i : Fin 3) : a₀ i ≤ M :=
    (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp ha₀).1 i)).2
  have hQ : Q ≤ 3*M^2 := by
    have h := (Finset.mem_filter.mp ha₀).2.2
    rw [Fin.sum_univ_three] at h
    have h0 := Nat.pow_le_pow_left (hM₀ 0) 2
    have h1 := Nat.pow_le_pow_left (hM₀ 1) 2
    have h2 := Nat.pow_le_pow_left (hM₀ 2) 2
    omega
  have hN : n ≤ 6*Q := by exact_mod_cast (show (n:ℤ) ≤ 6*(Q:ℤ) by rw [hncoe]; nlinarith [sq_nonneg (S:ℤ)])
  have hmag : n ≤ 18*M^3 := by
    have h := Nat.pow_le_pow_right (show 0<M by omega) (show 2≤3 by decide)
    omega
  have hτ' := hτ M hM n (by simpa using hmag)
  simp only [Int.natAbs_natCast] at hτ'
  have hcard := TripleMomentFiber.points_bound A X Y n (Nat.pos_of_ne_zero hn) hnA hinj
  calc
    (A.card:ℝ) ≤ 12*(n.divisors.card:ℝ)^2 := by exact_mod_cast hcard
    _ ≤ 3*C*(M:ℝ)^ε := by nlinarith only [hτ']
    _ ≤ max 1 (3*C)*(M:ℝ)^ε := mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)
