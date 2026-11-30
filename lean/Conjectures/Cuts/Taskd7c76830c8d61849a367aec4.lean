import Mathlib

namespace Conjectures.Goldbach.GaussianDyadic

def normTwo (u : ℕ) : Prop := ∃ a b : ℕ, u = a ^ 2 + b ^ 2
def shiftedPrime (p : ℕ) : Prop := p.Prime ∧ ∃ a b : ℕ, p = a ^ 2 + b ^ 2 + 1
def pair (n : ℕ) : Prop := ∃ p q : ℕ, shiftedPrime p ∧ shiftedPrime q ∧ p + q = n
def primitivePair (s m : ℕ) : Prop :=
  ∃ u v : ℕ, u + v = m ∧ normTwo u ∧ normTwo v ∧ (s*u+1).Prime ∧ (s*v+1).Prime

private theorem sq_mod_eight (a : ℕ) :
    a ^ 2 % 8 = 0 ∨ a ^ 2 % 8 = 1 ∨ a ^ 2 % 8 = 4 := by
  rw [Nat.pow_mod]
  have h := Nat.mod_lt a (by decide : 0 < 8)
  interval_cases (a % 8) <;> decide

private theorem even_of_sq_mod_eight_ne_one (a : ℕ) (h : a ^ 2 % 8 ≠ 1) : Even a := by
  rw [Nat.pow_mod] at h
  have hlt := Nat.mod_lt a (by decide : 0 < 8)
  rw [Nat.even_iff]
  interval_cases hr : a % 8 <;> simp_all <;> omega

private theorem first_even {a b c d : ℕ} (h : 8 ∣ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) : Even a := by
  apply even_of_sq_mod_eight_ne_one
  intro ha
  obtain ⟨t, ht⟩ := h
  rcases sq_mod_eight b with hb | hb | hb <;>
    rcases sq_mod_eight c with hc | hc | hc <;>
    rcases sq_mod_eight d with hd | hd | hd <;> omega

theorem divide_four (u v m : ℕ) (hu : normTwo u) (hv : normTwo v)
    (he : Even m) (h : u + v = 4*m) :
    ∃ u' v' : ℕ, u = 4*u' ∧ v = 4*v' ∧ normTwo u' ∧ normTwo v' ∧ u'+v'=m := by
  rcases hu with ⟨a,b,rfl⟩
  rcases hv with ⟨c,d,rfl⟩
  obtain ⟨t,ht⟩ := he
  have hd : 8 ∣ a^2+b^2+c^2+d^2 := ⟨t, by omega⟩
  have ea := first_even hd
  have eb := first_even (a := b) (b := a) (c := c) (d := d) (by convert hd using 1; ring)
  have ec := first_even (a := c) (b := a) (c := b) (d := d) (by convert hd using 1; ring)
  have ed := first_even (a := d) (b := a) (c := b) (d := c) (by convert hd using 1; ring)
  obtain ⟨a, rfl⟩ := ea
  obtain ⟨b, rfl⟩ := eb
  obtain ⟨c, rfl⟩ := ec
  obtain ⟨d, rfl⟩ := ed
  exact ⟨a^2+b^2,c^2+d^2,by ring,by ring,⟨a,b,rfl⟩,⟨c,d,rfl⟩,by nlinarith only [h]⟩

theorem peel (k u v m : ℕ) (hu : normTwo u) (hv : normTwo v) (he : Even m)
    (h : u+v = 4^k*m) :
    ∃ U V : ℕ, u = 4^k*U ∧ v = 4^k*V ∧ normTwo U ∧ normTwo V ∧ U+V=m := by
  induction k generalizing u v with
  | zero => exact ⟨u,v,by simp,by simp,hu,hv,by simpa using h⟩
  | succ k ih =>
    have hm : Even (4^k*m) := he.mul_left _
    have hs : u + v = 4*(4^k*m) := by rw [h,pow_succ]; ring
    obtain ⟨u',v',eu,ev,fu,fv,hs'⟩ := divide_four u v (4^k*m) hu hv hm hs
    obtain ⟨U,V,eU,eV,hU,hV,hUV⟩ := ih u' v' fu fv hs'
    exact ⟨U,V,by rw [eu,eU,pow_succ]; ring,by rw [ev,eV,pow_succ]; ring,hU,hV,hUV⟩

theorem lift_norm (k u : ℕ) (h : normTwo u) : normTwo (4^k*u) := by
  obtain ⟨a,b,rfl⟩ := h
  refine ⟨2^k*a,2^k*b,?_⟩
  have h4 : (4:ℕ)^k = ((2:ℕ)^k)^2 := by
    rw [←pow_mul, Nat.mul_comm k 2, pow_mul]
    norm_num
  rw [h4]
  ring

theorem pair_iff (k m : ℕ) (he : Even m) :
    pair (4^k*m+2) ↔ primitivePair (4^k) m := by
  constructor
  · rintro ⟨p,q,⟨hp,a,b,rfl⟩,⟨hq,c,d,rfl⟩,hs⟩
    obtain ⟨u,v,hu,hv,fu,fv,hs'⟩ := peel k (a^2+b^2) (c^2+d^2) m
      ⟨a,b,rfl⟩ ⟨c,d,rfl⟩ he (by omega)
    exact ⟨u,v,hs',fu,fv,hu ▸ hp,hv ▸ hq⟩
  · rintro ⟨u,v,h,hu,hv,hp,hq⟩
    obtain ⟨a,b,ha⟩ := lift_norm k u hu
    obtain ⟨c,d,hc⟩ := lift_norm k v hv
    exact ⟨4^k*u+1,4^k*v+1,⟨hp,a,b,by rw [ha]⟩,⟨hq,c,d,by rw [hc]⟩,
      by rw [←h]; ring⟩

theorem primitive_core (n : ℕ) (hn : 2 < n) (he : Even n) :
    ∃ k m : ℕ, 0 < m ∧ Even m ∧ ¬ 8 ∣ m ∧ n = 4^k*m+2 := by
  obtain ⟨v, hv⟩ := he
  have hv1 : 0 < v-1 := by omega
  obtain ⟨k,t,h4,ht⟩ := Nat.exists_eq_pow_mul_and_not_dvd hv1.ne' 4 (by decide)
  have hn' : n = 2*(v-1)+2 := by omega
  refine ⟨k,2*t,?_,⟨t,by omega⟩,?_,?_⟩
  · by_contra! hz
    have : t = 0 := by omega
    simp [this] at ht
    omega
  · intro hd
    apply h4
    obtain ⟨a,ha⟩ := hd
    exact ⟨a,by omega⟩
  · rw [hn', ht]
    ring

theorem scale_mod_nine (k m : ℕ) :
    ((4^k*m+2) % 9 ≠ 5 ∧ (4^k*m+2) % 9 ≠ 8) ↔
      (m % 9 ≠ 3 ∧ m % 9 ≠ 6) := by
  have hs : 4^k % 9 = 1 ∨ 4^k % 9 = 4 ∨ 4^k % 9 = 7 := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [pow_succ, Nat.mul_mod]
      rcases ih with h|h|h <;> simp [h]
  have hx : (4^k*m+2) % 9 = ((4^k % 9)*(m % 9)+2) % 9 := by
    simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
  rw [hx]
  have hb := Nat.mod_lt m (by decide : 0 < 9)
  rcases hs with h|h|h <;> rw [h] <;> omega

theorem four_core_exception (k : ℕ) (hk : 0 < k) : ¬ pair (4^k*4+2) := by
  rw [pair_iff k 4 (by decide)]
  rintro ⟨u,v,huv,⟨a,b,ha⟩,⟨c,d,hc⟩,hp,hq⟩
  have posU : 0 < u := by
    by_contra! hz
    have : u=0 := by omega
    simp [this] at hp
    exact Nat.not_prime_one hp
  have posV : 0 < v := by
    by_contra! hz
    have : v=0 := by omega
    simp [this] at hq
    exact Nat.not_prime_one hq
  have limit (a b : ℕ) (h : a^2+b^2 ≤ 3) : a^2+b^2 ≠ 3 := by
    have ha : a ≤ 1 := by nlinarith [sq_nonneg (a:ℤ)]
    have hb : b ≤ 1 := by nlinarith [sq_nonneg (b:ℤ)]
    interval_cases a <;> interval_cases b <;> decide
  have eu : u=2 := by have h := limit a b (by omega); have h' := limit c d (by omega); omega
  have hk' : 4 ≤ 4^k := by simpa using (Nat.pow_le_pow_right (by decide : 0 < 4) hk)
  have hmod : 4^k % 3 = 1 := by rw [Nat.pow_mod]; norm_num
  have hdiv : 3 ∣ 4^k*u+1 := by rw [eu,Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.mul_mod,hmod]
  exact (hp.eq_one_or_self_of_dvd 3 hdiv).elim (by decide) (by intro h; rw [eu] at h; omega)


def period (M : ℕ) : ℕ := Nat.lcmUpto (4*M+1)

/-- A common arithmetic progression of exponents makes every shifted
linear form with slope between one and M composite. -/
theorem composite_stretches (M : ℕ) : ∃ T : ℕ, T = period M ∧ 0 < T ∧
    ∀ j u : ℕ, 0 < j → 0 < u → u ≤ M → ¬ (4^(1+j*T)*u+1).Prime := by
  let T := period M
  refine ⟨T,rfl,Nat.lcmUpto_pos _,?_⟩
  intro j u hj hu hM hp
  let d := 4*u+1
  have hd : 1 < d := by dsimp [d]; omega
  have hcop : (4:ℕ).Coprime d := (Nat.coprime_mul_left_add_right 4 1 u).mpr (by decide)
  have hphi : 0 < d.totient := Nat.totient_pos.mpr (by omega)
  have hT : d.totient ∣ T := Finset.dvd_lcm (f := id)
    (Finset.mem_Icc.mpr ⟨hphi,(Nat.totient_le d).trans (by dsimp [d]; omega)⟩ : d.totient ∈ Finset.Icc 1 (4*M+1))
  obtain ⟨c,hc⟩ := hT
  have modpow : 4^(j*T) ≡ 1 [MOD d] := by
    have he : j*T = d.totient*(j*c) := by rw [hc]; ring
    rw [he,pow_mul]
    simpa only [one_pow] using (Nat.ModEq.pow_totient hcop).pow (j*c)
  have congr : 4^(1+j*T)*u+1 ≡ d [MOD d] := by
    rw [pow_add,pow_one]
    exact ((modpow.mul_left 4).mul_right u).add_right 1 |>.trans (by simp [d, Nat.ModEq])
  have dvd : d ∣ 4^(1+j*T)*u+1 := (congr.dvd_iff (dvd_refl d)).mpr (dvd_refl d)
  have hjT : 0 < j*T := Nat.mul_pos hj (Nat.lcmUpto_pos _)
  have grows : 4 < 4^(1+j*T) := by
    simpa only [pow_one] using (Nat.pow_lt_pow_right (by decide : 1 < 4) (show 1 < 1+j*T by omega))
  have smaller : d < 4^(1+j*T)*u+1 := by
    dsimp [d]
    exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right grows hu) 1
  exact ((hp.eq_one_or_self_of_dvd d dvd).elim (by omega) (by omega))

/-- The exponents and the primality failure can be chosen simultaneously
for all positive primitive cores up to an arbitrary length. -/
theorem simultaneous_exceptions (M : ℕ) : ∃ T : ℕ, T = period M ∧ 0 < T ∧
    ∀ j m : ℕ, 0 < j → 0 < m → m ≤ M → Even m →
      ¬ pair (4^(1+j*T)*m+2) := by
  obtain ⟨T,hEq,hT,hblock⟩ := composite_stretches M
  refine ⟨T,hEq,hT,?_⟩
  intro j m hj _ hm he hpair
  obtain ⟨u,v,huv,_,_,hp,_⟩ := (pair_iff _ _ he).mp hpair
  by_cases hu : u=0
  · simp [hu] at hp
    exact Nat.not_prime_one hp
  · exact hblock j u hj (by omega) (by omega) hp


noncomputable def badCores (k M : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 M).filter (fun m => Even m ∧ ¬ 8 ∣ m ∧
    m % 9 ≠ 3 ∧ m % 9 ≠ 6 ∧ ¬ primitivePair (4^k) m)

/-- Linear-size sets of primitive admissible cores can be simultaneously bad
when the dilation is unconstrained. The interval parameter is arbitrary. -/
theorem many_bad_cores (L : ℕ) : ∃ T : ℕ, T = period (72*L) ∧ 0 < T ∧
    ∀ j : ℕ, 0 < j → L ≤ (badCores (1+j*T) (72*L)).card := by
  classical
  obtain ⟨T,hEq,hT,hall⟩ := simultaneous_exceptions (72*L)
  refine ⟨T,hEq,hT,?_⟩
  intro j hj
  let f (i : ℕ) := 72*i+4
  have hsub : (Finset.range L).image f ⊆ badCores (1+j*T) (72*L) := by
    intro n hn
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hn
    have hlt := Finset.mem_range.mp hi
    have he : Even (f i) := ⟨36*i+2, by dsimp [f]; omega⟩
    have hpos : 0 < f i := by dsimp [f]; omega
    have hbig : f i ≤ 72*L := by dsimp [f]; omega
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨hpos,hbig⟩,he,?_,?_,?_,?_⟩
    · dsimp [f]; omega
    · dsimp [f]; omega
    · dsimp [f]; omega
    · intro hp
      exact hall j (f i) hj hpos hbig he ((pair_iff _ _ he).mpr hp)
  have hinj : Function.Injective f := by intro a b h; dsimp [f] at h; omega
  simpa only [Finset.card_image_of_injective _ hinj, Finset.card_range] using Finset.card_le_card hsub

theorem no_uniform_core_estimate (σ C : ℝ) (hσ : 0 < σ) (M₀ : ℕ) :
    ∃ k M : ℕ, M₀ ≤ M ∧ C*(M:ℝ)^(1-σ) < ((badCores k M).card : ℝ) := by
  have ht : Filter.Tendsto (fun n : ℕ => (n:ℝ)^σ) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hσ).comp tendsto_natCast_atTop_atTop
  obtain ⟨K,hK⟩ := Filter.eventually_atTop.mp (ht.eventually_gt_atTop (72*C))
  let L := max 1 (max K M₀)
  obtain ⟨T,_,hT,hcount⟩ := many_bad_cores L
  let M := 72*L
  have hl : 0 < L := by dsimp [L]; omega
  have hm : 0 < (M:ℝ) := by dsimp [M]; positivity
  have hfar : 72*C < (M:ℝ)^σ := hK M (by dsimp [M,L]; omega)
  have hsc : (M:ℝ)^(1-σ)*(M:ℝ)^σ = M := by rw [←Real.rpow_add hm,sub_add_cancel,Real.rpow_one]
  have hlarge : C*(M:ℝ)^(1-σ) < (L:ℝ) := by
    apply lt_of_mul_lt_mul_right (a := (M:ℝ)^σ)
    · calc
        C*(M:ℝ)^(1-σ)*(M:ℝ)^σ = C*M := by rw [mul_assoc,hsc]
        _ < (L:ℝ)*(M:ℝ)^σ := by
          have hh := mul_lt_mul_of_pos_left hfar (by exact_mod_cast hl : 0 < (L:ℝ))
          dsimp [M] at hh ⊢
          push_cast at hh ⊢
          nlinarith only [hh]
    · exact Real.rpow_nonneg hm.le _
  refine ⟨1+1*T,M,by dsimp [M,L]; omega,hlarge.trans_le ?_⟩
  exact_mod_cast hcount 1 (by decide)


noncomputable def failures (X : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 2 X).filter (fun n => Even n ∧ n % 9 ≠ 5 ∧ n % 9 ≠ 8 ∧ ¬pair n)

/-- Counts on each primitive layer inject into the original exceptional set. -/
theorem cores_embed (k M : ℕ) : (badCores k M).card ≤ (failures (4^k*M+2)).card := by
  classical
  let f (m : ℕ) := 4^k*m+2
  have hs : 0 < 4^k := by positivity
  have hinj : Function.Injective f := by
    intro u v h
    have he : 4^k*u=4^k*v := by dsimp [f] at h; omega
    exact Nat.eq_of_mul_eq_mul_left hs he
  have sub : (badCores k M).image f ⊆ failures (4^k*M+2) := by
    intro n hn
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hI,hEven,_,h3,h6,hbad⟩ := Finset.mem_filter.mp hm
    have hle := (Finset.mem_Icc.mp hI).2
    have hmod := (scale_mod_nine k m).mpr ⟨h3,h6⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨by dsimp [f]; omega,Nat.add_le_add_right (Nat.mul_le_mul_left _ hle) 2⟩,
      (hEven.mul_left _).add (by decide : Even 2),hmod.1,hmod.2,?_⟩
    exact fun h => hbad ((pair_iff _ _ hEven).mp h)
  simpa only [Finset.card_image_of_injective _ hinj] using Finset.card_le_card sub

/-- Conversely the global conjectural exponent gives a primitive estimate
whose constant grows at most linearly in the dilation. -/
theorem polynomial_cost_of_global (σ : ℝ) (hs : 0 < σ) (hs1 : σ < 1)
    (X₀ : ℕ) (H : ∀ X : ℕ, X₀ ≤ X → ((failures X).card : ℝ) ≤ (X:ℝ)^(1-σ)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ k M : ℕ, 1 ≤ M →
      ((badCores k M).card : ℝ) ≤ C*(4^k:ℕ)*(M:ℝ)^(1-σ) := by
  classical
  let C : ℝ := max 3 X₀
  have hC : (3:ℝ) ≤ C := le_max_left ..
  have hCX : (X₀:ℝ) ≤ C := le_max_right ..
  refine ⟨C,by linarith,?_⟩
  intro k M hM
  let s : ℕ := 4^k
  have hsN : 1 ≤ s := Nat.one_le_pow _ _ (by decide)
  have hsR : (1:ℝ) ≤ s := by exact_mod_cast hsN
  have hMR : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hscale : (0:ℝ) ≤ 1-σ := by linarith
  change _ ≤ C*(s:ℝ)*(M:ℝ)^(1-σ)
  by_cases hx : X₀ ≤ s*M+2
  · have lower : (1:ℝ) ≤ (s:ℝ)*(M:ℝ) := one_le_mul_of_one_le_of_one_le hsR hMR
    have upper : ((s*M+2:ℕ):ℝ) ≤ (3*(s:ℝ))*(M:ℝ) := by push_cast; nlinarith only [lower]
    have he : 1 ≤ 3*(s:ℝ) := by linarith
    have powle : (3*(s:ℝ))^(1-σ) ≤ 3*(s:ℝ) :=
      by simpa using Real.rpow_le_rpow_of_exponent_le he (show 1-σ ≤ 1 by linarith)
    calc
      _ ≤ ((failures (s*M+2)).card:ℝ) := by exact_mod_cast cores_embed k M
      _ ≤ ((s*M+2:ℕ):ℝ)^(1-σ) := H _ hx
      _ ≤ ((3*(s:ℝ))*(M:ℝ))^(1-σ) := Real.rpow_le_rpow (by positivity) upper hscale
      _ = (3*(s:ℝ))^(1-σ) * (M:ℝ)^(1-σ) := Real.mul_rpow (by positivity) (by positivity)
      _ ≤ C*(s:ℝ)*(M:ℝ)^(1-σ) := by gcongr; exact powle.trans (mul_le_mul_of_nonneg_right hC (by positivity))
  · have cm : (badCores k M).card ≤ M := by
      simpa [Nat.card_Icc] using (Finset.card_le_card (show badCores k M ⊆ Finset.Icc 1 M from Finset.filter_subset ..))
    have ml : M ≤ s*M := by simpa using Nat.mul_le_mul_right M hsN
    have hmc : (M:ℝ) ≤ C := (Nat.cast_le.mpr (show M ≤ X₀ by omega)).trans hCX
    have hpow : (1:ℝ) ≤ (M:ℝ)^(1-σ) := Real.one_le_rpow hMR hscale
    calc
      _ ≤ (M:ℝ) := Nat.cast_le.mpr cm
      _ ≤ C := hmc
      _ ≤ C*s*(M:ℝ)^(1-σ) := by
        calc
          C ≤ C*s := le_mul_of_one_le_right (by linarith) hsR
          _ ≤ _ := le_mul_of_one_le_right (by positivity) hpow


theorem logarithmic_family (J : ℕ) : J ≤ (failures (4^(J+1)+2)).card := by
  classical
  let f := fun i : ℕ => 4^(i+2)+2
  have hinj : Function.Injective f := by
    intro a b h
    have he : (4:ℕ)^(a+2) = 4^(b+2) := by dsimp [f] at h; omega
    have hiff := (Nat.pow_right_injective (by decide : 2 ≤ 4)) he
    omega
  have hsub : (Finset.range J).image f ⊆ failures (4^(J+1)+2) := by
    intro n hn
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hn
    have hlt := Finset.mem_range.mp hi
    have hs : f i = 4^(i+1)*4+2 := by simp [f,pow_succ]
    have hn := (scale_mod_nine (i+1) 4).mpr (by decide)
    have upper := Nat.pow_le_pow_right (by decide : 0 < 4) (show i+2 ≤ J+1 by omega)
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp [f]; exact Nat.le_add_left ..,
      Nat.add_le_add_right upper 2⟩,?_,hs ▸ hn.1,hs ▸ hn.2,?_⟩
    · rw [hs]; exact ((show Even 4 by decide).mul_left _).add (by decide)
    · rw [hs]; exact four_core_exception _ (by omega)
  simpa only [Finset.card_image_of_injective _ hinj, Finset.card_range] using Finset.card_le_card hsub

/-- The explicit period exhibits linear-size failure sets already at
dilations whose double logarithm is at most 32 times the core cutoff. -/
theorem quantitative_obstruction (L : ℕ) (hL : 0 < L) :
    ∃ k : ℕ, 72*L ≤ k ∧ L ≤ (badCores k (72*L)).card ∧
      Real.log (Real.log ((4:ℝ)^k)) ≤ 32*(72*(L:ℝ)) := by
  let M := 72*L
  obtain ⟨T,hEq,hT,hcount⟩ := many_bad_cores L
  have hd : 4*M+1 ∣ T := by
    rw [hEq]
    exact Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩ :
      4*M+1 ∈ Finset.Icc 1 (4*M+1))
  have lower := Nat.le_of_dvd hT hd
  refine ⟨1+T, by dsimp [M] at lower; omega,by simpa using hcount 1 (by decide),?_⟩
  have hfour : Real.log 4 < 2 := by linarith [Real.log_four_eq, Real.log_two_lt_d9]
  have hfour0 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hTR : (1:ℝ) ≤ T := by exact_mod_cast hT
  have hpsi : Real.log (T:ℝ) ≤ (Real.log 4+4)*(4*(M:ℝ)+1) := by
    rw [hEq]
    unfold period
    rw [←Chebyshev.psi_eq_log_lcmUpto]
    simpa [M] using Chebyshev.psi_le_const_mul_self (x:=((4*M+1:ℕ):ℝ)) (by positivity)
  rw [Real.log_pow]
  have harg : ((1+T:ℕ):ℝ)*Real.log 4 ≤ 4*(T:ℝ) := by
    push_cast
    nlinarith only [hTR,hfour, mul_le_mul_of_nonneg_left hfour.le (by linarith : 0 ≤ (T:ℝ))]
  have hlog := Real.log_le_log (by positivity) harg
  have heqLog : Real.log (4*(T:ℝ)) = Real.log 4 + Real.log T :=
    Real.log_mul (by norm_num) (by exact_mod_cast hT.ne')
  rw [heqLog] at hlog
  have hM : 1 ≤ (M:ℝ) := by exact_mod_cast (show 1 ≤ M by dsimp [M]; omega)
  rw [← show (M:ℝ) = 72*(L:ℝ) by simp [M]]
  nlinarith only [hlog,hpsi,hfour,hM,mul_le_mul_of_nonneg_right hfour.le (by linarith : 0 ≤ (M:ℝ))]


/-- Arbitrarily long progressions of admissible exceptions, with infinitely
many common dilations for every prescribed length. -/
theorem progression_of_exceptions (L j : ℕ) (hj : 0 < j) :
    ∀ i : ℕ, i < L →
      let k := 1+j*period (72*L)
      let n := 4^k * (72*i+4) + 2
      Even n ∧ n % 9 ≠ 5 ∧ n % 9 ≠ 8 ∧ ¬pair n := by
  obtain ⟨T,rfl,_,hs⟩ := simultaneous_exceptions (72*L)
  intro i hi k n
  have he : Even (72*i+4) := ⟨36*i+2,by omega⟩
  have hmod := (scale_mod_nine k (72*i+4)).mpr (by constructor <;> omega)
  exact ⟨(he.mul_left _).add (by decide : Even 2),hmod.1,hmod.2,
    hs j (72*i+4) hj (by omega) (by omega) he⟩

/-- Any coefficient in a power-saving estimate for all primitive core sizes
must grow at least as a power of the double logarithm on some dilations. -/
theorem necessary_dilation_cost (σ : ℝ) (hσ : 0 < σ) (H : ℕ → ℝ)
    (bound : ∀ k M : ℕ, 1 ≤ M →
      ((badCores k M).card:ℝ) ≤ H (4^k)*(M:ℝ)^(1-σ)) (L : ℕ) (hL : 0 < L) :
    ∃ k : ℕ, 72*L ≤ k ∧
      (Real.log (Real.log ((4:ℝ)^k)))^σ ≤ 72*(32:ℝ)^σ*H (4^k) := by
  obtain ⟨k,hk,hc,hlogs⟩ := quantitative_obstruction L hL
  refine ⟨k,hk,?_⟩
  let M := 72*L
  let s := (4:ℕ)^k
  have hl : 0 < (L:ℝ) := by exact_mod_cast hL
  have hm : 0 < (M:ℝ) := by dsimp [M]; positivity
  have hcard : (L:ℝ) ≤ H s*(M:ℝ)^(1-σ) :=
    (Nat.cast_le.mpr hc).trans (bound k M (by dsimp [M]; omega))
  have hMpow : (M:ℝ)^(1-σ)*(M:ℝ)^σ = M := by
    rw [←Real.rpow_add hm,sub_add_cancel,Real.rpow_one]
  have hcoeff : (M:ℝ)^σ ≤ 72*H s := by
    apply le_of_mul_le_mul_right (a := (L:ℝ)) _ hl
    calc
      (M:ℝ)^σ*L ≤ H s*(M:ℝ)^(1-σ)*(M:ℝ)^σ := by
        rw [mul_comm ((M:ℝ)^σ) (L:ℝ)]
        exact mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg hm.le _)
      _ = 72*H s*(L:ℝ) := by rw [mul_assoc,hMpow]; dsimp [M]; push_cast; ring
  have h4 : (1:ℝ) ≤ Real.log 4 :=
    ((Real.lt_log_iff_exp_lt (by norm_num : (0:ℝ)<4)).mpr (by linarith [Real.exp_one_lt_three])).le
  have hn : 0 ≤ Real.log (Real.log ((4:ℝ)^k)) := by
    apply Real.log_nonneg
    rw [Real.log_pow]
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast (show 1 ≤ k by omega)) h4
  have hscale : 32*(72*(L:ℝ)) = 32*(M:ℝ) := by simp [M]
  rw [hscale] at hlogs
  calc
    _ ≤ (32*(M:ℝ))^σ := Real.rpow_le_rpow hn hlogs hσ.le
    _ = (32:ℝ)^σ*(M:ℝ)^σ := Real.mul_rpow (by norm_num) hm.le
    _ ≤ (32:ℝ)^σ*(72*H s) := mul_le_mul_of_nonneg_left hcoeff (by positivity)
    _ = _ := by ring

end Conjectures.Goldbach.GaussianDyadic

open Conjectures.Goldbach.GaussianDyadic

theorem Conjectures.Cuts.Taskd7c76830c8d61849a367aec4 : (have x1 : ℕ → Prop := fun (x1 : ℕ) => Nat.Prime x1 ∧ ∃ (x2 : ℕ) (x3 : ℕ), x1 = x2 ^ (2 : ℕ) + x3 ^ (2 : ℕ) + (1 : ℕ); have x2 : ℕ → ℕ → Prop := fun (x2 x3 : ℕ) => ∃ (x4 : ℕ) (x5 : ℕ), x4 + x5 = x3 ∧ (∃ (x6 : ℕ) (x7 : ℕ), x4 = x6 ^ (2 : ℕ) + x7 ^ (2 : ℕ)) ∧ (∃ (x6 : ℕ) (x7 : ℕ), x5 = x6 ^ (2 : ℕ) + x7 ^ (2 : ℕ)) ∧ Nat.Prime ((4 : ℕ) ^ x2 * x4 + (1 : ℕ)) ∧ Nat.Prime ((4 : ℕ) ^ x2 * x5 + (1 : ℕ)); (∀ (x3 : ℕ), (2 : ℕ) < x3 → Even x3 → ∃ (x6 : ℕ) (x7 : ℕ), (0 : ℕ) < x7 ∧ Even x7 ∧ ¬(8 : ℕ) ∣ x7 ∧ x3 = (4 : ℕ) ^ x6 * x7 + (2 : ℕ)) ∧ ∀ (x3 x4 : ℕ), Even x4 → ((∃ (x6 : ℕ) (x7 : ℕ), x1 x6 ∧ x1 x7 ∧ x6 + x7 = (4 : ℕ) ^ x3 * x4 + (2 : ℕ)) ↔ x2 x3 x4) ∧ (((4 : ℕ) ^ x3 * x4 + (2 : ℕ)) % (9 : ℕ) ≠ (5 : ℕ) ∧ ((4 : ℕ) ^ x3 * x4 + (2 : ℕ)) % (9 : ℕ) ≠ (8 : ℕ) ↔ x4 % (9 : ℕ) ≠ (3 : ℕ) ∧ x4 % (9 : ℕ) ≠ (6 : ℕ))) := by
  intro lp core
  constructor
  · exact primitive_core
  · intro k m he
    exact ⟨pair_iff k m he, scale_mod_nine k m⟩
