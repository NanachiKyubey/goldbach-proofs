import GBLinnikWeilLastTrialNat
import GBLinnikWeilLastSpectralFast

open Set Finset
namespace GBLinnikWeilMiddleLow
open GBLinnikWeilLastTrial (U)
open GBLinnikWeilLastTrial (sqrtLo)
open GBLinnikWeilPointData GBLinnikWeilPointCases
open GBLinnikWeilTailMassNumerical GBLinnikWeilAtanCertificate GBLinnikWeilFastExp
open GBLinnikWeilCentralGrid GBLinnikWeilJointShape

def Uhi : ℚ := 1.8
def x (k : ℕ) : ℚ := min (9/5) (k*(1/25))
def mesh (i : ℕ) : ℚ := i*((471/50)/60)/V
def A (k : ℕ) : ℚ :=
  if k < 18 then 0 else ([0.27258, 0.56739, 0.77106, 0.94383, 1.09972, 1.24453, 1.38123, 1.51159, 1.63676, 1.75751, 1.8, 1.8, 1.8, 1.8, 1.8, 1.8, 1.8, 1.8, 1.8, 1.8, 1.8, 1.8, 1.8, 1.8, 1.8, 1.8, 1.8][k-18]?.getD U)
def B (k : ℕ) : ℚ :=
  if k < 18 then 0 else ([0.27259, 0.5674, 0.77107, 0.94384, 1.09973, 1.24454, 1.38124, 1.5116, 1.63677, 1.75752, 1.8, 1.8, 1.8, 1.8, 1.8, 1.8, 1.8, 1.8, 1.8, 1.8, 1.8, 1.8, 1.8, 1.8, 1.8, 1.8, 1.8][k-18]?.getD U)
def p (k i : ℕ) : ℚ := max (mesh (i+1)-x k) (x (k+1)-mesh i)
def q (k i : ℕ) : ℚ := x (k+1)+mesh (i+1)
def L (i : ℕ) : ℚ := ([3643306895148, 3630565523755, 3609415599648, 3579984873484, 3542450621706, 3497038092607, 3444018537492, 3383706848215, 3316458826588, 3242668115027, 3162762821280, 3077201873218, 2986471142302, 2891079376559, 2791553985540, 2688436720978, 2582279297442, 2473638997485, 2363074305307, 2251140612111, 2138386034860, 2025347388297, 1912546347748, 1800485837475, 1689646676265, 1580484508481, 1473427045110, 1368871635396, 1267183185536, 1168692436707, 1073694610379, 982448424591, 895175480635, 812060015398, 733249010697, 658852647070, 588945086003, 523565561277, 462719757186, 406381448779, 354494377091, 306974330455, 263711401632, 224572389458, 189403313145, 158032007211, 130270765249, 105919001370, 84765899168, 66593019382, 51176839122, 38291197424, 27709624161, 19207531678, 12564251157, 7564898398, 4002056516, 1677265921, 402314778, 326015][i]?.getD 0 : ℚ)/1000000000000
def trialFast (T : ℚ) : ℚ := GBLinnikWeilLastTrialNat.trial T
theorem trialFast_nonneg (T : ℚ) : 0 ≤ trialFast T := le_max_left ..
def d (i : ℕ) : ℚ := mesh (i+1)-mesh i
def cLo (k : ℕ) : ℚ := down ((∑ i ∈ range 60, d i*(L i*(trialFast (p k i)+trialFast (q k i))))/(2*piHi))
def wLo (k : ℕ) : ℚ :=
  if x (k+1)*V ≤ 3*piLo then down (wMin (x (k+1)*V)) else 0

def atanLo (q : ℚ) : ℚ := down ((GBLinnikWeilAtanCertificate.bounds piLo piHi 12 q).1)
def atanHi (q : ℚ) : ℚ := up ((GBLinnikWeilAtanCertificate.bounds piLo piHi 12 q).2)
-- Only the six interior optimizer brackets vary; rounded shape upper witnesses
-- are simple rational literals and will be independently checked.
def amp (k : ℕ) :=
  if k < 18 then 1 else ([0.982243, 0.932606, 0.889901, 0.852782, 0.820224, 0.791433, 0.765789, 0.742796, 0.722052, 0.703235, 0.696881, 0.696881, 0.696881, 0.696881, 0.696881, 0.696881, 0.696881, 0.696881, 0.696881, 0.696881, 0.696881, 0.696881, 0.696881, 0.696881, 0.696881, 0.696881, 0.696881][k-18]?.getD (0.790377:ℚ))
def ep (k : ℕ) := up (PointUpper.upper (-(piLo/2-atanHi (B k))*x k))
def em (k : ℕ) := up (PointUpper.upper (-(piLo/2+atanLo (B k))*x k))
def r (k : ℕ) := down (PointUpper.lower (-2*piHi*x k))
def dn (k : ℕ) := sqrtLo (1+r k)
def upperData (k : ℕ) : PointUpper :=
  ⟨A k,B k,atanLo (B k),atanHi (B k),ep k,em k,r k,amp k,dn k,
    up (amp k*(ep k+em k)/dn k)⟩

def spectralOK (i : ℕ) : Prop :=
  let r := mesh (i+1)*V
  0 ≤ r ∧ r ≤ 10 ∧ (r < piLo ∨ piHi < r) ∧ r ≤ 3*piLo ∧ 0 ≤ L i ∧ L i ≤ wMin r
instance (i : ℕ) : Decidable (spectralOK i) := by unfold spectralOK; infer_instance

def rowOK (k : ℕ) : Prop :=
  let b := x (k+1)*V
  (b ≤ 3*piLo → 0 ≤ b ∧ b ≤ 10 ∧ (b < piLo ∨ piHi < b)) ∧
  PointUpper.checks (x k) (upperData k) ∧ maxCases Uhi (x k) (upperData k) ∧
  0 ≤ cLo k ∧ (upperData k).output-(14/100)*wLo k ≤ (517/500)*cLo k
instance (k : ℕ) : Decidable (rowOK k) := by unfold rowOK; infer_instance

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem spectral_checked : ∀ i ∈ range 60, spectralOK i := by decide +kernel

theorem mesh_mono : Monotone (fun i => (mesh i:ℝ)) := by
  intro i j h
  unfold mesh
  push_cast
  gcongr; norm_num [V]

theorem x_nonneg (i : ℕ) : 0 ≤ x i := by
  unfold x
  exact le_min (by norm_num) (by positivity)

theorem p_nonneg (k i : ℕ) (h : x k ≤ x (k+1)) : 0 ≤ p k i := by
  have hm : mesh i ≤ mesh (i+1) := by
    have hh : (mesh i:ℝ) ≤ (mesh (i+1):ℝ) := mesh_mono (Nat.le_succ i)
    exact_mod_cast hh
  unfold p
  by_contra! hp
  have h₁ := lt_of_le_of_lt (le_max_left (mesh (i+1)-x k) (x (k+1)-mesh i)) hp
  have h₂ := lt_of_le_of_lt (le_max_right (mesh (i+1)-x k) (x (k+1)-mesh i)) hp
  linarith

theorem q_nonneg (k i : ℕ) : 0 ≤ q k i :=
  add_nonneg (x_nonneg _) (by unfold mesh; norm_num [V]; positivity)

theorem static_L {i : ℕ} (hi : i < 60) {s : ℝ}
    (hs : s ∈ Icc (mesh i:ℝ) (mesh (i+1):ℝ)) : (L i:ℝ) ≤ W s := by
  obtain ⟨hr,hr',hex,hend,_,hBound⟩ := spectral_checked i (mem_range.mpr hi)
  have hLw := (Rat.cast_le (K:=ℝ)).mpr hBound
  have hwm := wMin_spec hr hr' hex
  have heq : ((mesh (i+1)*V:ℚ):ℝ)/(V:ℝ) = (mesh (i+1):ℝ) := by
    rw [Rat.cast_mul]
    exact mul_div_cancel_right₀ _ (by norm_num [V])
  rw [heq] at hwm
  have hend' : (mesh (i+1):ℝ) ≤ 3*Real.pi/(V:ℝ) := by
    apply (le_div_iff₀ (by norm_num [V])).2
    have h := (Rat.cast_le (K:=ℝ)).mpr hend
    push_cast at h
    linarith only [h,piL]
  have hm (j : ℕ) : 0 ≤ (mesh j:ℝ) := by
    have h := mesh_mono (Nat.zero_le j)
    norm_num [mesh] at h ⊢
    linarith
  exact (hLw.trans hwm).trans (GBLinnikMinorWeilCos.weilHatWidth_first_lobe _ (by norm_num [V])
    ⟨(hm i).trans hs.1,hs.2.trans hend'⟩ ⟨hm (i+1),hend'⟩ hs.2)

theorem conv_spec {t : ℝ} {k : ℕ}
    (ht : t ∈ Icc (x k:ℝ) (x (k+1):ℝ)) (hc : 0 ≤ cLo k) :
    (cLo k:ℝ) ≤ conv (U:ℝ) t := by
  have ha : 0 ≤ x k := x_nonneg _
  have haR : 0 ≤ (x k:ℝ) := by exact_mod_cast ha
  have hX : x k ≤ x (k+1) := by exact_mod_cast ht.1.trans ht.2
  have hn : (cLo k:ℝ)*(2*Real.pi) ≤
      ∑ i ∈ range 60, (d i:ℝ)*((L i:ℝ)*((trialFast (p k i):ℝ)+(trialFast (q k i):ℝ))) := by
    have hcR : 0 ≤ (cLo k:ℝ) := by exact_mod_cast hc
    have hπ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left piH (by norm_num : 0≤(2:ℝ))) hcR
    refine hπ.trans ?_
    apply (le_div_iff₀ (by norm_num [piHi])).1
    have hr := (Rat.cast_le (K:=ℝ)).mpr (down_le
      ((∑ i ∈ range 60, d i*(L i*(trialFast (p k i)+trialFast (q k i))))/(2*piHi)))
    push_cast at hr
    exact hr
  refine ((le_div_iff₀ (by positivity)).2 hn).trans ?_
  apply iv_data_cell (by norm_num [U]) haR ht (x:=fun i => (mesh i:ℝ))
    mesh_mono (by norm_num [mesh]) (fun i => (L i:ℝ)) (fun i => (trialFast (p k i):ℝ))
      (fun i => (trialFast (q k i):ℝ)) (fun i => (d i:ℝ))
  · intro i hi
    exact_mod_cast (spectral_checked i (mem_range.mpr hi)).2.2.2.2.1
  · intro i _; exact_mod_cast trialFast_nonneg (p k i)
  · intro i _; exact_mod_cast trialFast_nonneg (q k i)
  · intro i hi s hs; exact static_L hi hs
  · intro i _
    simpa only [trialFast,p,Rat.cast_max,Rat.cast_sub] using GBLinnikWeilLastTrialNat.trialNat_spec (p_nonneg k i hX)
  · intro i _
    simpa only [trialFast,q,Rat.cast_add] using GBLinnikWeilLastTrialNat.trialNat_spec (q_nonneg k i)
  · intro i _
    simp [d]

theorem row_spec {t : ℝ} {k : ℕ}
    (ht : t ∈ Icc (x k:ℝ) (x (k+1):ℝ)) (hk : rowOK k) :
    G (Uhi:ℝ) t ≤ (14/100:ℝ)*W t + (517/500:ℝ)*conv (U:ℝ) t := by
  obtain ⟨hW,hp,hc,hconv,hcheck⟩ := hk
  have hG := checked_upper (by norm_num [Uhi]) hp hc
  have ha : 0 ≤ (x k:ℝ) := by exact_mod_cast x_nonneg k
  have hw : (wLo k:ℝ) ≤ W t := by
    by_cases hb : x (k+1)*V ≤ 3*piLo
    · have hwb := wMin_spec (hW hb).1 (hW hb).2.1 (hW hb).2.2
      have he : ((x (k+1)*V:ℚ):ℝ)/(V:ℝ) = (x (k+1):ℝ) := by
        rw [Rat.cast_mul]
        exact mul_div_cancel_right₀ _ (by norm_num [V])
      rw [he] at hwb
      have hb' : (x (k+1):ℝ) ≤ 3*Real.pi/(V:ℝ) := by
        apply (le_div_iff₀ (by norm_num [V])).2
        have h := (Rat.cast_le (K:=ℝ)).mpr hb
        push_cast at h
        linarith only [h,piL]
      have hh := (Rat.cast_le (K:=ℝ)).mpr (down_le (wMin (x (k+1)*V)))
      exact lower_w_at_right_endpoint ha ht hb' (by simpa only [W,wLo,hb,ite_true] using hh.trans hwb)
    · simpa only [W,wLo,hb,ite_false,Rat.cast_zero] using nonneg_hat t
  have hcheck' := (Rat.cast_le (K:=ℝ)).mpr hcheck
  push_cast at hcheck'
  have ht₀ := ha.trans ht.1
  have hG' : G (Uhi:ℝ) t ≤ (upperData k).output := by
    have hA := GBLinnikWeilOrdinate.maxJoint_antitone (U:=(Uhi:ℝ)) (by norm_num [Uhi])
      (mem_Ici.mpr ha) (mem_Ici.mpr ht₀) ht.1
    simpa only [G,abs_of_nonneg ht₀] using hA.trans hG
  exact GBLinnikWeilGrid.majorant_from_cell_data (by norm_num) (by norm_num)
    hG' hw (conv_spec ht hconv) hcheck'

#print axioms row_spec
end GBLinnikWeilMiddleLow
