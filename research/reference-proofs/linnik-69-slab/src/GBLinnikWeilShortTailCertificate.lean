import GBLinnikWeilShortTail
import Mathlib.Data.List.GetD

open Set MeasureTheory Finset
namespace GBLinnikWeilShortTailCertificate
open GBLinnikWeilCentralGrid GBLinnikWeilExponentialTail
open GBLinnikWeilTailMassNumerical GBLinnikWeilAtanCertificate
open GBLinnikWeilShortTail GBLinnikWeilPointData GBLinnikWeilGrid
open GBLinnikMinorWeilCos

def S : ℚ := 9/5
def step : ℚ := S/100
def s (i : ℕ) : ℚ := i*step

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def values : List (ℚ × ℚ) :=
  [(9999931384/10000000000,137213/10000000000),
   (9999923169/10000000000,153642/10000000000),
   (9999913972/10000000000,172038/10000000000),
   (9999903672/10000000000,192637/10000000000),
   (9999892140/10000000000,215702/10000000000),
   (9999879227/10000000000,241529/10000000000),
   (9999864768/10000000000,270449/10000000000),
   (9999848577/10000000000,302831/10000000000),
   (9999830448/10000000000,339091/10000000000),
   (9999810148/10000000000,379693/10000000000),
   (9999787418/10000000000,425157/10000000000),
   (9999761966/10000000000,476064/10000000000),
   (9999733467/10000000000,533067/10000000000),
   (9999701555/10000000000,596896/10000000000),
   (9999665823/10000000000,668367/10000000000),
   (9999625812/10000000000,748397/10000000000),
   (9999581011/10000000000,838009/10000000000),
   (9999530847/10000000000,938352/10000000000),
   (9999474676/10000000000,1050710/10000000000),
   (9999411780/10000000000,1176522/10000000000),
   (9999341356/10000000000,1317398/10000000000),
   (9999262499/10000000000,1475144/10000000000),
   (9999174203/10000000000,1651777/10000000000),
   (9999075337/10000000000,1849561/10000000000),
   (9998964636/10000000000,2071028/10000000000),
   (9998840684/10000000000,2319014/10000000000),
   (9998701895/10000000000,2596694/10000000000),
   (9998546495/10000000000,2907623/10000000000),
   (9998372495/10000000000,3255783/10000000000),
   (9998177672/10000000000,3645632/10000000000),
   (9997959533/10000000000,4082162/10000000000),
   (9997715291/10000000000,4570963/10000000000),
   (9997441825/10000000000,5118293/10000000000),
   (9997135640/10000000000,5731161/10000000000),
   (9996792826/10000000000,6417414/10000000000),
   (9996409005/10000000000,7185840/10000000000),
   (9995979277/10000000000,8046277/10000000000),
   (9995498159/10000000000,9009745/10000000000),
   (9994959514/10000000000,10088579/10000000000),
   (9994356474/10000000000,11296593/10000000000),
   (9993681355/10000000000,12649256/10000000000),
   (9992925560/10000000000,14163888/10000000000),
   (9992079468/10000000000,15859884/10000000000),
   (9991132319/10000000000,17758960/10000000000),
   (9990072077/10000000000,19885433/10000000000),
   (9988885282/10000000000,22266532/10000000000),
   (9987556880/10000000000,24932745/10000000000),
   (9986070043/10000000000,27918214/10000000000),
   (9984405959/10000000000,31261165/10000000000),
   (9982543603/10000000000,35004404/10000000000),
   (9980459482/10000000000,39195863/10000000000),
   (9978127356/10000000000,43889210/10000000000),
   (9975517918/10000000000,49144543/10000000000),
   (9972598452/10000000000,55029155/10000000000),
   (9969332446/10000000000,61618395/10000000000),
   (9965679171/10000000000,68996637/10000000000),
   (9961593212/10000000000,77258356/10000000000),
   (9957023956/10000000000,86509341/10000000000),
   (9951915027/10000000000,96868048/10000000000),
   (9946203673/10000000000,108467116/10000000000),
   (9939820091/10000000000,121455067/10000000000),
   (9932686700/10000000000,135998207/10000000000),
   (9924717347/10000000000,152282756/10000000000),
   (9915816463/10000000000,170517231/10000000000),
   (9905878143/10000000000,190935120/10000000000),
   (9894785185/10000000000,213797865/10000000000),
   (9882408066/10000000000,239398217/10000000000),
   (9868603870/10000000000,268063978/10000000000),
   (9853215188/10000000000,300162203/10000000000),
   (9836068994/10000000000,336103900/10000000000),
   (9816975526/10000000000,376349288/10000000000),
   (9795727186/10000000000,421413696/10000000000),
   (9772097518/10000000000,471874158/10000000000),
   (9745840282/10000000000,528376801/10000000000),
   (9716688695/10000000000,591645123/10000000000),
   (9684354895/10000000000,662489253/10000000000),
   (9648529711/10000000000,741816323/10000000000),
   (9608882824/10000000000,830642089/10000000000),
   (9565063415/10000000000,930103934/10000000000),
   (9516701430/10000000000,1041475432/10000000000),
   (9463409552/10000000000,1166182655/10000000000),
   (9404786031/10000000000,1305822436/10000000000),
   (9340418473/10000000000,1462182812/10000000000),
   (9269888710/10000000000,1637265924/10000000000),
   (9192778832/10000000000,1833313647/10000000000),
   (9108678434/10000000000,2052836306/10000000000),
   (9017193099/10000000000,2298644809/10000000000),
   (8917954024/10000000000,2573886648/10000000000),
   (8810628692/10000000000,2882086197/10000000000),
   (8694932324/10000000000,3227189843/10000000000),
   (8570639796/10000000000,3613616517/10000000000),
   (8437597588/10000000000,4046314276/10000000000),
   (8295735244/10000000000,4530823661/10000000000),
   (8145075742/10000000000,5073348645/10000000000),
   (7985744152/10000000000,5680836069/10000000000),
   (7817973964/10000000000,6361064595/10000000000),
   (7642110511/10000000000,7122744309/10000000000),
   (7458611052/10000000000,7975628252/10000000000),
   (7268041225/10000000000,8930637301/10000000000),
   (7071067800/10000000000,10000000010/10000000000)]

def invDen (i : ℕ) : ℚ := (values.getD i (0,0)).1
def expHi (i : ℕ) : ℚ := (values.getD i (0,0)).2
def x (i : ℕ) : ℚ := -2*piLo*(S-s (i+1))
def cost (i : ℕ) : ℚ := GBLinnikWeilFastExp.down (wMin (V*s (i+1)))

def valid (i : ℕ) : Prop :=
  let r := V*s (i+1)
  0 ≤ r ∧ r ≤ 10 ∧ (r < piLo ∨ piHi < r) ∧ 0 ≤ cost i ∧
  x i ≤ 32 ∧ PointUpper.upper (x i) ≤ expHi i ∧
  0 ≤ invDen i ∧ (invDen i)^2*(1+expHi i) ≤ 1
instance (i : ℕ) : Decidable (valid i) := by unfold valid; infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : ∀ i ∈ range 100, valid i := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sum_checked :
    (978/1000:ℚ)*piHi ≤ ∑ i ∈ range 100, step*(cost i*invDen i) := by decide +kernel

theorem s_mono : Monotone fun i => (s i:ℝ) := by
  intro i j hij
  unfold s
  push_cast
  gcongr
  norm_num [step,S]

theorem inverse_le {i : ℕ} (hh : valid i) (hEnd : (s (i+1):ℝ) ≤ (S:ℝ)) {t : ℝ} (ht : t ≤ (s (i+1):ℝ)) :
    (invDen i:ℝ) ≤ (den ((S:ℝ)-t))⁻¹ := by
  obtain ⟨_,_,_,_,hx,he,hd,hs⟩ := hh
  have hdR : 0 ≤ (invDen i:ℝ) := by exact_mod_cast hd
  have hSE : 0 ≤ (S:ℝ)-t := by linarith
  have hN := exp_upper_wide hx he
  have he' : Real.exp (-2*Real.pi*((S:ℝ)-t)) ≤ (expHi i:ℝ) := by
    apply le_trans _ hN
    apply Real.exp_le_exp.mpr
    push_cast [x]
    have hz := mul_le_mul_of_nonneg_right piL (by linarith : 0 ≤ (S:ℝ)-t)
    have hz' := mul_le_mul_of_nonneg_left (show (S:ℝ)-(s (i+1):ℝ) ≤ (S:ℝ)-t by linarith)
      (show 0 ≤ (piLo:ℝ) by norm_num [piLo])
    linarith
  have hSq := mul_le_mul_of_nonneg_left (add_le_add (le_refl (1:ℝ)) he') (sq_nonneg (invDen i:ℝ))
  have hp : (invDen i:ℝ)^2 * (1+Real.exp (-2*Real.pi*((S:ℝ)-t))) ≤ 1 :=
    hSq.trans (by exact_mod_cast hs)
  have hD : 0 < den ((S:ℝ)-t) := by unfold den; positivity
  rw [← one_div]
  apply (le_div_iff₀ hD).2
  have hPow : ((invDen i:ℝ)*den ((S:ℝ)-t))^2 ≤ 1 := by
    rw [mul_pow,den,Real.sq_sqrt (by positivity)]
    exact hp
  nlinarith

theorem mass : (978/1000:ℝ)*Real.pi ≤
    ∫ t in (0:ℝ)..(S:ℝ), W t / den ((S:ℝ)-t) := by
  have hcv : Continuous (fun t : ℝ => (den ((S:ℝ)-t))⁻¹) := by
    unfold den
    fun_prop (disch := intro r; positivity)
  have hi (a b : ℝ) : IntervalIntegrable (fun t => W t / den ((S:ℝ)-t)) volume a b := by
    simpa only [W,div_eq_mul_inv] using integ_hat.intervalIntegrable.mul_continuousOn hcv.continuousOn
  have hz : (s 0:ℝ) = 0 := by norm_num [s]
  have hu : (s 100:ℝ) = (S:ℝ) := by norm_num [s,step,S]
  have hs₃ : (S:ℝ) ≤ 3*Real.pi/(V:ℝ) := by
    apply (le_div_iff₀ (by norm_num [V])).2
    norm_num [S,V]
    linarith [Real.pi_gt_three]
  have h :=
    lower_grid (n:=100) (l:=fun i => (cost i:ℝ)*(invDen i:ℝ)) s_mono
      (fun _ _ => hi _ _) (fun i hi t ht => by
        have hv : 0 < (V:ℝ) := by norm_num [V]
        have hx := checked i (mem_range.mpr hi)
        have hxb := hx
        obtain ⟨hr,hr',hl,hc,hxx,hEh,hId,hIdSq⟩ := hxb
        have h0 : 0 ≤ (s i:ℝ) := hz ▸ s_mono (Nat.zero_le _)
        have hh : (s (i+1):ℝ) ≤ (S:ℝ) := hu ▸ s_mono (by omega)
        have hspec := wMin_spec hr hr' hl
        have hC : (cost i:ℝ) ≤ (wMin (V*s (i+1)):ℝ) :=
          (Rat.cast_le (K:=ℝ)).mpr (GBLinnikWeilFastExp.down_le _)
        have hE : ((V*s (i+1):ℚ):ℝ)/(V:ℝ) = (s (i+1):ℝ) := by
          push_cast
          rw [mul_comm, mul_div_cancel_right₀ _ hv.ne']
        rw [hE] at hspec
        have hW := hC.trans (hspec.trans (weilHatWidth_first_lobe _ hv
          ⟨h0.trans ht.1,ht.2.trans (hh.trans hs₃)⟩
          ⟨(h0.trans ht.1).trans ht.2,hh.trans hs₃⟩ ht.2))
        rw [div_eq_mul_inv]
        exact mul_le_mul hW (inverse_le hx hh ht.2)
          (by exact_mod_cast hId) (nonneg_hat t))
  rw [hz,hu] at h
  have he (i : ℕ) : ((s (i+1):ℝ)-(s i:ℝ)) = (step:ℝ) := by
    unfold s
    push_cast
    ring
  simp_rw [he] at h
  have hh := (Rat.cast_le (K:=ℝ)).mpr sum_checked
  push_cast at hh
  exact (mul_le_mul_of_nonneg_left piH (by norm_num)).trans (hh.trans h)

theorem shortened_tail {U T : ℝ} (hU : 0 ≤ U) (hT : (9/5:ℝ) ≤ T) :
    (978/1000:ℝ)*G U T ≤ conv U T :=
  conv_lower_kernel hU (by norm_num [S]) (by simpa [S] using hT) mass

#print axioms shortened_tail
end GBLinnikWeilShortTailCertificate
