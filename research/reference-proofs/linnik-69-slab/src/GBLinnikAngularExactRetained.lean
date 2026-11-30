import GBLinnikAngularMomentBudgetCaps
import GBLinnikAngularFiniteInt
open Finset
namespace GBLinnikAngularExactRetained
open GBLinnikAngularFiniteRadii GBLinnikAngularSharedGrid GBLinnikAngularRotationFixed

theorem exact_grouped (tab : Array (ℤ×ℤ)) (K q a : ℕ) (sel : (ℤ × ℤ) → ℤ) :
    ∑ i ∈ range K, (w3 K (i+1):ℤ) * sel (tab[(a*2^(i+1))%q]!) =
    ∑ b ∈ support K q, (coeff K q b:ℤ) * sel (tab[a*b%q]!) := by
  classical
  let f := fun i : ℕ => (w3 K (i+1):ℤ) * sel (tab[(a*2^(i+1))%q]!)
  have hm (i : ℕ) (hi : i∈range K) : residue q i ∈ support K q := mem_image_of_mem _ hi
  change ∑ i ∈ range K, f i = _
  rw [← sum_fiberwise_of_maps_to hm f]
  apply sum_congr rfl
  intro b hb
  unfold coeff
  push_cast
  rw [sum_mul]
  apply sum_congr rfl
  intro i hi
  have h := (mem_filter.mp hi).2
  have he : (a*2^(i+1))%q = (a*b)%q := by
    rw [Nat.mul_mod,← h]
    simp [residue,Nat.mul_mod]
  simp [f,he]

def sparseXY (tab : Array (ℤ×ℤ)) (q a : ℕ) (B : Finset ℕ) (W : ℕ → ℕ) : ℤ × ℤ :=
  ((∑ b ∈ B, (W b:ℤ)*(tab[a*b%q]!).1),
   (∑ b ∈ B, (W b:ℤ)*(tab[a*b%q]!).2))

theorem sparseXY_eq (tab : Array (ℤ×ℤ)) (K q a : ℕ) (B : Finset ℕ) (W : ℕ→ℕ)
    (hB : B = support K q) (hW : ∀ b∈B, W b=coeff K q b) :
    sparseXY tab q a B W = xyWith tab K q a := by
  subst B
  unfold sparseXY xyWith
  rw [exact_grouped tab K q a Prod.fst,exact_grouped tab K q a Prod.snd]
  apply Prod.ext <;> simp only <;> apply sum_congr rfl <;> intro b hb <;> rw [hW b hb]

def sparseNum (tab : Array (ℤ×ℤ)) (K d q : ℕ) (B : Finset ℕ) (W : ℕ→ℕ) : ℕ :=
  ∑ a∈aSet q, rawEnv (sparseXY tab q a B W) K d q

def chargeDen (K q : ℕ) : ℕ := 1000000*(denA K)^12*(q.totient)^2

theorem q_charge_sparse (tab : Array (ℤ×ℤ)) (K d q : ℕ) (B : Finset ℕ) (W : ℕ→ℕ)
    (hK : 4≤K) (hd : d≤12)
    (hB : B = support K q) (hW : ∀ b∈B, W b=coeff K q b) :
    chargeWith tab K d q = (sparseNum tab K d q B W:ℚ)/chargeDen K q := by
  rw [chargeWith_as_raw _ _ _ _ hK hd]
  unfold sparseNum numerWith chargeDen
  simp_rw [sparseXY_eq tab K q _ B W hB hW]
  push_cast
  rfl

theorem q_charge_sparse_cap {K d q : ℕ} {w : ℤ×ℤ} {tab : Array (ℤ×ℤ)}
    (hw : approx q = w) (ht : rotationWith q w = tab)
    (B : Finset ℕ) (W : ℕ→ℕ) (hK : 4≤K) (hd : d≤12) (hq : 0<q)
    (hB : B = support K q) (hW : ∀ b∈B, W b=coeff K q b) (cap : ℕ)
    (hc : sparseNum tab K d q B W * 10^12 ≤ cap*chargeDen K q) :
    qCharge K d q ≤ (cap:ℚ)/10^12 := by
  rw [qCharge_cached hw,ht,q_charge_sparse _ _ _ _ _ _ hK hd hB hW]
  have hden : (0:ℚ)<(chargeDen K q:ℚ) := by
    apply Nat.cast_pos.mpr
    have h4 : 0<K-2 := by omega
    have hp : 0<q.totient := Nat.totient_pos.mpr hq
    unfold chargeDen denA denR denom
    have hs : 0<scale := by decide
    positivity
  rw [div_le_div_iff₀ hden (by positivity)]
  exact_mod_cast hc

end GBLinnikAngularExactRetained
#print axioms GBLinnikAngularExactRetained.q_charge_sparse_cap
