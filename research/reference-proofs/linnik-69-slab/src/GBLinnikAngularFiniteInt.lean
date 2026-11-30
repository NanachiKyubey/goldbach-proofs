import GBLinnikAngularFiniteCached
open Finset
namespace GBLinnikAngularFiniteRadii
open GBLinnikAngularRotationFixed

def denR (K : ℕ) : ℕ := 800*5*denom K

def errorNum (K q : ℕ) : ℕ := 8*q*800*5*3*(K-2)

def rawR (v : ℤ × ℤ) (K q c : ℕ) : ℕ :=
  let X := (5*v.1-(c:ℤ)*(denom K:ℤ)).natAbs
  let Y := (5*v.2).natAbs
  800*(Nat.sqrt (X^2+Y^2)+1) + errorNum K q

def rawδ : ℕ := 22*101*5*scale

def denA (K : ℕ) : ℕ := 4*denR K

def rawA (K d R Z δ : ℕ) : ℕ :=
  (min (denA K) (4*(R+δ)))^(12-d) * (min (denA K) (5*(Z+δ)))^d

def rawEnv (v : ℤ × ℤ) (K d q : ℕ) : ℕ :=
  let R := rawR v K q 0
  let Z := rawR v K q 1
  1000000*rawA K d R Z rawδ +
    123000*rawA K d R Z (2*rawδ) +
    1730*rawA K d R Z (3*rawδ) + 162*(denA K)^12

theorem radWith_as_raw (v : ℤ × ℤ) (K q c : ℕ) (hK : 4≤K) :
    radWith v.1 v.2 K q c = (rawR v K q c:ℚ)/(denR K:ℚ) := by
  have h : (0:ℚ) < ((K-2:ℕ):ℚ) := by exact_mod_cast (show 0<K-2 by omega)
  unfold radWith rawR errorNum denR denom
  push_cast
  norm_num [scale]
  field_simp [h.ne']
  <;> ring

theorem δQ_as_raw (K : ℕ) (hK : 4≤K) :
    δQ K = (rawδ:ℚ)/(denR K:ℚ) := by
  have h : (0:ℚ)<((K-2:ℕ):ℚ) := by exact_mod_cast (show 0<K-2 by omega)
  unfold δQ rawδ denR denom
  push_cast
  norm_num [scale]
  field_simp
  <;> ring

theorem annQ_as_raw (K d R Z δ : ℕ) (hK : 4≤K) (hd : d≤12) :
    annQ d ((R:ℚ)/denR K) ((Z:ℚ)/denR K) ((δ:ℚ)/denR K)
    = (rawA K d R Z δ:ℚ)/((denA K:ℚ)^12) := by
  let D := (denR K:ℚ)
  have hsub : 0<K-2 := by omega
  have hD : 0<D := by unfold D denR denom; exact_mod_cast (show 0<800*5*(3*(K-2)*scale) from Nat.mul_pos (by decide) (Nat.mul_pos (Nat.mul_pos (by decide) hsub) (by decide)))
  have h₁ : min (1:ℚ) ((R:ℚ)/D+(δ:ℚ)/D) =
      min (4*D) (4*((R:ℚ)+δ))/(4*D) := by
    rw [←min_div_div_right (show (0:ℚ)≤4*D by positivity)]
    congr 1 <;> field_simp [hD.ne'] <;> ring
  have h₂ : min (1:ℚ) (5/4*((Z:ℚ)/D+(δ:ℚ)/D)) =
      min (4*D) (5*((Z:ℚ)+δ))/(4*D) := by
    rw [←min_div_div_right (show (0:ℚ)≤4*D by positivity)]
    congr 1 <;> field_simp [hD.ne'] <;> ring
  have he : 12-d+d=12 := by omega
  unfold annQ rawA denA
  change min 1 ((R:ℚ)/D+(δ:ℚ)/D)^(12-d) *
    min 1 (5/4*((Z:ℚ)/D+(δ:ℚ)/D))^d = _
  rw [h₁,h₂,div_pow,div_pow,div_mul_div_comm,← pow_add,he]
  push_cast
  rfl

theorem envWith_as_raw (v : ℤ × ℤ) (K d q : ℕ) (hK : 4≤K) (hd : d≤12) :
    envWith v K d q = (rawEnv v K d q:ℚ)/(1000000*(denA K:ℚ)^12) := by
  unfold envWith rawEnv
  dsimp only
  rw [radWith_as_raw v K q 0 hK,radWith_as_raw v K q 1 hK,δQ_as_raw K hK]
  rw [show 2*((rawδ:ℚ)/denR K) = ((2*rawδ:ℕ):ℚ)/denR K by push_cast; ring,
      show 3*((rawδ:ℚ)/denR K) = ((3*rawδ:ℕ):ℚ)/denR K by push_cast; ring]
  rw [annQ_as_raw _ _ _ _ _ hK hd,annQ_as_raw _ _ _ _ _ hK hd,annQ_as_raw _ _ _ _ _ hK hd]
  push_cast
  have hsub : 0<K-2 := by omega
  have hA : 0<(denA K:ℚ) := by unfold denA denR denom; exact_mod_cast (show 0<4*(800*5*(3*(K-2)*scale)) from Nat.mul_pos (by decide) (Nat.mul_pos (by decide) (Nat.mul_pos (Nat.mul_pos (by decide) hsub) (by decide))))
  field_simp [hA.ne']
  <;> ring

def numerWith (tab : Array (ℤ × ℤ)) (K d q : ℕ) : ℕ :=
  ∑ a ∈ aSet q, rawEnv (xyWith tab K q a) K d q

theorem chargeWith_as_raw (tab : Array (ℤ × ℤ)) (K d q : ℕ) (hK : 4≤K) (hd : d≤12) :
    chargeWith tab K d q =
      (numerWith tab K d q:ℚ)/(1000000*(denA K:ℚ)^12*(q.totient:ℚ)^2) := by
  unfold chargeWith
  simp_rw [envWith_as_raw _ _ _ _ hK hd]
  rw [←sum_div,div_div]
  unfold numerWith
  push_cast
  rfl

end GBLinnikAngularFiniteRadii
#print axioms GBLinnikAngularFiniteRadii.chargeWith_as_raw
