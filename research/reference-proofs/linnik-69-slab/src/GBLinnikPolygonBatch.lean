import GBLinnikPolygonRationalAdaptiveNew

namespace GBLinnikPolygon.Batch
open Enclosure Rational

def normals : Array (ℤ × ℤ × ℕ) := #[(1,0,1),(180,19,181),(84,13,85),(40,9,41),(24,7,25),(35,12,37),(4,3,5),(12,35,37),(7,24,25),(0,1,1),(-7,24,25),(-12,35,37),(-4,3,5),(-24,7,25),(-1,0,1),(-24,-7,25),(-4,-3,5),(-12,-35,37),(-7,-24,25),(0,-1,1),(7,-24,25),(12,-35,37),(4,-3,5),(35,-12,37),(24,-7,25),(40,-9,41),(84,-13,85),(180,-19,181)]

structure Layer where
  offsets : Array ℕ
  support : Array ℕ
  topNum : ℕ
  topDen : ℕ
  radNum : ℕ
  radDen : ℕ
  deriving Inhabited

def Layer.hs (r : Layer) (i : Fin 28) : RH :=
  let (a,b,d) := normals[i.val]!
  ⟨(a:ℚ)/d,(b:ℚ)/d,(r.offsets[min i.val (28-i.val)]!:ℚ)/100000⟩

def Layer.cert (r : Layer) (i : Fin 28) : Cert (Fin 28) :=
  let code := r.support[i.val]!
  ofIndices r.hs i (Fin.ofNat 28 (code % 28)) (Fin.ofNat 28 ((code / 28) % 28))

def Layer.parts (r : Layer) (i : Fin 28) : ℕ := (r.support[i.val]! / 784) + 1
def Layer.top (r : Layer) : ℚ := (r.topNum:ℚ)/r.topDen
def Layer.rad (r : Layer) : ℚ := (r.radNum:ℚ)/r.radDen

def Layer.Checked (r : Layer) (d : ℕ) : Prop :=
  ∀ i : Fin 28, RowChecks r.hs i (r.cert i) (10-d) d (r.parts i) (r.top^2) r.rad

instance (r : Layer) (d : ℕ) : Decidable (r.Checked d) := by
  unfold Layer.Checked
  infer_instance

theorem Layer.sound (r : Layer) (d : ℕ) (hr : r.Checked d) (z : ℂ)
    (hv : inside (fun i => (r.hs i).real) ⟨z.re,z.im⟩)
    (h₁ : ‖z‖ ≤ 1) (h₂ : ‖z-(1/5:ℂ)‖ ≤ (4/5:ℝ)) :
    ‖z^(10-d) * ((z-(1/5:ℂ))/(4/5:ℂ))^d‖ ≤ (r.top:ℝ) ∧ ‖z‖^2 ≤ (r.rad:ℝ) := by
  have hlo : ∃ i : Fin 28, (r.hs i).b < 0 := ⟨21, by change (-(35:ℚ))/37 < 0; norm_num⟩
  have hhi : ∃ i : Fin 28, 0 < (r.hs i).b := ⟨7, by change 0 < (35:ℚ)/37; norm_num⟩
  have hi := checking_adaptive r.hs r.cert (10-d) d r.parts (fun i => Nat.succ_pos _) _
    r.rad z.re z.im hlo hhi hv hr
  apply complex_of_clipped (10-d) d z r.top r.rad _ h₁ h₂ (by simpa using hi)
  exact Rat.cast_nonneg.mpr (div_nonneg (by positivity) (by positivity))

end GBLinnikPolygon.Batch
