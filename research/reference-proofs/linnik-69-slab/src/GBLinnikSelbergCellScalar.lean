import GBLinnikSelbergScalarAlgebra
import GBLinnikSelbergFiniteMath
import GBLinnikSelbergCellKeys
import GBLinnikSelbergMainMass

open Finset Real
noncomputable section
namespace GBLinnikSelbergCellScalar
open GBLinnikSelbergCellData GBLinnikSelbergCellKeys GBLinnikSelbergFiniteMellin GBLinnikSelbergAPExplicit
open GBLinnikSelbergWeighted GBLinnikSelbergMainMass

lemma log_le {r : Cell} {N : ℕ} (hlo : r.lo≤N) (hhi : N≤r.hi) (hl : 10^22≤r.lo) :
    Real.log N≤(logHi r:ℝ) := by
  have h0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have h1 : (N:ℝ)≤r.hi := by exact_mod_cast hhi
  have h2 := ButheGridLog.log_le_logUpper r.hi 1 (by decide) (by omega)
  have H : Real.log (r.hi:ℝ) ≤ (logHi r:ℝ) := by
    unfold logHi
    push_cast
    norm_num only [Nat.cast_one,div_one,ButheGridLog.scale] at h2
    rw [show (10:ℝ)^10=10000000000 by norm_num]
    exact h2
  exact (Real.log_le_log h0 h1).trans H

lemma shift_le_delta {r : Cell} (hr : r∈cells) {N h : ℕ} (hN : r.lo≤N)
    (hFrac : shift N h≤101/800) (hh : h≤2^r.slab) : shift N h≤(delta r:ℝ) := by
  obtain ⟨hlo,_,_,_,_,_,_⟩ := checked r hr
  obtain ⟨hd0,_,he⟩ := shift_checked r hr
  have hd0' : 0≤(delta r:ℝ) := by exact_mod_cast hd0
  rcases he with he|he
  · simpa [he] using hFrac
  · have hp : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
    have hR : (2:ℝ)^r.slab≤(delta r:ℝ)*(r.lo:ℝ) := by exact_mod_cast he
    have hN' : (r.lo:ℝ)≤N := by exact_mod_cast hN
    have hh' : (h:ℝ)≤(2:ℝ)^r.slab := by exact_mod_cast hh
    unfold shift
    apply (div_le_iff₀ hp).mpr
    exact hh'.trans (hR.trans (mul_le_mul_of_nonneg_left hN' hd0'))

lemma mass_le {r : Cell} (hr : r∈cells) {N h : ℕ} (hlo : r.lo≤N)
    (hδ : shift N h≤(delta r:ℝ)) :
    (massLo r:ℝ)≤mainMass N h := by
  obtain ⟨hrN,_,_,_,hrM,_,_⟩ := checked r hr
  obtain ⟨hd0,hd1,_⟩ := shift_checked r hr
  have hN : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hlo' : (r.lo:ℝ)≤N := by exact_mod_cast hlo
  have hdp : 0≤shift N h := by unfold shift; positivity
  have hd₁ := (Rat.cast_le (K:=ℝ)).mpr hd1
  push_cast at hd₁
  have hδ' : shift N h≤101/800 := hδ.trans hd₁
  have he := effective_mellin_main_lower hdp hδ' hN.le
  rw [mellin_one_re,← mainMass] at he
  have hp : (Real.pi:ℝ)≤3.141592654 := by linarith [Real.pi_lt_d20]
  have hpp := pow_le_pow_left₀ Real.pi_pos.le hp 2
  have hd₂ := pow_le_pow_left₀ hdp hδ 2
  have hupper : Real.pi^2*(shift N h)^2 ≤ (3.141592654:ℝ)^2*(delta r:ℝ)^2 :=
    mul_le_mul hpp hd₂ (sq_nonneg _) (by positivity)
  have hloP : 0<(r.lo:ℝ) := by exact_mod_cast (show 0<r.lo by omega)
  have hb : 0≤((3/8:ℝ)-(3.141592654:ℝ)^2*(delta r:ℝ)^2/4) := by
    have h : 0<(massLo r:ℝ) := by exact_mod_cast hrM
    simp only [massLo,Rat.cast_mul,Rat.cast_sub,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_natCast] at h
    exact ((mul_pos_iff_of_pos_right hloP).mp h).le
  have hn : ((3/8:ℝ)-(3.141592654:ℝ)^2*(delta r:ℝ)^2/4)*N ≤
      (3/8*(1-2*Real.pi^2*(shift N h)^2/3))*N :=
    mul_le_mul_of_nonneg_right (by linarith only [hupper]) hN.le
  have heq : (massLo r:ℝ) = ((3/8:ℝ)-(3.141592654:ℝ)^2*(delta r:ℝ)^2/4)*(r.lo:ℝ) := by
    push_cast [massLo]
    rfl
  rw [heq]
  exact (mul_le_mul_of_nonneg_left hlo' hb).trans (hn.trans he)

theorem scalar_le {r : Cell} (hr : r∈cells) {N h : ℕ} (hlo : r.lo≤N) (hhi : N≤r.hi)
    (hδ : shift N h≤(delta r:ℝ))
    (hG : (Glo r:ℝ)≤Gexact r.z) (hc : (phiStarSet r.z).card=r.count)
    {C : ℝ} (hC : (Cmin:ℝ)≤C) :
    (Real.log N / (C*Gexact r.z)) *
        (1+((851/1000:ℝ)*((phiStarSet r.z).card:ℝ)^2*((r.ap:ℝ)*Real.sqrt N) +
          (r.z:ℝ)*Real.log N*Gexact r.z)/mainMass N h) ≤ (r.cap:ℝ) := by
  obtain ⟨h0,hends,hGpos,hAP,hM,hcap,_⟩ := checked r hr
  let L : ℝ := Real.log N
  let Lu : ℝ := (logHi r:ℝ)
  let F : ℝ := mainMass N h
  let Fl : ℝ := (massLo r:ℝ)
  let G : ℝ := Gexact r.z
  let Gl : ℝ := (Glo r:ℝ)
  let S : ℝ := (851/1000:ℝ)*(r.count:ℝ)^2*((r.ap:ℝ)*Real.sqrt N)
  let Su : ℝ := (851/1000:ℝ)*(r.count:ℝ)^2*((r.ap:ℝ)*(sqrtHi r:ℝ))
  have hCP : 0<(Cmin:ℝ) := by norm_num [Cmin]
  have hCp : 0<C := hCP.trans_le hC
  have hGl : 0<Gl := by unfold Gl Glo; push_cast; exact div_pos (by exact_mod_cast hGpos) (by norm_num)
  have hGp : 0<G := hGl.trans_le hG
  have hFl : 0<Fl := by unfold Fl; exact_mod_cast hM
  have hFbound : Fl≤F := mass_le hr hlo hδ
  have hFp : 0<F := hFl.trans_le hFbound
  have hL : 0≤L := Real.log_natCast_nonneg _
  have hLu : L≤Lu := log_le hlo hhi h0
  have hA : 0<(r.ap:ℝ) := by exact_mod_cast hAP
  have hroot : Real.sqrt N ≤ (sqrtHi r:ℝ) := by
    exact (Real.sqrt_le_sqrt (by exact_mod_cast hhi : (N:ℝ)≤r.hi)).trans
      (by simpa [sqrtHi] using Real.real_sqrt_le_nat_sqrt_succ (a:=r.hi))
  have hs : S≤Su := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hroot hA.le) (by positivity)
  have hS : 0≤S := by unfold S; positivity
  rw [hc]
  change (L/(C*G))*(1+(S+(r.z:ℝ)*L*G)/F)≤_
  refine (GBLinnikSelbergScalarAlgebra.compare hL hLu hFl hFbound hGl hG hCP hC
    hS hs (Nat.cast_nonneg (α:=ℝ) r.z)).trans ?_
  have hc := (Rat.cast_le (K:=ℝ)).mpr hcap
  push_cast [numerical] at hc
  exact hc

end GBLinnikSelbergCellScalar
#print axioms GBLinnikSelbergCellScalar.scalar_le
