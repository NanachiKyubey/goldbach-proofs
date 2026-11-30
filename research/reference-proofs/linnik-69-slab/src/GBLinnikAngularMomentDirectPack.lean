import GBLinnikAngularMomentRadixEval
open Finset
namespace GBLinnikAngularMomentHistogram
open GBLinnikAngularFiniteRadii

def bigBase (K : ℕ) : ℕ := (3*K)^2+2
def rawPack (K d : ℕ) : ℕ :=
  ∑ i ∈ range K, w3 K (i+1)*(bigBase K)^(residueFreq i%d)

def atWeight (K d : ℕ) : ℕ→ℕ := hist (univ : Finset (Fin K)) (rawW K) (rawF K) d

theorem rawPack_eq (K d : ℕ) (hd : 0<d) :
    rawPack K d = pack (bigBase K) d (atWeight K d) := by
  unfold rawPack pack atWeight
  have hp := weighted_hist (univ : Finset (Fin K)) (rawW K) (rawF K) hd (fun r => (bigBase K)^r)
  unfold rawW rawF residueFreq at *
  rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ => w3 K (i+1)*(bigBase K)^(2^(i+1)%d)) K]
  exact hp

theorem atWeight_bound (K d : ℕ) (hd : 0<d) : ∑ r ∈ range d, atWeight K d r ≤ 3*K := by
  unfold atWeight
  have hsum := weighted_hist (univ : Finset (Fin K)) (rawW K) (rawF K) hd (fun _ => 1)
  simp only [mul_one] at hsum
  rw [←hsum]
  calc
    _ ≤ ∑ _ : Fin K, (3:ℕ) := sum_le_sum (by intro i hi; unfold rawW w3; split_ifs <;> decide)
    _ = _ := by simp [Nat.mul_comm]

def packedEnergy2 (K d P : ℕ) : ℕ :=
  ∑ r ∈ range d, (digit (bigBase K) P r)^2

theorem energy2_packed (K d : ℕ) (hd : 0<d) :
    packedEnergy2 K d (rawPack K d) =
      collision (univ : Finset (Fin K)) (rawW K) (rawF K) d := by
  unfold packedEnergy2
  rw [rawPack_eq K d hd]
  have hb : 2≤bigBase K := by unfold bigBase; omega
  have hh (r : ℕ) (hr : r<d) : atWeight K d r < bigBase K := by
    have h1 := single_le_sum (s:=range d) (f:=atWeight K d) (fun _ _=>Nat.zero_le _) (mem_range.mpr hr)
    have hh := atWeight_bound K d hd
    unfold bigBase
    have h2 : 3*K ≤ (3*K)^2+1 := by
      let x := 3*K
      change x ≤ x^2+1
      cases x with
      | zero => simp
      | succ u => nlinarith [Nat.zero_le u]
    omega
  have hsum : (∑ r ∈ range d, digit (bigBase K) (pack (bigBase K) d (atWeight K d)) r^2) =
       ∑ r ∈ range d, (atWeight K d r)^2 := by
    apply sum_congr rfl
    intro r hr
    rw [digit_pack _ _ _ _ hb (mem_range.mp hr) hh]
  rw [hsum]
  unfold collision
  have hsub : support (univ : Finset (Fin K)) (rawF K) d ⊆ range d := by
    intro r hr
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
    exact mem_range.mpr (Nat.mod_lt _ hd)
  symm
  apply sum_subset hsub
  intro r hr hr'
  have he : ((univ : Finset (Fin K)).filter (fun i => rawF K i%d=r))=∅ := by
    apply not_nonempty_iff_eq_empty.mp
    rintro ⟨i,hi⟩
    exact hr' (mem_image.mpr ⟨i,(mem_filter.mp hi).1,(mem_filter.mp hi).2⟩)
  simp [atWeight,hist,he]

theorem energy4_packed (K d : ℕ) (hd : 0<d) :
    digitEnergy d (bigBase K) ((rawPack K d)^2) =
      arrayEnergy4 d (coeffArray K d) := by
  rw [rawPack_eq K d hd]
  unfold arrayEnergy4 digitEnergy
  dsimp only
  apply sum_congr rfl
  intro r hr
  have hr' := mem_range.mp hr
  change (digit (bigBase K) ((pack (bigBase K) d (atWeight K d))^2) r +
    digit (bigBase K) ((pack (bigBase K) d (atWeight K d))^2) (r+d))^2 =
      (convPacked d (fun i => (coeffArray K d)[i]!) r)^2
  rw [convPacked_sound _ _ _ hr',pack_square]
  have hb : 2≤bigBase K := by unfold bigBase; omega
  have hm (a : ℕ) (_ : a<2*d) : linearCoeff d (atWeight K d) a < bigBase K := by
    have h1 := coeff_le_square d (atWeight K d) a
    have h2 := Nat.pow_le_pow_left (atWeight_bound K d hd) 2
    unfold bigBase
    omega
  rw [digit_pack _ _ _ _ hb (by omega : r<2*d) hm,
    digit_pack _ _ _ _ hb (by omega : r+d<2*d) hm,←cyc_coeff _ _ _ hr']
  congr 1
  unfold conv
  apply sum_congr rfl
  intro x hx
  apply sum_congr rfl
  intro y hy
  dsimp only
  rw [coeff_lookup _ _ _ (mem_range.mp hx),coeff_lookup _ _ _ (mem_range.mp hy)]
  rfl

def n2compact (K q : ℕ) : ℤ :=
  ∑ d ∈ q.divisors, (d:ℤ)*ArithmeticFunction.moebius (q/d)*(packedEnergy2 K d (rawPack K d):ℤ)
def n4compact (K q : ℕ) : ℤ :=
  ∑ d ∈ q.divisors, (d:ℤ)*ArithmeticFunction.moebius (q/d)*
    (digitEnergy d (bigBase K) ((rawPack K d)^2):ℤ)

theorem n2compact_eq (K q : ℕ) : n2compact K q = num2 K q := by
  unfold n2compact num2 momentNum
  apply sum_congr rfl
  intro d hd
  rw [energy2_packed _ _ (Nat.pos_of_mem_divisors hd)]

theorem n4compact_eq (K q : ℕ) : n4compact K q = num4 K q := by
  rw [←n4radix_eq]
  unfold n4compact n4radix
  apply sum_congr rfl
  intro d hd
  rw [energy4_packed _ _ (Nat.pos_of_mem_divisors hd)]

end GBLinnikAngularMomentHistogram
#print axioms GBLinnikAngularMomentHistogram.n4compact_eq
