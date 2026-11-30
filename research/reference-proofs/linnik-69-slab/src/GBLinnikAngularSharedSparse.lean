import GBLinnikAngularSharedBlock
open Finset
namespace GBLinnikAngularSharedGrid
open GBLinnikAngularFiniteRadii

def residue (q i : ℕ) : ℕ := 2^(i+1)%q
def support (K q : ℕ) : Finset ℕ := (range K).image (residue q)
def coeff (K q b : ℕ) : ℕ :=
  ∑ i ∈ (range K).filter (fun i => residue q i=b), w3 K (i+1)

theorem grouped (K q a : ℕ) (sel : (ℤ × ℤ) → ℤ) :
    ∑ i ∈ range K, (w3 K (i+1):ℤ) * sel (table[bin q ((a*2^(i+1))%q)]!) =
    ∑ b ∈ support K q, (coeff K q b:ℤ) * sel (table[bin q (a*b%q)]!) := by
  classical
  let f := fun i : ℕ => (w3 K (i+1):ℤ) * sel (table[bin q ((a*2^(i+1))%q)]!)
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

def gridSparse (q a : ℕ) (B : Finset ℕ) (W : ℕ → ℕ) : ℤ × ℤ :=
  ((∑ b ∈ B, (W b:ℤ)*(table[bin q (a*b%q)]!).1),
   (∑ b ∈ B, (W b:ℤ)*(table[bin q (a*b%q)]!).2))

theorem gridSparse_eq (K q a : ℕ) (B : Finset ℕ) (W : ℕ→ℕ)
    (hB : B = support K q) (hW : ∀ b∈B, W b=coeff K q b) :
    gridSparse q a B W = gridXYFast K q a := by
  subst B
  unfold gridSparse gridXYFast
  rw [grouped K q a Prod.fst,grouped K q a Prod.snd]
  apply Prod.ext <;> simp only <;> apply sum_congr rfl <;> intro b hb <;> rw [hW b hb]

def envSparse (K d q a : ℕ) (B : Finset ℕ) (W : ℕ→ℕ) : ℕ :=
  let v := gridSparse q a B W
  let R := rawGridR v K 0
  let Z := rawGridR v K 1
  1000000*rawA K d R Z rawδ + 123000*rawA K d R Z (2*rawδ) +
    1730*rawA K d R Z (3*rawδ) + 162*(denA K)^12

theorem envSparse_eq (K d q a : ℕ) (B : Finset ℕ) (W : ℕ→ℕ)
    (hB : B = support K q) (hW : ∀ b∈B, W b=coeff K q b) :
    envSparse K d q a B W = rawGridEnv K d q a := by
  unfold envSparse rawGridEnv
  rw [gridSparse_eq K q a B W hB hW]

def chargeSparse (K d q : ℕ) (B : Finset ℕ) (W : ℕ→ℕ) : ℚ :=
  ((∑ a ∈ aSet q, envSparse K d q a B W : ℕ):ℚ) /
    (1000000*(denA K:ℚ)^12*(q.totient:ℚ)^2)

theorem chargeSparse_eq (K d q : ℕ) (B : Finset ℕ) (W : ℕ→ℕ)
    (hB : B = support K q) (hW : ∀ b∈B, W b=coeff K q b) :
    chargeSparse K d q B W = charge K d q := by
  unfold chargeSparse charge
  simp_rw [envSparse_eq K d q _ B W hB hW]

end GBLinnikAngularSharedGrid
#print axioms GBLinnikAngularSharedGrid.chargeSparse_eq
