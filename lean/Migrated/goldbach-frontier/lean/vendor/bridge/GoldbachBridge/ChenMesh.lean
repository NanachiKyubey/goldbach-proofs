import Mathlib.Tactic.NormNum

namespace GoldbachBridge.RoughReflection.ChenCertificate

private def sumNat (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => sumNat f n + f n

/-- Integer numerator of the available level in units of 1/(11680 D). -/
private def level (D u : ℕ) : ℕ :=
  max (5840*D) <| min (11680*(D-u)) <|
    min (73*(57*D+96*u)) (160*(32*D+34*u))

private def groupLevel (D lo hi : ℕ) : ℕ :=
  min (level D (min lo (D-hi))) (level D (min (D/2) (min hi (D-lo))))

/-- One rectangle in the ordered three-prime simplex, rounded upwards in units
of 10⁻¹⁴. All six bounds are the extrema at its four corners. -/
private def tripleCell (aNum aDen mesh i j : ℕ) : ℕ :=
  let D := 6*aDen*mesh^2
  let x := fun row => 2*mesh*(3*aNum*mesh + (aDen-3*aNum)*row)
  let y := fun u col => u+(D-3*u)*col/(2*mesh)
  let loX := x i
  let hiX := x (i+1)
  let y00 := y loX j
  let y01 := y loX (j+1)
  let y10 := y hiX j
  let y11 := y hiX (j+1)
  let loY := min y00 y10
  let hiY := max y01 y11
  let loZ := min (D-loX-y01) (D-hiX-y11)
  let hiZ := max (D-loX-y00) (D-hiX-y10)
  let floorLevel := max (groupLevel D loX hiX)
                         (max (groupLevel D loY hiY) (groupLevel D loZ hiZ))
  let num := (aDen-3*aNum)*(D-3*loX)*D^3*11680
  let den := 3*aDen*loX*loY*loZ*floorLevel*mesh^2
  (10^14*num+den-1)/den

private def tripleBand (aNum aDen mesh band : ℕ) : ℕ :=
  sumNat (fun offset =>
    let row := 8*band + offset
    if row < mesh then sumNat (tripleCell aNum aDen mesh row) mesh else 0) 8

def tripleTicks (aNum aDen mesh : ℕ) : ℕ :=
  sumNat (tripleBand aNum aDen mesh) ((mesh+7)/8)

-- Each theorem checks eight rows independently to bound kernel replay memory.
local macro "certify_band" label:ident a:num b:num i:num ticks:num : command =>
  `(private theorem $label : tripleBand $a $b 200 $i = $ticks := by decide +kernel)

certify_band firstBand0 21 100 0 10730258330405
certify_band firstBand1 21 100 1 10165762968474
certify_band firstBand2 21 100 2 9611934564406
certify_band firstBand3 21 100 3 9067004484992
certify_band firstBand4 21 100 4 8529268952382
certify_band firstBand5 21 100 5 7997132311251
certify_band firstBand6 21 100 6 7469032121933
certify_band firstBand7 21 100 7 6943601401942
certify_band firstBand8 21 100 8 6424917538224
certify_band firstBand9 21 100 9 5920045984542
certify_band firstBand10 21 100 10 5437108012893
certify_band firstBand11 21 100 11 4977275967466
certify_band firstBand12 21 100 12 4538735307989
certify_band firstBand13 21 100 13 4119824133021
certify_band firstBand14 21 100 14 3719012944246
certify_band firstBand15 21 100 15 3334897115925
certify_band firstBand16 21 100 16 2966177339742
certify_band firstBand17 21 100 17 2611657390802
certify_band firstBand18 21 100 18 2268375834834
certify_band firstBand19 21 100 19 1927356064800
certify_band firstBand20 21 100 20 1585729246147
certify_band firstBand21 21 100 21 1242804090978
certify_band firstBand22 21 100 22 897877546093
certify_band firstBand23 21 100 23 550229688214
certify_band firstBand24 21 100 24 199118261866
certify_band secondBand0 2 9 0 8443377564997
certify_band secondBand1 2 9 1 8003656711720
certify_band secondBand2 2 9 2 7568808059504
certify_band secondBand3 2 9 3 7137787792403
certify_band secondBand4 2 9 4 6709564525012
certify_band secondBand5 2 9 5 6283199516315
certify_band secondBand6 2 9 6 5861229909874
certify_band secondBand7 2 9 7 5448594509551
certify_band secondBand8 2 9 8 5050665093163
certify_band secondBand9 2 9 9 4670063842480
certify_band secondBand10 2 9 10 4305618896808
certify_band secondBand11 2 9 11 3956185433579
certify_band secondBand12 2 9 12 3620705384565
certify_band secondBand13 2 9 13 3298196204093
certify_band secondBand14 2 9 14 2987744865469
certify_band secondBand15 2 9 15 2688504310082
certify_band secondBand16 2 9 16 2399683936641
certify_band secondBand17 2 9 17 2119947657052
certify_band secondBand18 2 9 18 1843267237648
certify_band secondBand19 2 9 19 1566343536246
certify_band secondBand20 2 9 20 1288700588644
certify_band secondBand21 2 9 21 1009879910802
certify_band secondBand22 2 9 22 729414718293
certify_band secondBand23 2 9 23 446827131830
certify_band secondBand24 2 9 24 161625194902

theorem triple_ticks_first : tripleTicks 21 100 200 = 123235137603567 := by
  unfold tripleTicks
  change sumNat (tripleBand 21 100 200) 25 = _
  norm_num only [sumNat, firstBand0, firstBand1, firstBand2, firstBand3, firstBand4, firstBand5, firstBand6, firstBand7, firstBand8, firstBand9, firstBand10, firstBand11, firstBand12, firstBand13, firstBand14, firstBand15, firstBand16, firstBand17, firstBand18, firstBand19, firstBand20, firstBand21, firstBand22, firstBand23, firstBand24]

theorem triple_ticks_second : tripleTicks 2 9 200 = 97599592531673 := by
  unfold tripleTicks
  change sumNat (tripleBand 2 9 200) 25 = _
  norm_num only [sumNat, secondBand0, secondBand1, secondBand2, secondBand3, secondBand4, secondBand5, secondBand6, secondBand7, secondBand8, secondBand9, secondBand10, secondBand11, secondBand12, secondBand13, secondBand14, secondBand15, secondBand16, secondBand17, secondBand18, secondBand19, secondBand20, secondBand21, secondBand22, secondBand23, secondBand24]

end GoldbachBridge.RoughReflection.ChenCertificate
