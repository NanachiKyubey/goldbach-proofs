import GBLinnikDir6Replay0W80
namespace GBLinnikDir6
set_option maxRecDepth 100000
set_option maxHeartbeats 0
abbrev hrw0_1 := rw0_1
abbrev hrw0_2 := rw0_2
abbrev hrw0_3 := rw0_3
abbrev hrs0_0 := rs0_0
abbrev hrs0_8 := rs0_8
abbrev hrs0_16 := rs0_16
abbrev hrs0_24 := rs0_24
abbrev hrs0_32 := rs0_32
abbrev hrs0_40 := rs0_40
abbrev hrs0_48 := rs0_48
abbrev hrs0_56 := rs0_56
abbrev hrs0_64 := rs0_64
abbrev hrs0_72 := rs0_72
abbrev hrs0_80 := rs0_80
theorem hrst0 : vecCheck (pairedStart 11 hrw0_1 hrw0_2) (decode hrs0_0)=true := rst0
theorem hstep0_8 : vecCheck (pairedBody hrw0_3 (decode hrs0_0) 8) (decode hrs0_8)=true := step0_8
theorem hstep0_16 : vecCheck (pairedBody hrw0_3 (decode hrs0_8) 8) (decode hrs0_16)=true := step0_16
theorem hstep0_24 : vecCheck (pairedBody hrw0_3 (decode hrs0_16) 8) (decode hrs0_24)=true := step0_24
theorem hstep0_32 : vecCheck (pairedBody hrw0_3 (decode hrs0_24) 8) (decode hrs0_32)=true := step0_32
theorem hstep0_40 : vecCheck (pairedBody hrw0_3 (decode hrs0_32) 8) (decode hrs0_40)=true := step0_40
theorem hstep0_48 : vecCheck (pairedBody hrw0_3 (decode hrs0_40) 8) (decode hrs0_48)=true := step0_48
theorem hstep0_56 : vecCheck (pairedBody hrw0_3 (decode hrs0_48) 8) (decode hrs0_56)=true := step0_56
theorem hstep0_64 : vecCheck (pairedBody hrw0_3 (decode hrs0_56) 8) (decode hrs0_64)=true := step0_64
theorem hstep0_72 : vecCheck (pairedBody hrw0_3 (decode hrs0_64) 8) (decode hrs0_72)=true := step0_72
theorem hstep0_80 : vecCheck (pairedBody hrw0_3 (decode hrs0_72) 8) (decode hrs0_80)=true := step0_80
def hrc0_80 : List Nat := [30926287188207420037855076689641145877395042258, 114598636879452255668033995947826140197731970357, 424650085450495609832528162196090972410585370760, 1573559149085526919768790819252012176126665070075, 5830892272385410957906070165361494908207050651457, 21606630655827105649921235118669296002919058188711, 80064345911177030192969500044550610315254553595950, 296682103753594280664287253886939112217003049752463]
theorem hrwin0_80 : pairedCheck 11 hrw0_1 hrw0_2 hrw0_3 (decode hrs0_80) hrc0_80=true := by decide +kernel
end GBLinnikDir6
