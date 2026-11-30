import GBLinnikDir6Replay2W80
namespace GBLinnikDir6
set_option maxRecDepth 100000
set_option maxHeartbeats 0
abbrev hrw2_1 := rw2_1
abbrev hrw2_2 := rw2_2
abbrev hrw2_3 := rw2_3
abbrev hrs2_0 := rs2_0
abbrev hrs2_8 := rs2_8
abbrev hrs2_16 := rs2_16
abbrev hrs2_24 := rs2_24
abbrev hrs2_32 := rs2_32
abbrev hrs2_40 := rs2_40
abbrev hrs2_48 := rs2_48
abbrev hrs2_56 := rs2_56
abbrev hrs2_64 := rs2_64
abbrev hrs2_72 := rs2_72
abbrev hrs2_80 := rs2_80
theorem hrst2 : vecCheck (pairedStart 11 hrw2_1 hrw2_2) (decode hrs2_0)=true := rst2
theorem hstep2_8 : vecCheck (pairedBody hrw2_3 (decode hrs2_0) 8) (decode hrs2_8)=true := step2_8
theorem hstep2_16 : vecCheck (pairedBody hrw2_3 (decode hrs2_8) 8) (decode hrs2_16)=true := step2_16
theorem hstep2_24 : vecCheck (pairedBody hrw2_3 (decode hrs2_16) 8) (decode hrs2_24)=true := step2_24
theorem hstep2_32 : vecCheck (pairedBody hrw2_3 (decode hrs2_24) 8) (decode hrs2_32)=true := step2_32
theorem hstep2_40 : vecCheck (pairedBody hrw2_3 (decode hrs2_32) 8) (decode hrs2_40)=true := step2_40
theorem hstep2_48 : vecCheck (pairedBody hrw2_3 (decode hrs2_40) 8) (decode hrs2_48)=true := step2_48
theorem hstep2_56 : vecCheck (pairedBody hrw2_3 (decode hrs2_48) 8) (decode hrs2_56)=true := step2_56
theorem hstep2_64 : vecCheck (pairedBody hrw2_3 (decode hrs2_56) 8) (decode hrs2_64)=true := step2_64
theorem hstep2_72 : vecCheck (pairedBody hrw2_3 (decode hrs2_64) 8) (decode hrs2_72)=true := step2_72
theorem hstep2_80 : vecCheck (pairedBody hrw2_3 (decode hrs2_72) 8) (decode hrs2_80)=true := step2_80
def hrc2_80 : List Nat := [22098176413581521137128227411484744773345378144738546046342266880, 134971757990668796079849440987127825876425760605647465707738352622, 824384060354943672922391087172156268645719943311117664164441319068, 5035197105729496970448579890289999576258632192763698528685415641359, 30754138770399285217273206396700295719521168489689741295706824660044, 187841203753914829496454529850566701593435895760001542811300175559977, 1147303584670562403030946247198542048083808922212375075212104985821793, 7007547153007272293225171251077752017159268828834869582959139233032189]
theorem hrwin2_80 : pairedCheck 11 hrw2_1 hrw2_2 hrw2_3 (decode hrs2_80) hrc2_80=true := by decide +kernel
end GBLinnikDir6
