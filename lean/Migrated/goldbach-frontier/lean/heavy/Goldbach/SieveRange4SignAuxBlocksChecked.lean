import Goldbach.SieveRange4SignAuxPackedData
import Goldbach.SieveRange4SignAuxBlocks2At0000
import Goldbach.SieveRange4SignAuxBlocks3At0000
import Goldbach.SieveRange4SignAuxBlocks3At0768
import Goldbach.SieveRange4SignAuxBlocks4At0000
import Goldbach.SieveRange4SignAuxBlocks4At0645
import Goldbach.SieveRange4SignAuxBlocks4At1254
import Goldbach.SieveRange4SignAuxBlocks4At1793
import Goldbach.SieveRange4SignAuxBlocks4At2415
import Goldbach.SieveRange4SignAuxBlocks4At3035
import Goldbach.SieveRange4SignAuxBlocks4At3634
import Goldbach.SieveRange4SignAuxBlocks4At4534
import Goldbach.SieveRange4SignAuxBlocks5At0000
import Goldbach.SieveRange4SignAuxBlocks5At0822
import Goldbach.SieveRange4SignAuxBlocks5At1604
import Goldbach.SieveRange4SignAuxBlocks5At2416
import Goldbach.SieveRange4SignAuxBlocks5At2826
import Goldbach.SieveRange4SignAuxBlocks5At3116
import Goldbach.SieveRange4SignAuxBlocks5At3626
import Goldbach.SieveRange4SignAuxBlocks5At4024
import Goldbach.SieveRange4SignAuxBlocks5At4362
import Goldbach.SieveRange4SignAuxBlocks6At0000

/-! Assembly of the sign shards: every block of every `signBlocks4 n`, `2 ≤ n ≤ 6`, passes. -/

namespace Goldbach.SieveRange4Sign

private theorem checked_full_range4 {n count : ℕ} (hn : (signBlocks4 n).length = count)
    (h : signRange4 n 0 count = true) :
    (signBlocks4 n).all (fun (m, c, r) => signTest4 m c r) = true := by
  simpa only [signRange4, List.drop_zero, List.take_of_length_le hn.le] using h

theorem allBlocks_ok4 (n : ℕ) (hlo : 2 ≤ n) (hhi : n ≤ 6) :
    (signBlocks4 n).all (fun (m, c, r) => signTest4 m c r) = true := by
  interval_cases n
  · exact checked_full_range4 signCounts4.1 sign2At0000
  · have h1389 := sign_join4 3 0 768 621 sign3At0000 sign3At0768
    exact checked_full_range4 signCounts4.2.1 h1389
  · have h1254 := sign_join4 4 0 645 609 sign4At0000 sign4At0645
    have h1793 := sign_join4 4 0 1254 539 h1254 sign4At1254
    have h2415 := sign_join4 4 0 1793 622 h1793 sign4At1793
    have h3035 := sign_join4 4 0 2415 620 h2415 sign4At2415
    have h3634 := sign_join4 4 0 3035 599 h3035 sign4At3035
    have h4534 := sign_join4 4 0 3634 900 h3634 sign4At3634
    have h5210 := sign_join4 4 0 4534 676 h4534 sign4At4534
    exact checked_full_range4 signCounts4.2.2.1 h5210
  · have h1604 := sign_join4 5 0 822 782 sign5At0000 sign5At0822
    have h2416 := sign_join4 5 0 1604 812 h1604 sign5At1604
    have h2826 := sign_join4 5 0 2416 410 h2416 sign5At2416
    have h3116 := sign_join4 5 0 2826 290 h2826 sign5At2826
    have h3626 := sign_join4 5 0 3116 510 h3116 sign5At3116
    have h4024 := sign_join4 5 0 3626 398 h3626 sign5At3626
    have h4362 := sign_join4 5 0 4024 338 h4024 sign5At4024
    have h4628 := sign_join4 5 0 4362 266 h4362 sign5At4362
    exact checked_full_range4 signCounts4.2.2.2.1 h4628
  · exact checked_full_range4 signCounts4.2.2.2.2 sign6At0000

end Goldbach.SieveRange4Sign
