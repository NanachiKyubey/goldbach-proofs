import Goldbach.SieveRange3SignAuxEnumeration
import Goldbach.SieveRange3SignAuxBlocks2At0000
import Goldbach.SieveRange3SignAuxBlocks3At0000
import Goldbach.SieveRange3SignAuxBlocks3At0639
import Goldbach.SieveRange3SignAuxBlocks4At0000
import Goldbach.SieveRange3SignAuxBlocks4At0700
import Goldbach.SieveRange3SignAuxBlocks4At1400
import Goldbach.SieveRange3SignAuxBlocks4At2100
import Goldbach.SieveRange3SignAuxBlocks4At2800
import Goldbach.SieveRange3SignAuxBlocks5At0000
import Goldbach.SieveRange3SignAuxBlocks5At0512
import Goldbach.SieveRange3SignAuxBlocks5At1056
import Goldbach.SieveRange3SignAuxBlocks5At1600
import Goldbach.SieveRange3SignAuxBlocks5At2144
import Goldbach.SieveRange3SignAuxBlocks5At2688
import Goldbach.SieveRange3SignAuxBlocks5At3232
import Goldbach.SieveRange3SignAuxBlocks6At0000

namespace Goldbach.SieveRange3Sign

private theorem checked_full_range {n count : ℕ} (hn : (signBlocks n).length = count)
    (h : signRange n 0 count = true) :
    (signBlocks n).all (fun (m, c, r) => signTest m c r) = true := by
  simpa only [signRange, List.drop_zero, List.take_of_length_le hn.le] using h

theorem allBlocks_ok (n : ℕ) (hlo : 2 ≤ n) (hhi : n ≤ 6) :
    (signBlocks n).all (fun (m, c, r) => signTest m c r) = true := by
  interval_cases n
  · exact checked_full_range signCounts.1 sign2At0000
  · exact checked_full_range signCounts.2.1
      (sign_join 3 0 639 639 sign3At0000 sign3At0639)
  · have h1400 := sign_join 4 0 700 700 sign4At0000 sign4At0700
    have h2100 := sign_join 4 0 1400 700 h1400 sign4At1400
    have h2800 := sign_join 4 0 2100 700 h2100 sign4At2100
    exact checked_full_range signCounts.2.2.1 (sign_join 4 0 2800 593 h2800 sign4At2800)
  · have h1056 := sign_join 5 0 512 544 sign5At0000 sign5At0512
    have h1600 := sign_join 5 0 1056 544 h1056 sign5At1056
    have h2144 := sign_join 5 0 1600 544 h1600 sign5At1600
    have h2688 := sign_join 5 0 2144 544 h2144 sign5At2144
    have h3232 := sign_join 5 0 2688 544 h2688 sign5At2688
    exact checked_full_range signCounts.2.2.2.1 (sign_join 5 0 3232 542 h3232 sign5At3232)
  · exact checked_full_range signCounts.2.2.2.2 sign6At0000

end Goldbach.SieveRange3Sign
