import Goldbach.DoubleSieve6Data225GeometryD7Part39BCuts
import Goldbach.DoubleSieve6Data225GeometryD7Part39BVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk192 : List (ChamberPacket 6) := [geometryD7Chunk192Packet]

theorem geometryD7Chunk192_checked : geometryD7Chunk192.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk192_misc
    geometryD7Chunk192_vertices_all geometryD7Chunk192_planes_all geometryD7Chunk192_pairs_all geometryD7Chunk192_rows_all, rfl⟩

end Goldbach.DS6.Finite
