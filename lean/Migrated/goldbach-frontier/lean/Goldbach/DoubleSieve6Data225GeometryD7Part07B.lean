import Goldbach.DoubleSieve6Data225GeometryD7Part07BCuts
import Goldbach.DoubleSieve6Data225GeometryD7Part07BVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk032 : List (ChamberPacket 6) := [geometryD7Chunk032Packet]

theorem geometryD7Chunk032_checked : geometryD7Chunk032.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk032_misc
    geometryD7Chunk032_vertices_all geometryD7Chunk032_planes_all geometryD7Chunk032_pairs_all geometryD7Chunk032_rows_all, rfl⟩

end Goldbach.DS6.Finite
