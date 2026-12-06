import Goldbach.DoubleSieve6Data225GeometryD7Part32CCuts
import Goldbach.DoubleSieve6Data225GeometryD7Part32CVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk158 : List (ChamberPacket 6) := [geometryD7Chunk158Packet]

theorem geometryD7Chunk158_checked : geometryD7Chunk158.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk158_misc
    geometryD7Chunk158_vertices_all geometryD7Chunk158_planes_all geometryD7Chunk158_pairs_all geometryD7Chunk158_rows_all, rfl⟩

end Goldbach.DS6.Finite
