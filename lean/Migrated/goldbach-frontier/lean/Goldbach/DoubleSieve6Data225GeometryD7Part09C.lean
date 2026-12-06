import Goldbach.DoubleSieve6Data225GeometryD7Part09CCuts
import Goldbach.DoubleSieve6Data225GeometryD7Part09CVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk043 : List (ChamberPacket 6) := [geometryD7Chunk043Packet]

theorem geometryD7Chunk043_checked : geometryD7Chunk043.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk043_misc
    geometryD7Chunk043_vertices_all geometryD7Chunk043_planes_all geometryD7Chunk043_pairs_all geometryD7Chunk043_rows_all, rfl⟩

end Goldbach.DS6.Finite
