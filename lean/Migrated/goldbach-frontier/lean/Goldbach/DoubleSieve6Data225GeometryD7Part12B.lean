import Goldbach.DoubleSieve6Data225GeometryD7Part12BCuts
import Goldbach.DoubleSieve6Data225GeometryD7Part12BVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk057 : List (ChamberPacket 6) := [geometryD7Chunk057Packet]

theorem geometryD7Chunk057_checked : geometryD7Chunk057.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk057_misc
    geometryD7Chunk057_vertices_all geometryD7Chunk057_planes_all geometryD7Chunk057_pairs_all geometryD7Chunk057_rows_all, rfl⟩

end Goldbach.DS6.Finite
