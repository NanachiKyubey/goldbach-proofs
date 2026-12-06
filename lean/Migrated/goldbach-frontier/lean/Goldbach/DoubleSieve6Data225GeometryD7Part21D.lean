import Goldbach.DoubleSieve6Data225GeometryD7Part21DCuts
import Goldbach.DoubleSieve6Data225GeometryD7Part21DVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk104 : List (ChamberPacket 6) := [geometryD7Chunk104Packet]

theorem geometryD7Chunk104_checked : geometryD7Chunk104.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk104_misc
    geometryD7Chunk104_vertices_all geometryD7Chunk104_planes_all geometryD7Chunk104_pairs_all geometryD7Chunk104_rows_all, rfl⟩

end Goldbach.DS6.Finite
