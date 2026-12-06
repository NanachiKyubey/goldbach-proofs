import Goldbach.DoubleSieve6Data225GeometryD7Part31BCuts
import Goldbach.DoubleSieve6Data225GeometryD7Part31BVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk152 : List (ChamberPacket 6) := [geometryD7Chunk152Packet]

theorem geometryD7Chunk152_checked : geometryD7Chunk152.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk152_misc
    geometryD7Chunk152_vertices_all geometryD7Chunk152_planes_all geometryD7Chunk152_pairs_all geometryD7Chunk152_rows_all, rfl⟩

end Goldbach.DS6.Finite
