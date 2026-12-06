import Goldbach.DoubleSieve6Data225GeometryD7Part33BCuts
import Goldbach.DoubleSieve6Data225GeometryD7Part33BVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk162 : List (ChamberPacket 6) := [geometryD7Chunk162Packet]

theorem geometryD7Chunk162_checked : geometryD7Chunk162.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk162_misc
    geometryD7Chunk162_vertices_all geometryD7Chunk162_planes_all geometryD7Chunk162_pairs_all geometryD7Chunk162_rows_all, rfl⟩

end Goldbach.DS6.Finite
