import Goldbach.DoubleSieve6Data225GeometryD7Part34BCuts
import Goldbach.DoubleSieve6Data225GeometryD7Part34BVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk167 : List (ChamberPacket 6) := [geometryD7Chunk167Packet]

theorem geometryD7Chunk167_checked : geometryD7Chunk167.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk167_misc
    geometryD7Chunk167_vertices_all geometryD7Chunk167_planes_all geometryD7Chunk167_pairs_all geometryD7Chunk167_rows_all, rfl⟩

end Goldbach.DS6.Finite
