import Goldbach.DoubleSieve6Data225GeometryD7Part28BCuts
import Goldbach.DoubleSieve6Data225GeometryD7Part28BVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk137 : List (ChamberPacket 6) := [geometryD7Chunk137Packet]

theorem geometryD7Chunk137_checked : geometryD7Chunk137.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk137_misc
    geometryD7Chunk137_vertices_all geometryD7Chunk137_planes_all geometryD7Chunk137_pairs_all geometryD7Chunk137_rows_all, rfl⟩

end Goldbach.DS6.Finite
