/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import HartsfieldAntimagic.PathCountsCore
public import HartsfieldAntimagic.PathCount10A
public import HartsfieldAntimagic.PathCount10B
public import HartsfieldAntimagic.PathCount10C
public import HartsfieldAntimagic.PathCount10D

/-!
# Complete Pure-Kernel Path & Cycle Antimagic Counts (`n = 4..10`, Proposition `prop:small` (a))

Assembles the four parallel endpoint-pair chunks `PathCount10A..D` to prove
`A(P_10) = 10892` and `A(C_10) = 108920`, completing Proposition `prop:small` (a) in 100%
pure-kernel Lean 4 (`A(P_n) = 2, 6, 16, 92, 352, 1910, 10892` for `n = 4..10`).
-/

@[expose] public section

namespace HartsfieldAntimagic

theorem orderedPairsFrom_range_9 :
    orderedPairsFrom (List.range' 1 9) =
      path10ChunkA ++ path10ChunkB ++ path10ChunkC ++ path10ChunkD := rfl

theorem pathPairsSum_10 : pathPairsSum 10 = 5446 := by
  unfold pathPairsSum
  rw [show 10 - 1 = 9 from rfl, orderedPairsFrom_range_9]
  simp only [List.map_append, List.sum_append]
  rw [path10ChunkA_sum, path10ChunkB_sum, path10ChunkC_sum, path10ChunkD_sum]

/-- `A(P_10) = 10892` (exact pure-kernel certificate). -/
theorem antimagicCount_pathGraph_10 : antimagicCount (pathGraph 10) = 10892 := by
  rw [antimagicCount_pathGraph_eq_two_mul_pathPairsSum 10 (by omega), pathPairsSum_10]

/-- `A(C_10) = 108920` (`= 10 · A(P_10)`, exact via Theorem `thm:deletion`). -/
theorem antimagicCount_cycleGraph_10 : antimagicCount (cycleGraph 10) = 108920 := by
  rw [antimagicCount_cycleGraph 10 (by omega), antimagicCount_pathGraph_10]

/-- Proposition `prop:small` (a) gives the exact antimagic counts for paths `P_4, ..., P_10`.
The cycle counts for `C_4, ..., C_10` follow separately from `antimagicCount_cycleGraph`. -/
theorem prop_small_a_path_counts :
    antimagicCount (pathGraph 4) = 2 ∧
    antimagicCount (pathGraph 5) = 6 ∧
    antimagicCount (pathGraph 6) = 16 ∧
    antimagicCount (pathGraph 7) = 92 ∧
    antimagicCount (pathGraph 8) = 352 ∧
    antimagicCount (pathGraph 9) = 1910 ∧
    antimagicCount (pathGraph 10) = 10892 :=
  ⟨antimagicCount_pathGraph_4, antimagicCount_pathGraph_5, antimagicCount_pathGraph_6,
   antimagicCount_pathGraph_7, antimagicCount_pathGraph_8, antimagicCount_pathGraph_9,
   antimagicCount_pathGraph_10⟩

end HartsfieldAntimagic
