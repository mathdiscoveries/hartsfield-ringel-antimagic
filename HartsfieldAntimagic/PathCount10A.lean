/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import HartsfieldAntimagic.PathCountsCore

/-!
# `P_10` Antimagic Count — Chunk A (Endpoint Pairs 1..9 of 36)

Pure-kernel reduction (`rfl`, zero `native_decide`, zero `sorry`) of `pathPair 10 a b`
summed over the first 9 ordered endpoint pairs `(1,2)..(1,9), (2,3)`.
-/

@[expose] public section

namespace HartsfieldAntimagic

def path10ChunkA : List (ℕ × ℕ) :=
  [(1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (2, 3)]

theorem path10ChunkA_sum :
    (path10ChunkA.map fun p => pathPair 10 p.1 p.2).sum = 2307 := rfl

end HartsfieldAntimagic
