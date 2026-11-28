/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import HartsfieldAntimagic.TreeCatalogData
public import HartsfieldAntimagic.TreeMinEval
public import HartsfieldAntimagic.TreeMinCert10G_06
public import HartsfieldAntimagic.TreeMinCert10G_07

public section

namespace HartsfieldAntimagic

set_option maxRecDepth 4096

def wit_10_99 : WNode := .br [(1, wit_10_99_r1), (2, wit_10_99_r2), (3, wit_10_99_r3), (4, wit_10_99_r4), (5, wit_10_99_r5), (6, wit_10_99_r6), (7, wit_10_99_r7), (8, wit_10_99_r8)]
theorem bound_10_99 : Nat.ble 10893 (evalPlan plan_10_99 9 wit_10_99) = true := by
  dsimp only [wit_10_99]
  rw [evalPlan_br_some _ _ _ rfl rfl rfl]
  simp only [sumRootBranches, br_10_99_r1, br_10_99_r2, br_10_99_r3, br_10_99_r4, br_10_99_r5, br_10_99_r6, br_10_99_r7, br_10_99_r8]
  rfl

end HartsfieldAntimagic
