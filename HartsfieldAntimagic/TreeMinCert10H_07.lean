/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import HartsfieldAntimagic.TreeCatalogData
public import HartsfieldAntimagic.TreeMinEval
public import HartsfieldAntimagic.TreeMinCert10H_05
public import HartsfieldAntimagic.TreeMinCert10H_06

public section

namespace HartsfieldAntimagic

set_option maxRecDepth 4096

def wit_10_78 : WNode := .br [(1, wit_10_78_r1), (2, wit_10_78_r2), (3, wit_10_78_r3), (4, wit_10_78_r4), (5, wit_10_78_r5), (6, wit_10_78_r6), (7, wit_10_78_r7), (8, wit_10_78_r8), (9, wit_10_78_r9)]
theorem bound_10_78 : Nat.ble 10893 (evalPlan plan_10_78 9 wit_10_78) = true := by
  dsimp only [wit_10_78]
  rw [evalPlan_br_none _ _ _ rfl rfl rfl]
  simp only [sumRootBranches, br_10_78_r1, br_10_78_r2, br_10_78_r3, br_10_78_r4, br_10_78_r5, br_10_78_r6, br_10_78_r7, br_10_78_r8, br_10_78_r9]
  rfl

end HartsfieldAntimagic
