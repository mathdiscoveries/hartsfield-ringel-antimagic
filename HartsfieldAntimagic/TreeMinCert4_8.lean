/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import HartsfieldAntimagic.TreeCatalogData
public import HartsfieldAntimagic.TreeMinEval
import HartsfieldAntimagic.TreeMinCore


/-!
# Tree Antimagic Lower-Bound Certificates (`4 ≤ n ≤ 8`, 40 non-path trees)
-/

@[expose] public section

namespace HartsfieldAntimagic

set_option maxRecDepth 4096

def plan_4_1 : TreePlan :=
  { nv := 1, pre := [],
    tail := .cherry 0 [1, 2, 3],
    perm := [0, 1, 2, 3], swapAut := none }
theorem plan_4_1_valid : checkPlan 4 (canonTrees4[1]'(by decide)) plan_4_1 = true := rfl
def wit_4_1 : WNode := .lf
theorem bound_4_1 : Nat.ble 3 (evalPlan plan_4_1 3 wit_4_1) = true := rfl

def plan_5_1 : TreePlan :=
  { nv := 1, pre := [],
    tail := .cherry 0 [1, 2, 3, 4],
    perm := [0, 1, 2, 3, 4], swapAut := none }
theorem plan_5_1_valid : checkPlan 5 (canonTrees5[1]'(by decide)) plan_5_1 = true := rfl
def wit_5_1 : WNode := .lf
theorem bound_5_1 : Nat.ble 7 (evalPlan plan_5_1 4 wit_5_1) = true := rfl

def plan_5_2 : TreePlan :=
  { nv := 2, pre := [(0,1,false,false)],
    tail := .cherryPair 0 [2, 3] 1 [4],
    perm := [0, 1, 2, 3, 4], swapAut := none }
theorem plan_5_2_valid : checkPlan 5 (canonTrees5[2]'(by decide)) plan_5_2 = true := rfl
def wit_5_2 : WNode := .br [(3,.lf),(4,.lf)]
theorem bound_5_2 : Nat.ble 7 (evalPlan plan_5_2 4 wit_5_2) = true := rfl

def plan_6_1 : TreePlan :=
  { nv := 1, pre := [],
    tail := .cherry 0 [1, 2, 3, 4, 5],
    perm := [0, 1, 2, 3, 4, 5], swapAut := none }
theorem plan_6_1_valid : checkPlan 6 (canonTrees6[1]'(by decide)) plan_6_1 = true := rfl
def wit_6_1 : WNode := .lf
theorem bound_6_1 : Nat.ble 17 (evalPlan plan_6_1 5 wit_6_1) = true := rfl

def plan_6_2 : TreePlan :=
  { nv := 2, pre := [(0,1,false,false)],
    tail := .cherryPair 0 [2, 3, 4] 1 [5],
    perm := [0, 1, 2, 3, 4, 5], swapAut := none }
theorem plan_6_2_valid : checkPlan 6 (canonTrees6[2]'(by decide)) plan_6_2 = true := rfl
def wit_6_2 : WNode := .br [(5,.lf)]
theorem bound_6_2 : Nat.ble 17 (evalPlan plan_6_2 5 wit_6_2) = true := rfl

def plan_6_3 : TreePlan :=
  { nv := 2, pre := [(0,1,false,false)],
    tail := .cherryPair 0 [2, 3] 1 [4, 5],
    perm := [0, 1, 2, 3, 4, 5], swapAut := none }
theorem plan_6_3_valid : checkPlan 6 (canonTrees6[3]'(by decide)) plan_6_3 = true := rfl
def wit_6_3 : WNode := .br [(2,.lf)]
theorem bound_6_3 : Nat.ble 17 (evalPlan plan_6_3 5 wit_6_3) = true := rfl

def plan_6_4 : TreePlan :=
  { nv := 3, pre := [(0,1,false,false), (0,2,false,false)],
    tail := .leaf3 0 3 1 4 2 5,
    perm := [0, 1, 2, 3, 4, 5], swapAut := none }
theorem plan_6_4_valid : checkPlan 6 (canonTrees6[4]'(by decide)) plan_6_4 = true := rfl
def wit_6_4 : WNode := .br [(1,.br [(4,.lft [0,5])]),(2,.br [(3,.lft [2,4]),(5,.lft [0,5])]),(3,.br [(2,.lft [3,5]),(5,.lft [3,5])]),(4,.br [(5,.lft [0,2,3,4])]),(5,.br [(4,.lft [1,2,3,5])])]
theorem bound_6_4 : Nat.ble 17 (evalPlan plan_6_4 5 wit_6_4) = true := rfl

def plan_6_5 : TreePlan :=
  { nv := 3, pre := [(0,1,false,false), (1,2,true,false)],
    tail := .cherryPair 0 [3, 4] 2 [5],
    perm := [0, 1, 3, 4, 2, 5], swapAut := none }
theorem plan_6_5_valid : checkPlan 6 (canonTrees6[5]'(by decide)) plan_6_5 = true := rfl
def wit_6_5 : WNode := .br [(1,.br [(5,.lf)]),(2,.br [(5,.lf)]),(3,.br [(4,.lf),(5,.lf)]),(4,.br [(5,.lf)])]
theorem bound_6_5 : Nat.ble 17 (evalPlan plan_6_5 5 wit_6_5) = true := rfl

def plan_7_1 : TreePlan :=
  { nv := 1, pre := [],
    tail := .cherry 0 [1, 2, 3, 4, 5, 6],
    perm := [0, 1, 2, 3, 4, 5, 6], swapAut := none }
theorem plan_7_1_valid : checkPlan 7 (canonTrees7[1]'(by decide)) plan_7_1 = true := rfl
def wit_7_1 : WNode := .lf
theorem bound_7_1 : Nat.ble 93 (evalPlan plan_7_1 6 wit_7_1) = true := rfl

def plan_7_2 : TreePlan :=
  { nv := 3, pre := [(1,2,false,true), (0,1,false,true)],
    tail := .cherry 0 [3, 4, 5, 6],
    perm := [0, 1, 3, 4, 5, 6, 2], swapAut := none }
theorem plan_7_2_valid : checkPlan 7 (canonTrees7[2]'(by decide)) plan_7_2 = true := rfl
def wit_7_2 : WNode := .br [(1,.br [(6,.lf)]),(2,.br [(5,.lf),(6,.lf)]),(3,.br [(4,.lf)])]
theorem bound_7_2 : Nat.ble 93 (evalPlan plan_7_2 6 wit_7_2) = true := rfl

def plan_7_3 : TreePlan :=
  { nv := 2, pre := [(0,1,false,false)],
    tail := .cherryPair 0 [2, 3, 4] 1 [5, 6],
    perm := [0, 1, 2, 3, 4, 5, 6], swapAut := none }
theorem plan_7_3_valid : checkPlan 7 (canonTrees7[3]'(by decide)) plan_7_3 = true := rfl
def wit_7_3 : WNode := .br [(4,.lf)]
theorem bound_7_3 : Nat.ble 93 (evalPlan plan_7_3 6 wit_7_3) = true := rfl

def plan_7_4 : TreePlan :=
  { nv := 3, pre := [(0,1,false,false), (0,2,false,false)],
    tail := .leaf2_1_1 0 3 4 1 5 2 6,
    perm := [0, 1, 2, 3, 4, 5, 6], swapAut := none }
theorem plan_7_4_valid : checkPlan 7 (canonTrees7[4]'(by decide)) plan_7_4 = true := rfl
def wit_7_4 : WNode := .br [(2,.br [(3,.lft [0,3,6,8,10])]),(4,.br [(5,.lft [0,1,3,6,8,10]),(6,.lft [0,2,3,4,5,7,11])]),(5,.br [(4,.lft [0,1,2,7,9,11]),(6,.lft [0,2,3,4,6,7,8,9,10])]),(6,.br [(4,.lft [1,2,3,4,5,6,10]),(5,.lft [1,2,3,5,6,7,8,9,11])])]
theorem bound_7_4 : Nat.ble 93 (evalPlan plan_7_4 6 wit_7_4) = true := rfl

def plan_7_5 : TreePlan :=
  { nv := 3, pre := [(0,1,false,false), (1,2,true,false)],
    tail := .cherryPair 0 [3, 4, 5] 2 [6],
    perm := [0, 1, 3, 4, 5, 2, 6], swapAut := none }
theorem plan_7_5_valid : checkPlan 7 (canonTrees7[5]'(by decide)) plan_7_5 = true := rfl
def wit_7_5 : WNode := .br [(1,.br [(6,.lf)]),(2,.br [(6,.lf)]),(3,.br [(6,.lf)]),(6,.br [(5,.lf)])]
theorem bound_7_5 : Nat.ble 93 (evalPlan plan_7_5 6 wit_7_5) = true := rfl

def plan_7_6 : TreePlan :=
  { nv := 3, pre := [(0,1,false,false), (0,2,false,false)],
    tail := .leaf2_1_1 1 3 4 0 5 2 6,
    perm := [0, 1, 2, 5, 3, 4, 6], swapAut := none }
theorem plan_7_6_valid : checkPlan 7 (canonTrees7[6]'(by decide)) plan_7_6 = true := rfl
def wit_7_6 : WNode := .br [(2,.br [(6,.lft [0,1,3,4,5,7,9])]),(3,.br [(6,.lft [0,1,4,5,6,7,9,10,11])]),(4,.br [(6,.lft [0,1,2,4,5,7,9,10])]),(5,.br [(4,.lft [0,1,2,4,7,8,9,11]),(6,.lft [0,1,2,3,4,5,7,8,9,11])]),(6,.br [(5,.lft [1,2,3,4,5,6,7,9,10])])]
theorem bound_7_6 : Nat.ble 93 (evalPlan plan_7_6 6 wit_7_6) = true := rfl

def plan_7_7 : TreePlan :=
  { nv := 4, pre := [(0,1,false,false), (0,2,false,false), (0,3,true,false)],
    tail := .leaf3 1 4 2 5 3 6,
    perm := [0, 1, 2, 3, 4, 5, 6], swapAut := none }
theorem plan_7_7_valid : checkPlan 7 (canonTrees7[7]'(by decide)) plan_7_7 = true := rfl
def wit_7_7 : WNode := .br [(1,.br [(3,.br [(6,.lft [0,5])]),(4,.br [(6,.lft [3,5])]),(6,.br [(3,.lft [1,4]),(4,.lft [2,4])])]),(2,.br [(3,.br [(4,.lft [0,2]),(6,.lft [1,3])]),(4,.br [(3,.lft [1,3])]),(5,.br [(6,.lft [2,3,5])]),(6,.br [(3,.lft [0,2]),(5,.lft [2,3,4])])]),(3,.br [(1,.br [(6,.lft [2,3])]),(2,.br [(4,.lft [0,2]),(6,.lft [4,5])]),(4,.br [(6,.lft [0,1,5])]),(5,.br [(6,.lft [2,3,4])]),(6,.br [(4,.lft [0,1,4]),(5,.lft [2,3,5])])]),(4,.br [(3,.br [(6,.lft [2,3,4])]),(5,.br [(6,.lft [0,3,4])]),(6,.br [(3,.lft [2,3,5]),(5,.lft [1,2,5])])]),(5,.br [(2,.br [(6,.lft [0,3,5])]),(3,.br [(6,.lft [0,1,5])]),(4,.br [(6,.lft [1,2,5])]),(6,.br [(2,.lft [1,2,4]),(3,.lft [0,1,4]),(4,.lft [0,3,4])])]),(6,.br [(2,.br [(5,.lft [0,1,5])]),(3,.br [(4,.lft [1,2,4]),(5,.lft [0,3,5])]),(4,.br [(3,.lft [0,3,5]),(5,.lft [0,3,4])]),(5,.br [(2,.lft [0,1,4]),(3,.lft [1,2,4]),(4,.lft [1,2,5])])])]
theorem bound_7_7 : Nat.ble 93 (evalPlan plan_7_7 6 wit_7_7) = true := rfl

def plan_7_8 : TreePlan :=
  { nv := 4, pre := [(0,2,false,false), (0,1,false,false), (1,3,true,false)],
    tail := .leaf3 0 4 2 5 3 6,
    perm := [0, 1, 2, 4, 3, 5, 6], swapAut := none }
theorem plan_7_8_valid : checkPlan 7 (canonTrees7[8]'(by decide)) plan_7_8 = true := rfl
def wit_7_8 : WNode := .br [(1,.br [(3,.br [(4,.lft [2,4]),(5,.lft [4,5])]),(4,.br [(3,.lft [2,4]),(5,.lft [0,5]),(6,.lft [0,1])]),(5,.br [(3,.lft [2,3,4]),(6,.lft [1,3])]),(6,.br [(3,.lft [2,4]),(4,.lft [1,5]),(5,.lft [1,3])])]),(2,.br [(3,.br [(5,.lft [2,4]),(6,.lft [1,5])]),(4,.br [(3,.lft [2,3,4])]),(5,.br [(3,.lft [2,4]),(4,.lft [0,3]),(6,.lft [0,1,3])]),(6,.br [(3,.lft [2,4]),(5,.lft [1,5])])]),(3,.br [(1,.br [(2,.lft [1,2])]),(4,.br [(5,.lft [0,4]),(6,.lft [2,3,4])]),(5,.br [(6,.lft [0,1,5])]),(6,.br [(4,.lft [2,4]),(5,.lft [0,5])])]),(4,.br [(1,.br [(6,.lft [2,4])]),(2,.br [(5,.lft [2,4])]),(3,.br [(1,.lft [3,5]),(5,.lft [2,4]),(6,.lft [0,5])]),(5,.br [(3,.lft [2,3]),(6,.lft [0,1,4,5])]),(6,.br [(1,.lft [1,4]),(3,.lft [0,5]),(5,.lft [2,3,4])])]),(5,.br [(1,.br [(4,.lft [1,2])]),(4,.br [(6,.lft [2,3,4])]),(6,.br [(4,.lft [1,2,3,5])])]),(6,.br [(1,.br [(5,.lft [1,2,5])]),(2,.br [(5,.lft [1,3,5])]),(5,.br [(4,.lft [0,4,5])])])]
theorem bound_7_8 : Nat.ble 93 (evalPlan plan_7_8 6 wit_7_8) = true := rfl

def plan_7_9 : TreePlan :=
  { nv := 3, pre := [(0,1,false,false), (1,2,true,false)],
    tail := .cherryPair 0 [3, 4] 2 [5, 6],
    perm := [0, 1, 3, 4, 2, 5, 6], swapAut := none }
theorem plan_7_9_valid : checkPlan 7 (canonTrees7[9]'(by decide)) plan_7_9 = true := rfl
def wit_7_9 : WNode := .br [(1,.br [(6,.lf)]),(2,.br [(5,.lf),(6,.lf)]),(6,.br [(1,.lf),(2,.lf)])]
theorem bound_7_9 : Nat.ble 93 (evalPlan plan_7_9 6 wit_7_9) = true := rfl

def plan_7_10 : TreePlan :=
  { nv := 4, pre := [(0,1,false,false), (1,2,true,false), (2,3,true,false)],
    tail := .cherryPair 0 [4, 5] 3 [6],
    perm := [0, 1, 4, 5, 2, 3, 6], swapAut := none }
theorem plan_7_10_valid : checkPlan 7 (canonTrees7[10]'(by decide)) plan_7_10 = true := rfl
def wit_7_10 : WNode := .br [(1,.br [(3,.br [(4,.lf)]),(4,.br [(5,.lf)]),(6,.br [(4,.lf)])]),(2,.br [(6,.br [(5,.lf)])]),(3,.br [(2,.br [(5,.lf)]),(4,.br [(6,.lf)]),(5,.br [(6,.lf)])]),(4,.br [(2,.br [(6,.lf)]),(5,.br [(3,.lf)]),(6,.br [(1,.lf),(3,.lf),(5,.lf)])]),(5,.br [(1,.br [(6,.lf)]),(2,.br [(6,.lf)]),(4,.br [(1,.lf),(3,.lf)]),(6,.br [(2,.lf),(3,.lf),(4,.lf)])]),(6,.br [(1,.br [(5,.lf)]),(2,.br [(4,.lf),(5,.lf)]),(3,.br [(5,.lf)]),(4,.br [(3,.lf)])])]
theorem bound_7_10 : Nat.ble 93 (evalPlan plan_7_10 6 wit_7_10) = true := rfl

def plan_8_1 : TreePlan :=
  { nv := 1, pre := [],
    tail := .cherry 0 [1, 2, 3, 4, 5, 6, 7],
    perm := [0, 1, 2, 3, 4, 5, 6, 7], swapAut := none }
theorem plan_8_1_valid : checkPlan 8 (canonTrees8[1]'(by decide)) plan_8_1 = true := rfl
def wit_8_1 : WNode := .lf
theorem bound_8_1 : Nat.ble 353 (evalPlan plan_8_1 7 wit_8_1) = true := rfl

def plan_8_2 : TreePlan :=
  { nv := 3, pre := [(1,2,false,true), (0,1,false,true)],
    tail := .cherry 0 [3, 4, 5, 6, 7],
    perm := [0, 1, 3, 4, 5, 6, 7, 2], swapAut := none }
theorem plan_8_2_valid : checkPlan 8 (canonTrees8[2]'(by decide)) plan_8_2 = true := rfl
def wit_8_2 : WNode := .br [(1,.br [(7,.lf)]),(2,.br [(6,.lf),(7,.lf)])]
theorem bound_8_2 : Nat.ble 353 (evalPlan plan_8_2 7 wit_8_2) = true := rfl

def plan_8_3 : TreePlan :=
  { nv := 2, pre := [(0,1,false,false)],
    tail := .cherryPair 0 [2, 3, 4, 5] 1 [6, 7],
    perm := [0, 1, 2, 3, 4, 5, 6, 7], swapAut := none }
theorem plan_8_3_valid : checkPlan 8 (canonTrees8[3]'(by decide)) plan_8_3 = true := rfl
def wit_8_3 : WNode := .br [(5,.lf)]
theorem bound_8_3 : Nat.ble 353 (evalPlan plan_8_3 7 wit_8_3) = true := rfl

def plan_8_4 : TreePlan :=
  { nv := 4, pre := [(0,1,false,false), (0,2,false,false), (2,3,true,true)],
    tail := .cherryPair 0 [4, 5, 6] 1 [7],
    perm := [0, 1, 2, 4, 5, 6, 7, 3], swapAut := some [0, 2, 1, 7, 4, 5, 6, 3] }
theorem plan_8_4_valid : checkPlan 8 (canonTrees8[4]'(by decide)) plan_8_4 = true := rfl
def wit_8_4 : WNode := .br [(3,.br [(4,.br [(7,.lf)])]),(4,.br [(5,.br [(3,.lf)]),(7,.br [(1,.lf)])]),(5,.br [(6,.br [(2,.lf),(4,.lf),(7,.lf)]),(7,.br [(1,.lf),(3,.lf),(6,.lf)])]),(6,.br [(7,.br [(5,.lf)])])]
theorem bound_8_4 : Nat.ble 353 (evalPlan plan_8_4 7 wit_8_4) = true := rfl

def plan_8_5 : TreePlan :=
  { nv := 4, pre := [(2,3,false,true), (1,2,false,true), (0,1,false,true)],
    tail := .cherry 0 [4, 5, 6, 7],
    perm := [0, 1, 4, 5, 6, 7, 2, 3], swapAut := none }
theorem plan_8_5_valid : checkPlan 8 (canonTrees8[5]'(by decide)) plan_8_5 = true := rfl
def wit_8_5 : WNode := .br [(1,.br [(4,.br [(5,.lf)]),(5,.br [(6,.lf)]),(6,.br [(7,.lf)]),(7,.br [(2,.lf),(3,.lf),(4,.lf),(5,.lf),(6,.lf)])]),(2,.br [(3,.br [(5,.lf)]),(4,.br [(6,.lf)]),(5,.br [(7,.lf)]),(6,.br [(3,.lf),(4,.lf),(5,.lf),(7,.lf)])])]
theorem bound_8_5 : Nat.ble 353 (evalPlan plan_8_5 7 wit_8_5) = true := rfl

def plan_8_6 : TreePlan :=
  { nv := 2, pre := [(0,1,false,false)],
    tail := .cherryPair 0 [2, 3, 4] 1 [5, 6, 7],
    perm := [0, 1, 2, 3, 4, 5, 6, 7], swapAut := none }
theorem plan_8_6_valid : checkPlan 8 (canonTrees8[6]'(by decide)) plan_8_6 = true := rfl
def wit_8_6 : WNode := .br [(1,.lf)]
theorem bound_8_6 : Nat.ble 353 (evalPlan plan_8_6 7 wit_8_6) = true := rfl

def plan_8_7 : TreePlan :=
  { nv := 4, pre := [(2,3,false,true), (0,2,false,true), (0,1,false,false)],
    tail := .cherryPair 0 [4, 5] 1 [6, 7],
    perm := [0, 1, 2, 4, 5, 6, 7, 3], swapAut := none }
theorem plan_8_7_valid : checkPlan 8 (canonTrees8[7]'(by decide)) plan_8_7 = true := rfl
def wit_8_7 : WNode := .br [(1,.br [(3,.br [(4,.lf)]),(4,.br [(5,.lf)]),(5,.br [(6,.lf)]),(6,.br [(7,.lf)]),(7,.br [(2,.lf),(3,.lf),(4,.lf),(5,.lf),(6,.lf)])]),(2,.br [(1,.br [(3,.lf)]),(3,.br [(5,.lf)]),(5,.br [(7,.lf)]),(6,.br [(5,.lf),(7,.lf)]),(7,.br [(6,.lf)])])]
theorem bound_8_7 : Nat.ble 353 (evalPlan plan_8_7 7 wit_8_7) = true := rfl

def plan_8_8 : TreePlan :=
  { nv := 4, pre := [(2,3,false,true), (1,2,false,true), (0,1,false,false)],
    tail := .cherryPair 0 [4, 5, 6] 1 [7],
    perm := [0, 1, 4, 5, 6, 2, 7, 3], swapAut := none }
theorem plan_8_8_valid : checkPlan 8 (canonTrees8[8]'(by decide)) plan_8_8 = true := rfl
def wit_8_8 : WNode := .br [(1,.br [(2,.br [(3,.lf)]),(3,.br [(4,.lf)]),(5,.br [(6,.lf)]),(7,.br [(2,.lf),(4,.lf),(6,.lf)])]),(2,.br [(1,.br [(3,.lf)]),(3,.br [(5,.lf)]),(4,.br [(6,.lf)]),(5,.br [(7,.lf)]),(6,.br [(1,.lf),(3,.lf),(5,.lf),(7,.lf)]),(7,.br [(1,.lf)])])]
theorem bound_8_8 : Nat.ble 353 (evalPlan plan_8_8 7 wit_8_8) = true := rfl

def plan_8_9 : TreePlan :=
  { nv := 4, pre := [(0,2,false,false), (0,3,false,false), (0,1,false,false)],
    tail := .leaf4 0 4 1 5 2 6 3 7,
    perm := [0, 1, 2, 3, 4, 5, 6, 7], swapAut := some [0, 1, 3, 2, 4, 5, 7, 6] }
theorem plan_8_9_valid : checkPlan 8 (canonTrees8[9]'(by decide)) plan_8_9 = true := rfl
def wit_8_9 : WNode := .br [(1,.br [(5,.br [(7,.lft [0,1,3,5,6,11,13,19,21])]),(7,.br [(5,.lft [0,1,3,5,6,11,15,19,21])])]),(2,.br [(3,.br [(7,.lft [0,3,6,8,10,14,16,20,22])]),(6,.br [(7,.lft [0,3,5,6,7,11,13,19,21])]),(7,.br [(3,.lft [1,5,8,10,11,14,16,20,22]),(6,.lft [0,1,5,6,9,11,15,19,21])])]),(3,.br [(7,.br [(2,.lft [3,4,6,7,9,12,13,18,19])])]),(4,.br [(5,.br [(7,.lft [0,1,6,8,10,13,14,16,20,22])]),(6,.br [(7,.lft [0,2,3,4,5,6,9,12,17,18,23])]),(7,.br [(5,.lft [3,5,8,10,11,14,15,16,20,22]),(6,.lft [0,1,2,4,5,7,11,12,17,18,23])])]),(5,.br [(6,.br [(7,.lft [0,3,4,9,10,11,12,14,16,18,21,22])]),(7,.br [(1,.lft [2,3,4,5,8,9,17,22,23]),(4,.lft [3,5,6,7,9,12,13,17,18,19]),(6,.lft [1,2,5,6,7,8,14,16,17,19,20,23])])]),(6,.br [(7,.br [(2,.lft [2,3,4,8,9,11,17,22,23]),(4,.lft [0,1,2,3,4,9,10,14,15,20,21]),(5,.lft [0,3,4,6,8,10,12,13,15,18,21,22])])])]
theorem bound_8_9 : Nat.ble 353 (evalPlan plan_8_9 7 wit_8_9) = true := rfl

def plan_8_10 : TreePlan :=
  { nv := 4, pre := [(0,2,false,false), (0,1,false,false), (1,3,true,false)],
    tail := .leaf2_1_1 0 4 5 2 6 3 7,
    perm := [0, 1, 2, 4, 5, 3, 6, 7], swapAut := none }
theorem plan_8_10_valid : checkPlan 8 (canonTrees8[10]'(by decide)) plan_8_10 = true := rfl
def wit_8_10 : WNode := .br [(1,.br [(3,.br [(6,.lft [0,1,3,5,8,9,10])]),(4,.br [(6,.lft [2,3,4,5,9,11]),(7,.lft [1,2,3,4,7,11])]),(6,.br [(4,.lft [0,1,2,4,7,11])])]),(2,.br [(6,.br [(5,.lft [2,3,4,5,7,11])])]),(3,.br [(4,.br [(7,.lft [0,1,5,6,7,8,10])]),(5,.br [(7,.lft [0,4,5,7,9,11])])]),(4,.br [(1,.br [(7,.lft [0,2,4,5,7,11])]),(5,.br [(3,.lft [1,3,5,6,7,8,9]),(7,.lft [3,5,6,7,8,9,10])]),(6,.br [(7,.lft [2,4,5,7,9,11])]),(7,.br [(5,.lft [0,1,3,6,8,10]),(6,.lft [0,2,3,4,5,7,11])])]),(5,.br [(6,.br [(7,.lft [0,1,2,4,5,6,7,8,10,11])]),(7,.br [(6,.lft [0,2,3,4,6,7,8,9,10])])]),(6,.br [(3,.br [(7,.lft [2,3,4,6,7,8,10])]),(4,.br [(7,.lft [0,2,4,6,8,9,10])]),(5,.br [(7,.lft [0,2,3,4,6,7,8,9,10])]),(7,.br [(5,.lft [1,2,3,5,6,7,8,9,11])])]),(7,.br [(1,.br [(6,.lft [1,2,3,5,6,7,8,9,11])]),(2,.br [(6,.lft [1,2,3,5,7,9,11])]),(3,.br [(6,.lft [1,3,5,6,7,8,9])]),(4,.br [(3,.lft [0,1,4,6,7,9,11]),(6,.lft [1,2,3,6,7,8,11])]),(6,.br [(5,.lft [0,4,5,6,9,10,11])])])]
theorem bound_8_10 : Nat.ble 353 (evalPlan plan_8_10 7 wit_8_10) = true := rfl

def plan_8_11 : TreePlan :=
  { nv := 3, pre := [(0,1,false,false), (1,2,true,false)],
    tail := .cherryPair 0 [3, 4, 5] 2 [6, 7],
    perm := [0, 1, 3, 4, 5, 2, 6, 7], swapAut := none }
theorem plan_8_11_valid : checkPlan 8 (canonTrees8[11]'(by decide)) plan_8_11 = true := rfl
def wit_8_11 : WNode := .br [(1,.br [(7,.lf)]),(2,.br [(6,.lf),(7,.lf)]),(3,.br [(5,.lf)])]
theorem bound_8_11 : Nat.ble 353 (evalPlan plan_8_11 7 wit_8_11) = true := rfl

def plan_8_12 : TreePlan :=
  { nv := 4, pre := [(0,1,false,false), (1,2,true,false), (2,3,true,false)],
    tail := .cherryPair 0 [4, 5, 6] 3 [7],
    perm := [0, 1, 4, 5, 6, 2, 3, 7], swapAut := none }
theorem plan_8_12_valid : checkPlan 8 (canonTrees8[12]'(by decide)) plan_8_12 = true := rfl
def wit_8_12 : WNode := .br [(1,.br [(5,.br [(6,.lf)]),(7,.br [(6,.lf)])]),(2,.br [(3,.br [(5,.lf)]),(4,.br [(6,.lf)]),(5,.br [(7,.lf)]),(6,.br [(5,.lf)]),(7,.br [(6,.lf)])]),(3,.br [(5,.br [(4,.lf)]),(7,.br [(2,.lf)])]),(4,.br [(3,.br [(7,.lf)]),(5,.br [(3,.lf),(7,.lf)]),(7,.br [(3,.lf)])]),(5,.br [(2,.br [(7,.lf)]),(3,.br [(7,.lf)]),(6,.br [(2,.lf)])]),(6,.br [(1,.br [(7,.lf)]),(2,.br [(7,.lf)])]),(7,.br [(5,.br [(6,.lf)])])]
theorem bound_8_12 : Nat.ble 353 (evalPlan plan_8_12 7 wit_8_12) = true := rfl

def plan_8_13 : TreePlan :=
  { nv := 4, pre := [(0,1,false,false), (0,2,false,false), (0,3,true,true)],
    tail := .cherryPair 1 [4, 5] 2 [6, 7],
    perm := [0, 1, 2, 3, 4, 5, 6, 7], swapAut := some [0, 2, 1, 3, 6, 7, 4, 5] }
theorem plan_8_13_valid : checkPlan 8 (canonTrees8[13]'(by decide)) plan_8_13 = true := rfl
def wit_8_13 : WNode := .br [(1,.br [(2,.br [(5,.lf)]),(4,.br [(3,.lf)]),(5,.br [(2,.lf)])]),(2,.br [(5,.br [(1,.lf)])]),(3,.br [(4,.br [(1,.lf)]),(6,.br [(7,.lf)])]),(5,.br [(6,.br [(7,.lf)])]),(6,.br [(7,.br [(5,.lf)])])]
theorem bound_8_13 : Nat.ble 353 (evalPlan plan_8_13 7 wit_8_13) = true := rfl

def plan_8_14 : TreePlan :=
  { nv := 4, pre := [(0,2,false,false), (0,3,false,false), (0,1,true,false)],
    tail := .leaf2_1_1 1 4 5 2 6 3 7,
    perm := [0, 1, 2, 3, 4, 5, 6, 7], swapAut := some [0, 1, 3, 2, 4, 5, 7, 6] }
theorem plan_8_14_valid : checkPlan 8 (canonTrees8[14]'(by decide)) plan_8_14 = true := rfl
def wit_8_14 : WNode := .br [(2,.br [(5,.br [(6,.lft [0,2,3,4,5,11])]),(7,.br [(6,.lft [0,1,3,5,7,9])])]),(3,.br [(4,.br [(5,.lft [0,4,6,7,8,9])]),(7,.br [(2,.lft [0,2,3,5,7,11]),(4,.lft [0,1,5,6,7,10]),(5,.lft [0,1,2,4,5,7,9])])]),(4,.br [(7,.br [(6,.lft [0,2,4,5,7,9,11])])]),(5,.br [(6,.br [(7,.lft [2,3,4,6,7,8,9,10])]),(7,.br [(4,.lft [0,1,2,3,4,5,7,11]),(6,.lft [0,2,4,5,7,8,10,11])])]),(6,.br [(7,.br [(2,.lft [0,2,3,4,6,7,8,10,11]),(3,.lft [0,3,4,6,7,8,10]),(4,.lft [0,1,3,6,7,8,9,10])])])]
theorem bound_8_14 : Nat.ble 353 (evalPlan plan_8_14 7 wit_8_14) = true := rfl

def plan_8_15 : TreePlan :=
  { nv := 4, pre := [(0,2,false,false), (1,3,false,false), (0,1,false,false)],
    tail := .leaf4 0 4 1 5 2 6 3 7,
    perm := [0, 1, 2, 4, 3, 5, 6, 7], swapAut := some [1, 0, 3, 2, 5, 4, 7, 6] }
theorem plan_8_15_valid : checkPlan 8 (canonTrees8[15]'(by decide)) plan_8_15 = true := rfl
def wit_8_15 : WNode := .br [(1,.br [(4,.br [(6,.lft [0,2,6,7,9,15,17,18,23])]),(6,.br [(3,.lft [1,3,6,8,10,13,16,21,22])]),(7,.br [(5,.lft [0,1,3,5,6,7,15,19,21])])]),(2,.br [(6,.br [(5,.lft [0,1,2,4,5,6,12,18,19])]),(7,.br [(3,.lft [6,7,8,10,11,14,16,20,21]),(6,.lft [0,1,3,5,6,9,11,13,15,19,21])])]),(3,.br [(7,.br [(5,.lft [0,2,4,7,9,11,15,17,18,19,23])])]),(4,.br [(6,.br [(5,.lft [1,2,3,4,8,10,16,18,20,22]),(7,.lft [0,2,3,4,5,6,9,15,17,18,19])]),(7,.br [(5,.lft [0,5,8,9,10,11,13,14,15,16,19,20,21]),(6,.lft [0,1,2,4,5,7,9,11,12,15,17,18,19,23])])]),(5,.br [(6,.br [(7,.lft [0,2,3,4,8,9,10,11,12,13,16,18,20,21])]),(7,.br [(6,.lft [0,1,2,4,5,6,7,8,9,10,14,15,16,17,18,19,22,23])])]),(6,.br [(7,.br [(3,.lft [2,3,4,8,11,12,15,16,19,20,21]),(4,.lft [0,2,4,9,10,11,13,16,18,20,21,22]),(5,.lft [0,2,3,4,8,9,10,11,12,13,16,18,20,21])])])]
theorem bound_8_15 : Nat.ble 353 (evalPlan plan_8_15 7 wit_8_15) = true := rfl

def plan_8_16 : TreePlan :=
  { nv := 4, pre := [(0,1,false,false), (0,2,false,false), (2,3,true,false)],
    tail := .leaf2_1_1 1 4 5 0 6 3 7,
    perm := [0, 1, 2, 6, 4, 5, 3, 7], swapAut := none }
theorem plan_8_16_valid : checkPlan 8 (canonTrees8[16]'(by decide)) plan_8_16 = true := rfl
def wit_8_16 : WNode := .br [(1,.br [(6,.br [(7,.lft [0,1,2,3,4,5,6,7])])]),(2,.br [(7,.br [(6,.lft [1,2,3,4,6,7,10,11])])]),(3,.br [(6,.br [(7,.lft [1,2,3,6,7,10,11])]),(7,.br [(6,.lft [0,1,2,4,5,7,9,10])])]),(4,.br [(1,.br [(7,.lft [0,1,6,7,8,9,10])]),(3,.br [(7,.lft [0,1,4,5,6,7,10,11])]),(5,.br [(3,.lft [3,4,5,7,8,9,10,11]),(7,.lft [1,2,3,6,7,10,11])]),(7,.br [(3,.lft [0,1,4,6,7,9,11]),(6,.lft [0,1,5,6,7,8,9])])]),(5,.br [(2,.br [(7,.lft [4,5,6,7,8,9,10,11])]),(6,.br [(2,.lft [1,2,3,4,5,8,10]),(7,.lft [0,1,5,6,7,8,9])]),(7,.br [(6,.lft [0,1,2,3,4,5,7,9,11])])]),(6,.br [(1,.br [(7,.lft [4,5,6,7,8,9,10,11])]),(5,.br [(7,.lft [0,1,2,3,4,5,7])]),(7,.br [(5,.lft [1,2,3,4,5,6,7,10,11])])]),(7,.br [(1,.br [(6,.lft [1,4,5,6,7,9,10,11])]),(2,.br [(5,.lft [1,3,4,5,6,8,10]),(6,.lft [1,3,4,6,9,10,11])]),(3,.br [(6,.lft [0,3,4,5,7,8,10,11])]),(4,.br [(3,.lft [0,1,4,6,7,8,9,11])]),(6,.br [(5,.lft [0,1,4,5,6,7,8,9,11])])])]
theorem bound_8_16 : Nat.ble 353 (evalPlan plan_8_16 7 wit_8_16) = true := rfl

def plan_8_17 : TreePlan :=
  { nv := 5, pre := [(0,2,false,false), (0,3,false,false), (0,1,true,false), (1,4,true,false)],
    tail := .leaf3 2 5 3 6 4 7,
    perm := [0, 1, 2, 3, 4, 5, 6, 7], swapAut := some [0, 1, 3, 2, 4, 6, 5, 7] }
theorem plan_8_17_valid : checkPlan 8 (canonTrees8[17]'(by decide)) plan_8_17 = true := rfl
def wit_8_17 : WNode := .br [(1,.br [(3,.br [(5,.br [(6,.lft [3,4]),(7,.lft [0,4])]),(6,.br [(7,.lft [0,1,5])]),(7,.br [(5,.lft [3,4]),(6,.lft [1,5])])]),(4,.br [(5,.br [(6,.lft [2,4])]),(6,.br [(7,.lft [2,5])]),(7,.br [(6,.lft [2,3,5])])]),(5,.br [(4,.br [(7,.lft [2,5])]),(6,.br [(7,.lft [4,5])]),(7,.br [(3,.lft [1,2,5])])]),(6,.br [(5,.br [(4,.lft [2,3])]),(7,.br [(3,.lft [1,4]),(4,.lft [2,4])])]),(7,.br [(3,.br [(4,.lft [0,1]),(5,.lft [1,3])]),(5,.br [(3,.lft [0,5])]),(6,.br [(3,.lft [0,1]),(4,.lft [3,4]),(5,.lft [4,5])])])]),(2,.br [(3,.br [(4,.br [(7,.lft [0,2,4])]),(5,.br [(7,.lft [0,1])]),(7,.br [(4,.lft [0,2,4]),(6,.lft [0,1,3])])]),(4,.br [(5,.br [(7,.lft [3,4])])]),(5,.br [(6,.br [(4,.lft [2,5])]),(7,.br [(6,.lft [2,3,5])])]),(6,.br [(3,.br [(5,.lft [0,1,5])]),(5,.br [(7,.lft [2,3,4,5])]),(7,.br [(3,.lft [1,2]),(5,.lft [2,3,4])])]),(7,.br [(3,.br [(6,.lft [2,4])]),(4,.br [(3,.lft [0,5])]),(5,.br [(3,.lft [0,1]),(4,.lft [2,5]),(6,.lft [2,4,5])]),(6,.br [(3,.lft [0,1])])])]),(3,.br [(4,.br [(5,.br [(6,.lft [0,4])]),(7,.br [(2,.lft [1,3]),(5,.lft [1,4]),(6,.lft [0,1,5])])]),(5,.br [(4,.br [(7,.lft [0,5])]),(6,.br [(4,.lft [1,2]),(7,.lft [2,3,4])]),(7,.br [(1,.lft [0,3,4]),(4,.lft [0,5]),(6,.lft [2,3,4])])]),(6,.br [(4,.br [(2,.lft [0,5]),(5,.lft [0,5]),(7,.lft [0,4])]),(5,.br [(1,.lft [0,4]),(4,.lft [0,1,5]),(7,.lft [2,3])]),(7,.br [(2,.lft [3,4,5]),(4,.lft [0,4]),(5,.lft [2,3,5])])]),(7,.br [(4,.br [(5,.lft [1,2]),(6,.lft [0,1,5])]),(6,.br [(5,.lft [2,5])])])]),(4,.br [(5,.br [(3,.br [(7,.lft [0,1])]),(6,.br [(3,.lft [3,4]),(7,.lft [0,1,4])]),(7,.br [(6,.lft [0,3,4])])]),(6,.br [(5,.br [(7,.lft [0,2,3])]),(7,.br [(3,.lft [2,3,5]),(5,.lft [1,2,5])])]),(7,.br [(5,.br [(6,.lft [1,2,3])]),(6,.br [(5,.lft [0,1,5])])])]),(5,.br [(6,.br [(3,.br [(2,.lft [0,3,5])]),(4,.br [(7,.lft [0,3,4])]),(7,.br [(4,.lft [0,3,4])])]),(7,.br [(4,.br [(1,.lft [1,2,4])])])]),(6,.br [(7,.br [(1,.br [(5,.lft [0,3,4])])])])]
theorem bound_8_17 : Nat.ble 353 (evalPlan plan_8_17 7 wit_8_17) = true := rfl

def plan_8_18 : TreePlan :=
  { nv := 4, pre := [(0,2,false,false), (0,1,false,false), (1,3,true,false)],
    tail := .leaf2_1_1 3 4 5 0 6 2 7,
    perm := [0, 1, 2, 6, 3, 7, 4, 5], swapAut := none }
theorem plan_8_18_valid : checkPlan 8 (canonTrees8[18]'(by decide)) plan_8_18 = true := rfl
def wit_8_18 : WNode := .br [(1,.br [(6,.br [(4,.lft [0,1,3,5,6,8,10])])]),(3,.br [(2,.br [(1,.lft [1,3,4,5,6,10])]),(4,.br [(5,.lft [0,3,6,7,9,10]),(7,.lft [0,1,4,6,7,9,11])])]),(4,.br [(3,.br [(1,.lft [0,1,2,5,6,8])]),(6,.br [(7,.lft [1,2,3,6,8,10])]),(7,.br [(5,.lft [0,1,2,7,9,11])])]),(5,.br [(1,.br [(4,.lft [1,3,4,5,6,8])]),(2,.br [(3,.lft [0,1,2,3,5,6,8,10]),(6,.lft [0,1,2,4,7,9,11])]),(6,.br [(2,.lft [0,1,4,7,9,11]),(4,.lft [2,4,7,8,9,11]),(7,.lft [0,1,3,5,7,10])]),(7,.br [(6,.lft [1,2,3,4,5,7,9])])]),(6,.br [(1,.br [(5,.lft [0,2,3,5,6,7,8,9,11])]),(2,.br [(4,.lft [1,2,3,5,6,8])]),(7,.br [(3,.lft [0,2,5,6,7,10,11]),(5,.lft [0,1,2,3,4,5,7,8,9])])]),(7,.br [(2,.br [(5,.lft [1,2,5,6,7,8,9,11])]),(3,.br [(4,.lft [2,3,5,7,9,10,11])]),(4,.br [(3,.lft [4,5,6,7,9,10,11]),(5,.lft [0,1,4,6,7,8,9,11])]),(5,.br [(4,.lft [0,1,2,4,8,9,11])]),(6,.br [(1,.lft [0,1,4,5,6,7,8,11]),(2,.lft [0,1,2,3,6,8,10]),(4,.lft [0,2,3,6,7,9,10,11])])])]
theorem bound_8_18 : Nat.ble 353 (evalPlan plan_8_18 7 wit_8_18) = true := rfl

def plan_8_19 : TreePlan :=
  { nv := 5, pre := [(0,1,false,false), (0,2,false,false), (1,3,true,false), (2,4,true,false)],
    tail := .leaf3 0 5 3 6 4 7,
    perm := [0, 1, 2, 5, 3, 4, 6, 7], swapAut := some [0, 2, 1, 4, 3, 5, 7, 6] }
theorem plan_8_19_valid : checkPlan 8 (canonTrees8[19]'(by decide)) plan_8_19 = true := rfl
def wit_8_19 : WNode := .br [(1,.br [(3,.br [(2,.br [(7,.lft [0,3])]),(6,.br [(7,.lft [3,4])])]),(4,.br [(3,.br [(5,.lft [2,4]),(7,.lft [0,1])]),(7,.br [(5,.lft [0,5])])]),(5,.br [(3,.br [(4,.lft [2,4])]),(4,.br [(6,.lft [2,4])]),(6,.br [(7,.lft [0,2])]),(7,.br [(2,.lft [3,5])])]),(6,.br [(2,.br [(3,.lft [2,4])]),(3,.br [(4,.lft [0,5])]),(4,.br [(5,.lft [2,4])]),(5,.br [(2,.lft [3,5]),(7,.lft [0,2,4,5])]),(7,.br [(4,.lft [1,4])])]),(7,.br [(2,.br [(3,.lft [0,3])]),(4,.br [(5,.lft [0,3])]),(5,.br [(6,.lft [2,3,4])])])]),(2,.br [(3,.br [(1,.br [(5,.lft [2,4])]),(5,.br [(7,.lft [3,5])])]),(4,.br [(6,.br [(7,.lft [0,2])])]),(5,.br [(1,.br [(3,.lft [2,4])]),(3,.br [(4,.lft [2,4]),(7,.lft [0,1,3,5])]),(4,.br [(6,.lft [2,4])]),(6,.br [(1,.lft [1,4]),(7,.lft [2,4])])]),(6,.br [(4,.br [(7,.lft [0,3])]),(5,.br [(7,.lft [0,3,4])])]),(7,.br [(4,.br [(6,.lft [0,3])])])]),(3,.br [(4,.br [(1,.br [(5,.lft [2,4]),(6,.lft [0,1,2,4,5]),(7,.lft [1,2,3,4])]),(2,.br [(5,.lft [2,4])]),(5,.br [(1,.lft [3,5])]),(6,.br [(2,.lft [3,5])]),(7,.br [(5,.lft [1,4])])]),(5,.br [(1,.br [(4,.lft [2,4])]),(2,.br [(4,.lft [2,4]),(6,.lft [0,2,4])]),(6,.br [(1,.lft [1,3,4,5])]),(7,.br [(2,.lft [0,3,5])])]),(6,.br [(1,.br [(4,.lft [1,2,3,4])]),(2,.br [(5,.lft [0,2,3,4])]),(4,.br [(7,.lft [0,3,5])]),(7,.br [(1,.lft [2,3,5])])]),(7,.br [(1,.br [(4,.lft [1,2,4])]),(2,.br [(5,.lft [1,2,4])]),(5,.br [(6,.lft [0,2,3])]),(6,.br [(1,.lft [0,3,5])])])]),(4,.br [(5,.br [(1,.br [(7,.lft [0,1,5])]),(3,.br [(7,.lft [0,2,3,4,5])]),(6,.br [(1,.lft [0,1,4])])]),(6,.br [(7,.br [(1,.lft [0,2,4])])]),(7,.br [(1,.br [(5,.lft [0,1,5])]),(5,.br [(3,.lft [1,3,5])]),(6,.br [(5,.lft [2,3,5])])])]),(5,.br [(6,.br [(1,.br [(3,.lft [0,2,3])]),(2,.br [(7,.lft [0,1,3,5])]),(3,.br [(4,.lft [0,2,4])]),(7,.br [(4,.lft [2,4,5])])]),(7,.br [(3,.br [(4,.lft [0,2,3])]),(6,.br [(2,.lft [1,2,4])])])]),(6,.br [(7,.br [(4,.br [(1,.lft [0,1,4]),(5,.lft [0,2,3,4])]),(5,.br [(3,.lft [1,2,4])])])])]
theorem bound_8_19 : Nat.ble 353 (evalPlan plan_8_19 7 wit_8_19) = true := rfl

def plan_8_20 : TreePlan :=
  { nv := 5, pre := [(0,2,false,false), (0,1,false,false), (1,3,true,false), (3,4,true,false)],
    tail := .leaf3 0 5 2 6 4 7,
    perm := [0, 1, 2, 5, 3, 6, 4, 7], swapAut := none }
theorem plan_8_20_valid : checkPlan 8 (canonTrees8[20]'(by decide)) plan_8_20 = true := rfl
def wit_8_20 : WNode := .br [(1,.br [(3,.br [(4,.br [(7,.lft [2,4])]),(5,.br [(4,.lft [2,4]),(7,.lft [4,5])]),(6,.br [(5,.lft [0,2])])]),(4,.br [(2,.br [(6,.lft [2,4])]),(6,.br [(7,.lft [0,3])]),(7,.br [(6,.lft [1,5])])]),(5,.br [(3,.br [(6,.lft [2,4]),(7,.lft [4,5])]),(4,.br [(6,.lft [0,5]),(7,.lft [0,1])]),(6,.br [(3,.lft [0,3]),(4,.lft [3,5])]),(7,.br [(6,.lft [1,3])])]),(6,.br [(2,.br [(4,.lft [2,4]),(7,.lft [1,3])]),(3,.br [(7,.lft [2,4])]),(4,.br [(7,.lft [0,5])]),(5,.br [(4,.lft [3,5]),(7,.lft [1,3])]),(7,.br [(3,.lft [1,2,4]),(4,.lft [1,5]),(5,.lft [1,3])])]),(7,.br [(3,.br [(5,.lft [2,4,5]),(6,.lft [2,3])]),(4,.br [(3,.lft [2,4]),(5,.lft [1,5])]),(5,.br [(3,.lft [0,4])]),(6,.br [(3,.lft [1,2])])])]),(2,.br [(3,.br [(5,.br [(6,.lft [1,2,4])]),(6,.br [(7,.lft [1,4,5])]),(7,.br [(5,.lft [2,4])])]),(4,.br [(5,.br [(7,.lft [0,1])]),(7,.br [(3,.lft [4,5])])]),(5,.br [(3,.br [(6,.lft [2,4]),(7,.lft [2,4])]),(4,.br [(7,.lft [0,5])]),(6,.br [(7,.lft [1,3])]),(7,.br [(3,.lft [2,4]),(4,.lft [0,3]),(6,.lft [0,1,3,5])])]),(6,.br [(1,.br [(7,.lft [0,5])]),(3,.br [(7,.lft [3,4,5])]),(5,.br [(3,.lft [0,2])]),(7,.br [(3,.lft [0,2])])]),(7,.br [(1,.br [(6,.lft [0,5])]),(3,.br [(5,.lft [2,4]),(6,.lft [2,5])]),(4,.br [(3,.lft [2,3,4])]),(5,.br [(3,.lft [2,4]),(6,.lft [1,5])]),(6,.br [(3,.lft [0,4]),(5,.lft [0,1])])])]),(3,.br [(1,.br [(2,.br [(7,.lft [4,5])])]),(2,.br [(1,.br [(7,.lft [2,3,4])]),(6,.br [(5,.lft [1,3])]),(7,.br [(6,.lft [0,1])])]),(4,.br [(2,.br [(6,.lft [2,4])]),(5,.br [(6,.lft [0,4]),(7,.lft [0,5])]),(6,.br [(5,.lft [0,2,5]),(7,.lft [2,4])]),(7,.br [(2,.lft [2,4,5]),(5,.lft [1,4]),(6,.lft [3,4])])]),(5,.br [(4,.br [(7,.lft [2,5])]),(6,.br [(2,.lft [1,3]),(7,.lft [3,5])]),(7,.br [(1,.lft [1,5]),(4,.lft [0,3]),(6,.lft [0,1])])]),(6,.br [(2,.br [(4,.lft [2,4])]),(4,.br [(2,.lft [2,5]),(5,.lft [2,5])]),(5,.br [(1,.lft [2,3]),(7,.lft [1,5])]),(7,.br [(1,.lft [0,5]),(2,.lft [1,5]),(4,.lft [1,4]),(5,.lft [0,3])])]),(7,.br [(4,.br [(6,.lft [3,4])]),(6,.br [(4,.lft [1,2,4]),(5,.lft [3,5])])])]),(4,.br [(1,.br [(3,.br [(6,.lft [2,3,4])])]),(2,.br [(1,.br [(3,.lft [2,3,5])]),(5,.br [(7,.lft [2,3])])]),(3,.br [(1,.br [(2,.lft [0,1,4]),(7,.lft [1,3])]),(5,.br [(7,.lft [2,4])]),(6,.br [(7,.lft [0,5])]),(7,.br [(5,.lft [2,4]),(6,.lft [0,5])])]),(5,.br [(2,.br [(7,.lft [2,3,4])]),(3,.br [(1,.lft [3,5]),(2,.lft [3,5]),(6,.lft [0,2]),(7,.lft [2,4])]),(6,.br [(7,.lft [1,4,5])]),(7,.br [(6,.lft [0,1,2])])]),(6,.br [(1,.br [(7,.lft [1,2,4])]),(3,.br [(1,.lft [1,2,3]),(5,.lft [0,3]),(7,.lft [0,5])]),(5,.br [(3,.lft [2,5]),(7,.lft [4,5])]),(7,.br [(1,.lft [0,1,4]),(3,.lft [0,3,5])])]),(7,.br [(1,.br [(6,.lft [2,4])]),(2,.br [(5,.lft [1,2,4])]),(3,.br [(1,.lft [0,5]),(5,.lft [2,4]),(6,.lft [0,5])]),(5,.br [(3,.lft [2,3]),(6,.lft [2,4,5])])])]),(5,.br [(1,.br [(4,.br [(7,.lft [2,4,5])])]),(2,.br [(3,.br [(6,.lft [1,2,4])])]),(3,.br [(2,.br [(6,.lft [1,2,4])]),(7,.br [(1,.lft [3,4,5])])]),(4,.br [(1,.br [(7,.lft [2,3,4])])]),(6,.br [(3,.br [(7,.lft [0,2,5])]),(4,.br [(7,.lft [1,4,5])])]),(7,.br [(3,.br [(2,.lft [0,3,5])]),(4,.br [(6,.lft [0,2,3,4])]),(6,.br [(4,.lft [2,3,5])])])]),(6,.br [(2,.br [(3,.br [(5,.lft [0,3,5])])]),(4,.br [(2,.br [(7,.lft [2,3,4])])]),(5,.br [(3,.br [(2,.lft [0,1,3,5])]),(7,.br [(4,.lft [3,4,5])])]),(7,.br [(5,.br [(4,.lft [0,4,5])])])]),(7,.br [(1,.br [(4,.br [(5,.lft [1,3,5])])]),(2,.br [(5,.br [(4,.lft [2,3,5])])]),(3,.br [(2,.br [(5,.lft [1,2,4])]),(6,.br [(1,.lft [0,3,5]),(2,.lft [1,3,5])])]),(4,.br [(2,.br [(6,.lft [0,3,5])]),(5,.br [(2,.lft [0,1,4])]),(6,.br [(1,.lft [1,2,4]),(5,.lft [0,4,5])])]),(5,.br [(1,.br [(6,.lft [1,2,3,5])]),(3,.br [(4,.lft [0,3,5])]),(6,.br [(4,.lft [0,2,4,5])])]),(6,.br [(1,.br [(5,.lft [0,1,4])]),(2,.br [(5,.lft [0,3,5])]),(4,.br [(3,.lft [0,3,5])]),(5,.br [(2,.lft [0,2,4]),(4,.lft [1,2,3,4])])])])]
theorem bound_8_20 : Nat.ble 353 (evalPlan plan_8_20 7 wit_8_20) = true := rfl

def plan_8_21 : TreePlan :=
  { nv := 4, pre := [(0,1,false,false), (2,3,false,false), (1,2,true,true)],
    tail := .cherryPair 0 [4, 5] 3 [6, 7],
    perm := [0, 1, 4, 5, 2, 3, 6, 7], swapAut := some [3, 2, 1, 0, 6, 7, 4, 5] }
theorem plan_8_21_valid : checkPlan 8 (canonTrees8[21]'(by decide)) plan_8_21 = true := rfl
def wit_8_21 : WNode := .br [(1,.br [(5,.br [(4,.lf)]),(6,.br [(7,.lf)]),(7,.br [(6,.lf)])]),(2,.br [(5,.br [(3,.lf),(6,.lf)]),(6,.br [(7,.lf)])]),(4,.br [(6,.br [(2,.lf)])]),(5,.br [(7,.br [(2,.lf)])]),(6,.br [(7,.br [(1,.lf),(2,.lf)])])]
theorem bound_8_21 : Nat.ble 353 (evalPlan plan_8_21 7 wit_8_21) = true := rfl

def plan_8_22 : TreePlan :=
  { nv := 5, pre := [(0,1,false,false), (1,2,true,false), (2,3,true,false), (3,4,true,false)],
    tail := .cherryPair 0 [5, 6] 4 [7],
    perm := [0, 1, 5, 6, 2, 3, 4, 7], swapAut := none }
theorem plan_8_22_valid : checkPlan 8 (canonTrees8[22]'(by decide)) plan_8_22 = true := rfl
def wit_8_22 : WNode := .br [(1,.br [(2,.br [(3,.br [(5,.lf)]),(7,.br [(3,.lf)])]),(3,.br [(4,.br [(7,.lf)]),(6,.br [(4,.lf)])]),(4,.br [(5,.br [(6,.lf)]),(6,.br [(5,.lf)]),(7,.br [(5,.lf)])]),(5,.br [(4,.br [(6,.lf)]),(6,.br [(2,.lf),(3,.lf),(7,.lf)]),(7,.br [(6,.lf)])]),(6,.br [(3,.br [(7,.lf)]),(4,.br [(7,.lf)]),(5,.br [(7,.lf)]),(7,.br [(4,.lf),(5,.lf)])]),(7,.br [(5,.br [(6,.lf)]),(6,.br [(4,.lf)])])]),(2,.br [(1,.br [(7,.br [(3,.lf)])]),(3,.br [(5,.br [(7,.lf)])]),(4,.br [(7,.br [(6,.lf)])]),(6,.br [(4,.br [(5,.lf)]),(7,.br [(5,.lf)])])]),(3,.br [(1,.br [(4,.br [(5,.lf)])]),(2,.br [(5,.br [(7,.lf)])]),(5,.br [(7,.br [(6,.lf)])]),(6,.br [(5,.br [(1,.lf)])]),(7,.br [(6,.br [(1,.lf),(2,.lf),(5,.lf)])])]),(4,.br [(1,.br [(5,.br [(6,.lf)]),(7,.br [(5,.lf)])]),(2,.br [(7,.br [(6,.lf)])]),(3,.br [(1,.br [(7,.lf)])]),(6,.br [(1,.br [(7,.lf)]),(3,.br [(1,.lf)]),(5,.br [(1,.lf),(3,.lf),(7,.lf)]),(7,.br [(1,.lf),(5,.lf)])])]),(5,.br [(1,.br [(4,.br [(6,.lf)]),(6,.br [(7,.lf)])]),(2,.br [(3,.br [(7,.lf)])]),(3,.br [(1,.br [(4,.lf)]),(2,.br [(7,.lf)]),(6,.br [(4,.lf)])]),(4,.br [(1,.br [(7,.lf)]),(3,.br [(7,.lf)]),(7,.br [(1,.lf),(3,.lf)])]),(6,.br [(3,.br [(2,.lf)])]),(7,.br [(4,.br [(1,.lf),(3,.lf),(6,.lf)]),(6,.br [(2,.lf),(3,.lf),(4,.lf)])])]),(6,.br [(2,.br [(4,.br [(7,.lf)]),(5,.br [(7,.lf)])]),(3,.br [(5,.br [(1,.lf)]),(7,.br [(1,.lf)])]),(4,.br [(1,.br [(5,.lf)]),(5,.br [(1,.lf),(3,.lf)])]),(5,.br [(1,.br [(7,.lf)]),(3,.br [(2,.lf)])]),(7,.br [(3,.br [(5,.lf)]),(5,.br [(2,.lf),(3,.lf),(4,.lf)])])]),(7,.br [(1,.br [(3,.br [(4,.lf)]),(4,.br [(5,.lf)]),(5,.br [(6,.lf)]),(6,.br [(4,.lf)])]),(3,.br [(2,.br [(5,.lf)]),(6,.br [(1,.lf),(2,.lf),(5,.lf)])]),(4,.br [(2,.br [(6,.lf)]),(5,.br [(3,.lf)]),(6,.br [(1,.lf)])]),(5,.br [(1,.br [(6,.lf)]),(4,.br [(3,.lf)])]),(6,.br [(2,.br [(5,.lf)]),(4,.br [(5,.lf)]),(5,.br [(3,.lf),(4,.lf)])])])]
theorem bound_8_22 : Nat.ble 353 (evalPlan plan_8_22 7 wit_8_22) = true := rfl

end HartsfieldAntimagic
