/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import HartsfieldAntimagic.Basic
public import HartsfieldAntimagic.RegularDeletion
public import HartsfieldAntimagic.PathCounts
public import HartsfieldAntimagic.StarUniqueness
public import HartsfieldAntimagic.TreeCatalog
public import HartsfieldAntimagic.TreeMinCore
public import HartsfieldAntimagic.TreeMinCert4_8
public import HartsfieldAntimagic.TreeMinCert9
public import HartsfieldAntimagic.TreeMinCert10A
public import HartsfieldAntimagic.TreeMinCert10B
public import HartsfieldAntimagic.TreeMinCert10C
public import HartsfieldAntimagic.TreeMinCert10D
public import HartsfieldAntimagic.TreeMinCert10E
public import HartsfieldAntimagic.TreeMinCert10F
public import HartsfieldAntimagic.TreeMinCert10G
public import HartsfieldAntimagic.TreeMinCert10H
public import HartsfieldAntimagic.TreeMinCert10I
public import HartsfieldAntimagic.TreeMinCert10J

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Complete Pure-Kernel Tree Census & Extremal Trees (`Proposition prop:census`, `4 ≤ n ≤ 10`)

Assembles:
- Inductive completeness of all 199 canonical trees of order `3 ≤ n ≤ 10` (`TreeCatalog`),
- Exact pure-kernel path counts `A(P_4..P_10)` (`PathCounts`),
- Pure-kernel pruned witness-trie lower bounds `A(T) > A(P_n)` on all 191 non-path canonical
  trees of order `4 ≤ n ≤ 10` (`TreeMinCore` + `TreeMinCert4_8`, `TreeMinCert9`,
  `TreeMinCert10A..J`),
- Pure-kernel star maximality uniqueness (`StarUniqueness`),

to prove **Proposition `prop:census`** in 100% pure-kernel Lean 4 (`0 sorry`, `0 native_decide`,
standard 3 axioms):
- **`prop_census_a_path_unique_min`**: For every finite tree `T` on `4 ≤ |V| ≤ 10` vertices,
  `A(P_{|V|}) ≤ A(T)`, with equality if and only if `T ≃g P_{|V|}`.
- **`prop_census_extremal_trees`**: Full Proposition `prop:census` (both extremal unique-min
  path `P_n` and unique-max star `K_{1, n-1}` across all finite trees on `4 ≤ n ≤ 10` vertices).
-/

@[expose] public section

namespace HartsfieldAntimagic

section CanonStrictBounds

private theorem canonTrees4_length : canonTrees4.length = 2 := rfl
private theorem canonTrees5_length : canonTrees5.length = 3 := rfl
private theorem canonTrees6_length : canonTrees6.length = 6 := rfl
private theorem canonTrees7_length : canonTrees7.length = 11 := rfl
private theorem canonTrees8_length : canonTrees8.length = 23 := rfl
private theorem canonTrees9_length : canonTrees9.length = 47 := rfl
private theorem canonTrees10_length : canonTrees10.length = 106 := rfl

attribute [local irreducible] evalPlan checkPlan canonTrees4 canonTrees5 canonTrees6 canonTrees7 canonTrees8 canonTrees9 canonTrees10

private theorem antimagicCount_ge_of_evalPlan' (n m target : ℕ) (hm : m = n - 1) (es : List (ℕ × ℕ))
    (plan : TreePlan) (w : WNode)
    (hplan : checkPlan n es plan = true)
    (hbound : Nat.ble target (evalPlan plan m w) = true) :
    target ≤ antimagicCount (simpleGraphOfPairs n es) := by
  subst hm
  exact antimagicCount_ge_of_evalPlan n target es plan w hplan hbound

theorem canonTrees4_gt_path (tid : ℕ) (h1 : 1 ≤ tid) (h : tid < canonTrees4.length) :
    antimagicCount (pathGraph 4) < antimagicCount (simpleGraphOfPairs 4 (canonTrees4[tid]'h)) := by
  rw [antimagicCount_pathGraph_4]
  have hhi : tid ≤ 1 := by rw [canonTrees4_length] at h; omega
  have hge : 3 ≤ antimagicCount (simpleGraphOfPairs 4 (canonTrees4[tid]'h)) := by
    interval_cases tid
    · exact antimagicCount_ge_of_evalPlan' 4 3 3 rfl _ plan_4_1 wit_4_1 plan_4_1_valid bound_4_1
  omega

theorem canonTrees5_gt_path (tid : ℕ) (h1 : 1 ≤ tid) (h : tid < canonTrees5.length) :
    antimagicCount (pathGraph 5) < antimagicCount (simpleGraphOfPairs 5 (canonTrees5[tid]'h)) := by
  rw [antimagicCount_pathGraph_5]
  have hhi : tid ≤ 2 := by rw [canonTrees5_length] at h; omega
  have hge : 7 ≤ antimagicCount (simpleGraphOfPairs 5 (canonTrees5[tid]'h)) := by
    interval_cases tid
    · exact antimagicCount_ge_of_evalPlan' 5 4 7 rfl _ plan_5_1 wit_5_1 plan_5_1_valid bound_5_1
    · exact antimagicCount_ge_of_evalPlan' 5 4 7 rfl _ plan_5_2 wit_5_2 plan_5_2_valid bound_5_2
  omega

theorem canonTrees6_gt_path (tid : ℕ) (h1 : 1 ≤ tid) (h : tid < canonTrees6.length) :
    antimagicCount (pathGraph 6) < antimagicCount (simpleGraphOfPairs 6 (canonTrees6[tid]'h)) := by
  rw [antimagicCount_pathGraph_6]
  have hhi : tid ≤ 5 := by rw [canonTrees6_length] at h; omega
  have hge : 17 ≤ antimagicCount (simpleGraphOfPairs 6 (canonTrees6[tid]'h)) := by
    interval_cases tid
    · exact antimagicCount_ge_of_evalPlan' 6 5 17 rfl _ plan_6_1 wit_6_1 plan_6_1_valid bound_6_1
    · exact antimagicCount_ge_of_evalPlan' 6 5 17 rfl _ plan_6_2 wit_6_2 plan_6_2_valid bound_6_2
    · exact antimagicCount_ge_of_evalPlan' 6 5 17 rfl _ plan_6_3 wit_6_3 plan_6_3_valid bound_6_3
    · exact antimagicCount_ge_of_evalPlan' 6 5 17 rfl _ plan_6_4 wit_6_4 plan_6_4_valid bound_6_4
    · exact antimagicCount_ge_of_evalPlan' 6 5 17 rfl _ plan_6_5 wit_6_5 plan_6_5_valid bound_6_5
  omega

theorem canonTrees7_gt_path (tid : ℕ) (h1 : 1 ≤ tid) (h : tid < canonTrees7.length) :
    antimagicCount (pathGraph 7) < antimagicCount (simpleGraphOfPairs 7 (canonTrees7[tid]'h)) := by
  rw [antimagicCount_pathGraph_7]
  have hhi : tid ≤ 10 := by rw [canonTrees7_length] at h; omega
  have hge : 93 ≤ antimagicCount (simpleGraphOfPairs 7 (canonTrees7[tid]'h)) := by
    interval_cases tid
    · exact antimagicCount_ge_of_evalPlan' 7 6 93 rfl _ plan_7_1 wit_7_1 plan_7_1_valid bound_7_1
    · exact antimagicCount_ge_of_evalPlan' 7 6 93 rfl _ plan_7_2 wit_7_2 plan_7_2_valid bound_7_2
    · exact antimagicCount_ge_of_evalPlan' 7 6 93 rfl _ plan_7_3 wit_7_3 plan_7_3_valid bound_7_3
    · exact antimagicCount_ge_of_evalPlan' 7 6 93 rfl _ plan_7_4 wit_7_4 plan_7_4_valid bound_7_4
    · exact antimagicCount_ge_of_evalPlan' 7 6 93 rfl _ plan_7_5 wit_7_5 plan_7_5_valid bound_7_5
    · exact antimagicCount_ge_of_evalPlan' 7 6 93 rfl _ plan_7_6 wit_7_6 plan_7_6_valid bound_7_6
    · exact antimagicCount_ge_of_evalPlan' 7 6 93 rfl _ plan_7_7 wit_7_7 plan_7_7_valid bound_7_7
    · exact antimagicCount_ge_of_evalPlan' 7 6 93 rfl _ plan_7_8 wit_7_8 plan_7_8_valid bound_7_8
    · exact antimagicCount_ge_of_evalPlan' 7 6 93 rfl _ plan_7_9 wit_7_9 plan_7_9_valid bound_7_9
    · exact antimagicCount_ge_of_evalPlan' 7 6 93 rfl _ plan_7_10 wit_7_10 plan_7_10_valid bound_7_10
  omega

theorem canonTrees8_gt_path (tid : ℕ) (h1 : 1 ≤ tid) (h : tid < canonTrees8.length) :
    antimagicCount (pathGraph 8) < antimagicCount (simpleGraphOfPairs 8 (canonTrees8[tid]'h)) := by
  rw [antimagicCount_pathGraph_8]
  have hhi : tid ≤ 22 := by rw [canonTrees8_length] at h; omega
  have hge : 353 ≤ antimagicCount (simpleGraphOfPairs 8 (canonTrees8[tid]'h)) := by
    interval_cases tid
    · exact antimagicCount_ge_of_evalPlan' 8 7 353 rfl _ plan_8_1 wit_8_1 plan_8_1_valid bound_8_1
    · exact antimagicCount_ge_of_evalPlan' 8 7 353 rfl _ plan_8_2 wit_8_2 plan_8_2_valid bound_8_2
    · exact antimagicCount_ge_of_evalPlan' 8 7 353 rfl _ plan_8_3 wit_8_3 plan_8_3_valid bound_8_3
    · exact antimagicCount_ge_of_evalPlan' 8 7 353 rfl _ plan_8_4 wit_8_4 plan_8_4_valid bound_8_4
    · exact antimagicCount_ge_of_evalPlan' 8 7 353 rfl _ plan_8_5 wit_8_5 plan_8_5_valid bound_8_5
    · exact antimagicCount_ge_of_evalPlan' 8 7 353 rfl _ plan_8_6 wit_8_6 plan_8_6_valid bound_8_6
    · exact antimagicCount_ge_of_evalPlan' 8 7 353 rfl _ plan_8_7 wit_8_7 plan_8_7_valid bound_8_7
    · exact antimagicCount_ge_of_evalPlan' 8 7 353 rfl _ plan_8_8 wit_8_8 plan_8_8_valid bound_8_8
    · exact antimagicCount_ge_of_evalPlan' 8 7 353 rfl _ plan_8_9 wit_8_9 plan_8_9_valid bound_8_9
    · exact antimagicCount_ge_of_evalPlan' 8 7 353 rfl _ plan_8_10 wit_8_10 plan_8_10_valid bound_8_10
    · exact antimagicCount_ge_of_evalPlan' 8 7 353 rfl _ plan_8_11 wit_8_11 plan_8_11_valid bound_8_11
    · exact antimagicCount_ge_of_evalPlan' 8 7 353 rfl _ plan_8_12 wit_8_12 plan_8_12_valid bound_8_12
    · exact antimagicCount_ge_of_evalPlan' 8 7 353 rfl _ plan_8_13 wit_8_13 plan_8_13_valid bound_8_13
    · exact antimagicCount_ge_of_evalPlan' 8 7 353 rfl _ plan_8_14 wit_8_14 plan_8_14_valid bound_8_14
    · exact antimagicCount_ge_of_evalPlan' 8 7 353 rfl _ plan_8_15 wit_8_15 plan_8_15_valid bound_8_15
    · exact antimagicCount_ge_of_evalPlan' 8 7 353 rfl _ plan_8_16 wit_8_16 plan_8_16_valid bound_8_16
    · exact antimagicCount_ge_of_evalPlan' 8 7 353 rfl _ plan_8_17 wit_8_17 plan_8_17_valid bound_8_17
    · exact antimagicCount_ge_of_evalPlan' 8 7 353 rfl _ plan_8_18 wit_8_18 plan_8_18_valid bound_8_18
    · exact antimagicCount_ge_of_evalPlan' 8 7 353 rfl _ plan_8_19 wit_8_19 plan_8_19_valid bound_8_19
    · exact antimagicCount_ge_of_evalPlan' 8 7 353 rfl _ plan_8_20 wit_8_20 plan_8_20_valid bound_8_20
    · exact antimagicCount_ge_of_evalPlan' 8 7 353 rfl _ plan_8_21 wit_8_21 plan_8_21_valid bound_8_21
    · exact antimagicCount_ge_of_evalPlan' 8 7 353 rfl _ plan_8_22 wit_8_22 plan_8_22_valid bound_8_22
  omega

private theorem canonTrees9_gt_path_1 (tid : ℕ) (h1 : 1 ≤ tid) (h2 : tid ≤ 16)
    (h : tid < canonTrees9.length) :
    1911 ≤ antimagicCount (simpleGraphOfPairs 9 (canonTrees9[tid]'h)) := by
  interval_cases tid
  · exact antimagicCount_ge_of_evalPlan' 9 8 1911 rfl _ plan_9_1 wit_9_1 plan_9_1_valid bound_9_1
  · exact antimagicCount_ge_of_evalPlan' 9 8 1911 rfl _ plan_9_2 wit_9_2 plan_9_2_valid bound_9_2
  · exact antimagicCount_ge_of_evalPlan' 9 8 1911 rfl _ plan_9_3 wit_9_3 plan_9_3_valid bound_9_3
  · exact antimagicCount_ge_of_evalPlan' 9 8 1911 rfl _ plan_9_4 wit_9_4 plan_9_4_valid bound_9_4
  · exact antimagicCount_ge_of_evalPlan' 9 8 1911 rfl _ plan_9_5 wit_9_5 plan_9_5_valid bound_9_5
  · exact antimagicCount_ge_of_evalPlan' 9 8 1911 rfl _ plan_9_6 wit_9_6 plan_9_6_valid bound_9_6
  · exact antimagicCount_ge_of_evalPlan' 9 8 1911 rfl _ plan_9_7 wit_9_7 plan_9_7_valid bound_9_7
  · exact antimagicCount_ge_of_evalPlan' 9 8 1911 rfl _ plan_9_8 wit_9_8 plan_9_8_valid bound_9_8
  · exact antimagicCount_ge_of_evalPlan' 9 8 1911 rfl _ plan_9_9 wit_9_9 plan_9_9_valid bound_9_9
  · exact antimagicCount_ge_of_evalPlan' 9 8 1911 rfl _ plan_9_10 wit_9_10 plan_9_10_valid bound_9_10
  · exact antimagicCount_ge_of_evalPlan' 9 8 1911 rfl _ plan_9_11 wit_9_11 plan_9_11_valid bound_9_11
  · exact antimagicCount_ge_of_evalPlan' 9 8 1911 rfl _ plan_9_12 wit_9_12 plan_9_12_valid bound_9_12
  · exact antimagicCount_ge_of_evalPlan' 9 8 1911 rfl _ plan_9_13 wit_9_13 plan_9_13_valid bound_9_13
  · exact antimagicCount_ge_of_evalPlan' 9 8 1911 rfl _ plan_9_14 wit_9_14 plan_9_14_valid bound_9_14
  · exact antimagicCount_ge_of_evalPlan' 9 8 1911 rfl _ plan_9_15 wit_9_15 plan_9_15_valid bound_9_15
  · exact antimagicCount_ge_of_evalPlan' 9 8 1911 rfl _ plan_9_16 wit_9_16 plan_9_16_valid bound_9_16

private theorem canonTrees9_gt_path_2 (tid : ℕ) (h1 : 17 ≤ tid) (h2 : tid ≤ 32)
    (h : tid < canonTrees9.length) :
    1911 ≤ antimagicCount (simpleGraphOfPairs 9 (canonTrees9[tid]'h)) := by
  interval_cases tid
  · exact antimagicCount_ge_of_evalPlan' 9 8 1911 rfl _ plan_9_17 wit_9_17 plan_9_17_valid bound_9_17
  · exact antimagicCount_ge_of_evalPlan' 9 8 1911 rfl _ plan_9_18 wit_9_18 plan_9_18_valid bound_9_18
  · exact antimagicCount_ge_of_evalPlan' 9 8 1911 rfl _ plan_9_19 wit_9_19 plan_9_19_valid bound_9_19
  · exact antimagicCount_ge_of_evalPlan' 9 8 1911 rfl _ plan_9_20 wit_9_20 plan_9_20_valid bound_9_20
  · exact antimagicCount_ge_of_evalPlan' 9 8 1911 rfl _ plan_9_21 wit_9_21 plan_9_21_valid bound_9_21
  · exact antimagicCount_ge_of_evalPlan' 9 8 1911 rfl _ plan_9_22 wit_9_22 plan_9_22_valid bound_9_22
  · exact antimagicCount_ge_of_evalPlan' 9 8 1911 rfl _ plan_9_23 wit_9_23 plan_9_23_valid bound_9_23
  · exact antimagicCount_ge_of_evalPlan' 9 8 1911 rfl _ plan_9_24 wit_9_24 plan_9_24_valid bound_9_24
  · exact antimagicCount_ge_of_evalPlan' 9 8 1911 rfl _ plan_9_25 wit_9_25 plan_9_25_valid bound_9_25
  · exact antimagicCount_ge_of_evalPlan' 9 8 1911 rfl _ plan_9_26 wit_9_26 plan_9_26_valid bound_9_26
  · exact antimagicCount_ge_of_evalPlan' 9 8 1911 rfl _ plan_9_27 wit_9_27 plan_9_27_valid bound_9_27
  · exact antimagicCount_ge_of_evalPlan' 9 8 1911 rfl _ plan_9_28 wit_9_28 plan_9_28_valid bound_9_28
  · exact antimagicCount_ge_of_evalPlan' 9 8 1911 rfl _ plan_9_29 wit_9_29 plan_9_29_valid bound_9_29
  · exact antimagicCount_ge_of_evalPlan' 9 8 1911 rfl _ plan_9_30 wit_9_30 plan_9_30_valid bound_9_30
  · exact antimagicCount_ge_of_evalPlan' 9 8 1911 rfl _ plan_9_31 wit_9_31 plan_9_31_valid bound_9_31
  · exact antimagicCount_ge_of_evalPlan' 9 8 1911 rfl _ plan_9_32 wit_9_32 plan_9_32_valid bound_9_32

private theorem canonTrees9_gt_path_3 (tid : ℕ) (h1 : 33 ≤ tid) (h2 : tid ≤ 46)
    (h : tid < canonTrees9.length) :
    1911 ≤ antimagicCount (simpleGraphOfPairs 9 (canonTrees9[tid]'h)) := by
  interval_cases tid
  · exact antimagicCount_ge_of_evalPlan' 9 8 1911 rfl _ plan_9_33 wit_9_33 plan_9_33_valid bound_9_33
  · exact antimagicCount_ge_of_evalPlan' 9 8 1911 rfl _ plan_9_34 wit_9_34 plan_9_34_valid bound_9_34
  · exact antimagicCount_ge_of_evalPlan' 9 8 1911 rfl _ plan_9_35 wit_9_35 plan_9_35_valid bound_9_35
  · exact antimagicCount_ge_of_evalPlan' 9 8 1911 rfl _ plan_9_36 wit_9_36 plan_9_36_valid bound_9_36
  · exact antimagicCount_ge_of_evalPlan' 9 8 1911 rfl _ plan_9_37 wit_9_37 plan_9_37_valid bound_9_37
  · exact antimagicCount_ge_of_evalPlan' 9 8 1911 rfl _ plan_9_38 wit_9_38 plan_9_38_valid bound_9_38
  · exact antimagicCount_ge_of_evalPlan' 9 8 1911 rfl _ plan_9_39 wit_9_39 plan_9_39_valid bound_9_39
  · exact antimagicCount_ge_of_evalPlan' 9 8 1911 rfl _ plan_9_40 wit_9_40 plan_9_40_valid bound_9_40
  · exact antimagicCount_ge_of_evalPlan' 9 8 1911 rfl _ plan_9_41 wit_9_41 plan_9_41_valid bound_9_41
  · exact antimagicCount_ge_of_evalPlan' 9 8 1911 rfl _ plan_9_42 wit_9_42 plan_9_42_valid bound_9_42
  · exact antimagicCount_ge_of_evalPlan' 9 8 1911 rfl _ plan_9_43 wit_9_43 plan_9_43_valid bound_9_43
  · exact antimagicCount_ge_of_evalPlan' 9 8 1911 rfl _ plan_9_44 wit_9_44 plan_9_44_valid bound_9_44
  · exact antimagicCount_ge_of_evalPlan' 9 8 1911 rfl _ plan_9_45 wit_9_45 plan_9_45_valid bound_9_45
  · exact antimagicCount_ge_of_evalPlan' 9 8 1911 rfl _ plan_9_46 wit_9_46 plan_9_46_valid bound_9_46

theorem canonTrees9_gt_path (tid : ℕ) (h1 : 1 ≤ tid) (h : tid < canonTrees9.length) :
    antimagicCount (pathGraph 9) < antimagicCount (simpleGraphOfPairs 9 (canonTrees9[tid]'h)) := by
  rw [antimagicCount_pathGraph_9]
  have hhi : tid ≤ 46 := by rw [canonTrees9_length] at h; omega
  have hge : 1911 ≤ antimagicCount (simpleGraphOfPairs 9 (canonTrees9[tid]'h)) := by
    by_cases c1 : tid ≤ 16
    · exact canonTrees9_gt_path_1 tid h1 c1 h
    · by_cases c2 : tid ≤ 32
      · exact canonTrees9_gt_path_2 tid (by omega) c2 h
      · exact canonTrees9_gt_path_3 tid (by omega) hhi h
  omega

private theorem canonTrees10_gt_path_1 (tid : ℕ) (h1 : 1 ≤ tid) (h2 : tid ≤ 15)
    (h : tid < canonTrees10.length) :
    10893 ≤ antimagicCount (simpleGraphOfPairs 10 (canonTrees10[tid]'h)) := by
  interval_cases tid
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_1 wit_10_1 plan_10_1_valid bound_10_1
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_2 wit_10_2 plan_10_2_valid bound_10_2
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_3 wit_10_3 plan_10_3_valid bound_10_3
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_4 wit_10_4 plan_10_4_valid bound_10_4
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_5 wit_10_5 plan_10_5_valid bound_10_5
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_6 wit_10_6 plan_10_6_valid bound_10_6
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_7 wit_10_7 plan_10_7_valid bound_10_7
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_8 wit_10_8 plan_10_8_valid bound_10_8
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_9 wit_10_9 plan_10_9_valid bound_10_9
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_10 wit_10_10 plan_10_10_valid bound_10_10
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_11 wit_10_11 plan_10_11_valid bound_10_11
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_12 wit_10_12 plan_10_12_valid bound_10_12
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_13 wit_10_13 plan_10_13_valid bound_10_13
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_14 wit_10_14 plan_10_14_valid bound_10_14
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_15 wit_10_15 plan_10_15_valid bound_10_15

private theorem canonTrees10_gt_path_2 (tid : ℕ) (h1 : 16 ≤ tid) (h2 : tid ≤ 30)
    (h : tid < canonTrees10.length) :
    10893 ≤ antimagicCount (simpleGraphOfPairs 10 (canonTrees10[tid]'h)) := by
  interval_cases tid
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_16 wit_10_16 plan_10_16_valid bound_10_16
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_17 wit_10_17 plan_10_17_valid bound_10_17
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_18 wit_10_18 plan_10_18_valid bound_10_18
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_19 wit_10_19 plan_10_19_valid bound_10_19
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_20 wit_10_20 plan_10_20_valid bound_10_20
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_21 wit_10_21 plan_10_21_valid bound_10_21
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_22 wit_10_22 plan_10_22_valid bound_10_22
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_23 wit_10_23 plan_10_23_valid bound_10_23
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_24 wit_10_24 plan_10_24_valid bound_10_24
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_25 wit_10_25 plan_10_25_valid bound_10_25
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_26 wit_10_26 plan_10_26_valid bound_10_26
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_27 wit_10_27 plan_10_27_valid bound_10_27
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_28 wit_10_28 plan_10_28_valid bound_10_28
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_29 wit_10_29 plan_10_29_valid bound_10_29
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_30 wit_10_30 plan_10_30_valid bound_10_30

private theorem canonTrees10_gt_path_3 (tid : ℕ) (h1 : 31 ≤ tid) (h2 : tid ≤ 45)
    (h : tid < canonTrees10.length) :
    10893 ≤ antimagicCount (simpleGraphOfPairs 10 (canonTrees10[tid]'h)) := by
  interval_cases tid
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_31 wit_10_31 plan_10_31_valid bound_10_31
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_32 wit_10_32 plan_10_32_valid bound_10_32
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_33 wit_10_33 plan_10_33_valid bound_10_33
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_34 wit_10_34 plan_10_34_valid bound_10_34
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_35 wit_10_35 plan_10_35_valid bound_10_35
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_36 wit_10_36 plan_10_36_valid bound_10_36
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_37 wit_10_37 plan_10_37_valid bound_10_37
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_38 wit_10_38 plan_10_38_valid bound_10_38
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_39 wit_10_39 plan_10_39_valid bound_10_39
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_40 wit_10_40 plan_10_40_valid bound_10_40
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_41 wit_10_41 plan_10_41_valid bound_10_41
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_42 wit_10_42 plan_10_42_valid bound_10_42
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_43 wit_10_43 plan_10_43_valid bound_10_43
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_44 wit_10_44 plan_10_44_valid bound_10_44
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_45 wit_10_45 plan_10_45_valid bound_10_45

private theorem canonTrees10_gt_path_4 (tid : ℕ) (h1 : 46 ≤ tid) (h2 : tid ≤ 60)
    (h : tid < canonTrees10.length) :
    10893 ≤ antimagicCount (simpleGraphOfPairs 10 (canonTrees10[tid]'h)) := by
  interval_cases tid
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_46 wit_10_46 plan_10_46_valid bound_10_46
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_47 wit_10_47 plan_10_47_valid bound_10_47
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_48 wit_10_48 plan_10_48_valid bound_10_48
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_49 wit_10_49 plan_10_49_valid bound_10_49
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_50 wit_10_50 plan_10_50_valid bound_10_50
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_51 wit_10_51 plan_10_51_valid bound_10_51
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_52 wit_10_52 plan_10_52_valid bound_10_52
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_53 wit_10_53 plan_10_53_valid bound_10_53
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_54 wit_10_54 plan_10_54_valid bound_10_54
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_55 wit_10_55 plan_10_55_valid bound_10_55
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_56 wit_10_56 plan_10_56_valid bound_10_56
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_57 wit_10_57 plan_10_57_valid bound_10_57
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_58 wit_10_58 plan_10_58_valid bound_10_58
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_59 wit_10_59 plan_10_59_valid bound_10_59
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_60 wit_10_60 plan_10_60_valid bound_10_60

private theorem canonTrees10_gt_path_5 (tid : ℕ) (h1 : 61 ≤ tid) (h2 : tid ≤ 75)
    (h : tid < canonTrees10.length) :
    10893 ≤ antimagicCount (simpleGraphOfPairs 10 (canonTrees10[tid]'h)) := by
  interval_cases tid
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_61 wit_10_61 plan_10_61_valid bound_10_61
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_62 wit_10_62 plan_10_62_valid bound_10_62
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_63 wit_10_63 plan_10_63_valid bound_10_63
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_64 wit_10_64 plan_10_64_valid bound_10_64
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_65 wit_10_65 plan_10_65_valid bound_10_65
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_66 wit_10_66 plan_10_66_valid bound_10_66
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_67 wit_10_67 plan_10_67_valid bound_10_67
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_68 wit_10_68 plan_10_68_valid bound_10_68
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_69 wit_10_69 plan_10_69_valid bound_10_69
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_70 wit_10_70 plan_10_70_valid bound_10_70
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_71 wit_10_71 plan_10_71_valid bound_10_71
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_72 wit_10_72 plan_10_72_valid bound_10_72
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_73 wit_10_73 plan_10_73_valid bound_10_73
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_74 wit_10_74 plan_10_74_valid bound_10_74
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_75 wit_10_75 plan_10_75_valid bound_10_75

private theorem canonTrees10_gt_path_6 (tid : ℕ) (h1 : 76 ≤ tid) (h2 : tid ≤ 90)
    (h : tid < canonTrees10.length) :
    10893 ≤ antimagicCount (simpleGraphOfPairs 10 (canonTrees10[tid]'h)) := by
  interval_cases tid
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_76 wit_10_76 plan_10_76_valid bound_10_76
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_77 wit_10_77 plan_10_77_valid bound_10_77
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_78 wit_10_78 plan_10_78_valid bound_10_78
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_79 wit_10_79 plan_10_79_valid bound_10_79
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_80 wit_10_80 plan_10_80_valid bound_10_80
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_81 wit_10_81 plan_10_81_valid bound_10_81
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_82 wit_10_82 plan_10_82_valid bound_10_82
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_83 wit_10_83 plan_10_83_valid bound_10_83
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_84 wit_10_84 plan_10_84_valid bound_10_84
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_85 wit_10_85 plan_10_85_valid bound_10_85
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_86 wit_10_86 plan_10_86_valid bound_10_86
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_87 wit_10_87 plan_10_87_valid bound_10_87
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_88 wit_10_88 plan_10_88_valid bound_10_88
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_89 wit_10_89 plan_10_89_valid bound_10_89
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_90 wit_10_90 plan_10_90_valid bound_10_90

private theorem canonTrees10_gt_path_7 (tid : ℕ) (h1 : 91 ≤ tid) (h2 : tid ≤ 105)
    (h : tid < canonTrees10.length) :
    10893 ≤ antimagicCount (simpleGraphOfPairs 10 (canonTrees10[tid]'h)) := by
  interval_cases tid
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_91 wit_10_91 plan_10_91_valid bound_10_91
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_92 wit_10_92 plan_10_92_valid bound_10_92
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_93 wit_10_93 plan_10_93_valid bound_10_93
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_94 wit_10_94 plan_10_94_valid bound_10_94
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_95 wit_10_95 plan_10_95_valid bound_10_95
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_96 wit_10_96 plan_10_96_valid bound_10_96
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_97 wit_10_97 plan_10_97_valid bound_10_97
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_98 wit_10_98 plan_10_98_valid bound_10_98
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_99 wit_10_99 plan_10_99_valid bound_10_99
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_100 wit_10_100 plan_10_100_valid bound_10_100
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_101 wit_10_101 plan_10_101_valid bound_10_101
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_102 wit_10_102 plan_10_102_valid bound_10_102
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_103 wit_10_103 plan_10_103_valid bound_10_103
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_104 wit_10_104 plan_10_104_valid bound_10_104
  · exact antimagicCount_ge_of_evalPlan' 10 9 10893 rfl _ plan_10_105 wit_10_105 plan_10_105_valid bound_10_105

theorem canonTrees10_gt_path (tid : ℕ) (h1 : 1 ≤ tid) (h : tid < canonTrees10.length) :
    antimagicCount (pathGraph 10) < antimagicCount (simpleGraphOfPairs 10 (canonTrees10[tid]'h)) := by
  rw [antimagicCount_pathGraph_10]
  have hhi : tid ≤ 105 := by rw [canonTrees10_length] at h; omega
  have hge : 10893 ≤ antimagicCount (simpleGraphOfPairs 10 (canonTrees10[tid]'h)) := by
    by_cases c1 : tid ≤ 15
    · exact canonTrees10_gt_path_1 tid h1 c1 h
    · by_cases c2 : tid ≤ 30
      · exact canonTrees10_gt_path_2 tid (by omega) c2 h
      · by_cases c3 : tid ≤ 45
        · exact canonTrees10_gt_path_3 tid (by omega) c3 h
        · by_cases c4 : tid ≤ 60
          · exact canonTrees10_gt_path_4 tid (by omega) c4 h
          · by_cases c5 : tid ≤ 75
            · exact canonTrees10_gt_path_5 tid (by omega) c5 h
            · by_cases c6 : tid ≤ 90
              · exact canonTrees10_gt_path_6 tid (by omega) c6 h
              · exact canonTrees10_gt_path_7 tid (by omega) hhi h
  omega

end CanonStrictBounds

section PathUniqueMin

/-- Generic `Fin n` reduction for path unique minimality from a complete canonical catalog. -/
theorem path_unique_min_of_catalog (n : ℕ) (canons : List (List (ℕ × ℕ)))
    (h0 : 0 < canons.length)
    (hiso0 : simpleGraphOfPairs n (canons[0]'h0) ≃g pathGraph n)
    (hcat : ∀ (T : SimpleGraph (Fin n)) [DecidableRel T.Adj], T.IsTree →
      ∃ tid, ∃ h : tid < canons.length, Nonempty (T ≃g simpleGraphOfPairs n (canons[tid]'h)))
    (hgt : ∀ tid, 1 ≤ tid → ∀ h : tid < canons.length,
      antimagicCount (pathGraph n) < antimagicCount (simpleGraphOfPairs n (canons[tid]'h)))
    (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (hT : T.IsTree) :
    antimagicCount (pathGraph n) ≤ antimagicCount T ∧
      (antimagicCount T = antimagicCount (pathGraph n) ↔ Nonempty (T ≃g pathGraph n)) := by
  obtain ⟨tid, htid, ⟨φ⟩⟩ := hcat T hT
  have hcount : antimagicCount T = antimagicCount (simpleGraphOfPairs n (canons[tid]'htid)) :=
    antimagicCount_congr φ
  by_cases hzero : tid = 0
  · subst hzero
    have hφp : T ≃g pathGraph n := φ.trans hiso0
    have heq : antimagicCount T = antimagicCount (pathGraph n) := antimagicCount_congr hφp
    exact ⟨le_of_eq heq.symm, ⟨fun _ => ⟨hφp⟩, fun _ => heq⟩⟩
  · have hlt : antimagicCount (pathGraph n) < antimagicCount T := by
      rw [hcount]
      exact hgt tid (by omega) htid
    refine ⟨le_of_lt hlt, ⟨fun heq => by omega, ?_⟩⟩
    rintro ⟨ψ⟩
    have heq : antimagicCount T = antimagicCount (pathGraph n) := antimagicCount_congr ψ
    omega

/-- Transport a graph `T : SimpleGraph V` along `e : V ≃ Fin n` to `SimpleGraph (Fin n)`. -/
def transportGraphFin {V : Type*} {n : ℕ} (e : V ≃ Fin n) (T : SimpleGraph V) :
    SimpleGraph (Fin n) where
  Adj u v := T.Adj (e.symm u) (e.symm v)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => T.loopless.irrefl _ h⟩

instance instDecidableRelTransportGraphFin {V : Type*} {n : ℕ} (e : V ≃ Fin n)
    (T : SimpleGraph V) [DecidableRel T.Adj] :
    DecidableRel (transportGraphFin e T).Adj := fun u v =>
  inferInstanceAs (Decidable (T.Adj (e.symm u) (e.symm v)))

def isoTransportGraphFin {V : Type*} {n : ℕ} (e : V ≃ Fin n) (T : SimpleGraph V) :
    T ≃g transportGraphFin e T where
  toEquiv := e
  map_rel_iff' := fun {u v} => by
    change T.Adj (e.symm (e u)) (e.symm (e v)) ↔ T.Adj u v
    simp

/-- **Proposition `prop:census` (a) (Pure-Kernel Path Unique Minimality, `4 ≤ n ≤ 10`):**
For every finite tree `T` on `4 ≤ |V| ≤ 10` vertices,
`A(P_{|V|}) ≤ A(T)`, with equality if and only if `T` is isomorphic to the path `P_{|V|}`. -/
theorem prop_census_a_path_unique_min {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj]
    (hT : T.IsTree) (hlo : 4 ≤ Fintype.card V) (hhi : Fintype.card V ≤ 10) :
    antimagicCount (pathGraph (Fintype.card V)) ≤ antimagicCount T ∧
      (antimagicCount T = antimagicCount (pathGraph (Fintype.card V)) ↔
        Nonempty (T ≃g pathGraph (Fintype.card V))) := by
  have hdispatch : ∀ (n : ℕ) (hn4 : 4 ≤ n) (hn10 : n ≤ 10)
      (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.IsTree →
      antimagicCount (pathGraph n) ≤ antimagicCount G ∧
        (antimagicCount G = antimagicCount (pathGraph n) ↔ Nonempty (G ≃g pathGraph n)) := by
    intro n hn4 hn10 G _ hG
    interval_cases n
    · exact path_unique_min_of_catalog 4 canonTrees4 (by decide) canonTrees4_zero_iso_path
        tree_fin4_iso_canon canonTrees4_gt_path G hG
    · exact path_unique_min_of_catalog 5 canonTrees5 (by decide) canonTrees5_zero_iso_path
        tree_fin5_iso_canon canonTrees5_gt_path G hG
    · exact path_unique_min_of_catalog 6 canonTrees6 (by decide) canonTrees6_zero_iso_path
        tree_fin6_iso_canon canonTrees6_gt_path G hG
    · exact path_unique_min_of_catalog 7 canonTrees7 (by decide) canonTrees7_zero_iso_path
        tree_fin7_iso_canon canonTrees7_gt_path G hG
    · exact path_unique_min_of_catalog 8 canonTrees8 (by decide) canonTrees8_zero_iso_path
        tree_fin8_iso_canon canonTrees8_gt_path G hG
    · exact path_unique_min_of_catalog 9 canonTrees9 (by decide) canonTrees9_zero_iso_path
        tree_fin9_iso_canon canonTrees9_gt_path G hG
    · exact path_unique_min_of_catalog 10 canonTrees10 (by decide) canonTrees10_zero_iso_path
        tree_fin10_iso_canon canonTrees10_gt_path G hG
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G := transportGraphFin e T
  have hφ : T ≃g G := isoTransportGraphFin e T
  have hG : G.IsTree := (iso_isTree hφ).mp hT
  rcases hdispatch (Fintype.card V) hlo hhi G hG with ⟨hle, hiff⟩
  rw [antimagicCount_congr hφ]
  refine ⟨hle, hiff.trans ⟨?_, ?_⟩⟩
  · rintro ⟨ψ⟩; exact ⟨hφ.trans ψ⟩
  · rintro ⟨ψ⟩; exact ⟨hφ.symm.trans ψ⟩

/-- **Proposition `prop:census` (Full Pure-Kernel Extremal Trees Theorem, `4 ≤ n ≤ 10`):**
Among all finite trees `T` on `4 ≤ |V| ≤ 10` vertices:
(a) `A(P_{|V|}) ≤ A(T)` with equality iff `T ≃g P_{|V|}` (path uniquely minimizes `A(T)`);
(b) `A(T) ≤ (|V| - 1)!` with equality iff `T ≃g K_{1, |V| - 1}` (star uniquely maximizes `A(T)`). -/
theorem prop_census_extremal_trees {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj]
    (hT : T.IsTree) (hlo : 4 ≤ Fintype.card V) (hhi : Fintype.card V ≤ 10) :
    (antimagicCount (pathGraph (Fintype.card V)) ≤ antimagicCount T ∧
      (antimagicCount T = antimagicCount (pathGraph (Fintype.card V)) ↔
        Nonempty (T ≃g pathGraph (Fintype.card V)))) ∧
    (antimagicCount T ≤ Nat.factorial (Fintype.card V - 1) ∧
      (antimagicCount T = Nat.factorial (Fintype.card V - 1) ↔
        Nonempty (T ≃g starGraph (Fintype.card V - 1)))) := by
  have hm : T.edgeFinset.card = Fintype.card V - 1 := by
    have := hT.card_edgeFinset; omega
  refine ⟨prop_census_a_path_unique_min T hT hlo hhi, ?_, star_unique_all_antimagic_le_10 hT hlo hhi⟩
  rw [← hm]
  exact antimagicCount_le_factorial T

end PathUniqueMin

end HartsfieldAntimagic
