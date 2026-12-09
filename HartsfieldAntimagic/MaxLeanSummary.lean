/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import HartsfieldAntimagic.FamilyStructure
public import HartsfieldAntimagic.PathCounts
public import HartsfieldAntimagic.SmallGraphCensus
public import HartsfieldAntimagic.TreeCensus

/-!
# Max-Lean Pure-Kernel Summary Umbrella for `HartsfieldAntimagic`

Combines the multi-part theorems of the 5 newly formalized pure-kernel claims
into single 1-to-1 claim declarations for Draft 2 (`trust-boundary.json`) and
Palomar packaging (`Challenge.lean` / `Solution.lean`), leaving every existing
SHA-pinned module untouched.
-/

@[expose] public section

namespace HartsfieldAntimagic

/-- **Proposition `prop:small` (Full Pure-Kernel Paths & Connected Graphs on `3 ≤ n ≤ 6`):**
(a) `A(P_n) = 2, 6, 16, 92, 352, 1910, 10892` for `n = 4, ..., 10`;
(b) Every finite connected graph `G` on `3 ≤ |V| ≤ 6` vertices is antimagic with `A(G) ≥ 2`. -/
theorem prop_small_paths_and_graphs.{u} :
    (antimagicCount (pathGraph 4) = 2 ∧
      antimagicCount (pathGraph 5) = 6 ∧
      antimagicCount (pathGraph 6) = 16 ∧
      antimagicCount (pathGraph 7) = 92 ∧
      antimagicCount (pathGraph 8) = 352 ∧
      antimagicCount (pathGraph 9) = 1910 ∧
      antimagicCount (pathGraph 10) = 10892) ∧
    (∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      3 ≤ Fintype.card V → Fintype.card V ≤ 6 → G.Connected →
        IsAntimagic G ∧ 2 ≤ antimagicCount G) :=
  ⟨prop_small_a_path_counts, fun G _ hlo hhi hconn => prop_small_b_connected_le_6 G hlo hhi hconn⟩

/-- **Proposition `prop:zero` (Full Pure-Kernel Zero-Modulus Identification and `T_k'`):**
For every `k ≥ 1`, `x_{3k}` is the unique vertex of `T_k` whose lifted vertex sum is divisible
by `6k + 15`, and `T_k'` (`T_k` with a pendant leaf at `x_{3k}`) is an antimagic tree with
`6k + 16` vertices. -/
theorem graftedHoleJump_zero_mod_and_ext_antimagic (k : ℕ) (hk : 1 ≤ k)
    [Fintype (graftedHoleJumpTree k).edgeSet]
    [Fintype (graftedHoleJumpExtTree k).edgeSet] :
    (∀ v : GraftedHoleJumpVert k,
      (6 * k + 15) ∣ vertexSum (graftedHoleJumpTree k) (graftedHoleJumpLiftLabeling k) v ↔
        v = graftedHoleJumpZeroVertex k) ∧
    ((graftedHoleJumpExtTree k).IsTree ∧
      Fintype.card (Option (GraftedHoleJumpVert k)) = 6 * k + 16 ∧
      IsAntimagic (graftedHoleJumpExtTree k)) :=
  ⟨graftedHoleJump_zero_mod_unique k hk, graftedHoleJumpExtTree_isAntimagic k hk⟩

/-- **Proposition `prop:outside` (Full Pure-Kernel Structural Invariants of `T_k` and `T_k'`):** -/
theorem graftedHoleJump_both_invariants (k : ℕ) (hk : 1 ≤ k) :
    ((∀ v, (graftedHoleJumpTree k).degree v ≤ 3) ∧
      (∃ v, (graftedHoleJumpTree k).degree v = 3) ∧
      (Finset.univ.filter fun v => (graftedHoleJumpTree k).degree v = 2).card = 6 * k + 1 ∧
      (Finset.univ.filter fun v => (graftedHoleJumpTree k).degree v = 3).card = 6 ∧
      (Finset.univ.filter fun v => (graftedHoleJumpTree k).degree v = 1).card = 8 ∧
      (∃ u v, (graftedHoleJumpTree k).Adj u v ∧
        (graftedHoleJumpTree k).degree u = 2 ∧ (graftedHoleJumpTree k).degree v = 2) ∧
      (∃ u v, (graftedHoleJumpTree k).Adj u v ∧
        (graftedHoleJumpTree k).degree u = 3 ∧ (graftedHoleJumpTree k).degree v = 3) ∧
      (((graftedHoleJumpTree k).induce {v | Even ((graftedHoleJumpTree k).degree v)}).IsAcyclic ∧
        ∃ c1 c2 c3 :
          ((graftedHoleJumpTree k).induce {v | Even ((graftedHoleJumpTree k).degree v)}).ConnectedComponent,
          c1 ≠ c2 ∧ c1 ≠ c3 ∧ c2 ≠ c3) ∧
      ((graftedHoleJumpTree k).degree (Sum.inl (Sum.inl ⟨0, by omega⟩)) = 3 ∧
        ∀ w, (graftedHoleJumpTree k).Adj (Sum.inl (Sum.inl ⟨0, by omega⟩)) w →
          (graftedHoleJumpTree k).degree w ≠ 1) ∧
      (¬∃ (u v : GraftedHoleJumpVert k) (p : (graftedHoleJumpTree k).Walk u v),
        p.IsPath ∧ ∀ w, (graftedHoleJumpTree k).degree w = 3 → w ∈ p.support) ∧
      ((graftedHoleJumpTree k).ediam = ((6 * k + 5 : ℕ) : ℕ∞) ∧
        (graftedHoleJumpTree k).diam = 6 * k + 5)) ∧
    ((∀ v, (graftedHoleJumpExtTree k).degree v ≤ 3) ∧
      (∃ v, (graftedHoleJumpExtTree k).degree v = 3) ∧
      (Finset.univ.filter fun v => (graftedHoleJumpExtTree k).degree v = 2).card = 6 * k ∧
      (Finset.univ.filter fun v => (graftedHoleJumpExtTree k).degree v = 3).card = 7 ∧
      (Finset.univ.filter fun v => (graftedHoleJumpExtTree k).degree v = 1).card = 9 ∧
      (∃ u v, (graftedHoleJumpExtTree k).Adj u v ∧
        (graftedHoleJumpExtTree k).degree u = 2 ∧ (graftedHoleJumpExtTree k).degree v = 2) ∧
      (∃ u v, (graftedHoleJumpExtTree k).Adj u v ∧
        (graftedHoleJumpExtTree k).degree u = 3 ∧ (graftedHoleJumpExtTree k).degree v = 3) ∧
      (((graftedHoleJumpExtTree k).induce {v | Even ((graftedHoleJumpExtTree k).degree v)}).IsAcyclic ∧
        ∃ c1 c2 c3 :
          ((graftedHoleJumpExtTree k).induce {v | Even ((graftedHoleJumpExtTree k).degree v)}).ConnectedComponent,
          c1 ≠ c2 ∧ c1 ≠ c3 ∧ c2 ≠ c3) ∧
      ((graftedHoleJumpExtTree k).degree (some (Sum.inl (Sum.inl ⟨0, by omega⟩))) = 3 ∧
        ∀ w, (graftedHoleJumpExtTree k).Adj (some (Sum.inl (Sum.inl ⟨0, by omega⟩))) w →
          (graftedHoleJumpExtTree k).degree w ≠ 1) ∧
      (¬∃ (u v : Option (GraftedHoleJumpVert k)) (p : (graftedHoleJumpExtTree k).Walk u v),
        p.IsPath ∧ ∀ w, (graftedHoleJumpExtTree k).degree w = 3 → w ∈ p.support) ∧
      ((graftedHoleJumpExtTree k).ediam = ((6 * k + 5 : ℕ) : ℕ∞) ∧
        (graftedHoleJumpExtTree k).diam = 6 * k + 5)) :=
  ⟨graftedHoleJumpTree_invariants k hk, graftedHoleJumpExtTree_invariants k hk⟩

/-- **Corollary `cor:outside` (Full Pure-Kernel Exclusion of `T_k` and `T_k'` from All 10 Prior Tree Classes):** -/
theorem graftedHoleJump_both_outside_all_classes (k : ℕ) (hk : 1 ≤ k) :
    (¬ClassAtMostOneDeg2 (graftedHoleJumpTree k) ∧
      ¬ClassRootedMinTwoChildren (graftedHoleJumpTree k) ∧
      ¬ClassLiangWongZhu (graftedHoleJumpTree k) ∧
      ¬ClassEvenDegInducesPath (graftedHoleJumpTree k) ∧
      ¬ClassMengOddAtMostTwoDeg2 (graftedHoleJumpTree k) ∧
      ¬ClassKuoLiLiuUniformSubdiv (graftedHoleJumpTree k) ∧
      ¬ClassBranchOnOnePath (graftedHoleJumpTree k) ∧
      ¬ClassMoraTeyPendant (graftedHoleJumpTree k) ∧
      ¬ClassMuthukkumarRajendran (graftedHoleJumpTree k) ∧
      ¬ClassDiameterFourOrFive (graftedHoleJumpTree k) ∧
      ¬ClassCompleteMaryTree (graftedHoleJumpTree k)) ∧
    (¬ClassAtMostOneDeg2 (graftedHoleJumpExtTree k) ∧
      ¬ClassRootedMinTwoChildren (graftedHoleJumpExtTree k) ∧
      ¬ClassLiangWongZhu (graftedHoleJumpExtTree k) ∧
      ¬ClassEvenDegInducesPath (graftedHoleJumpExtTree k) ∧
      ¬ClassMengOddAtMostTwoDeg2 (graftedHoleJumpExtTree k) ∧
      ¬ClassKuoLiLiuUniformSubdiv (graftedHoleJumpExtTree k) ∧
      ¬ClassBranchOnOnePath (graftedHoleJumpExtTree k) ∧
      ¬ClassMoraTeyPendant (graftedHoleJumpExtTree k) ∧
      ¬ClassMuthukkumarRajendran (graftedHoleJumpExtTree k) ∧
      ¬ClassDiameterFourOrFive (graftedHoleJumpExtTree k) ∧
      ¬ClassCompleteMaryTree (graftedHoleJumpExtTree k)) :=
  ⟨graftedHoleJumpTree_outside_all_classes k hk, graftedHoleJumpExtTree_outside_all_classes k hk⟩

/-- Polymorphic `DecidableRel` wrapper for `graftedHoleJump_both_invariants` (independent of
which `DecidableRel` instance is provided, since `DecidableRel` is a `Subsingleton`). -/
theorem graftedHoleJump_invariants_all (k : ℕ) (hk : 1 ≤ k)
    [DecidableRel (graftedHoleJumpTree k).Adj] [DecidableRel (graftedHoleJumpExtTree k).Adj] :
    ((∀ v, (graftedHoleJumpTree k).degree v ≤ 3) ∧
      (∃ v, (graftedHoleJumpTree k).degree v = 3) ∧
      (Finset.univ.filter fun v => (graftedHoleJumpTree k).degree v = 2).card = 6 * k + 1 ∧
      (Finset.univ.filter fun v => (graftedHoleJumpTree k).degree v = 3).card = 6 ∧
      (Finset.univ.filter fun v => (graftedHoleJumpTree k).degree v = 1).card = 8 ∧
      (∃ u v, (graftedHoleJumpTree k).Adj u v ∧
        (graftedHoleJumpTree k).degree u = 2 ∧ (graftedHoleJumpTree k).degree v = 2) ∧
      (∃ u v, (graftedHoleJumpTree k).Adj u v ∧
        (graftedHoleJumpTree k).degree u = 3 ∧ (graftedHoleJumpTree k).degree v = 3) ∧
      (((graftedHoleJumpTree k).induce {v | Even ((graftedHoleJumpTree k).degree v)}).IsAcyclic ∧
        ∃ c1 c2 c3 :
          ((graftedHoleJumpTree k).induce {v | Even ((graftedHoleJumpTree k).degree v)}).ConnectedComponent,
          c1 ≠ c2 ∧ c1 ≠ c3 ∧ c2 ≠ c3) ∧
      ((graftedHoleJumpTree k).degree (Sum.inl (Sum.inl ⟨0, Nat.zero_lt_succ (6 * k)⟩)) = 3 ∧
        ∀ w, (graftedHoleJumpTree k).Adj (Sum.inl (Sum.inl ⟨0, Nat.zero_lt_succ (6 * k)⟩)) w →
          (graftedHoleJumpTree k).degree w ≠ 1) ∧
      (¬∃ (u v : GraftedHoleJumpVert k) (p : (graftedHoleJumpTree k).Walk u v),
        p.IsPath ∧ ∀ w, (graftedHoleJumpTree k).degree w = 3 → w ∈ p.support) ∧
      ((graftedHoleJumpTree k).ediam = ((6 * k + 5 : ℕ) : ℕ∞) ∧
        (graftedHoleJumpTree k).diam = 6 * k + 5)) ∧
    ((∀ v, (graftedHoleJumpExtTree k).degree v ≤ 3) ∧
      (∃ v, (graftedHoleJumpExtTree k).degree v = 3) ∧
      (Finset.univ.filter fun v => (graftedHoleJumpExtTree k).degree v = 2).card = 6 * k ∧
      (Finset.univ.filter fun v => (graftedHoleJumpExtTree k).degree v = 3).card = 7 ∧
      (Finset.univ.filter fun v => (graftedHoleJumpExtTree k).degree v = 1).card = 9 ∧
      (∃ u v, (graftedHoleJumpExtTree k).Adj u v ∧
        (graftedHoleJumpExtTree k).degree u = 2 ∧ (graftedHoleJumpExtTree k).degree v = 2) ∧
      (∃ u v, (graftedHoleJumpExtTree k).Adj u v ∧
        (graftedHoleJumpExtTree k).degree u = 3 ∧ (graftedHoleJumpExtTree k).degree v = 3) ∧
      (((graftedHoleJumpExtTree k).induce {v | Even ((graftedHoleJumpExtTree k).degree v)}).IsAcyclic ∧
        ∃ c1 c2 c3 :
          ((graftedHoleJumpExtTree k).induce {v | Even ((graftedHoleJumpExtTree k).degree v)}).ConnectedComponent,
          c1 ≠ c2 ∧ c1 ≠ c3 ∧ c2 ≠ c3) ∧
      ((graftedHoleJumpExtTree k).degree (some (Sum.inl (Sum.inl ⟨0, Nat.zero_lt_succ (6 * k)⟩))) = 3 ∧
        ∀ w, (graftedHoleJumpExtTree k).Adj (some (Sum.inl (Sum.inl ⟨0, Nat.zero_lt_succ (6 * k)⟩))) w →
          (graftedHoleJumpExtTree k).degree w ≠ 1) ∧
      (¬∃ (u v : Option (GraftedHoleJumpVert k)) (p : (graftedHoleJumpExtTree k).Walk u v),
        p.IsPath ∧ ∀ w, (graftedHoleJumpExtTree k).degree w = 3 → w ∈ p.support) ∧
      ((graftedHoleJumpExtTree k).ediam = ((6 * k + 5 : ℕ) : ℕ∞) ∧
        (graftedHoleJumpExtTree k).diam = 6 * k + 5)) := by
  rename_i d1 d2
  have hd1 : d1 = instDecidableRelGraftedHoleJumpTree k := Subsingleton.elim _ _
  have hd2 : d2 = instDecidableRelGraftedHoleJumpExtTree k := Subsingleton.elim _ _
  subst hd1; subst hd2
  exact graftedHoleJump_both_invariants k hk

/-- Polymorphic `DecidableRel` wrapper for `graftedHoleJump_both_outside_all_classes`. -/
theorem graftedHoleJump_outside_all_classes_all (k : ℕ) (hk : 1 ≤ k)
    [DecidableRel (graftedHoleJumpTree k).Adj] [DecidableRel (graftedHoleJumpExtTree k).Adj] :
    (¬ClassAtMostOneDeg2 (graftedHoleJumpTree k) ∧
      ¬ClassRootedMinTwoChildren (graftedHoleJumpTree k) ∧
      ¬ClassLiangWongZhu (graftedHoleJumpTree k) ∧
      ¬ClassEvenDegInducesPath (graftedHoleJumpTree k) ∧
      ¬ClassMengOddAtMostTwoDeg2 (graftedHoleJumpTree k) ∧
      ¬ClassKuoLiLiuUniformSubdiv (graftedHoleJumpTree k) ∧
      ¬ClassBranchOnOnePath (graftedHoleJumpTree k) ∧
      ¬ClassMoraTeyPendant (graftedHoleJumpTree k) ∧
      ¬ClassMuthukkumarRajendran (graftedHoleJumpTree k) ∧
      ¬ClassDiameterFourOrFive (graftedHoleJumpTree k) ∧
      ¬ClassCompleteMaryTree (graftedHoleJumpTree k)) ∧
    (¬ClassAtMostOneDeg2 (graftedHoleJumpExtTree k) ∧
      ¬ClassRootedMinTwoChildren (graftedHoleJumpExtTree k) ∧
      ¬ClassLiangWongZhu (graftedHoleJumpExtTree k) ∧
      ¬ClassEvenDegInducesPath (graftedHoleJumpExtTree k) ∧
      ¬ClassMengOddAtMostTwoDeg2 (graftedHoleJumpExtTree k) ∧
      ¬ClassKuoLiLiuUniformSubdiv (graftedHoleJumpExtTree k) ∧
      ¬ClassBranchOnOnePath (graftedHoleJumpExtTree k) ∧
      ¬ClassMoraTeyPendant (graftedHoleJumpExtTree k) ∧
      ¬ClassMuthukkumarRajendran (graftedHoleJumpExtTree k) ∧
      ¬ClassDiameterFourOrFive (graftedHoleJumpExtTree k) ∧
      ¬ClassCompleteMaryTree (graftedHoleJumpExtTree k)) := by
  rename_i d1 d2
  have hd1 : d1 = instDecidableRelGraftedHoleJumpTree k := Subsingleton.elim _ _
  have hd2 : d2 = instDecidableRelGraftedHoleJumpExtTree k := Subsingleton.elim _ _
  subst hd1; subst hd2
  exact graftedHoleJump_both_outside_all_classes k hk

end HartsfieldAntimagic
