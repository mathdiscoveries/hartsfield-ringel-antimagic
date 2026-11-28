/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import HartsfieldAntimagic

/-!
# Hartsfield–Ringel Antimagic Labelings — Palomar Solution Module

Re-exports and discharges all 25 compared theorems from `Challenge.lean` using the
pure-kernel `HartsfieldAntimagic` library (zero `sorry`, zero `native_decide`, standard
axioms `propext`, `Classical.choice`, and `Quot.sound` only).
-/

@[expose] public section

namespace HartsfieldAntimagic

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
