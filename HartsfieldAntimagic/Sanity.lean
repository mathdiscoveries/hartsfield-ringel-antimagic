/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Solution
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Executable Sanity Tests and Hypothesis-Satisfiability Witnesses for `HartsfieldAntimagic`

Positive and negative executable checks on the core definitions of `Challenge.lean`
(including `signedShell`, `signedInterval`, `pathGraph`, `cycleGraph`, `starGraph`,
`hefetzDegreeGap`, `boxMonomial`, `vertexSum`, `IsAntimagicLabeling`,
`IsModAntimagicLabeling`, `IsAntimagic`, `IsEdgeTransitive`, `ClassAtMostOneDeg2`),
plus kernel-verified hypothesis-satisfiability witnesses for all 29 universally
quantified compared theorems in `Challenge.lean`.
-/

@[expose] public section

open Finset MvPolynomial

namespace HartsfieldAntimagic.Sanity

/-! ## Helper Definitions and Basic Graph Witnesses -/

/-- Explicit edge labeling of `P_3` assigning `1` to `{0, 1}` and `2` to `{1, 2}`. -/
def sanityPath3Label : EdgeLabeling (pathGraph 3) :=
  fun e => if (e : Sym2 (Fin 3)) = s((0 : Fin 3), 1) then 1 else 2

/-- Constant all-1 edge labeling of `P_3` (negative witness). -/
def sanityPath3ConstLabel : EdgeLabeling (pathGraph 3) :=
  fun _ => 1

/-- Explicit enumeration of the 3 edges of `K_3 = (⊤ : SimpleGraph (Fin 3))`. -/
def sanityK3Edge (i : Fin 3) : (⊤ : SimpleGraph (Fin 3)).edgeSet :=
  match i with
  | ⟨0, _⟩ => ⟨s((0 : Fin 3), 1), by decide⟩
  | ⟨1, _⟩ => ⟨s((1 : Fin 3), 2), by decide⟩
  | ⟨2, _⟩ => ⟨s((0 : Fin 3), 2), by decide⟩

/-- Inverse map from `K_3` edges to `Fin 3`. -/
def sanityK3EdgeInv (e : (⊤ : SimpleGraph (Fin 3)).edgeSet) : Fin 3 :=
  if (e : Sym2 (Fin 3)) = s((0 : Fin 3), 1) then 0
  else if (e : Sym2 (Fin 3)) = s((1 : Fin 3), 2) then 1
  else 2

/-- Equivalence `Fin 3 ≃ (⊤ : SimpleGraph (Fin 3)).edgeSet`. -/
def sanityK3EdgeEquiv : Fin 3 ≃ (⊤ : SimpleGraph (Fin 3)).edgeSet where
  toFun := sanityK3Edge
  invFun := sanityK3EdgeInv
  left_inv i := by fin_cases i <;> decide
  right_inv e := by
    rcases e with ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ u v =>
      fin_cases u <;> fin_cases v
      all_goals first
        | exact absurd hs (by decide)
        | (apply Subtype.ext; dsimp [sanityK3Edge, sanityK3EdgeInv]; try decide)

/-- Explicit enumeration of the 4 edges of `C_4 = cycleGraph 4`. -/
def sanityC4Edge (i : Fin 4) : (cycleGraph 4).edgeSet :=
  match i with
  | ⟨0, _⟩ => ⟨s((0 : Fin 4), 1), by decide⟩
  | ⟨1, _⟩ => ⟨s((1 : Fin 4), 2), by decide⟩
  | ⟨2, _⟩ => ⟨s((2 : Fin 4), 3), by decide⟩
  | ⟨3, _⟩ => ⟨s((3 : Fin 4), 0), by decide⟩

/-- Inverse map from `C_4` edges to `Fin 4`. -/
def sanityC4EdgeInv (e : (cycleGraph 4).edgeSet) : Fin 4 :=
  if (e : Sym2 (Fin 4)) = s((0 : Fin 4), 1) then 0
  else if (e : Sym2 (Fin 4)) = s((1 : Fin 4), 2) then 1
  else if (e : Sym2 (Fin 4)) = s((2 : Fin 4), 3) then 2
  else 3

/-- Equivalence `Fin (2 * 2) ≃ (cycleGraph (2 * 2)).edgeSet`. -/
def sanityC4EdgeEquiv : Fin (2 * 2) ≃ (cycleGraph (2 * 2)).edgeSet where
  toFun := sanityC4Edge
  invFun := sanityC4EdgeInv
  left_inv i := by fin_cases i <;> decide
  right_inv e := by
    rcases e with ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ u v =>
      fin_cases u <;> fin_cases v
      all_goals first
        | exact absurd hs (by decide)
        | (apply Subtype.ext; dsimp [sanityC4Edge, sanityC4EdgeInv]; try decide)

/-- `starGraph m` is a tree for every `m : ℕ`. -/
theorem sanity_starGraph_isTree (m : ℕ) : (starGraph m).IsTree := by
  constructor
  · refine ⟨fun u v => ?_⟩
    by_cases hu : u.1 = 0
    · by_cases hv : v.1 = 0
      · have heq : u = v := Fin.ext (hu.trans hv.symm)
        subst heq
        exact ⟨.nil⟩
      · exact ⟨.cons (Or.inl ⟨hu, hv⟩) .nil⟩
    · by_cases hv : v.1 = 0
      · exact ⟨.cons (Or.inr ⟨hv, hu⟩) .nil⟩
      · exact ⟨.cons (v := (0 : Fin (m + 1))) (Or.inr ⟨rfl, hu⟩) (.cons (Or.inl ⟨rfl, hv⟩) .nil)⟩
  · intro v p hp
    match p with
    | .nil => exact hp.ne_nil rfl
    | .cons _ .nil =>
      have h3 := hp.three_le_length
      simp at h3
    | .cons _ (.cons _ .nil) =>
      have h3 := hp.three_le_length
      simp at h3
    | .cons (v := a) h1 (.cons (v := b) h2 (.cons (v := c) h3 q)) =>
      have hnd := hp.support_nodup
      simp only [SimpleGraph.Walk.support_cons, List.tail_cons] at hnd
      by_cases hv : v.1 = 0
      · have ha : a.1 ≠ 0 := by rcases h1 with ⟨_, h⟩ | ⟨_, h⟩ <;> [exact h; exact absurd hv h]
        have hb : b.1 = 0 := by rcases h2 with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact absurd h ha; exact h]
        have hbv : b = v := Fin.ext (hb.trans hv.symm)
        rw [hbv] at hnd
        have hnd2 := (List.nodup_cons.mp hnd).2
        exact (List.nodup_cons.mp hnd2).1 (SimpleGraph.Walk.end_mem_support q)
      · have ha : a.1 = 0 := by rcases h1 with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact absurd h hv; exact h]
        have hb : b.1 ≠ 0 := by rcases h2 with ⟨_, h⟩ | ⟨_, h⟩ <;> [exact h; exact absurd ha h]
        have hc : c.1 = 0 := by rcases h3 with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact absurd h hb; exact h]
        have hca : c = a := Fin.ext (hc.trans ha.symm)
        exact (List.nodup_cons.mp hnd).1
          (List.mem_cons_of_mem _ (hca ▸ SimpleGraph.Walk.start_mem_support q))

/-- `pathGraph 3` is connected. -/
theorem sanity_pathGraph3_connected : (pathGraph 3).Connected := by
  refine ⟨fun u v => ?_⟩
  have h01 : (pathGraph 3).Adj 0 1 := by decide
  have h12 : (pathGraph 3).Adj 1 2 := by decide
  fin_cases u <;> fin_cases v
  · exact ⟨.nil⟩
  · exact ⟨.cons h01 .nil⟩
  · exact ⟨.cons h01 (.cons h12 .nil)⟩
  · exact ⟨.cons h01.symm .nil⟩
  · exact ⟨.nil⟩
  · exact ⟨.cons h12 .nil⟩
  · exact ⟨.cons h12.symm (.cons h01.symm .nil)⟩
  · exact ⟨.cons h12.symm .nil⟩
  · exact ⟨.nil⟩

/-- `⊤ : SimpleGraph (Fin 2)` is edge-transitive (unique edge). -/
theorem sanity_k2_edgeTransitive : IsEdgeTransitive (⊤ : SimpleGraph (Fin 2)) := by
  intro e₁ e₂
  refine ⟨SimpleGraph.Iso.refl, ?_⟩
  rcases e₁ with ⟨s1, h1⟩
  rcases e₂ with ⟨s2, h2⟩
  induction s1 using Sym2.ind with
  | _ a b =>
    induction s2 using Sym2.ind with
    | _ c d =>
      fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d
      all_goals first
        | exact absurd h1 (by decide)
        | exact absurd h2 (by decide)
        | (dsimp; decide)

/-! ## Positive Sanity Tests -/

theorem sanity_pos_signedShell_mem : (1 : ℤ) ∈ signedShell 2 ∧ (-2 : ℤ) ∈ signedShell 2 := by
  decide

theorem sanity_pos_signedShell_card : (signedShell 2).card = 4 := by
  decide

theorem sanity_pos_signedInterval_mem : (0 : ℤ) ∈ signedInterval 2 ∧ (signedInterval 2).card = 5 := by
  decide

theorem sanity_pos_pathGraph_adj : (pathGraph 3).Adj 0 1 ∧ (pathGraph 3).Adj 1 2 := by
  decide

theorem sanity_pos_cycleGraph_wrap : (cycleGraph 3).Adj 2 0 ∧ (cycleGraph 4).Adj 3 0 := by
  decide

theorem sanity_pos_starGraph_adj : (starGraph 3).Adj 0 1 ∧ (starGraph 3).Adj 0 3 := by
  decide

theorem sanity_pos_hefetzDegreeGap : hefetzDegreeGap 4 3 = 3 ∧ hefetzDegreeGap 3 3 = 0 := by
  decide

theorem sanity_pos_boxMonomial :
    boxMonomial 3 (0 : Fin 3) = 2 ∧ boxMonomial 4 (3 : Fin 4) = 3 := by
  simp [boxMonomial]

theorem sanity_pos_path3_vertexSums :
    vertexSum (pathGraph 3) sanityPath3Label 0 = 1 ∧
    vertexSum (pathGraph 3) sanityPath3Label 1 = 3 ∧
    vertexSum (pathGraph 3) sanityPath3Label 2 = 2 := by
  decide

theorem sanity_pos_path3_bijective :
    IsBijectiveEdgeLabeling (pathGraph 3) sanityPath3Label := by
  refine ⟨?_, ?_, ?_⟩
  · intro e _
    rcases e with ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ u v =>
      fin_cases u <;> fin_cases v
      all_goals first
        | exact absurd hs (by decide)
        | (dsimp [sanityPath3Label]; change _ ∈ Finset.Icc 1 (pathGraph 3).edgeFinset.card; decide)
  · intro e₁ _ e₂ _ heq
    rcases e₁ with ⟨s1, h1⟩
    rcases e₂ with ⟨s2, h2⟩
    induction s1 using Sym2.ind with
    | _ a b =>
      induction s2 using Sym2.ind with
      | _ c d =>
        fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d
        all_goals first
          | exact absurd h1 (by decide)
          | exact absurd h2 (by decide)
          | (dsimp [sanityPath3Label] at heq; exact absurd heq (by decide))
          | (apply Subtype.ext; simp [Sym2.eq_swap])
  · intro y hy
    have hy' : y = 1 ∨ y = 2 := by
      have hc : (pathGraph 3).edgeFinset.card = 2 := by decide
      simp only [Finset.mem_coe, Finset.mem_Icc, hc] at hy
      omega
    rcases hy' with rfl | rfl
    · exact ⟨⟨s((0 : Fin 3), 1), by decide⟩, Set.mem_univ _, by decide⟩
    · exact ⟨⟨s((1 : Fin 3), 2), by decide⟩, Set.mem_univ _, by decide⟩

theorem sanity_pos_path3_isAntimagicLabeling :
    IsAntimagicLabeling (pathGraph 3) sanityPath3Label := by
  refine ⟨sanity_pos_path3_bijective, fun u v h => ?_⟩
  fin_cases u <;> fin_cases v
  all_goals first | rfl | exact absurd h (by decide)

theorem sanity_pos_path3_isModAntimagicLabeling :
    IsModAntimagicLabeling (pathGraph 3) sanityPath3Label := by
  have hcard : (pathGraph 3).edgeFinset.card + 1 = 3 := by decide
  refine ⟨sanity_pos_path3_bijective, ?_, ?_⟩
  · intro u v h
    have h' : (vertexSum (pathGraph 3) sanityPath3Label u : ZMod 3) =
        (vertexSum (pathGraph 3) sanityPath3Label v : ZMod 3) := by
      revert h; rw [hcard]; intro h; exact h
    fin_cases u <;> fin_cases v
    all_goals first | rfl | exact absurd h' (by decide)
  · intro z
    revert z
    rw [hcard]
    intro z
    fin_cases z
    · exact ⟨1, by dsimp; rw [sanity_pos_path3_vertexSums.2.1]; exact ZMod.natCast_self 3⟩
    · exact ⟨0, by dsimp; rw [sanity_pos_path3_vertexSums.1]; exact Nat.cast_one⟩
    · exact ⟨2, by dsimp; rw [sanity_pos_path3_vertexSums.2.2]; exact Nat.cast_ofNat⟩

theorem sanity_pos_classAtMostOneDeg2_path3 : ClassAtMostOneDeg2 (pathGraph 3) := by
  unfold ClassAtMostOneDeg2
  decide

/-! ## Negative Sanity Tests -/

theorem sanity_neg_signedShell_zero : (0 : ℤ) ∉ signedShell 2 ∧ (3 : ℤ) ∉ signedShell 2 := by
  decide

theorem sanity_neg_signedShell_empty : signedShell 0 = ∅ := by
  decide

theorem sanity_neg_pathGraph_nonadj : ¬(pathGraph 3).Adj 0 2 ∧ ¬(pathGraph 3).Adj 1 1 := by
  decide

theorem sanity_neg_cycleGraph_nonadj : ¬(cycleGraph 4).Adj 0 2 ∧ ¬(cycleGraph 1).Adj 0 0 := by
  decide

theorem sanity_neg_starGraph_nonadj : ¬(starGraph 3).Adj 1 2 ∧ ¬(starGraph 3).Adj 0 0 := by
  decide

theorem sanity_neg_hefetzDegreeGap_neg : hefetzDegreeGap 2 3 = -2 ∧ ¬(hefetzDegreeGap 2 1 ≤ 0) := by
  decide

theorem sanity_neg_boxMonomial_one : boxMonomial 1 (0 : Fin 1) = 0 := by
  simp [boxMonomial]

theorem sanity_neg_constLabel_not_antimagic :
    ¬IsAntimagicLabeling (pathGraph 3) sanityPath3ConstLabel := by
  intro h
  have hinj := h.2
  have h02 : vertexSum (pathGraph 3) sanityPath3ConstLabel 0 =
      vertexSum (pathGraph 3) sanityPath3ConstLabel 2 := by decide
  have heq := hinj h02
  exact absurd heq (by decide)

theorem sanity_neg_path2_not_antimagic : ¬IsAntimagic (pathGraph 2) := by
  rintro ⟨f, _, hinj⟩
  have h01 : vertexSum (pathGraph 2) f 0 = vertexSum (pathGraph 2) f 1 := by
    unfold vertexSum
    refine Finset.sum_congr rfl fun e _ => ?_
    rcases e with ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ u v =>
      fin_cases u <;> fin_cases v
      all_goals first | exact absurd hs (by decide) | simp
  exact absurd (hinj h01) (by decide)

theorem sanity_neg_classAtMostOneDeg2_path4 : ¬ClassAtMostOneDeg2 (pathGraph 4) := by
  unfold ClassAtMostOneDeg2
  decide

/-! ## Triangle Box Coefficient Witness (`n = 3`) -/

private theorem sanity_k3_vertexSumPoly_0 :
    vertexSumPoly (⊤ : SimpleGraph (Fin 3)) sanityK3EdgeEquiv 0 = X 0 + X 2 := by
  unfold vertexSumPoly
  rw [Fin.sum_univ_three]
  simp [sanityK3EdgeEquiv, sanityK3Edge]

private theorem sanity_k3_vertexSumPoly_1 :
    vertexSumPoly (⊤ : SimpleGraph (Fin 3)) sanityK3EdgeEquiv 1 = X 0 + X 1 := by
  unfold vertexSumPoly
  rw [Fin.sum_univ_three]
  simp [sanityK3EdgeEquiv, sanityK3Edge]

private theorem sanity_k3_vertexSumPoly_2 :
    vertexSumPoly (⊤ : SimpleGraph (Fin 3)) sanityK3EdgeEquiv 2 = X 1 + X 2 := by
  unfold vertexSumPoly
  rw [Fin.sum_univ_three]
  simp [sanityK3EdgeEquiv, sanityK3Edge]

theorem sanity_pos_vertexDiffPoly :
    vertexDiffPoly (⊤ : SimpleGraph (Fin 3)) sanityK3EdgeEquiv =
      ((X 0 + X 1) - (X 0 + X 2)) * ((X 1 + X 2) - (X 0 + X 2)) *
        ((X 1 + X 2) - (X 0 + X 1)) := by
  have hioi0 : Finset.Ioi (0 : Fin 3) = {1, 2} := by decide
  have hioi1 : Finset.Ioi (1 : Fin 3) = {2} := by decide
  have hioi2 : Finset.Ioi (2 : Fin 3) = ∅ := by decide
  unfold vertexDiffPoly
  rw [Fin.prod_univ_three, hioi0, hioi1, hioi2]
  simp [Finset.prod_singleton,
    sanity_k3_vertexSumPoly_0, sanity_k3_vertexSumPoly_1, sanity_k3_vertexSumPoly_2, mul_assoc]

theorem sanity_pos_hefetzBoxCoeff :
    hefetzBoxCoeff 3 (vertexDiffPoly (⊤ : SimpleGraph (Fin 3)) sanityK3EdgeEquiv) = 6 := by
  have hioi0 : Finset.Ioi (0 : Fin 3) = {1, 2} := by decide
  have hioi1 : Finset.Ioi (1 : Fin 3) = {2} := by decide
  have hioi2 : Finset.Ioi (2 : Fin 3) = ∅ := by decide
  have he : edgeVandermondePoly 3 =
      ((X 1 : MvPolynomial (Fin 3) ℤ) - X 0) * (X 2 - X 0) * (X 2 - X 1) := by
    unfold edgeVandermondePoly
    rw [Fin.prod_univ_three, hioi0, hioi1, hioi2]
    simp [Finset.prod_singleton, mul_assoc]
  have hprod : edgeVandermondePoly 3 *
      vertexDiffPoly (⊤ : SimpleGraph (Fin 3)) sanityK3EdgeEquiv =
      C 6 * (X 0 ^ 2 * X 1 ^ 2 * X 2 ^ 2) +
      (- (X 0 ^ 4 * X 1 ^ 2) + C 2 * (X 0 ^ 3 * X 1 ^ 3) - (X 0 ^ 2 * X 1 ^ 4)
       + C 2 * (X 0 ^ 4 * X 1 * X 2) - C 2 * (X 0 ^ 3 * X 1 ^ 2 * X 2)
       - C 2 * (X 0 ^ 2 * X 1 ^ 3 * X 2) + C 2 * (X 0 * X 1 ^ 4 * X 2)
       - (X 0 ^ 4 * X 2 ^ 2) - C 2 * (X 0 ^ 3 * X 1 * X 2 ^ 2)
       - C 2 * (X 0 * X 1 ^ 3 * X 2 ^ 2) - (X 1 ^ 4 * X 2 ^ 2)
       + C 2 * (X 0 ^ 3 * X 2 ^ 3) - C 2 * (X 0 ^ 2 * X 1 * X 2 ^ 3)
       - C 2 * (X 0 * X 1 ^ 2 * X 2 ^ 3) + C 2 * (X 1 ^ 3 * X 2 ^ 3)
       - (X 0 ^ 2 * X 2 ^ 4) + C 2 * (X 0 * X 1 * X 2 ^ 4) - (X 1 ^ 2 * X 2 ^ 4)) := by
    rw [he, sanity_pos_vertexDiffPoly]
    simp only [map_ofNat]
    ring
  have hterm : ∀ (a b c : ℕ), (a ≠ 2 ∨ b ≠ 2 ∨ c ≠ 2) →
      ((X 0 : MvPolynomial (Fin 3) ℤ) ^ a * X 1 ^ b * X 2 ^ c).coeff (boxMonomial 3) = 0 := by
    intro a b c hne
    have hpow : (X 0 : MvPolynomial (Fin 3) ℤ) ^ a * X 1 ^ b * X 2 ^ c =
        monomial (Finsupp.single (0 : Fin 3) a + Finsupp.single 1 b + Finsupp.single 2 c) 1 := by
      simp [X_pow_eq_monomial, monomial_mul_monomial]
    rw [hpow, coeff_monomial]
    have hneq : Finsupp.single (0 : Fin 3) a + Finsupp.single 1 b + Finsupp.single 2 c ≠
        boxMonomial 3 := by
      intro heq
      have h0 := congrArg (fun f => f (0 : Fin 3)) heq
      have h1 := congrArg (fun f => f (1 : Fin 3)) heq
      have h2 := congrArg (fun f => f (2 : Fin 3)) heq
      simp [boxMonomial] at h0 h1 h2
      rcases hne with ha | hb | hc
      · exact ha h0
      · exact hb h1
      · exact hc h2
    simp [hneq]
  have hmain : ((X 0 : MvPolynomial (Fin 3) ℤ) ^ 2 * X 1 ^ 2 * X 2 ^ 2).coeff (boxMonomial 3) = 1 := by
    have hpow : (X 0 : MvPolynomial (Fin 3) ℤ) ^ 2 * X 1 ^ 2 * X 2 ^ 2 =
        monomial (boxMonomial 3) 1 := by
      have hd : Finsupp.single (0 : Fin 3) 2 + Finsupp.single 1 2 + Finsupp.single 2 2 =
          boxMonomial 3 := by
        ext i; fin_cases i <;> simp [boxMonomial]
      rw [← hd]
      simp [X_pow_eq_monomial, monomial_mul_monomial]
    rw [hpow, coeff_monomial]
    simp
  unfold hefetzBoxCoeff
  rw [hprod]
  have hadd : ∀ (p q : MvPolynomial (Fin 3) ℤ) (d : Fin 3 →₀ ℕ),
      (p + q).coeff d = p.coeff d + q.coeff d := fun p q d => (lcoeff ℤ d).map_add p q
  simp only [hadd, coeff_sub, coeff_neg, coeff_C_mul]
  have h1 := hterm 4 2 0 (by decide)
  have h2 := hterm 3 3 0 (by decide)
  have h3 := hterm 2 4 0 (by decide)
  have h4 := hterm 4 1 1 (by decide)
  have h5 := hterm 3 2 1 (by decide)
  have h6 := hterm 2 3 1 (by decide)
  have h7 := hterm 1 4 1 (by decide)
  have h8 := hterm 4 0 2 (by decide)
  have h9 := hterm 3 1 2 (by decide)
  have h10 := hterm 1 3 2 (by decide)
  have h11 := hterm 0 4 2 (by decide)
  have h12 := hterm 3 0 3 (by decide)
  have h13 := hterm 2 1 3 (by decide)
  have h14 := hterm 1 2 3 (by decide)
  have h15 := hterm 0 3 3 (by decide)
  have h16 := hterm 2 0 4 (by decide)
  have h17 := hterm 1 1 4 (by decide)
  have h18 := hterm 0 2 4 (by decide)
  simp only [pow_zero, mul_one] at h1 h2 h3
  simp only [pow_one] at h4 h5 h6 h7 h9 h10 h13 h14 h17
  simp only [pow_zero, one_mul, mul_one] at h8 h11 h12 h15 h16 h18
  rw [hmain, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18]
  norm_num

private theorem sanity_k3_hefetzBoxCoeff_ne_zero :
    hefetzBoxCoeff 3 (vertexDiffPoly (⊤ : SimpleGraph (Fin 3)) sanityK3EdgeEquiv) ≠ 0 := by
  rw [sanity_pos_hefetzBoxCoeff]
  decide

/-! ## Hypothesis-Satisfiability Witnesses for All 29 Quantified Compared Theorems -/

theorem antimagicCount_completeGraph_nonvacuous :
    ∃ (n : ℕ) (_ : ↑(⊤ : SimpleGraph (Fin n)).edgeSet), True :=
  ⟨2, ⟨s((0 : Fin 2), 1), by decide⟩, trivial⟩

theorem antimagicCount_cycleGraph_nonvacuous :
    ∃ (n : ℕ) (_ : 3 ≤ n), True :=
  ⟨3, le_rfl, trivial⟩

theorem antimagicCount_starGraph_nonvacuous :
    ∃ (m : ℕ) (_ : 2 ≤ m), True :=
  ⟨2, le_rfl, trivial⟩

theorem bsa_modular_shell_lifting_nonvacuous :
    ∃ (V1 : Type) (V2 : Type) (inst : Fintype V1) (inst_1 : DecidableEq V1)
      (_ : Fintype V2) (_ : DecidableEq V2)
      (T1 : SimpleGraph V1) (inst_4 : Fintype ↑T1.edgeSet)
      (T : SimpleGraph (V1 ⊕ V2)) (_ : Fintype ↑T.edgeSet)
      (q : ℕ) (r : ℕ) (parent : Fin r → V1 ⊕ V2) (child : Fin r × Bool ≃ V2)
      (_ : IsEvenChildrenGrafting T1 T r parent child)
      (ψ : SignedEdgeLabeling T1) (_ : @IsBSALabeling V1 inst inst_1 T1 inst_4 q ψ), True :=
  ⟨Fin 3, Fin 0 × Bool, inferInstance, inferInstance, inferInstance, inferInstance,
    pathGraph 3, inferInstance,
    graftedGraph (pathGraph 3) Fin.elim0 (Equiv.refl _) (fun i => Fin.elim0 i),
    @Fintype.ofFinite _ (Set.Finite.to_subtype (Set.toFinite _)),
    1, 0, Fin.elim0, Equiv.refl _,
    ⟨fun i => Fin.elim0 i, fun p₁ => Fin.elim0 p₁.1, fun _ _ => Iff.rfl⟩,
    pathBSALabeling 1, path_isBSALabeling 1 le_rfl, trivial⟩

theorem bsa_grafted_isAntimagic_nonvacuous :
    ∃ (V1 : Type) (V2 : Type) (inst : Fintype V1) (inst_1 : DecidableEq V1)
      (_ : Fintype V2) (_ : DecidableEq V2)
      (T1 : SimpleGraph V1) (inst_4 : Fintype ↑T1.edgeSet)
      (T : SimpleGraph (V1 ⊕ V2)) (_ : Fintype ↑T.edgeSet)
      (q : ℕ) (r : ℕ) (parent : Fin r → V1 ⊕ V2) (child : Fin r × Bool ≃ V2)
      (_ : IsEvenChildrenGrafting T1 T r parent child)
      (_ : @IsBSACore V1 inst inst_1 T1 inst_4 q), True :=
  ⟨Fin 3, Fin 0 × Bool, inferInstance, inferInstance, inferInstance, inferInstance,
    pathGraph 3, inferInstance,
    graftedGraph (pathGraph 3) Fin.elim0 (Equiv.refl _) (fun i => Fin.elim0 i),
    @Fintype.ofFinite _ (Set.Finite.to_subtype (Set.toFinite _)),
    1, 0, Fin.elim0, Equiv.refl _,
    ⟨fun i => Fin.elim0 i, fun p₁ => Fin.elim0 p₁.1, fun _ _ => Iff.rfl⟩,
    path_isBSACore 1 le_rfl, trivial⟩

theorem evenCycle_hefetzBoxCoeff_eq_zero_nonvacuous :
    ∃ (k : ℕ) (_ : 2 ≤ k) (_ : Fin (2 * k) ≃ ↑(cycleGraph (2 * k)).edgeSet), True :=
  ⟨2, le_rfl, sanityC4EdgeEquiv, trivial⟩

theorem even_order_zero_mod_leaf_extension_nonvacuous :
    ∃ (V : Type) (inst : DecidableEq V) (G : SimpleGraph V) (inst_1 : Fintype ↑G.edgeSet)
      (_ : G.Connected) (_ : 2 ≤ (@SimpleGraph.edgeFinset V G inst_1).card)
      (f : EdgeLabeling G) (_ : @IsModAntimagicLabeling V inst G inst_1 f), True :=
  ⟨Fin 3, inferInstance, pathGraph 3, inferInstance,
    sanity_pathGraph3_connected, by decide,
    sanityPath3Label, sanity_pos_path3_isModAntimagicLabeling, trivial⟩

theorem graftedHoleJumpExtTree_isAntimagic_nonvacuous :
    ∃ (k : ℕ) (_ : 1 ≤ k) (_ : Fintype ↑(graftedHoleJumpTree k).edgeSet)
      (_ : Fintype ↑(graftedHoleJumpExtTree k).edgeSet), True :=
  ⟨1, le_rfl, inferInstance, inferInstance, trivial⟩

theorem graftedHoleJump_zero_mod_unique_nonvacuous :
    ∃ (k : ℕ) (_ : 1 ≤ k) (_ : Fintype ↑(graftedHoleJumpTree k).edgeSet)
      (_ : GraftedHoleJumpVert k), True :=
  ⟨1, le_rfl, inferInstance, graftedHoleJumpZeroVertex 1, trivial⟩

theorem graftedHoleJump_invariants_all_nonvacuous :
    ∃ (k : ℕ) (_ : 1 ≤ k) (_ : DecidableRel (graftedHoleJumpTree k).Adj)
      (_ : DecidableRel (graftedHoleJumpExtTree k).Adj), True :=
  ⟨1, le_rfl, inferInstance, inferInstance, trivial⟩

theorem graftedHoleJump_odd_and_even_antimagic_nonvacuous :
    ∃ (k : ℕ) (_ : 1 ≤ k) (_ : Fintype ↑(graftedHoleJumpTree k).edgeSet), True :=
  ⟨1, le_rfl, inferInstance, trivial⟩

theorem graftedHoleJump_outside_all_classes_all_nonvacuous :
    ∃ (k : ℕ) (_ : 1 ≤ k) (_ : DecidableRel (graftedHoleJumpTree k).Adj)
      (_ : DecidableRel (graftedHoleJumpExtTree k).Adj), True :=
  ⟨1, le_rfl, inferInstance, inferInstance, trivial⟩

theorem hefetzBoxCoeff_eq_zero_of_signReversingAut_nonvacuous :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (e : Fin n ≃ ↑G.edgeSet) (φ : G ≃g G)
      (_ : (Equiv.Perm.sign φ.toEquiv : ℤ) *
        (Equiv.Perm.sign (e.trans ((Iso.edgeEquiv φ).trans e.symm)) : ℤ) = -1), True := by
  let φ : cycleGraph 4 ≃g cycleGraph 4 :=
    { toEquiv := Equiv.swap (1 : Fin 4) 3
      map_rel_iff' := by
        intro u v
        fin_cases u <;> fin_cases v <;> decide }
  have hsignV : (Equiv.Perm.sign φ.toEquiv : ℤ) = -1 := by
    change (Equiv.Perm.sign (Equiv.swap (1 : Fin 4) 3) : ℤ) = -1
    rw [Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 3)]
    rfl
  let e0 := cycleEdgeEquiv 4 (by decide)
  have hαE : e0.trans ((Iso.edgeEquiv φ).trans e0.symm) = (Fin.revPerm : Equiv.Perm (Fin 4)) := by
    ext j
    have heq : e0 ((e0.trans ((Iso.edgeEquiv φ).trans e0.symm)) j) = e0 (Fin.revPerm j) := by
      simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
      apply Subtype.ext
      fin_cases j <;> decide
    exact congrArg Fin.val (e0.injective heq)
  refine ⟨4, cycleGraph 4, e0, φ, ?_, trivial⟩
  rw [hsignV, hαE, sign_fin_revPerm]
  decide

theorem hefetzDegreeGap_isTree_nonvacuous :
    ∃ (n : ℕ) (_ : 2 ≤ n) (T : SimpleGraph (Fin n)) (_ : Fintype ↑T.edgeSet)
      (_ : T.IsTree), True :=
  ⟨2, le_rfl, starGraph 1, inferInstance, sanity_starGraph_isTree 1, trivial⟩

theorem hefetzDegreeGap_le_zero_iff_nonvacuous :
    ∃ (n : ℕ) (_ : ℕ) (_ : 2 ≤ n), True :=
  ⟨2, 2, le_rfl, trivial⟩

theorem holeJump_sum_leg0_nonvacuous :
    ∃ (k : ℕ) (_ : 1 ≤ k) (_ : Fin (6 * k + 1)), True :=
  ⟨1, le_rfl, ⟨0, by decide⟩, trivial⟩

theorem holeJump_sum_short_nonvacuous :
    ∃ (_ : ℕ) (_ : Fin 2 × Bool), True :=
  ⟨1, (0, false), trivial⟩

theorem holeJumpStar_isBSALabeling_nonvacuous :
    ∃ (k : ℕ) (_ : 1 ≤ k), True :=
  ⟨1, le_rfl, trivial⟩

theorem holeJumpStar_isBSACore_nonvacuous :
    ∃ (k : ℕ) (_ : 1 ≤ k), True :=
  ⟨1, le_rfl, trivial⟩

theorem isAntimagic_of_hefetzBoxCoeff_ne_zero_nonvacuous :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : Fintype ↑G.edgeSet)
      (e : Fin n ≃ ↑G.edgeSet)
      (_ : hefetzBoxCoeff n (vertexDiffPoly G e) ≠ 0), True :=
  ⟨3, (⊤ : SimpleGraph (Fin 3)), inferInstance, sanityK3EdgeEquiv,
    sanity_k3_hefetzBoxCoeff_ne_zero, trivial⟩

theorem no_box_monomial_of_degreeGap_pos_nonvacuous :
    ∃ (n : ℕ) (m : ℕ) (_ : 0 < hefetzDegreeGap n m)
      (d : Fin m →₀ ℕ) (_ : ∀ (i : Fin m), d i ≤ m - 1), True :=
  ⟨2, 1, by decide, 0, fun _ => Nat.zero_le _, trivial⟩

theorem path_isBSACore_nonvacuous :
    ∃ (t : ℕ) (_ : 1 ≤ t), True :=
  ⟨1, le_rfl, trivial⟩

theorem prop_census_a_path_unique_min_nonvacuous :
    ∃ (V : Type) (inst : Fintype V) (_ : DecidableEq V)
      (T : SimpleGraph V) (_ : DecidableRel T.Adj)
      (_ : T.IsTree) (_ : 4 ≤ @Fintype.card V inst) (_ : @Fintype.card V inst ≤ 10), True :=
  ⟨Fin 4, inferInstance, inferInstance, starGraph 3, inferInstance,
    sanity_starGraph_isTree 3, by decide, by decide, trivial⟩

theorem prop_census_extremal_trees_nonvacuous :
    ∃ (V : Type) (inst : Fintype V) (_ : DecidableEq V)
      (T : SimpleGraph V) (_ : DecidableRel T.Adj)
      (_ : T.IsTree) (_ : 4 ≤ @Fintype.card V inst) (_ : @Fintype.card V inst ≤ 10), True :=
  ⟨Fin 4, inferInstance, inferInstance, starGraph 3, inferInstance,
    sanity_starGraph_isTree 3, by decide, by decide, trivial⟩

theorem prop_small_b_connected_le_6_nonvacuous :
    ∃ (V : Type) (inst : Fintype V) (_ : DecidableEq V)
      (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (_ : 3 ≤ @Fintype.card V inst) (_ : @Fintype.card V inst ≤ 6)
      (_ : G.Connected), True :=
  ⟨Fin 3, inferInstance, inferInstance, (⊤ : SimpleGraph (Fin 3)), inferInstance,
    by decide, by decide,
    ⟨fun u v => if h : u = v then h ▸ ⟨.nil⟩ else ⟨.cons h .nil⟩⟩,
    trivial⟩

theorem regular_edgeTransitive_deletion_nonvacuous :
    ∃ (V : Type) (inst : Fintype V) (_ : DecidableEq V)
      (G : SimpleGraph V) (inst_2 : DecidableRel G.Adj)
      (r : ℕ) (_ : letI := inst; letI := inst_2; G.IsRegularOfDegree r)
      (_ : IsEdgeTransitive G) (_ : ↑G.edgeSet), True :=
  ⟨Fin 2, inferInstance, inferInstance, (⊤ : SimpleGraph (Fin 2)), inferInstance,
    1, fun v => by fin_cases v <;> decide,
    sanity_k2_edgeTransitive, ⟨s((0 : Fin 2), 1), by decide⟩, trivial⟩

theorem regular_zero_shift_deletion_nonvacuous :
    ∃ (V : Type) (inst : Fintype V) (inst_1 : DecidableEq V)
      (G : SimpleGraph V) (inst_2 : DecidableRel G.Adj)
      (r : ℕ) (_ : letI := inst; letI := inst_2; G.IsRegularOfDegree r)
      (_ : letI := inst; letI := inst_1; letI := inst_2; 1 ≤ G.edgeFinset.card), True :=
  ⟨Fin 2, inferInstance, inferInstance, (⊤ : SimpleGraph (Fin 2)), inferInstance,
    1, fun v => by fin_cases v <;> decide, by decide, trivial⟩

theorem star_unique_all_antimagic_le_10_nonvacuous :
    ∃ (V : Type) (inst : Fintype V) (_ : DecidableEq V)
      (T : SimpleGraph V) (_ : DecidableRel T.Adj)
      (_ : T.IsTree) (_ : 4 ≤ @Fintype.card V inst) (_ : @Fintype.card V inst ≤ 10), True :=
  ⟨Fin 4, inferInstance, inferInstance, starGraph 3, inferInstance,
    sanity_starGraph_isTree 3, by decide, by decide, trivial⟩

theorem subdivStar_isBSACore_nonvacuous :
    ∃ (s : ℕ) (_ : 1 ≤ s), True :=
  ⟨1, le_rfl, trivial⟩

/-! ## Complete Affirmative and Negative Definition Calibration Tests -/

/-- Explicit signed edge labeling of `P_3` assigning `+1` to `{0, 1}` and `-1` to `{1, 2}`. -/
def sanityPath3Signed : SignedEdgeLabeling (pathGraph 3) :=
  fun e => if (e : Sym2 (Fin 3)) = s((0 : Fin 3), 1) then 1 else -1

theorem sanity_neg_edgeLabeling_ne :
    (sanityPath3Label : EdgeLabeling (pathGraph 3)) ≠ sanityPath3ConstLabel := by
  intro h
  have h1 := congrArg (fun f => f ⟨s((1 : Fin 3), 2), by decide⟩) h
  revert h1
  decide

theorem sanity_neg_constLabel_not_bijective :
    ¬IsBijectiveEdgeLabeling (pathGraph 3) sanityPath3ConstLabel := by
  intro h
  have h2 : (2 : ℕ) ∈ (Finset.Icc 1 (pathGraph 3).edgeFinset.card : Set ℕ) := by
    change 2 ∈ Finset.Icc 1 (pathGraph 3).edgeFinset.card
    decide
  obtain ⟨e, _, he⟩ := h.2.2 h2
  dsimp [sanityPath3ConstLabel] at he
  exact absurd he (by decide)

theorem sanity_neg_vertexSum_path3 :
    vertexSum (pathGraph 3) sanityPath3Label 0 ≠ 2 := by
  decide

theorem sanity_pos_path3_isAntimagic :
    IsAntimagic (pathGraph 3) :=
  ⟨sanityPath3Label, sanity_pos_path3_isAntimagicLabeling⟩

theorem sanity_neg_constLabel_not_modAntimagic :
    ¬IsModAntimagicLabeling (pathGraph 3) sanityPath3ConstLabel :=
  fun h => sanity_neg_constLabel_not_bijective h.1

theorem sanity_pos_antimagicCount_c3 :
    antimagicCount (cycleGraph 3) = 3 * antimagicCount (pathGraph 3) :=
  antimagicCount_cycleGraph 3 (by decide)

/-- Reversed edge labeling of `P_3` assigning `2` to `{0, 1}` and `1` to `{1, 2}`. -/
def sanityPath3LabelRev : EdgeLabeling (pathGraph 3) :=
  fun e => if (e : Sym2 (Fin 3)) = s((0 : Fin 3), 1) then 2 else 1

private theorem sanity_pos_path3_rev_isAntimagicLabeling :
    IsAntimagicLabeling (pathGraph 3) sanityPath3LabelRev := by
  refine ⟨⟨?_, ?_, ?_⟩, fun u v h => ?_⟩
  · intro e _
    rcases e with ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ u v =>
      fin_cases u <;> fin_cases v
      all_goals first
        | exact absurd hs (by decide)
        | (dsimp [sanityPath3LabelRev]; change _ ∈ Finset.Icc 1 (pathGraph 3).edgeFinset.card; decide)
  · intro e₁ _ e₂ _ heq
    rcases e₁ with ⟨s1, h1⟩
    rcases e₂ with ⟨s2, h2⟩
    induction s1 using Sym2.ind with
    | _ a b =>
      induction s2 using Sym2.ind with
      | _ c d =>
        fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d
        all_goals first
          | exact absurd h1 (by decide)
          | exact absurd h2 (by decide)
          | (dsimp [sanityPath3LabelRev] at heq; exact absurd heq (by decide))
          | (apply Subtype.ext; simp [Sym2.eq_swap])
  · intro y hy
    have hy' : y = 1 ∨ y = 2 := by
      have hc : (pathGraph 3).edgeFinset.card = 2 := by decide
      simp only [Finset.mem_coe, Finset.mem_Icc, hc] at hy
      omega
    rcases hy' with rfl | rfl
    · exact ⟨⟨s((1 : Fin 3), 2), by decide⟩, Set.mem_univ _, by decide⟩
    · exact ⟨⟨s((0 : Fin 3), 1), by decide⟩, Set.mem_univ _, by decide⟩
  · fin_cases u <;> fin_cases v
    all_goals first | rfl | exact absurd h (by decide)

theorem sanity_pos_antimagicCount_path3 :
    antimagicCount (pathGraph 3) = 2 := by
  let e01 : (pathGraph 3).edgeSet := ⟨s((0 : Fin 3), 1), by decide⟩
  let e12 : (pathGraph 3).edgeSet := ⟨s((1 : Fin 3), 2), by decide⟩
  have hedge : ∀ e : (pathGraph 3).edgeSet, e = e01 ∨ e = e12 := by
    intro ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ u v =>
      fin_cases u <;> fin_cases v
      all_goals first
        | exact absurd hs (by decide)
        | (left; apply Subtype.ext; simp [e01, Sym2.eq_swap]; done)
        | (right; apply Subtype.ext; simp [e12, Sym2.eq_swap]; done)
  have hc : (pathGraph 3).edgeFinset.card = 2 := by decide
  have hne_e : e01 ≠ e12 := by decide
  let equiv : Bool ≃ { f : EdgeLabeling (pathGraph 3) // IsAntimagicLabeling (pathGraph 3) f } :=
    { toFun := fun b =>
        match b with
        | true => ⟨sanityPath3Label, sanity_pos_path3_isAntimagicLabeling⟩
        | false => ⟨sanityPath3LabelRev, sanity_pos_path3_rev_isAntimagicLabeling⟩
      invFun := fun f => decide (f.1 e01 = 1)
      left_inv := fun b => by cases b <;> decide
      right_inv := fun ⟨f, hf⟩ => by
        have hmem01 := hf.1.1 (Set.mem_univ e01)
        have hmem12 := hf.1.1 (Set.mem_univ e12)
        simp only [Finset.mem_coe, Finset.mem_Icc, hc] at hmem01 hmem12
        have hne_val : f e01 ≠ f e12 :=
          fun heq => hne_e (hf.1.2.1 (Set.mem_univ e01) (Set.mem_univ e12) heq)
        apply Subtype.ext
        by_cases h1 : f e01 = 1
        · have h2 : f e12 = 2 := by omega
          have hd : decide (f e01 = 1) = true := decide_eq_true h1
          dsimp only
          rw [hd]
          funext e
          rcases hedge e with rfl | rfl
          · rw [h1]; decide
          · rw [h2]; decide
        · have h1' : f e01 = 2 := by omega
          have h2 : f e12 = 1 := by omega
          have hd : decide (f e01 = 1) = false := decide_eq_false h1
          dsimp only
          rw [hd]
          funext e
          rcases hedge e with rfl | rfl
          · rw [h1']; decide
          · rw [h2]; decide }
  unfold antimagicCount
  rw [← Nat.card_congr equiv]
  simp [Nat.card_eq_fintype_card]

theorem sanity_neg_antimagicCount_p2 :
    antimagicCount (pathGraph 2) ≠ 1 := by
  have : IsEmpty {f : EdgeLabeling (pathGraph 2) // IsAntimagicLabeling (pathGraph 2) f} :=
    ⟨fun ⟨f, hf⟩ => sanity_neg_path2_not_antimagic ⟨f, hf⟩⟩
  simp [antimagicCount]

theorem sanity_neg_signedShell_not_mem_zero :
    (0 : ℤ) ∉ signedShell 2 := by
  decide

theorem sanity_neg_signedInterval_not_mem_three :
    (3 : ℤ) ∉ signedInterval 2 := by
  decide

theorem sanity_pos_signedEdgeLabeling :
    (sanityPath3Signed : SignedEdgeLabeling (pathGraph 3)) ⟨s((0 : Fin 3), 1), by decide⟩ = 1 := by
  decide

theorem sanity_neg_signedEdgeLabeling :
    (sanityPath3Signed : SignedEdgeLabeling (pathGraph 3)) ≠ fun _ => 0 := by
  intro h
  have h0 := congrArg (fun f => f ⟨s((0 : Fin 3), 1), by decide⟩) h
  revert h0
  decide

theorem sanity_pos_signedVertexSum :
    signedVertexSum (pathGraph 3) sanityPath3Signed 1 = 0 := by
  decide

theorem sanity_neg_signedVertexSum :
    signedVertexSum (pathGraph 3) sanityPath3Signed 0 ≠ 0 := by
  decide

theorem sanity_pos_isBSALabeling :
    ∃ ψ : SignedEdgeLabeling (subdivStar 1), IsBSALabeling (subdivStar 1) 3 ψ :=
  subdivStar_isBSACore 1 (by decide)

theorem sanity_neg_isBSALabeling_q0 (ψ : SignedEdgeLabeling (pathGraph 3)) :
    ¬IsBSALabeling (pathGraph 3) 0 ψ :=
  fun h => absurd h.pos_q (by decide)

theorem sanity_pos_isBSACore :
    IsBSACore (pathGraph 3) 1 :=
  path_isBSACore 1 le_rfl

theorem sanity_neg_isBSACore_q0 :
    ¬IsBSACore (pathGraph 3) 0 :=
  fun ⟨_, h⟩ => absurd h.pos_q (by decide)

theorem sanity_neg_path4_not_edgeTransitive :
    ¬IsEdgeTransitive (pathGraph 4) := by
  intro h
  obtain ⟨φ, hφ⟩ := h ⟨s((0 : Fin 4), 1), by decide⟩ ⟨s((1 : Fin 4), 2), by decide⟩
  dsimp only at hφ
  have hmem : φ 0 ∈ (s((1 : Fin 4), 2) : Sym2 (Fin 4)) := by
    rw [← hφ]; simp
  have h0_only : ∀ w : Fin 4, (pathGraph 4).Adj 0 w → w = 1 := fun w hw => by
    fin_cases w <;> first | rfl | exact absurd hw (by decide)
  have h12 : φ 0 = 1 ∨ φ 0 = 2 := by simpa [Sym2.mem_iff] using hmem
  rcases h12 with h1 | h2
  · have ha : (pathGraph 4).Adj 0 (φ.symm 0) := by
      have := φ.symm.map_rel_iff.mpr (show (pathGraph 4).Adj 1 0 by decide)
      simpa [← h1] using this
    have hb : (pathGraph 4).Adj 0 (φ.symm 2) := by
      have := φ.symm.map_rel_iff.mpr (show (pathGraph 4).Adj 1 2 by decide)
      simpa [← h1] using this
    exact absurd (φ.symm.injective ((h0_only _ ha).trans (h0_only _ hb).symm)) (by decide)
  · have ha : (pathGraph 4).Adj 0 (φ.symm 1) := by
      have := φ.symm.map_rel_iff.mpr (show (pathGraph 4).Adj 2 1 by decide)
      simpa [← h2] using this
    have hb : (pathGraph 4).Adj 0 (φ.symm 3) := by
      have := φ.symm.map_rel_iff.mpr (show (pathGraph 4).Adj 2 3 by decide)
      simpa [← h2] using this
    exact absurd (φ.symm.injective ((h0_only _ ha).trans (h0_only _ hb).symm)) (by decide)

theorem sanity_pos_isEvenChildrenGrafting :
    IsEvenChildrenGrafting (⊥ : SimpleGraph Unit)
      (graftedGraph (⊥ : SimpleGraph Unit)
        (fun (_ : Fin 1) => (Sum.inl () : Unit ⊕ (Fin 1 × Bool))) (Equiv.refl _)
        (fun _ _ h => nomatch h))
      1 (fun _ => Sum.inl ()) (Equiv.refl _) :=
  ⟨fun _ _ h => (nomatch h), fun _ _ h => (nomatch h.1), fun _ _ => Iff.rfl⟩

theorem sanity_neg_isEvenChildrenGrafting :
    ¬IsEvenChildrenGrafting (⊥ : SimpleGraph Unit) (⊥ : SimpleGraph (Unit ⊕ (Fin 1 × Bool)))
      1 (fun _ => Sum.inl ()) (Equiv.refl _) := by
  intro h
  exact (h.adj_iff (Sum.inl ()) (Sum.inr (0, false))).mpr (Or.inr ⟨(0, false), Or.inl ⟨rfl, rfl⟩⟩)

theorem sanity_pos_graftedGraph :
    (graftedGraph (⊥ : SimpleGraph Unit)
      (fun (_ : Fin 1) => (Sum.inl () : Unit ⊕ (Fin 1 × Bool))) (Equiv.refl _)
      (fun _ _ h => nomatch h)).Adj (Sum.inl ()) (Sum.inr (0, false)) :=
  Or.inr ⟨(0, false), Or.inl ⟨rfl, rfl⟩⟩

theorem sanity_neg_graftedGraph :
    ¬(graftedGraph (⊥ : SimpleGraph Unit)
      (fun (_ : Fin 1) => (Sum.inl () : Unit ⊕ (Fin 1 × Bool))) (Equiv.refl _)
      (fun _ _ h => nomatch h)).Adj (Sum.inr (0, false)) (Sum.inr (0, true)) := by
  rintro (⟨_, _, h, _, _⟩ | ⟨p, ⟨h1, _⟩ | ⟨h1, _⟩⟩)
  · cases h
  · cases h1
  · cases h1

theorem sanity_pos_leafExtendGraph :
    (leafExtendGraph (pathGraph 3) 0).Adj none (some 0) :=
  rfl

theorem sanity_neg_leafExtendGraph :
    ¬(leafExtendGraph (pathGraph 3) 0).Adj none (some 1) := by
  decide

theorem sanity_neg_cycleGraph_nonadj_0_2 :
    ¬(cycleGraph 4).Adj 0 2 := by
  decide

theorem sanity_neg_starGraph_nonadj_1_2 :
    ¬(starGraph 3).Adj 1 2 := by
  decide

theorem sanity_pos_subdivStarVert :
    Fintype.card (SubdivStarVert 1) = 7 := by
  simp [SubdivStarVert]

theorem sanity_neg_subdivStarVert :
    (none : SubdivStarVert 1) ≠ some (0, false) := by
  decide

theorem sanity_pos_subdivStar :
    (subdivStar 1).Adj (none : SubdivStarVert 1) (some (0, false)) := by
  decide

theorem sanity_neg_subdivStar :
    ¬(subdivStar 1).Adj (none : SubdivStarVert 1) (some (0, true)) := by
  decide

theorem sanity_neg_holeJumpVert :
    (Sum.inl 0 : HoleJumpVert 1) ≠ (Sum.inl 1 : HoleJumpVert 1) := by
  decide

theorem sanity_pos_holeJumpStar :
    (holeJumpStar 1).Adj (Sum.inl 0 : HoleJumpVert 1) (Sum.inl 1) := by
  decide

theorem sanity_neg_holeJumpStar :
    ¬(holeJumpStar 1).Adj (Sum.inl 0 : HoleJumpVert 1) (Sum.inl 2) := by
  decide

theorem sanity_pos_graftedHoleJumpParent :
    graftedHoleJumpParent 1 0 = Sum.inl (Sum.inl 6) := by
  decide

theorem sanity_neg_graftedHoleJumpParent :
    graftedHoleJumpParent 1 0 ≠ Sum.inl (Sum.inl 0) := by
  decide

theorem sanity_pos_graftedHoleJumpTree :
    (graftedHoleJumpTree 1).Adj (Sum.inl (Sum.inl 6) : GraftedHoleJumpVert 1) (Sum.inr (0, false)) := by
  decide

theorem sanity_neg_graftedHoleJumpTree :
    ¬(graftedHoleJumpTree 1).Adj (Sum.inl (Sum.inl 0) : GraftedHoleJumpVert 1) (Sum.inl (Sum.inl 2)) := by
  decide

theorem sanity_neg_graftedHoleJumpVert :
    (Sum.inl (Sum.inl 0) : GraftedHoleJumpVert 1) ≠ Sum.inr (0, false) := by
  decide

theorem sanity_pos_graftedHoleJumpZeroVertex :
    graftedHoleJumpZeroVertex 1 = Sum.inl (Sum.inl 3) := by
  decide

theorem sanity_neg_graftedHoleJumpZeroVertex :
    graftedHoleJumpZeroVertex 1 ≠ Sum.inl (Sum.inl 0) := by
  decide

theorem sanity_pos_graftedHoleJumpExtTree :
    (graftedHoleJumpExtTree 1).Adj none (some (Sum.inl (Sum.inl 3))) := by
  decide

theorem sanity_neg_graftedHoleJumpExtTree :
    ¬(graftedHoleJumpExtTree 1).Adj none (some (Sum.inl (Sum.inl 0))) := by
  decide

theorem sanity_pos_vertexSumPoly :
    vertexSumPoly (⊤ : SimpleGraph (Fin 3)) sanityK3EdgeEquiv 0 = X 0 + X 2 :=
  sanity_k3_vertexSumPoly_0

theorem sanity_neg_vertexSumPoly :
    vertexSumPoly (⊤ : SimpleGraph (Fin 3)) sanityK3EdgeEquiv 0 ≠ 0 := by
  rw [sanity_k3_vertexSumPoly_0]
  intro h
  have hc := congrArg (fun p => p.coeff (Finsupp.single (0 : Fin 3) 1)) h
  simp [coeff_X] at hc
  split_ifs at hc <;> omega

theorem sanity_neg_vertexDiffPoly :
    vertexDiffPoly (⊤ : SimpleGraph (Fin 3)) sanityK3EdgeEquiv ≠ 0 := by
  intro h
  exact sanity_k3_hefetzBoxCoeff_ne_zero (by simp [hefetzBoxCoeff, h])

theorem sanity_pos_edgeVandermondePoly :
    edgeVandermondePoly 1 = 1 := by
  simp [edgeVandermondePoly]

theorem sanity_neg_edgeVandermondePoly :
    edgeVandermondePoly 1 ≠ 0 := by
  rw [sanity_pos_edgeVandermondePoly]
  exact one_ne_zero

theorem sanity_neg_boxMonomial :
    boxMonomial 3 (0 : Fin 3) ≠ 0 := by
  simp [boxMonomial]

theorem sanity_neg_hefetzBoxCoeff :
    hefetzBoxCoeff 3 (vertexDiffPoly (⊤ : SimpleGraph (Fin 3)) sanityK3EdgeEquiv) ≠ 0 :=
  sanity_k3_hefetzBoxCoeff_ne_zero

theorem sanity_neg_hefetzDegreeGap :
    hefetzDegreeGap 2 3 ≠ 0 := by
  decide

theorem sanity_pos_twoCopiesJoined :
    (twoCopiesJoined (⊥ : SimpleGraph Unit) () ()).Adj (Sum.inl ()) (Sum.inr ()) :=
  ⟨rfl, rfl⟩

theorem sanity_neg_twoCopiesJoined :
    ¬(twoCopiesJoined (⊥ : SimpleGraph (Fin 2)) 0 0).Adj (Sum.inl 0) (Sum.inr 1) := by
  decide

theorem sanity_pos_classRootedMinTwoChildren :
    ClassRootedMinTwoChildren (pathGraph 3) :=
  ⟨1, fun v hv => by fin_cases v <;> first | exact absurd rfl hv | decide⟩

theorem sanity_neg_classRootedMinTwoChildren :
    ¬ClassRootedMinTwoChildren (graftedHoleJumpTree 1) :=
  (graftedHoleJump_outside_all_classes_all 1 (by decide)).1.2.1

theorem sanity_pos_classLiangWongZhu :
    ClassLiangWongZhu (pathGraph 3) := by
  refine Or.inl ⟨fun u hu v hv hne => ?_, fun u hu v hv hne => ?_⟩
  · simp only [Set.mem_ofPred_eq] at hu hv
    fin_cases u <;> fin_cases v <;>
      first | exact absurd rfl hne | exact absurd hu (by decide) | exact absurd hv (by decide)
  · simp only [Set.mem_ofPred_eq] at hu hv
    fin_cases u <;> fin_cases v <;>
      first | exact absurd rfl hne | exact absurd hu (by decide) | exact absurd hv (by decide) | decide

theorem sanity_neg_classLiangWongZhu :
    ¬ClassLiangWongZhu (graftedHoleJumpTree 1) :=
  (graftedHoleJump_outside_all_classes_all 1 (by decide)).1.2.2.1

theorem sanity_pos_classEvenDegInducesPath :
    ClassEvenDegInducesPath (pathGraph 3) := by
  have : Nonempty {v : Fin 3 | Even ((pathGraph 3).degree v)} := ⟨⟨1, by decide⟩⟩
  refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ => ?_⟩
  have hu1 : u = 1 := by
    simp only [Set.mem_ofPred_eq] at hu
    fin_cases u <;> first | rfl | exact absurd hu (by decide)
  have hv1 : v = 1 := by
    simp only [Set.mem_ofPred_eq] at hv
    fin_cases v <;> first | rfl | exact absurd hv (by decide)
  have heq : (⟨u, hu⟩ : {v : Fin 3 | Even ((pathGraph 3).degree v)}) = ⟨v, hv⟩ :=
    Subtype.ext (hu1.trans hv1.symm)
  rw [heq]

theorem sanity_neg_classEvenDegInducesPath :
    ¬ClassEvenDegInducesPath (graftedHoleJumpTree 1) :=
  (graftedHoleJump_outside_all_classes_all 1 (by decide)).1.2.2.2.1

theorem sanity_pos_classMengOddAtMostTwoDeg2 :
    ClassMengOddAtMostTwoDeg2 (pathGraph 3) :=
  ⟨⟨1, by decide⟩, by decide⟩

theorem sanity_neg_classMengOddAtMostTwoDeg2 :
    ¬ClassMengOddAtMostTwoDeg2 (graftedHoleJumpTree 1) :=
  (graftedHoleJump_outside_all_classes_all 1 (by decide)).1.2.2.2.2.1

theorem sanity_pos_classKuoLiLiuUniformSubdiv :
    ClassKuoLiLiuUniformSubdiv (pathGraph 3) :=
  Or.inr (by decide)

theorem sanity_neg_classKuoLiLiuUniformSubdiv :
    ¬ClassKuoLiLiuUniformSubdiv (graftedHoleJumpTree 1) :=
  (graftedHoleJump_outside_all_classes_all 1 (by decide)).1.2.2.2.2.2.1

theorem sanity_pos_classBranchOnOnePath :
    ClassBranchOnOnePath (twoCopiesJoined (starGraph 2) 0 0) := by
  have hadj : (twoCopiesJoined (starGraph 2) 0 0).Adj (Sum.inl 0) (Sum.inr 0) := ⟨rfl, rfl⟩
  refine ⟨Sum.inl 0, Sum.inr 0, SimpleGraph.Walk.cons hadj .nil,
    by simp [SimpleGraph.Walk.isPath_def], ?_⟩
  intro w hw
  rcases w with w | w <;> fin_cases w <;>
    first | exact absurd hw (by decide) | simp

theorem sanity_neg_classBranchOnOnePath :
    ¬ClassBranchOnOnePath (graftedHoleJumpTree 1) :=
  (graftedHoleJump_outside_all_classes_all 1 (by decide)).1.2.2.2.2.2.2.1

theorem sanity_pos_classMoraTeyPendant :
    ClassMoraTeyPendant (starGraph 3) := by
  intro v hv
  fin_cases v
  · exact ⟨1, by decide, by decide⟩
  · exact absurd hv (by decide)
  · exact absurd hv (by decide)
  · exact absurd hv (by decide)

theorem sanity_neg_classMoraTeyPendant :
    ¬ClassMoraTeyPendant (graftedHoleJumpTree 1) :=
  (graftedHoleJump_outside_all_classes_all 1 (by decide)).1.2.2.2.2.2.2.2.1

theorem sanity_pos_classMuthukkumarRajendran :
    ClassMuthukkumarRajendran (twoCopiesJoined (⊥ : SimpleGraph Unit) () ()) :=
  ⟨Unit, inferInstance, ⊥, (), (), ⟨SimpleGraph.Iso.refl⟩⟩

theorem sanity_pos_classMuthukkumarRajendran_nonMaxDeg :
    ClassMuthukkumarRajendran (twoCopiesJoined (starGraph 3) 1 1) :=
  ⟨Fin 4, inferInstance, starGraph 3, 1, 1, ⟨SimpleGraph.Iso.refl⟩⟩

theorem sanity_neg_classMuthukkumarRajendran :
    ¬ClassMuthukkumarRajendran (graftedHoleJumpTree 1) :=
  (graftedHoleJump_outside_all_classes_all 1 (by decide)).1.2.2.2.2.2.2.2.2.1

theorem sanity_neg_classMuthukkumarRajendran_ext :
    ¬ClassMuthukkumarRajendran (graftedHoleJumpExtTree 1) :=
  (graftedHoleJump_outside_all_classes_all 1 (by decide)).2.2.2.2.2.2.2.2.2.1

theorem sanity_pos_classDiameterFourOrFive :
    ClassDiameterFourOrFive (pathGraph 5) := by
  have h01 : (pathGraph 5).edist 0 1 = 1 := SimpleGraph.edist_eq_one_iff_adj.mpr (by decide)
  have h12 : (pathGraph 5).edist 1 2 = 1 := SimpleGraph.edist_eq_one_iff_adj.mpr (by decide)
  have h23 : (pathGraph 5).edist 2 3 = 1 := SimpleGraph.edist_eq_one_iff_adj.mpr (by decide)
  have h34 : (pathGraph 5).edist 3 4 = 1 := SimpleGraph.edist_eq_one_iff_adj.mpr (by decide)
  have hmid : ∀ v : Fin 5, (pathGraph 5).edist v 2 ≤ 2 := by
    intro v
    fin_cases v <;> dsimp only
    · calc (pathGraph 5).edist 0 2
          ≤ (pathGraph 5).edist 0 1 + (pathGraph 5).edist 1 2 := SimpleGraph.edist_triangle
        _ = 2 := by rw [h01, h12]; norm_num
    · change (pathGraph 5).edist 1 2 ≤ 2; rw [h12]; norm_num
    · simp
    · change (pathGraph 5).edist 3 2 ≤ 2; rw [SimpleGraph.edist_comm, h23]; norm_num
    · calc (pathGraph 5).edist 4 2
          ≤ (pathGraph 5).edist 4 3 + (pathGraph 5).edist 3 2 := SimpleGraph.edist_triangle
        _ = 2 := by rw [SimpleGraph.edist_comm (u := (4 : Fin 5)), h34,
            SimpleGraph.edist_comm (u := (3 : Fin 5)), h23]; norm_num
  have hle : (pathGraph 5).ediam ≤ ((4 : ℕ) : ℕ∞) :=
    SimpleGraph.ediam_le_of_edist_le fun u v => by
      calc (pathGraph 5).edist u v
          ≤ (pathGraph 5).edist u 2 + (pathGraph 5).edist 2 v := SimpleGraph.edist_triangle
        _ = (pathGraph 5).edist u 2 + (pathGraph 5).edist v 2 := by
            rw [SimpleGraph.edist_comm (u := (2 : Fin 5))]
        _ ≤ 2 + 2 := add_le_add (hmid u) (hmid v)
        _ = ((4 : ℕ) : ℕ∞) := by norm_num
  have hwalk : ∀ {u v : Fin 5} (p : (pathGraph 5).Walk u v),
      Int.natAbs ((u.1 : ℤ) - (v.1 : ℤ)) ≤ p.length := by
    intro u v p
    induction p with
    | nil => simp
    | @cons a b c hab _ ih =>
      simp only [SimpleGraph.Walk.length_cons]
      have h1 : a.1 + 1 = b.1 ∨ b.1 + 1 = a.1 := hab
      omega
  have hge : ((4 : ℕ) : ℕ∞) ≤ (pathGraph 5).ediam := by
    have hdist : ((4 : ℕ) : ℕ∞) ≤ (pathGraph 5).edist 0 4 := by
      rw [SimpleGraph.edist_eq_sInf, le_sInf_iff]
      rintro _ ⟨p, rfl⟩
      have hp := hwalk p
      have h4 : 4 ≤ p.length := by
        have hval : Int.natAbs (((0 : Fin 5).1 : ℤ) - ((4 : Fin 5).1 : ℤ)) = 4 := by decide
        omega
      exact Nat.cast_le.mpr h4
    exact hdist.trans SimpleGraph.edist_le_ediam
  have hediam : (pathGraph 5).ediam = ((4 : ℕ) : ℕ∞) := le_antisymm hle hge
  exact Or.inl (by rw [SimpleGraph.diam, hediam, ENat.toNat_natCast])

theorem sanity_neg_classDiameterFourOrFive :
    ¬ClassDiameterFourOrFive (graftedHoleJumpTree 1) :=
  (graftedHoleJump_outside_all_classes_all 1 (by decide)).1.2.2.2.2.2.2.2.2.2.1

theorem sanity_pos_classCompleteMaryTree :
    ClassCompleteMaryTree (pathGraph 3) :=
  Or.inr (by decide)

theorem sanity_neg_classCompleteMaryTree :
    ¬ClassCompleteMaryTree (graftedHoleJumpTree 1) :=
  (graftedHoleJump_outside_all_classes_all 1 (by decide)).1.2.2.2.2.2.2.2.2.2.2

theorem sanity_pos_iso_edgeEquiv :
    (Iso.edgeEquiv (SimpleGraph.Iso.refl : pathGraph 3 ≃g pathGraph 3))
      ⟨s((0 : Fin 3), 1), by decide⟩ = ⟨s((0 : Fin 3), 1), by decide⟩ := by
  simp [Iso.edgeEquiv]

theorem sanity_neg_iso_edgeEquiv :
    (Iso.edgeEquiv (SimpleGraph.Iso.refl : pathGraph 3 ≃g pathGraph 3))
      ⟨s((0 : Fin 3), 1), by decide⟩ ≠ ⟨s((1 : Fin 3), 2), by decide⟩ := by
  intro h
  have hv : s((0 : Fin 3), 1) = s((1 : Fin 3), 2) := by
    simpa [Iso.edgeEquiv] using congrArg Subtype.val h
  exact absurd hv (by decide)

theorem sanity_pos_bsaShellLiftLabeling :
    IsModAntimagicLabeling (graftedHoleJumpTree 1)
      (bsaShellLiftLabeling (q := 3 * 1 + 2)
        (graftedHoleJump_isEvenChildrenGrafting 1)
        (holeJumpBSALabeling 1)) :=
  bsa_modular_shell_lifting (q := 3 * 1 + 2)
    (graftedHoleJump_isEvenChildrenGrafting 1)
    (holeJumpStar_isBSALabeling 1 le_rfl)

theorem sanity_neg_bsaShellLiftLabeling :
    bsaShellLiftLabeling (q := 3 * 1 + 2)
      (graftedHoleJump_isEvenChildrenGrafting 1)
      (holeJumpBSALabeling 1)
      ⟨s(Sum.inl (Sum.inl (0 : Fin 7)), Sum.inl (Sum.inl (1 : Fin 7))),
        Or.inl ⟨Sum.inl 0, Sum.inl 1, rfl, rfl, Or.inl rfl⟩⟩ ≠ 0 := by
  have hmod := sanity_pos_bsaShellLiftLabeling
  have hmem := hmod.1.1 (Set.mem_univ
    ⟨s(Sum.inl (Sum.inl (0 : Fin 7)), Sum.inl (Sum.inl (1 : Fin 7))),
      Or.inl ⟨Sum.inl 0, Sum.inl 1, rfl, rfl, Or.inl rfl⟩⟩)
  simp only [Finset.mem_coe, Finset.mem_Icc] at hmem
  omega

theorem sanity_pos_holeJumpM :
    holeJumpM 1 3 = 4 := by
  decide

theorem sanity_neg_holeJumpM :
    holeJumpM 1 3 ≠ 3 := by
  decide

theorem sanity_pos_holeJumpZ :
    holeJumpZ 1 0 = 4 := by
  decide

theorem sanity_neg_holeJumpZ :
    holeJumpZ 1 0 ≠ 0 := by
  decide

theorem sanity_pos_holeJumpLeg0Val :
    holeJumpLeg0Val 1 0 = 4 := by
  decide

theorem sanity_neg_holeJumpLeg0Val :
    holeJumpLeg0Val 1 3 ≠ 4 := by
  decide

theorem sanity_pos_holeJumpBSALabeling :
    holeJumpBSALabeling 1 ⟨s(Sum.inl (0 : Fin 7), Sum.inl (1 : Fin 7)), Or.inl rfl⟩ = 4 := by
  simp only [holeJumpBSALabeling, holeJumpLeg0Val, holeJumpZ, holeJumpM, Sym2.lift_mk]
  decide

theorem sanity_neg_holeJumpBSALabeling :
    holeJumpBSALabeling 1 ⟨s(Sum.inl (0 : Fin 7), Sum.inl (1 : Fin 7)), Or.inl rfl⟩ ≠ 0 := by
  simp only [holeJumpBSALabeling, holeJumpLeg0Val, holeJumpZ, holeJumpM, Sym2.lift_mk]
  decide

theorem sanity_pos_graftedHoleJumpLiftLabeling :
    (6 * 1 + 15) ∣
      vertexSum (graftedHoleJumpTree 1) (graftedHoleJumpLiftLabeling 1)
        (graftedHoleJumpZeroVertex 1) :=
  (graftedHoleJump_zero_mod_unique 1 le_rfl (graftedHoleJumpZeroVertex 1)).mpr rfl

theorem sanity_neg_graftedHoleJumpLiftLabeling :
    ¬((6 * 1 + 15) ∣
      vertexSum (graftedHoleJumpTree 1) (graftedHoleJumpLiftLabeling 1)
        (Sum.inl (Sum.inl (0 : Fin 7)))) := by
  intro h
  exact absurd ((graftedHoleJump_zero_mod_unique 1 le_rfl _).mp h) (by decide)

end HartsfieldAntimagic.Sanity
