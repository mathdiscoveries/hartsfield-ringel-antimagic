/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import HartsfieldAntimagic.Basic
public import Mathlib.Combinatorics.Nullstellensatz
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.GroupTheory.Perm.Sign

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Hefetz Combinatorial Nullstellensatz Obstructions, Equal-Cardinality Vandermonde Antisymmetrization, and Audit Witnesses

Pure-kernel Lean 4 formalization of Prong 2 (`m1-report.md` §2):

- **Theorem 2.1 (`hefetzDegreeGap_le_zero_iff`, `hefetzDegreeGap_isTree`,
  `no_box_monomial_of_degreeGap_pos`, `eval_ones_starReducedPoly`,
  `edgeVandermonde_mul_starReducedPoly`, `star_alternating_pigeonhole_vanishing`):**
  Sharp Hefetz degree-gap barrier $\Gamma(G) = \binom{n}{2} - \binom{m}{2} \le 0 \iff m \ge n$
  ($n \ge 2$), $\Gamma(T) = n - 1 > 0$ on trees with $n \ge 2$ vertices, and alternating Pigeonhole vanishing of all
  box-bounded monomials in $\Delta_E(x) R_{K_{1,m}}(x) = (-1)^m P_{K_{1,m}}(x)$ on stars.
- **Theorem 2.2 (`vandermonde_antisymmetrization`, `isAntimagic_of_hefetzBoxCoeff_ne_zero`):**
  Vandermonde antisymmetrization identity
  $c_{\mathrm{box}}(G) = (-1)^{\binom{n}{2}} \sum_{\pi \in S_n} \operatorname{sgn}(\pi) c_\pi(G)$
  and genuine Alon Combinatorial Nullstellensatz certification (`c_box ≠ 0 → IsAntimagic G`)
  for every finite simple graph `G` with equally many vertices and edges (`|V| = |E|`, including
  disconnected graphs; connected unicyclic graphs are a special case) via Mathlib's
  `MvPolynomial.combinatorial_nullstellensatz_exists_eval_nonzero`.
- **Proposition 2.4 (`seqAvoidCounterexample_*`):** Exact homogeneous degree-3 polynomial
  $F(x_1, x_2, x_3) = (x_1 + x_2 + x_3)^3 - 36 x_1 x_2 x_3$ refuting sequential-avoidance CN
  without $\Delta_E$: every raw staircase coefficient equals $+3 \neq 0$, yet $F$ vanishes on
  all $6$ bijections onto $\{1, 2, 3\}$ and satisfies $c_{\mathrm{box}}(F) = 0$.
- **Theorem 2.3 (`hefetzBoxCoeff_eq_zero_of_signReversingAut`, `evenCycle_hefetzBoxCoeff_eq_zero`,
  `paw_vertexDiffPoly_factorization`, `paw_hefetzBoxCoeff_eq_zero`, `paw_all_aut_sign_preserving`,
  and exact pure-kernel box-coefficient certifications on all 8 unicyclic graphs for $3 \le n \le 5$):**
  Parity-reversing automorphism vanishing (for every even cycle $C_{2k}$, $k \ge 2$, and
  `Tadpole_{4,1}` / `Banner`), matching-swap internal cancellation on `Paw`, and exact
  unicyclic CN certificates on $C_3$ (`-6`), $C_5$ (`-980`), $\mathrm{Tadpole}_{3,2}$ (`-400`),
  `Bull` (`+180`), and `Cricket` (`+40`), proving `IsAntimagic` directly via Alon's CN.
-/

@[expose] public section

open Finset MvPolynomial

namespace HartsfieldAntimagic

/-! ## Section 1: Hefetz Polynomials and Canonical Monomials -/

section HefetzPolys

/-- The linear vertex-sum polynomial `s_v(x) = ∑_{e ∋ v} x_e ∈ ℤ[x_0, ..., x_{m-1}]`. -/
noncomputable def vertexSumPoly {n m : ℕ} (G : SimpleGraph (Fin n)) (e : Fin m ≃ G.edgeSet)
    (v : Fin n) : MvPolynomial (Fin m) ℤ :=
  ∑ i : Fin m, if v ∈ ((e i : G.edgeSet) : Sym2 (Fin n)) then X i else 0

/-- The vertex-sum difference polynomial `P_G(x) = ∏_{0 ≤ u < v < n} (s_v(x) - s_u(x))`. -/
noncomputable def vertexDiffPoly {n m : ℕ} (G : SimpleGraph (Fin n)) (e : Fin m ≃ G.edgeSet) :
    MvPolynomial (Fin m) ℤ :=
  ∏ u : Fin n, ∏ v ∈ Finset.Ioi u, (vertexSumPoly G e v - vertexSumPoly G e u)

/-- The edge-distinctness Vandermonde polynomial `Δ_E(x) = ∏_{0 ≤ i < j < m} (x_j - x_i)`. -/
noncomputable def edgeVandermondePoly (m : ℕ) : MvPolynomial (Fin m) ℤ :=
  ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (X j - X i)

/-- Hefetz's combined polynomial `Q_G(x) = Δ_E(x) · P_G(x)`. -/
noncomputable def hefetzPoly {n m : ℕ} (G : SimpleGraph (Fin n)) (e : Fin m ≃ G.edgeSet) :
    MvPolynomial (Fin m) ℤ :=
  edgeVandermondePoly m * vertexDiffPoly G e

/-- The top box monomial `x_0^{n-1} ⋯ x_{n-1}^{n-1}` on `Fin n`. -/
noncomputable def boxMonomial (n : ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun _ => n - 1)

/-- The staircase monomial `x_0^{π(0)} ⋯ x_{n-1}^{π(n-1)}` indexed by `π ∈ S_n`. -/
noncomputable def staircaseMonomial (n : ℕ) (π : Equiv.Perm (Fin n)) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (π i : ℕ))

/-- Raw `P_G` staircase coefficient `c_π(P) = [∏_i x_i^{π(i)}] P(x)`. -/
noncomputable def rawStaircaseCoeff (n : ℕ) (P : MvPolynomial (Fin n) ℤ)
    (π : Equiv.Perm (Fin n)) : ℤ :=
  P.coeff (staircaseMonomial n π)

/-- Hefetz's top-degree box coefficient `c_box(P) = [(x_0 ⋯ x_{n-1})^{n-1}] (Δ_E(x) · P(x))`. -/
noncomputable def hefetzBoxCoeff (n : ℕ) (P : MvPolynomial (Fin n) ℤ) : ℤ :=
  (edgeVandermondePoly n * P).coeff (boxMonomial n)

@[simp]
theorem boxMonomial_apply (n : ℕ) (i : Fin n) : boxMonomial n i = n - 1 := rfl

@[simp]
theorem staircaseMonomial_apply (n : ℕ) (π : Equiv.Perm (Fin n)) (i : Fin n) :
    staircaseMonomial n π i = (π i : ℕ) := rfl

/-- Evaluating `edgeVandermondePoly m` gives `∏_{i < j} (x j - x i)`. -/
theorem eval_edgeVandermondePoly (m : ℕ) (x : Fin m → ℤ) :
    eval x (edgeVandermondePoly m) = ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (x j - x i) := by
  unfold edgeVandermondePoly
  simp [map_prod]

/-- `edgeVandermondePoly m` is the determinant of the Vandermonde matrix on `X`. -/
theorem edgeVandermondePoly_eq_det_vandermonde (m : ℕ) :
    edgeVandermondePoly m =
      (Matrix.vandermonde (X : Fin m → MvPolynomial (Fin m) ℤ)).det := by
  rw [Matrix.det_vandermonde]
  rfl

/-- `edgeVandermondePoly m` is alternating under variable permutations:
`rename σ (Δ_E) = sgn(σ) • Δ_E`. -/
theorem rename_edgeVandermondePoly (m : ℕ) (σ : Equiv.Perm (Fin m)) :
    rename σ (edgeVandermondePoly m) = (Equiv.Perm.sign σ : ℤ) • edgeVandermondePoly m := by
  rw [edgeVandermondePoly_eq_det_vandermonde]
  have hdet := RingHom.map_det (rename σ : MvPolynomial (Fin m) ℤ →ₐ[ℤ] MvPolynomial (Fin m) ℤ).toRingHom
    (Matrix.vandermonde (X : Fin m → MvPolynomial (Fin m) ℤ))
  change (rename σ : MvPolynomial (Fin m) ℤ →ₐ[ℤ] MvPolynomial (Fin m) ℤ).toRingHom _ = _
  rw [hdet]
  have hmat : (rename σ : MvPolynomial (Fin m) ℤ →ₐ[ℤ] MvPolynomial (Fin m) ℤ).toRingHom.mapMatrix
      (Matrix.vandermonde (X : Fin m → MvPolynomial (Fin m) ℤ)) =
      (Matrix.vandermonde (X : Fin m → MvPolynomial (Fin m) ℤ)).submatrix σ id := by
    ext i j
    simp [Matrix.vandermonde_apply, Matrix.submatrix_apply]
  rw [hmat, Matrix.det_permute]
  simp [zsmul_eq_mul]

/-- The number of pairs `0 ≤ i < j < n` equals `n.choose 2`. -/
theorem card_pairs_lt (n : ℕ) :
    (∑ i : Fin n, (Finset.Ioi i).card) = Nat.choose n 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ, Nat.choose_succ_succ, Nat.choose_one_right]
    have h0 : (Finset.Ioi (0 : Fin (n + 1))).card = n := by
      have hcard : (Finset.Ioi (0 : Fin (n + 1))).card = (Finset.univ.erase (0 : Fin (n + 1))).card := by
        congr 1
        ext x
        simp
      rw [hcard, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
      omega
    rw [h0]
    congr 1
    rw [← ih]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.card_bij (fun j _ => j.pred (by
      have hj : i.succ < j := Finset.mem_Ioi.mp ‹_›
      intro h0
      rw [h0] at hj
      exact Nat.not_lt_zero _ hj)) ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Ioi] at hj ⊢
      have hlt : i.1 + 1 < j.1 := hj
      change i.1 < j.1 - 1
      omega
    · intro a ha b hb hab
      have ha0 : a ≠ 0 := by
        have := Finset.mem_Ioi.mp ha
        intro h; rw [h] at this; exact Nat.not_lt_zero _ this
      have hb0 : b ≠ 0 := by
        have := Finset.mem_Ioi.mp hb
        intro h; rw [h] at this; exact Nat.not_lt_zero _ this
      have := congrArg Fin.succ hab
      simpa [Fin.succ_pred] using this
    · intro j hj
      refine ⟨j.succ, ?_, by simp⟩
      rw [Finset.mem_Ioi] at hj ⊢
      exact Fin.succ_lt_succ_iff.mpr hj

/-- `edgeVandermondePoly m` is homogeneous of degree `m.choose 2`. -/
theorem edgeVandermondePoly_isHomogeneous (m : ℕ) :
    (edgeVandermondePoly m).IsHomogeneous (Nat.choose m 2) := by
  unfold edgeVandermondePoly
  rw [← card_pairs_lt m]
  refine IsHomogeneous.prod Finset.univ _ (fun i => (Finset.Ioi i).card) (fun i _ => ?_)
  have hcard : (Finset.Ioi i).card = ∑ _ ∈ Finset.Ioi i, 1 := by simp
  rw [hcard]
  refine IsHomogeneous.prod (Finset.Ioi i) _ (fun _ => 1) (fun j _ => ?_)
  exact (isHomogeneous_X ℤ j).sub (isHomogeneous_X ℤ i)

/-- Total degree of `edgeVandermondePoly m` is at most `m.choose 2`. -/
theorem totalDegree_edgeVandermondePoly_le (m : ℕ) :
    (edgeVandermondePoly m).totalDegree ≤ Nat.choose m 2 :=
  (edgeVandermondePoly_isHomogeneous m).totalDegree_le

/-- `vertexSumPoly G e v` is homogeneous of degree `1`. -/
theorem vertexSumPoly_isHomogeneous {n m : ℕ} (G : SimpleGraph (Fin n)) (e : Fin m ≃ G.edgeSet)
    (v : Fin n) : (vertexSumPoly G e v).IsHomogeneous 1 := by
  unfold vertexSumPoly
  refine IsHomogeneous.sum _ _ _ (fun i _ => ?_)
  split_ifs
  · exact isHomogeneous_X ℤ i
  · exact isHomogeneous_zero (Fin m) ℤ 1

/-- `vertexDiffPoly G e` is homogeneous of degree `n.choose 2`. -/
theorem vertexDiffPoly_isHomogeneous {n m : ℕ} (G : SimpleGraph (Fin n)) (e : Fin m ≃ G.edgeSet) :
    (vertexDiffPoly G e).IsHomogeneous (Nat.choose n 2) := by
  unfold vertexDiffPoly
  rw [← card_pairs_lt n]
  refine IsHomogeneous.prod Finset.univ _ (fun u => (Finset.Ioi u).card) (fun u _ => ?_)
  have hcard : (Finset.Ioi u).card = ∑ _ ∈ Finset.Ioi u, 1 := by simp
  rw [hcard]
  refine IsHomogeneous.prod (Finset.Ioi u) _ (fun _ => 1) (fun v _ => ?_)
  exact (vertexSumPoly_isHomogeneous G e v).sub (vertexSumPoly_isHomogeneous G e u)

/-- Total degree of `hefetzPoly G e` is at most `m.choose 2 + n.choose 2`. -/
theorem totalDegree_hefetzPoly_le {n m : ℕ} (G : SimpleGraph (Fin n)) (e : Fin m ≃ G.edgeSet) :
    (hefetzPoly G e).totalDegree ≤ Nat.choose m 2 + Nat.choose n 2 := by
  unfold hefetzPoly
  exact ((edgeVandermondePoly_isHomogeneous m).mul (vertexDiffPoly_isHomogeneous G e)).totalDegree_le

/-- Degree of `boxMonomial n` equals `2 * n.choose 2`. -/
theorem degree_boxMonomial (n : ℕ) :
    Finsupp.degree (boxMonomial n) = 2 * Nat.choose n 2 := by
  rw [Finsupp.degree_apply,
    Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by simpa using hi)]
  simp only [boxMonomial_apply, Finset.sum_const, Finset.card_fin, smul_eq_mul]
  rw [Nat.choose_two_right]
  have hdiv : 2 ∣ n * (n - 1) := Nat.even_mul_pred_self n |>.two_dvd
  omega

/-- Degree of `staircaseMonomial n π` equals `n.choose 2`. -/
theorem degree_staircaseMonomial (n : ℕ) (π : Equiv.Perm (Fin n)) :
    Finsupp.degree (staircaseMonomial n π) = Nat.choose n 2 := by
  rw [Finsupp.degree_apply,
    Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by simpa using hi)]
  simp only [staircaseMonomial_apply]
  rw [Fintype.sum_equiv π (fun i => (π i : ℕ)) (fun j => (j : ℕ)) (fun _ => rfl)]
  rw [Fin.sum_univ_eq_sum_range (fun k => k) n, Finset.sum_range_id, Nat.choose_two_right]

/-- Evaluating `vertexSumPoly` on natural-number edge labels reproduces `vertexSum`. -/
theorem eval_vertexSumPoly_nat {n m : ℕ} (G : SimpleGraph (Fin n)) [Fintype G.edgeSet]
    (e : Fin m ≃ G.edgeSet) (f : Fin m → ℕ) (v : Fin n) :
    eval (fun i => (f i : ℤ)) (vertexSumPoly G e v) =
      (vertexSum G (fun ed => f (e.symm ed)) v : ℤ) := by
  unfold vertexSumPoly vertexSum
  rw [map_sum, Nat.cast_sum]
  rw [← Fintype.sum_equiv e (fun i => eval (fun j => (f j : ℤ))
    (if v ∈ ((e i : G.edgeSet) : Sym2 (Fin n)) then X i else 0)) _ (fun i => ?_)]
  simp only [Equiv.symm_apply_apply]
  split_ifs <;> simp

end HefetzPolys

/-! ## Section 2: Theorem 2.1 — Hefetz Degree-Gap & Star Pigeonhole Obstruction -/

section DegreeGapAndStars

/-- The Hefetz degree gap `Γ(n, m) = C(n, 2) - C(m, 2) ∈ ℤ` (`m1-report.md` Theorem 2.1). -/
def hefetzDegreeGap (n m : ℕ) : ℤ :=
  (Nat.choose n 2 : ℤ) - (Nat.choose m 2 : ℤ)

/-- Helper: `2 * C(k, 2) = k * (k - 1)`. -/
theorem two_mul_choose_two (k : ℕ) : 2 * Nat.choose k 2 = k * (k - 1) := by
  rw [Nat.choose_two_right]
  have hdiv : 2 ∣ k * (k - 1) := Nat.even_mul_pred_self k |>.two_dvd
  omega

/-- Theorem 2.1(1): For `n ≥ 2`, `Γ(n, m) ≤ 0 ↔ n ≤ m`. -/
theorem hefetzDegreeGap_le_zero_iff {n m : ℕ} (hn : 2 ≤ n) :
    hefetzDegreeGap n m ≤ 0 ↔ n ≤ m := by
  unfold hefetzDegreeGap
  have h1 := two_mul_choose_two n
  have h2 := two_mul_choose_two m
  constructor
  · intro hle
    have hmul : n * (n - 1) ≤ m * (m - 1) := by omega
    by_contra hlt
    have hstrict : m * (m - 1) < n * (n - 1) := by
      have hpos : 0 < n - 1 := by omega
      have hlt1 : m < n := by omega
      calc m * (m - 1) ≤ m * (n - 1) := Nat.mul_le_mul_left m (by omega)
        _ < n * (n - 1) := Nat.mul_lt_mul_of_pos_right hlt1 hpos
    omega
  · intro hnm
    have hmul : n * (n - 1) ≤ m * (m - 1) := Nat.mul_le_mul hnm (Nat.sub_le_sub_right hnm 1)
    omega

/-- Theorem 2.1(1): Among connected graphs (`n ≥ 2`), `Γ(n, m) = 0 ↔ m = n` (unicyclic). -/
theorem hefetzDegreeGap_eq_zero_iff {n m : ℕ} (hn : 2 ≤ n) :
    hefetzDegreeGap n m = 0 ↔ n = m := by
  unfold hefetzDegreeGap
  have h1 := two_mul_choose_two n
  have h2 := two_mul_choose_two m
  constructor
  · intro heq
    have hmul : n * (n - 1) = m * (m - 1) := by omega
    rcases lt_trichotomy n m with hlt | rfl | hgt
    · have hstrict : n * (n - 1) < m * (m - 1) := by
        calc n * (n - 1) ≤ n * (m - 1) := Nat.mul_le_mul_left n (by omega)
          _ < m * (m - 1) := Nat.mul_lt_mul_of_pos_right hlt (by omega)
      omega
    · rfl
    · have hstrict : m * (m - 1) < n * (n - 1) := by
        calc m * (m - 1) ≤ m * (n - 1) := Nat.mul_le_mul_left m (by omega)
          _ < n * (n - 1) := Nat.mul_lt_mul_of_pos_right hgt (by omega)
      omega
  · rintro rfl; omega

/-- Theorem 2.1(2): For every `n ≥ 2`, `Γ(n, n - 1) = n - 1 > 0`. -/
theorem hefetzDegreeGap_tree {n : ℕ} (hn : 2 ≤ n) :
    hefetzDegreeGap n (n - 1) = (n : ℤ) - 1 := by
  unfold hefetzDegreeGap
  have h1 := two_mul_choose_two n
  have h2 := two_mul_choose_two (n - 1)
  have hsub : n - 1 - 1 = n - 2 := by omega
  have hmul : n * (n - 1) = (n - 1) * (n - 2) + 2 * (n - 1) := by
    cases n with
    | zero => omega
    | succ k =>
      cases k with
      | zero => omega
      | succ r => simp; ring
  rw [hsub] at h2
  omega

/-- Theorem 2.1(2) on actual `SimpleGraph (Fin n)` trees: every tree `T` on `n ≥ 2` vertices
has `Γ(T) = n - 1 > 0`. -/
theorem hefetzDegreeGap_isTree {n : ℕ} (hn : 2 ≤ n) (T : SimpleGraph (Fin n))
    [Fintype T.edgeSet] (hT : T.IsTree) :
    hefetzDegreeGap n T.edgeFinset.card = (n : ℤ) - 1 ∧
      0 < hefetzDegreeGap n T.edgeFinset.card := by
  have hm : T.edgeFinset.card = n - 1 := by
    have h := hT.card_edgeFinset
    rw [Fintype.card_fin] at h
    omega
  rw [hm, hefetzDegreeGap_tree hn]
  omega

/-- Box-capacity bound: every monomial `d` in `{0, ..., m - 1}^m` has total degree
at most `m * (m - 1) = 2 * C(m, 2)`. -/
theorem box_capacity_le (m : ℕ) (d : Fin m →₀ ℕ) (hd : ∀ i : Fin m, d i ≤ m - 1) :
    Finsupp.degree d ≤ 2 * Nat.choose m 2 := by
  rw [Finsupp.degree_apply,
    Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by simpa using hi),
    two_mul_choose_two]
  calc ∑ i : Fin m, d i ≤ ∑ _i : Fin m, (m - 1) := Finset.sum_le_sum fun i _ => hd i
    _ = m * (m - 1) := by simp

/-- Theorem 2.1(1)–(2): Whenever `Γ(n, m) > 0` (in particular, for every tree on `n ≥ 2`
vertices), zero `{0, ..., m - 1}^m`-bounded monomials exist at degree `C(m, 2) + C(n, 2)`. -/
theorem no_box_monomial_of_degreeGap_pos {n m : ℕ} (hgap : 0 < hefetzDegreeGap n m)
    (d : Fin m →₀ ℕ) (hd : ∀ i : Fin m, d i ≤ m - 1) :
    Finsupp.degree d ≠ Nat.choose m 2 + Nat.choose n 2 := by
  have hle := box_capacity_le m d hd
  unfold hefetzDegreeGap at hgap
  omega

/-- The star graph `K_{1, m}` on `Fin (m + 1)` with center `0` and leaves `1, ..., m`. -/
def starGraph (m : ℕ) : SimpleGraph (Fin (m + 1)) where
  Adj u v := (u.1 = 0 ∧ v.1 ≠ 0) ∨ (v.1 = 0 ∧ u.1 ≠ 0)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => Or.elim h (fun h1 => h1.2 h1.1) (fun h1 => h1.2 h1.1)⟩

instance instDecidableRelStarGraph (m : ℕ) : DecidableRel (starGraph m).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

/-- Edge equivalence `Fin m ≃ (starGraph m).edgeSet` sending `i ↦ {0, i.succ}`. -/
noncomputable def starEdgeEquiv (m : ℕ) : Fin m ≃ (starGraph m).edgeSet :=
  Equiv.ofBijective
    (fun i => ⟨s((0 : Fin (m + 1)), i.succ),
      (starGraph m).mem_edgeSet.mpr (Or.inl ⟨rfl, Fin.val_ne_of_ne (Fin.succ_ne_zero i)⟩)⟩)
    (by
      constructor
      · intro i j hij
        have hval := congrArg Subtype.val hij
        rcases Sym2.eq_iff.mp hval with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact Fin.succ_injective _ h2
        · exfalso; exact Fin.succ_ne_zero j h1.symm
      · rintro ⟨e, he⟩
        induction e using Sym2.ind with
        | _ u v =>
          have hadj : (starGraph m).Adj u v := (starGraph m).mem_edgeSet.mp he
          rcases hadj with ⟨hu, hv⟩ | ⟨hv, hu⟩
          · have hu0 : u = 0 := Fin.ext hu
            have hvne : v ≠ 0 := fun h => hv (congrArg Fin.val h)
            refine ⟨v.pred hvne, Subtype.ext ?_⟩
            simp [hu0, Fin.succ_pred]
          · have hv0 : v = 0 := Fin.ext hv
            have hune : u ≠ 0 := fun h => hu (congrArg Fin.val h)
            refine ⟨u.pred hune, Subtype.ext ?_⟩
            simp [hv0, Fin.succ_pred, Sym2.eq_swap])

/-- `K_{1, m}` has exactly `m` edges. -/
theorem starGraph_edgeFinset_card (m : ℕ) : (starGraph m).edgeFinset.card = m := by
  rw [SimpleGraph.edgeFinset_card, ← Fintype.card_congr (starEdgeEquiv m), Fintype.card_fin]

/-- The reduced star polynomial `R_{K_{1,m}}(x) = ∏_{j=0}^{m-1} ∑_{i ≠ j} x_i`. -/
noncomputable def starReducedPoly (m : ℕ) : MvPolynomial (Fin m) ℤ :=
  ∏ j : Fin m, ∑ i ∈ Finset.univ.erase j, X i

/-- Theorem 2.1(2): Evaluating `R_{K_{1,m}}` without `Δ_E` at `(1, ..., 1)` yields `(m - 1)^m`,
failing to enforce edge injectivity (`R_{K_{1,3}}(1, 1, 1) = 8 ≠ 0`). -/
theorem eval_ones_starReducedPoly (m : ℕ) :
    eval (fun _ => (1 : ℤ)) (starReducedPoly m) = ((m : ℤ) - 1) ^ m := by
  unfold starReducedPoly
  rw [map_prod]
  have hterm : ∀ j : Fin m,
      eval (fun _ => (1 : ℤ)) (∑ i ∈ Finset.univ.erase j, (X i : MvPolynomial (Fin m) ℤ)) =
        (m : ℤ) - 1 := by
    intro j
    rw [map_sum]
    simp only [eval_X, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j),
      Finset.card_fin, nsmul_eq_mul, mul_one]
    have hm : 1 ≤ m := Fin.pos j
    omega
  simp_rw [hterm]
  simp

/-- `starReducedPoly m` is symmetric under every edge permutation `σ ∈ S_m`. -/
theorem rename_starReducedPoly (m : ℕ) (σ : Equiv.Perm (Fin m)) :
    rename σ (starReducedPoly m) = starReducedPoly m := by
  unfold starReducedPoly
  rw [map_prod]
  refine Fintype.prod_equiv σ _ _ fun j => ?_
  rw [map_sum]
  refine Finset.sum_bij (fun i _ => σ i) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_erase] at hi ⊢
    exact ⟨fun h => hi.1 (σ.injective h), Finset.mem_univ _⟩
  · intro a _ b _ hab; exact σ.injective hab
  · intro k hk
    rw [Finset.mem_erase] at hk
    refine ⟨σ.symm k, ?_, by simp⟩
    rw [Finset.mem_erase]
    exact ⟨fun h => hk.1 (by rw [← h]; simp), Finset.mem_univ _⟩
  · intro i _; simp

/-- `starReducedPoly m` is homogeneous of degree `m`. -/
theorem starReducedPoly_isHomogeneous (m : ℕ) :
    (starReducedPoly m).IsHomogeneous m := by
  unfold starReducedPoly
  have hm : m = ∑ _ : Fin m, 1 := by simp
  conv_rhs => rw [hm]
  refine IsHomogeneous.prod Finset.univ _ (fun _ => 1) (fun j _ => ?_)
  exact IsHomogeneous.sum _ _ _ (fun i _ => isHomogeneous_X ℤ i)

/-- Exact polynomial factorization on stars `K_{1,m}`:
`Δ_E(x) · R_{K_{1,m}}(x) = (-1)^m · P_{K_{1,m}}(x)`. -/
theorem edgeVandermonde_mul_starReducedPoly (m : ℕ) :
    edgeVandermondePoly m * starReducedPoly m =
      (-1 : MvPolynomial (Fin m) ℤ) ^ m * vertexDiffPoly (starGraph m) (starEdgeEquiv m) := by
  have hs0 : vertexSumPoly (starGraph m) (starEdgeEquiv m) 0 = ∑ i : Fin m, X i := by
    unfold vertexSumPoly
    refine Finset.sum_congr rfl fun i _ => ?_
    have hmem : (0 : Fin (m + 1)) ∈ ((starEdgeEquiv m i : (starGraph m).edgeSet) :
        Sym2 (Fin (m + 1))) := by
      simp [starEdgeEquiv]
    simp [hmem]
  have hs_succ : ∀ j : Fin m,
      vertexSumPoly (starGraph m) (starEdgeEquiv m) j.succ = X j := by
    intro j
    unfold vertexSumPoly
    rw [Finset.sum_eq_single j]
    · have hmem : j.succ ∈ ((starEdgeEquiv m j : (starGraph m).edgeSet) : Sym2 (Fin (m + 1))) := by
        simp [starEdgeEquiv]
      simp [hmem]
    · intro i _ hij
      have hnot : j.succ ∉ ((starEdgeEquiv m i : (starGraph m).edgeSet) : Sym2 (Fin (m + 1))) := by
        simp only [starEdgeEquiv, Equiv.ofBijective_apply, Sym2.mem_iff]
        rintro (h | h)
        · exact Fin.succ_ne_zero j h
        · exact hij (Fin.succ_injective _ h).symm
      simp [hnot]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hP : vertexDiffPoly (starGraph m) (starEdgeEquiv m) =
      (∏ j : Fin m, (X j - ∑ i : Fin m, X i)) * edgeVandermondePoly m := by
    unfold vertexDiffPoly
    rw [Fin.prod_univ_succ]
    congr 1
    · rw [hs0]
      refine Finset.prod_bij (fun v hv => v.pred (by
        have := Finset.mem_Ioi.mp hv
        intro h; rw [h] at this; exact Nat.not_lt_zero _ this)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a ha b hb hab
        have ha0 : a ≠ 0 := fun h => by
          have := Finset.mem_Ioi.mp ha; rw [h] at this; exact Nat.not_lt_zero _ this
        have hb0 : b ≠ 0 := fun h => by
          have := Finset.mem_Ioi.mp hb; rw [h] at this; exact Nat.not_lt_zero _ this
        have := congrArg Fin.succ hab
        simpa [Fin.succ_pred] using this
      · intro j _
        refine ⟨j.succ, ?_, by simp⟩
        rw [Finset.mem_Ioi]
        exact Fin.succ_pos j
      · intro v hv
        have hv0 : v ≠ 0 := fun h => by
          have := Finset.mem_Ioi.mp hv; rw [h] at this; exact Nat.not_lt_zero _ this
        conv_lhs => rw [← Fin.succ_pred v hv0]
        rw [hs_succ]
    · unfold edgeVandermondePoly
      refine Finset.prod_congr rfl fun i _ => ?_
      refine Finset.prod_bij (fun v hv => v.pred (by
        have := Finset.mem_Ioi.mp hv
        intro h; rw [h] at this; exact Nat.not_lt_zero _ this)) ?_ ?_ ?_ ?_
      · intro v hv
        rw [Finset.mem_Ioi] at hv ⊢
        have hlt : i.1 + 1 < v.1 := hv
        change i.1 < v.1 - 1
        omega
      · intro a ha b hb hab
        have ha0 : a ≠ 0 := fun h => by
          have := Finset.mem_Ioi.mp ha; rw [h] at this; exact Nat.not_lt_zero _ this
        have hb0 : b ≠ 0 := fun h => by
          have := Finset.mem_Ioi.mp hb; rw [h] at this; exact Nat.not_lt_zero _ this
        have := congrArg Fin.succ hab
        simpa [Fin.succ_pred] using this
      · intro j hj
        refine ⟨j.succ, ?_, by simp⟩
        rw [Finset.mem_Ioi] at hj ⊢
        exact Fin.succ_lt_succ_iff.mpr hj
      · intro v hv
        have hv0 : v ≠ 0 := fun h => by
          have := Finset.mem_Ioi.mp hv; rw [h] at this; exact Nat.not_lt_zero _ this
        conv_lhs => rw [← Fin.succ_pred v hv0]
        rw [hs_succ, hs_succ]
  have hneg : ∀ j : Fin m,
      (X j - ∑ i : Fin m, (X i : MvPolynomial (Fin m) ℤ)) =
        (-1 : MvPolynomial (Fin m) ℤ) * ∑ i ∈ Finset.univ.erase j, X i := by
    intro j
    have hsplit := Finset.add_sum_erase Finset.univ (fun i : Fin m => (X i : MvPolynomial (Fin m) ℤ))
      (Finset.mem_univ j)
    rw [← hsplit]
    ring
  rw [hP]
  simp_rw [hneg, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  have hsq : (-1 : MvPolynomial (Fin m) ℤ) ^ m * (-1 : MvPolynomial (Fin m) ℤ) ^ m = 1 := by
    rw [← mul_pow]
    simp
  unfold starReducedPoly
  calc edgeVandermondePoly m * ∏ j : Fin m, ∑ i ∈ Finset.univ.erase j, X i
      = ((-1 : MvPolynomial (Fin m) ℤ) ^ m * (-1 : MvPolynomial (Fin m) ℤ) ^ m) *
          (edgeVandermondePoly m * ∏ j : Fin m, ∑ i ∈ Finset.univ.erase j, X i) := by
          rw [hsq, one_mul]
    _ = (-1 : MvPolynomial (Fin m) ℤ) ^ m *
          (((-1 : MvPolynomial (Fin m) ℤ) ^ m * ∏ j : Fin m, ∑ i ∈ Finset.univ.erase j, X i) *
            edgeVandermondePoly m) := by ring

/-- Theorem 2.1(2) (Star Pigeonhole + Skew-Symmetry Vanishing):
For every `m ≥ 1` and every `{0, ..., m - 1}^m`-bounded monomial `d`, the coefficient of `d`
in `Δ_E(x) · R_{K_{1,m}}(x)` (and equivalently in `P_{K_{1,m}}(x)`) vanishes identically. -/
theorem star_alternating_pigeonhole_vanishing (m : ℕ) (hm : 1 ≤ m)
    (d : Fin m →₀ ℕ) (hd : ∀ i : Fin m, d i ≤ m - 1) :
    (edgeVandermondePoly m * starReducedPoly m).coeff d = 0 ∧
      (vertexDiffPoly (starGraph m) (starEdgeEquiv m)).coeff d = 0 := by
  have hprod : (edgeVandermondePoly m * starReducedPoly m).coeff d = 0 := by
    have hhom : (edgeVandermondePoly m * starReducedPoly m).IsHomogeneous (Nat.choose m 2 + m) :=
      (edgeVandermondePoly_isHomogeneous m).mul (starReducedPoly_isHomogeneous m)
    by_cases hdeg : Finsupp.degree d = Nat.choose m 2 + m
    · -- Pigeonhole: sum of m exponents in {0..m-1} is C(m,2) + m > C(m,2), so two exponents agree
      have hnotinj : ¬Function.Injective (fun i : Fin m => d i) := by
        intro hinj
        let f : Fin m → Fin m := fun i => ⟨d i, by have := hd i; omega⟩
        have hfinj : Function.Injective f := fun a b hab => hinj (congrArg Fin.val hab)
        have hf_bij : Function.Bijective f :=
          (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, rfl⟩
        let σ : Equiv.Perm (Fin m) := Equiv.ofBijective f hf_bij
        have hsum : Finsupp.degree d = Nat.choose m 2 := by
          rw [Finsupp.degree_apply,
            Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by simpa using hi)]
          have hfeq : (fun i : Fin m => d i) = (fun i : Fin m => (σ i : ℕ)) := by
            funext i; rfl
          rw [hfeq, Fintype.sum_equiv σ (fun i => (σ i : ℕ)) (fun j => (j : ℕ)) (fun _ => rfl),
            Fin.sum_univ_eq_sum_range (fun k => k) m, Finset.sum_range_id, Nat.choose_two_right]
        omega
      rw [Function.Injective] at hnotinj
      push Not at hnotinj
      rcases hnotinj with ⟨a, b, hab_eq, hab_ne⟩
      let τ : Equiv.Perm (Fin m) := Equiv.swap a b
      have hmap : Finsupp.mapDomain τ d = d := by
        ext i
        rw [Finsupp.mapDomain_equiv_apply]
        by_cases hia : i = a
        · subst hia; simp [τ, hab_eq]
        · by_cases hib : i = b
          · subst hib; simp [τ, hab_eq]
          · simp [τ, Equiv.swap_apply_of_ne_of_ne hia hib]
      have hren : rename τ (edgeVandermondePoly m * starReducedPoly m) =
          -(edgeVandermondePoly m * starReducedPoly m) := by
        rw [map_mul, rename_edgeVandermondePoly, rename_starReducedPoly,
          Equiv.Perm.sign_swap hab_ne]
        simp
      have hcoeff : (edgeVandermondePoly m * starReducedPoly m).coeff d =
          -((edgeVandermondePoly m * starReducedPoly m).coeff d) := by
        have h1 : (rename τ (edgeVandermondePoly m * starReducedPoly m)).coeff
            (Finsupp.mapDomain τ d) = (edgeVandermondePoly m * starReducedPoly m).coeff d :=
          coeff_rename_mapDomain τ τ.injective _ d
        rw [hren, hmap, coeff_neg] at h1
        exact h1.symm
      omega
    · exact hhom.coeff_eq_zero hdeg
  refine ⟨hprod, ?_⟩
  rw [edgeVandermonde_mul_starReducedPoly] at hprod
  have hneg_pow : ((-1 : MvPolynomial (Fin m) ℤ) ^ m *
      vertexDiffPoly (starGraph m) (starEdgeEquiv m)).coeff d =
      (-1 : ℤ) ^ m * (vertexDiffPoly (starGraph m) (starEdgeEquiv m)).coeff d := by
    have hC : (-1 : MvPolynomial (Fin m) ℤ) ^ m = C ((-1 : ℤ) ^ m) := by
      rw [map_pow, map_neg, map_one]
    rw [hC, coeff_C_mul]
  rw [hneg_pow] at hprod
  rcases mul_eq_zero.mp hprod with hpow | hP
  · exfalso
    have hne : ((-1 : ℤ) ^ m) ≠ 0 := pow_ne_zero m (by omega)
    exact hne hpow
  · exact hP

end DegreeGapAndStars

/-! ## Section 3: Theorem 2.2 — Equal-Cardinality (`|V| = |E|`) Vandermonde Antisymmetrization & Alon CN Certification -/

section VandermondeAntisymmetrization

/-- Expanding `edgeVandermondePoly n` as a signed sum of staircase monomials over `S_n`. -/
theorem edgeVandermondePoly_eq_sum_perm (n : ℕ) :
    edgeVandermondePoly n =
      ∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : ℤ) • monomial (staircaseMonomial n σ) (1 : ℤ) := by
  rw [edgeVandermondePoly_eq_det_vandermonde, ← Matrix.det_transpose, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  have hprod : (∏ i : Fin n,
      (Matrix.vandermonde (X : Fin n → MvPolynomial (Fin n) ℤ)).transpose (σ i) i) =
      ∏ i : Fin n, (X i : MvPolynomial (Fin n) ℤ) ^ (σ i : ℕ) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [Matrix.transpose_apply, Matrix.vandermonde_apply]
  rw [hprod]
  have hmon : monomial (staircaseMonomial n σ) (1 : ℤ) =
      ∏ i : Fin n, (X i : MvPolynomial (Fin n) ℤ) ^ (staircaseMonomial n σ i) := by
    rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rw [hmon]
  rfl

/-- Sign of the order-reversing permutation `Fin.revPerm` on `Fin n` is `(-1)^C(n, 2)`. -/
theorem sign_fin_revPerm (n : ℕ) :
    (Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤ) = (-1 : ℤ) ^ Nat.choose n 2 := by
  have hren1 := rename_edgeVandermondePoly n (Fin.revPerm (n := n))
  have hren2 : rename (Fin.revPerm (n := n)) (edgeVandermondePoly n) =
      (-1 : ℤ) ^ Nat.choose n 2 • edgeVandermondePoly n := by
    unfold edgeVandermondePoly
    rw [map_prod]
    simp_rw [map_prod, map_sub, rename_X]
    have hpair : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        ((X (Fin.revPerm j) : MvPolynomial (Fin n) ℤ) - X (Fin.revPerm i))) =
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (-((X j : MvPolynomial (Fin n) ℤ) - X i)) := by
      rw [Finset.prod_sigma', Finset.prod_sigma']
      refine Finset.prod_bij (fun p _ => ⟨p.2.rev, p.1.rev⟩) ?_ ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_sigma] at hp ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [Finset.mem_Ioi] at hp ⊢
        exact Fin.rev_lt_rev.mpr hp.2
      · intro a _ b _ hab
        rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at hab
        have h1 : a1 = b1 := Fin.rev_injective hab.2
        have h2 : a2 = b2 := Fin.rev_injective hab.1
        subst h1; subst h2; rfl
      · intro q hq
        rw [Finset.mem_sigma] at hq
        refine ⟨⟨q.2.rev, q.1.rev⟩, ?_, by simp⟩
        rw [Finset.mem_sigma]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [Finset.mem_Ioi] at hq ⊢
        exact Fin.rev_lt_rev.mpr hq.2
      · intro p _
        dsimp [Fin.revPerm]
        ring
    rw [hpair]
    simp_rw [Finset.prod_neg, Finset.prod_mul_distrib]
    have hpow : (∏ i : Fin n, (-1 : MvPolynomial (Fin n) ℤ) ^ (Finset.Ioi i).card) =
        (-1 : MvPolynomial (Fin n) ℤ) ^ Nat.choose n 2 := by
      rw [Finset.prod_pow_eq_pow_sum, card_pairs_lt]
    rw [hpow]
    simp [zsmul_eq_mul]
  have h1coeff : (edgeVandermondePoly n).coeff (staircaseMonomial n 1) = 1 := by
    rw [edgeVandermondePoly_eq_sum_perm, coeff_sum]
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
    · simp [coeff_monomial]
    · intro σ _ hσ
      rw [coeff_smul, coeff_monomial, ite_eq_right]
      · simp
      · intro heq
        apply hσ
        ext i
        have := congrArg (fun f : Fin n →₀ ℕ => f i) heq
        simpa [staircaseMonomial] using this
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hboth := congrArg (fun p : MvPolynomial (Fin n) ℤ => p.coeff (staircaseMonomial n 1))
    (hren1.symm.trans hren2)
  simp only [coeff_smul, h1coeff, smul_eq_mul, mul_one] at hboth
  exact hboth

/-- Complementary staircase monomials satisfy `staircaseMonomial n σ + staircaseMonomial n (revPerm * σ) = boxMonomial n`. -/
theorem staircaseMonomial_add_rev (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    staircaseMonomial n σ + staircaseMonomial n (Fin.revPerm * σ) = boxMonomial n := by
  ext i
  simp only [Finsupp.add_apply, staircaseMonomial_apply, boxMonomial_apply,
    Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.val_rev]
  have hlt := (σ i).2
  omega

/-- Theorem 2.2 (Vandermonde Antisymmetrization Identity):
For every `P ∈ ℤ[x_0, ..., x_{n-1}]` (in particular `P = P_G` for any finite simple graph `G`
with equally many vertices and edges `m = n`, including disconnected graphs; connected unicyclic
graphs are a special case),
`c_box(P) = (-1)^C(n, 2) · ∑_{π ∈ S_n} sgn(π) · c_π(P)`. -/
theorem vandermonde_antisymmetrization (n : ℕ) (P : MvPolynomial (Fin n) ℤ) :
    hefetzBoxCoeff n P =
      (-1 : ℤ) ^ Nat.choose n 2 *
        ∑ π : Equiv.Perm (Fin n), (Equiv.Perm.sign π : ℤ) * rawStaircaseCoeff n P π := by
  unfold hefetzBoxCoeff
  rw [edgeVandermondePoly_eq_sum_perm, Finset.sum_mul, coeff_sum]
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      (((Equiv.Perm.sign σ : ℤ) • monomial (staircaseMonomial n σ) (1 : ℤ)) * P).coeff
          (boxMonomial n) =
        (Equiv.Perm.sign σ : ℤ) * rawStaircaseCoeff n P (Fin.revPerm * σ) := by
    intro σ
    rw [smul_mul_assoc, coeff_smul, smul_eq_mul]
    congr 1
    rw [← staircaseMonomial_add_rev n σ, coeff_monomial_mul', one_mul]
    simp only [le_add_iff_nonneg_right, zero_le, ↓reduceIte, add_tsub_cancel_left]
    rfl
  simp_rw [hterm]
  let mulRev : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) := Equiv.mulLeft Fin.revPerm
  rw [Fintype.sum_equiv mulRev _
    (fun π => (-1 : ℤ) ^ Nat.choose n 2 * ((Equiv.Perm.sign π : ℤ) * rawStaircaseCoeff n P π))
    (fun σ => ?_)]
  · rw [← Finset.mul_sum]
  · dsimp [mulRev]
    have hsign : (Equiv.Perm.sign (Fin.revPerm * σ) : ℤ) =
        (-1 : ℤ) ^ Nat.choose n 2 * (Equiv.Perm.sign σ : ℤ) := by
      rw [map_mul, Units.val_mul, sign_fin_revPerm]
    rw [hsign]
    have hsq : (-1 : ℤ) ^ Nat.choose n 2 * (-1 : ℤ) ^ Nat.choose n 2 = 1 := by
      rw [← mul_pow]; simp
    calc (Equiv.Perm.sign σ : ℤ) * rawStaircaseCoeff n P (Fin.revPerm * σ)
        = ((-1 : ℤ) ^ Nat.choose n 2 * (-1 : ℤ) ^ Nat.choose n 2) *
            ((Equiv.Perm.sign σ : ℤ) * rawStaircaseCoeff n P (Fin.revPerm * σ)) := by
            rw [hsq, one_mul]
      _ = (-1 : ℤ) ^ Nat.choose n 2 *
            ((-1 : ℤ) ^ Nat.choose n 2 * (Equiv.Perm.sign σ : ℤ) *
              rawStaircaseCoeff n P (Fin.revPerm * σ)) := by ring

/-- Genuine Alon Combinatorial Nullstellensatz certification (module Theorem 2.3(3)):
For ANY finite `n`-vertex, `n`-edge graph `G` (`e : Fin n ≃ G.edgeSet`), if
`hefetzBoxCoeff n (vertexDiffPoly G e) ≠ 0`, then `G` is Hartsfield–Ringel antimagic! -/
theorem isAntimagic_of_hefetzBoxCoeff_ne_zero {n : ℕ} (G : SimpleGraph (Fin n))
    [Fintype G.edgeSet] (e : Fin n ≃ G.edgeSet)
    (hnonzero : hefetzBoxCoeff n (vertexDiffPoly G e) ≠ 0) :
    IsAntimagic G := by
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨fun ed => Fin.elim0 (e.symm ed), ?_, fun u => Fin.elim0 u⟩
    rw [isBijectiveEdgeLabeling_iff_mapsTo_and_injective]
    exact ⟨fun ed => Fin.elim0 (e.symm ed), fun a => Fin.elim0 (e.symm a)⟩
  have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
  set Q := hefetzPoly G e
  have hcoeff : Q.coeff (boxMonomial n) ≠ 0 := hnonzero
  have hdeg_le : Q.totalDegree ≤ (boxMonomial n).degree := by
    rw [degree_boxMonomial, two_mul]
    exact totalDegree_hefetzPoly_le G e
  have hdeg_ge : (boxMonomial n).degree ≤ Q.totalDegree := by
    rw [Finsupp.degree_apply]
    exact MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hcoeff)
  have hdeg_eq : Q.totalDegree = (boxMonomial n).degree := le_antisymm hdeg_le hdeg_ge
  let S : Fin n → Finset ℤ :=
    fun _ => (Finset.Icc 1 n).map ⟨Nat.cast, Nat.cast_injective⟩
  have hScard : ∀ i : Fin n, boxMonomial n i < (S i).card := by
    intro i
    simp only [S, boxMonomial_apply, Finset.card_map, Nat.card_Icc]
    omega
  obtain ⟨x, hxS, hxne⟩ :=
    MvPolynomial.combinatorial_nullstellensatz_exists_eval_nonzero Q (boxMonomial n)
      hcoeff hdeg_eq S hScard
  have hx_mem : ∀ i : Fin n, ∃ k : ℕ, k ∈ Finset.Icc 1 n ∧ x i = (k : ℤ) := by
    intro i
    have hmem := hxS i
    simp only [S, Finset.mem_map, Function.Embedding.coeFn_mk] at hmem
    rcases hmem with ⟨k, hk, hkx⟩
    exact ⟨k, hk, hkx.symm⟩
  let fNat : Fin n → ℕ := fun i => (x i).toNat
  have hfNat_cast : ∀ i : Fin n, (fNat i : ℤ) = x i := by
    intro i
    rcases hx_mem i with ⟨k, _, hkx⟩
    simp [fNat, hkx]
  have hfNat_mem : ∀ i : Fin n, fNat i ∈ Finset.Icc 1 n := by
    intro i
    rcases hx_mem i with ⟨k, hk, hkx⟩
    have hkeq : fNat i = k := by simp [fNat, hkx]
    rw [hkeq]; exact hk
  have hsplit : eval x (edgeVandermondePoly n) * eval x (vertexDiffPoly G e) ≠ 0 := by
    simpa [Q, hefetzPoly, map_mul] using hxne
  have hΔne : eval x (edgeVandermondePoly n) ≠ 0 := left_ne_zero_of_mul hsplit
  have hPne : eval x (vertexDiffPoly G e) ≠ 0 := right_ne_zero_of_mul hsplit
  have hx_inj : Function.Injective x := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · apply hΔne
      rw [eval_edgeVandermondePoly]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      refine Finset.prod_eq_zero (Finset.mem_Ioi.mpr hlt) ?_
      rw [hij, sub_self]
    · apply hΔne
      rw [eval_edgeVandermondePoly]
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      refine Finset.prod_eq_zero (Finset.mem_Ioi.mpr hgt) ?_
      rw [hij, sub_self]
  let f : EdgeLabeling G := fun ed => fNat (e.symm ed)
  have hm_card : G.edgeFinset.card = n := by
    rw [SimpleGraph.edgeFinset_card, ← Fintype.card_congr e, Fintype.card_fin]
  refine ⟨f, ?_, ?_⟩
  · rw [isBijectiveEdgeLabeling_iff_mapsTo_and_injective, hm_card]
    refine ⟨fun ed => hfNat_mem (e.symm ed), fun a b hab => ?_⟩
    apply e.symm.injective
    apply hx_inj
    rw [← hfNat_cast, ← hfNat_cast]
    exact congrArg Nat.cast hab
  · intro u v huv
    by_contra hne
    have heval_sum : ∀ w : Fin n, eval x (vertexSumPoly G e w) = (vertexSum G f w : ℤ) := by
      intro w
      have hx_eq : x = fun i => (fNat i : ℤ) := funext fun i => (hfNat_cast i).symm
      rw [hx_eq]
      exact eval_vertexSumPoly_nat G e fNat w
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · apply hPne
      unfold vertexDiffPoly
      rw [map_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ u) ?_
      rw [map_prod]
      refine Finset.prod_eq_zero (Finset.mem_Ioi.mpr hlt) ?_
      rw [map_sub, heval_sum v, heval_sum u, huv, sub_self]
    · apply hPne
      unfold vertexDiffPoly
      rw [map_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
      rw [map_prod]
      refine Finset.prod_eq_zero (Finset.mem_Ioi.mpr hgt) ?_
      rw [map_sub, heval_sum u, heval_sum v, huv, sub_self]

end VandermondeAntisymmetrization

/-! ## Section 4: Proposition 2.4 — Counterexample Refuting Sequential-Avoidance CN Without `Δ_E` -/

section SequentialAvoidanceCounterexample

/-- Proposition 2.4 counterexample polynomial:
`F(x_0, x_1, x_2) = (x_0 + x_1 + x_2)^3 - 36 x_0 x_1 x_2 ∈ ℤ[x_0, x_1, x_2]`. -/
noncomputable def seqAvoidCounterexample : MvPolynomial (Fin 3) ℤ :=
  (X 0 + X 1 + X 2) ^ 3 - C 36 * X 0 * X 1 * X 2

/-- `F` is homogeneous of degree `3 = C(3, 2)`. -/
theorem seqAvoidCounterexample_isHomogeneous : seqAvoidCounterexample.IsHomogeneous 3 := by
  unfold seqAvoidCounterexample
  have h1 : ((X 0 + X 1 + X 2 : MvPolynomial (Fin 3) ℤ) ^ 3).IsHomogeneous 3 := by
    have hlin : (X 0 + X 1 + X 2 : MvPolynomial (Fin 3) ℤ).IsHomogeneous 1 :=
      ((isHomogeneous_X ℤ 0).add (isHomogeneous_X ℤ 1)).add (isHomogeneous_X ℤ 2)
    simpa using hlin.pow 3
  have h2 : (C (36 : ℤ) * X 0 * X 1 * X 2 : MvPolynomial (Fin 3) ℤ).IsHomogeneous 3 := by
    have ha : (C (36 : ℤ) * X 0 : MvPolynomial (Fin 3) ℤ).IsHomogeneous 1 := by
      simpa using (isHomogeneous_C (Fin 3) (36 : ℤ)).mul (isHomogeneous_X ℤ 0)
    have hb : (C (36 : ℤ) * X 0 * X 1 : MvPolynomial (Fin 3) ℤ).IsHomogeneous 2 := by
      simpa using ha.mul (isHomogeneous_X ℤ 1)
    simpa using hb.mul (isHomogeneous_X ℤ 2)
  exact h1.sub h2

/-- Proposition 2.4(i): Every one of the `3! = 6` raw staircase coefficients of `F` equals `+3 ≠ 0`. -/
theorem seqAvoidCounterexample_rawStaircaseCoeff (π : Equiv.Perm (Fin 3)) :
    rawStaircaseCoeff 3 seqAvoidCounterexample π = 3 := by
  unfold rawStaircaseCoeff seqAvoidCounterexample
  have hexp : (X 0 + X 1 + X 2 : MvPolynomial (Fin 3) ℤ) ^ 3 - C 36 * X 0 * X 1 * X 2 =
      X 0 ^ 3 + X 1 ^ 3 + X 2 ^ 3 +
      C 3 * (X 0 ^ 2 * X 1) + C 3 * (X 0 ^ 2 * X 2) +
      C 3 * (X 1 ^ 2 * X 0) + C 3 * (X 1 ^ 2 * X 2) +
      C 3 * (X 2 ^ 2 * X 0) + C 3 * (X 2 ^ 2 * X 1) -
      C 30 * (X 0 * X 1 * X 2) := by
    have hC3 : (C (3 : ℤ) : MvPolynomial (Fin 3) ℤ) = 3 := map_ofNat C 3
    have hC30 : (C (30 : ℤ) : MvPolynomial (Fin 3) ℤ) = 30 := map_ofNat C 30
    have hC36 : (C (36 : ℤ) : MvPolynomial (Fin 3) ℤ) = 36 := map_ofNat C 36
    rw [hC3, hC30, hC36]
    ring
  rw [hexp]
  have hmon : ∀ (a b c : ℕ),
      (X 0 ^ a * X 1 ^ b * X 2 ^ c : MvPolynomial (Fin 3) ℤ) =
        monomial (Finsupp.equivFunOnFinite.symm ![a, b, c]) 1 := by
    intro a b c
    rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_three]
    simp
  have h1 : (X 0 ^ 3 : MvPolynomial (Fin 3) ℤ) =
      monomial (Finsupp.equivFunOnFinite.symm ![3, 0, 0]) 1 := by simpa using hmon 3 0 0
  have h2 : (X 1 ^ 3 : MvPolynomial (Fin 3) ℤ) =
      monomial (Finsupp.equivFunOnFinite.symm ![0, 3, 0]) 1 := by simpa using hmon 0 3 0
  have h3 : (X 2 ^ 3 : MvPolynomial (Fin 3) ℤ) =
      monomial (Finsupp.equivFunOnFinite.symm ![0, 0, 3]) 1 := by simpa using hmon 0 0 3
  have h4 : (X 0 ^ 2 * X 1 : MvPolynomial (Fin 3) ℤ) =
      monomial (Finsupp.equivFunOnFinite.symm ![2, 1, 0]) 1 := by simpa using hmon 2 1 0
  have h5 : (X 0 ^ 2 * X 2 : MvPolynomial (Fin 3) ℤ) =
      monomial (Finsupp.equivFunOnFinite.symm ![2, 0, 1]) 1 := by simpa using hmon 2 0 1
  have h6 : (X 1 ^ 2 * X 0 : MvPolynomial (Fin 3) ℤ) =
      monomial (Finsupp.equivFunOnFinite.symm ![1, 2, 0]) 1 := by
    rw [mul_comm]; simpa using hmon 1 2 0
  have h7 : (X 1 ^ 2 * X 2 : MvPolynomial (Fin 3) ℤ) =
      monomial (Finsupp.equivFunOnFinite.symm ![0, 2, 1]) 1 := by simpa using hmon 0 2 1
  have h8 : (X 2 ^ 2 * X 0 : MvPolynomial (Fin 3) ℤ) =
      monomial (Finsupp.equivFunOnFinite.symm ![1, 0, 2]) 1 := by
    rw [mul_comm]; simpa using hmon 1 0 2
  have h9 : (X 2 ^ 2 * X 1 : MvPolynomial (Fin 3) ℤ) =
      monomial (Finsupp.equivFunOnFinite.symm ![0, 1, 2]) 1 := by
    rw [mul_comm]; simpa using hmon 0 1 2
  have h10 : (X 0 * X 1 * X 2 : MvPolynomial (Fin 3) ℤ) =
      monomial (Finsupp.equivFunOnFinite.symm ![1, 1, 1]) 1 := by simpa using hmon 1 1 1
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  have hadd : ∀ (p q : MvPolynomial (Fin 3) ℤ) (d : Fin 3 →₀ ℕ),
      (p + q).coeff d = p.coeff d + q.coeff d := fun p q d => (lcoeff ℤ d).map_add p q
  simp only [hadd, coeff_sub, coeff_C_mul, coeff_monomial]
  have hcheck : ∀ (a b c : ℕ),
      (Finsupp.equivFunOnFinite.symm ![a, b, c] = staircaseMonomial 3 π) ↔
        a = (π 0 : ℕ) ∧ b = (π 1 : ℕ) ∧ c = (π 2 : ℕ) := by
    intro a b c
    constructor
    · intro h
      exact ⟨by simpa using congrArg (fun f : Fin 3 →₀ ℕ => f 0) h,
             by simpa using congrArg (fun f : Fin 3 →₀ ℕ => f 1) h,
             by simpa using congrArg (fun f : Fin 3 →₀ ℕ => f 2) h⟩
    · rintro ⟨ha, hb, hc⟩
      ext i; fin_cases i <;> simp [staircaseMonomial, ha, hb, hc]
  simp_rw [hcheck]
  have h0 := (π 0).2; have h1' := (π 1).2; have h2' := (π 2).2
  have h01 : (π 0 : ℕ) ≠ (π 1 : ℕ) := fun h => by
    have := π.injective (Fin.ext h); exact Fin.zero_ne_one this
  have h02 : (π 0 : ℕ) ≠ (π 2 : ℕ) := fun h => by
    have := π.injective (Fin.ext h); exact (by decide : (0 : Fin 3) ≠ 2) this
  have h12 : (π 1 : ℕ) ≠ (π 2 : ℕ) := fun h => by
    have := π.injective (Fin.ext h); exact (by decide : (1 : Fin 3) ≠ 2) this
  have hcases :
      ((π 0 : ℕ) = 0 ∧ (π 1 : ℕ) = 1 ∧ (π 2 : ℕ) = 2) ∨
      ((π 0 : ℕ) = 0 ∧ (π 1 : ℕ) = 2 ∧ (π 2 : ℕ) = 1) ∨
      ((π 0 : ℕ) = 1 ∧ (π 1 : ℕ) = 0 ∧ (π 2 : ℕ) = 2) ∨
      ((π 0 : ℕ) = 1 ∧ (π 1 : ℕ) = 2 ∧ (π 2 : ℕ) = 0) ∨
      ((π 0 : ℕ) = 2 ∧ (π 1 : ℕ) = 0 ∧ (π 2 : ℕ) = 1) ∨
      ((π 0 : ℕ) = 2 ∧ (π 1 : ℕ) = 1 ∧ (π 2 : ℕ) = 0) := by omega
  rcases hcases with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ <;>
    simp [ha, hb, hc]

/-- Proposition 2.4(ii): `F` vanishes identically on all `3! = 6` bijections onto `{1, 2, 3}`. -/
theorem seqAvoidCounterexample_eval_perm (σ : Equiv.Perm (Fin 3)) :
    eval (fun i => ((σ i : ℕ) + 1 : ℤ)) seqAvoidCounterexample = 0 := by
  unfold seqAvoidCounterexample
  simp only [map_sub, map_pow, map_add, map_mul, eval_X, eval_C]
  have hsum : ∑ i : Fin 3, ((σ i : ℕ) + 1 : ℤ) = 6 := by
    rw [Fintype.sum_equiv σ (fun i => ((σ i : ℕ) + 1 : ℤ)) (fun j => ((j : ℕ) + 1 : ℤ))
      (fun _ => rfl), Fin.sum_univ_three]
    norm_num
  have hprod : ∏ i : Fin 3, ((σ i : ℕ) + 1 : ℤ) = 6 := by
    rw [Fintype.prod_equiv σ (fun i => ((σ i : ℕ) + 1 : ℤ)) (fun j => ((j : ℕ) + 1 : ℤ))
      (fun _ => rfl), Fin.prod_univ_three]
    norm_num
  rw [Fin.sum_univ_three] at hsum
  rw [Fin.prod_univ_three] at hprod
  have hs : ((σ 0 : ℕ) + 1 : ℤ) + ((σ 1 : ℕ) + 1 : ℤ) + ((σ 2 : ℕ) + 1 : ℤ) = 6 := hsum
  have hp : ((σ 0 : ℕ) + 1 : ℤ) * ((σ 1 : ℕ) + 1 : ℤ) * ((σ 2 : ℕ) + 1 : ℤ) = 6 := hprod
  rw [hs]
  linarith

/-- Proposition 2.4(iii): Multiplying `F` by `Δ_E` cancels all six `+3` summands to `0`. -/
theorem seqAvoidCounterexample_hefetzBoxCoeff :
    hefetzBoxCoeff 3 seqAvoidCounterexample = 0 := by
  rw [vandermonde_antisymmetrization]
  simp_rw [seqAvoidCounterexample_rawStaircaseCoeff]
  rw [← Finset.sum_mul]
  have hsum_sign : (∑ π : Equiv.Perm (Fin 3), (Equiv.Perm.sign π : ℤ)) = 0 := by
    let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    have hne : (0 : Fin 3) ≠ 1 := by decide
    have hbij : (∑ π : Equiv.Perm (Fin 3), (Equiv.Perm.sign π : ℤ)) =
        ∑ π : Equiv.Perm (Fin 3), (Equiv.Perm.sign (τ * π) : ℤ) :=
      (Fintype.sum_equiv (Equiv.mulLeft τ) _ _ (fun _ => rfl)).symm
    have hneg : (∑ π : Equiv.Perm (Fin 3), (Equiv.Perm.sign (τ * π) : ℤ)) =
        -(∑ π : Equiv.Perm (Fin 3), (Equiv.Perm.sign π : ℤ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [map_mul, Equiv.Perm.sign_swap hne]
      simp
    omega
  rw [hsum_sign, zero_mul, mul_zero]

end SequentialAvoidanceCounterexample

/-! ## Section 5: Theorem 2.3 — Parity-Reversing Automorphisms, Even Cycles `C_{2k}`, and `Paw` -/

section AutomorphismAndPaw

/-- Permuting edges via a graph automorphism `φ : G ≃g G` multiplies `P_G` by `sgn(φ_V)`. -/
theorem rename_vertexDiffPoly_of_aut {n : ℕ} (G : SimpleGraph (Fin n)) (e : Fin n ≃ G.edgeSet)
    (φ : G ≃g G) :
    let αE : Equiv.Perm (Fin n) := e.trans ((Iso.edgeEquiv φ).trans e.symm)
    rename αE (vertexDiffPoly G e) =
      (Equiv.Perm.sign (φ.toEquiv) : ℤ) • vertexDiffPoly G e := by
  intro αE
  have hsum : ∀ v : Fin n,
      rename αE (vertexSumPoly G e v) = vertexSumPoly G e (φ v) := by
    intro v
    unfold vertexSumPoly
    rw [map_sum]
    refine Fintype.sum_equiv αE _ _ fun i => ?_
    have hmem : v ∈ ((e i : G.edgeSet) : Sym2 (Fin n)) ↔
        φ v ∈ ((e (αE i) : G.edgeSet) : Sym2 (Fin n)) := by
      have heq : (e (αE i) : G.edgeSet) = Iso.edgeEquiv φ (e i) := by
        simp [αE]
      rw [heq]
      rcases h : e i with ⟨ed, hed⟩
      induction ed using Sym2.ind with
      | _ a b =>
        simp only [Iso.edgeEquiv, Equiv.coe_fn_mk, Sym2.mem_iff]
        constructor
        · rintro (rfl | rfl) <;> simp
        · intro hm
          rcases Sym2.mem_map.mp hm with ⟨w, hw, hwf⟩
          have hwv : w = v := φ.injective hwf
          subst hwv
          exact Sym2.mem_iff.mp hw
    by_cases h1 : v ∈ ((e i : G.edgeSet) : Sym2 (Fin n))
    · have h2 : φ v ∈ ((e (αE i) : G.edgeSet) : Sym2 (Fin n)) := hmem.mp h1
      simp [h1, h2]
    · have h2 : φ v ∉ ((e (αE i) : G.edgeSet) : Sym2 (Fin n)) := fun hc => h1 (hmem.mpr hc)
      simp [h1, h2]
  have hvand : vertexDiffPoly G e =
      (Matrix.vandermonde (fun v : Fin n => vertexSumPoly G e v)).det := by
    rw [Matrix.det_vandermonde]
    rfl
  rw [hvand]
  have hdet := RingHom.map_det (rename αE : MvPolynomial (Fin n) ℤ →ₐ[ℤ] MvPolynomial (Fin n) ℤ).toRingHom
    (Matrix.vandermonde (fun v : Fin n => vertexSumPoly G e v))
  change (rename αE : MvPolynomial (Fin n) ℤ →ₐ[ℤ] MvPolynomial (Fin n) ℤ).toRingHom _ = _
  rw [hdet]
  have hmat : (rename αE : MvPolynomial (Fin n) ℤ →ₐ[ℤ] MvPolynomial (Fin n) ℤ).toRingHom.mapMatrix
      (Matrix.vandermonde (fun v : Fin n => vertexSumPoly G e v)) =
      (Matrix.vandermonde (fun v : Fin n => vertexSumPoly G e v)).submatrix φ.toEquiv id := by
    ext v j
    simp [Matrix.vandermonde_apply, Matrix.submatrix_apply, hsum]
  rw [hmat, Matrix.det_permute]
  simp [zsmul_eq_mul]

/-- Theorem 2.3(1) (Parity-Reversing Automorphism Vanishing):
If an `m = n` graph `G` admits an automorphism `φ : G ≃g G` with
`sgn(φ_V) · sgn(φ_E) = -1`, then `c_box(G) = 0`. -/
theorem hefetzBoxCoeff_eq_zero_of_signReversingAut {n : ℕ} (G : SimpleGraph (Fin n))
    (e : Fin n ≃ G.edgeSet) (φ : G ≃g G)
    (hrev : (Equiv.Perm.sign φ.toEquiv : ℤ) *
      (Equiv.Perm.sign (e.trans ((Iso.edgeEquiv φ).trans e.symm)) : ℤ) = -1) :
    hefetzBoxCoeff n (vertexDiffPoly G e) = 0 := by
  let αE : Equiv.Perm (Fin n) := e.trans ((Iso.edgeEquiv φ).trans e.symm)
  have hQ : rename αE (edgeVandermondePoly n * vertexDiffPoly G e) =
      -(edgeVandermondePoly n * vertexDiffPoly G e) := by
    rw [map_mul, rename_edgeVandermondePoly, rename_vertexDiffPoly_of_aut G e φ,
      smul_mul_smul_comm]
    have hsign : (Equiv.Perm.sign αE : ℤ) * (Equiv.Perm.sign φ.toEquiv : ℤ) = -1 := by
      rw [mul_comm]; exact hrev
    rw [hsign, neg_one_smul]
  have hbox : Finsupp.mapDomain αE (boxMonomial n) = boxMonomial n := by
    ext i
    rw [Finsupp.mapDomain_equiv_apply]
    simp
  have hcoeff := coeff_rename_mapDomain αE αE.injective
    (edgeVandermondePoly n * vertexDiffPoly G e) (boxMonomial n)
  rw [hQ, hbox, coeff_neg] at hcoeff
  unfold hefetzBoxCoeff
  omega

/-- The cycle graph `C_n` on `Fin n` (`n ≥ 3`): `i` and `j` are adjacent iff
`(i + 1) % n = j` or `(j + 1) % n = i`. -/
def cycleGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := ((i.1 + 1) % n = j.1 ∨ (j.1 + 1) % n = i.1) ∧ i ≠ j
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

instance instDecidableRelCycleGraph (n : ℕ) : DecidableRel (cycleGraph n).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

/-- Edge equivalence `Fin n ≃ (cycleGraph n).edgeSet` (`n ≥ 3`) sending `j ↦ {j, (j + 1) % n}`. -/
noncomputable def cycleEdgeEquiv (n : ℕ) (hn : 3 ≤ n) : Fin n ≃ (cycleGraph n).edgeSet :=
  Equiv.ofBijective
    (fun j => ⟨s(j, ⟨(j.1 + 1) % n, Nat.mod_lt _ (by omega)⟩),
      (cycleGraph n).mem_edgeSet.mpr ⟨Or.inl rfl, by
        intro h
        have hv := congrArg Fin.val h
        dsimp at hv
        have hj := j.2
        by_cases hlast : j.1 + 1 < n
        · rw [Nat.mod_eq_of_lt hlast] at hv; omega
        · have heq : j.1 + 1 = n := by omega
          rw [heq, Nat.mod_self] at hv; omega⟩⟩)
    (by
      constructor
      · intro i j hij
        have hval := congrArg Subtype.val hij
        have hi := i.2; have hj := j.2
        rcases Sym2.eq_iff.mp hval with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact h1
        · exfalso
          have hv1 := congrArg Fin.val h1
          have hv2 := congrArg Fin.val h2
          dsimp at hv1 hv2
          by_cases hi' : i.1 + 1 < n <;> by_cases hj' : j.1 + 1 < n
          · rw [Nat.mod_eq_of_lt hi'] at hv2; rw [Nat.mod_eq_of_lt hj'] at hv1; omega
          · have hje : j.1 + 1 = n := by omega
            rw [Nat.mod_eq_of_lt hi'] at hv2; rw [hje, Nat.mod_self] at hv1; omega
          · have hie : i.1 + 1 = n := by omega
            rw [hie, Nat.mod_self] at hv2; rw [Nat.mod_eq_of_lt hj'] at hv1; omega
          · have hie : i.1 + 1 = n := by omega
            have hje : j.1 + 1 = n := by omega
            rw [hie, Nat.mod_self] at hv2; rw [hje, Nat.mod_self] at hv1; omega
      · rintro ⟨e, he⟩
        induction e using Sym2.ind with
        | _ u v =>
          have hadj : (cycleGraph n).Adj u v := (cycleGraph n).mem_edgeSet.mp he
          rcases hadj.1 with h | h
          · refine ⟨u, Subtype.ext ?_⟩
            dsimp
            have hv : (⟨(u.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = v := Fin.ext h
            rw [hv]
          · refine ⟨v, Subtype.ext ?_⟩
            dsimp
            have hu : (⟨(v.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = u := Fin.ext h
            rw [hu, Sym2.eq_swap])

/-- `C_n` has `n` edges for every `n ≥ 3`. -/
theorem cycleGraph_edgeFinset_card (n : ℕ) (hn : 3 ≤ n) :
    (cycleGraph n).edgeFinset.card = n := by
  rw [SimpleGraph.edgeFinset_card, ← Fintype.card_congr (cycleEdgeEquiv n hn), Fintype.card_fin]

/-- Sign of the cyclic shift `v ↦ (v + 1) % n` on `Fin n` (`n ≥ 1`) is `(-1)^(n - 1)`. -/
theorem sign_cyclicShift (n : ℕ) (hn : 1 ≤ n) :
    let shift : Equiv.Perm (Fin n) :=
      { toFun := fun v => ⟨(v.1 + 1) % n, Nat.mod_lt _ (by omega)⟩
        invFun := fun v => ⟨(v.1 + n - 1) % n, Nat.mod_lt _ (by omega)⟩
        left_inv := fun v => by
          ext; dsimp; have hv := v.2
          by_cases hlast : v.1 + 1 < n
          · have h1 : (v.1 + 1) % n = v.1 + 1 := Nat.mod_eq_of_lt hlast
            rw [h1, show v.1 + 1 + n - 1 = v.1 + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hv]
          · have heq : v.1 + 1 = n := by omega
            have h1 : (v.1 + 1) % n = 0 := by rw [heq, Nat.mod_self]
            rw [h1, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
        right_inv := fun v => by
          ext; dsimp; have hv := v.2
          by_cases hv0 : v.1 = 0
          · have h1 : (v.1 + n - 1) % n = n - 1 := by
              rw [hv0, zero_add]; exact Nat.mod_eq_of_lt (by omega)
            rw [h1, show n - 1 + 1 = n by omega, Nat.mod_self, hv0]
          · have h1 : (v.1 + n - 1) % n = v.1 - 1 := by
              rw [show v.1 + n - 1 = (v.1 - 1) + n by omega, Nat.add_mod_right]
              exact Nat.mod_eq_of_lt (by omega)
            rw [h1, show v.1 - 1 + 1 = v.1 by omega, Nat.mod_eq_of_lt hv] }
    (Equiv.Perm.sign shift : ℤ) = (-1 : ℤ) ^ (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  intro shift
  have hcyc : shift = Fin.cycleRange (Fin.last m) := by
    ext v
    dsimp [shift]
    have hv := v.2
    by_cases hlast : v.1 < m
    · have hlt : v < Fin.last m := hlast
      rw [Nat.mod_eq_of_lt (by omega), Fin.cycleRange_of_lt hlt]
      simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : v.1 + 1 < m + 1)]
    · have heq : v = Fin.last m := Fin.ext (by dsimp; omega)
      rw [heq, Fin.cycleRange_self]
      dsimp
      rw [Nat.mod_self]
  rw [hcyc, Fin.sign_cycleRange]
  simp [Units.val_pow_eq_pow_val]

/-- Sign of antipodal reflection `v ↦ (2k - v) % 2k` on `Fin (2k)` (`k ≥ 2`) is `(-1)^(k - 1)`. -/
theorem sign_evenCycle_reflV (k : ℕ) (hk : 2 ≤ k) :
    let reflV : Equiv.Perm (Fin (2 * k)) :=
      { toFun := fun v => ⟨(2 * k - v.1) % (2 * k), Nat.mod_lt _ (by omega)⟩
        invFun := fun v => ⟨(2 * k - v.1) % (2 * k), Nat.mod_lt _ (by omega)⟩
        left_inv := fun v => by
          ext; dsimp; have hv := v.2
          by_cases hv0 : v.1 = 0
          · simp [hv0]
          · have h1 : (2 * k - v.1) % (2 * k) = 2 * k - v.1 := Nat.mod_eq_of_lt (by omega)
            rw [h1, show 2 * k - (2 * k - v.1) = v.1 by omega, Nat.mod_eq_of_lt hv]
        right_inv := fun v => by
          ext; dsimp; have hv := v.2
          by_cases hv0 : v.1 = 0
          · simp [hv0]
          · have h1 : (2 * k - v.1) % (2 * k) = 2 * k - v.1 := Nat.mod_eq_of_lt (by omega)
            rw [h1, show 2 * k - (2 * k - v.1) = v.1 by omega, Nat.mod_eq_of_lt hv] }
    (Equiv.Perm.sign reflV : ℤ) = (-1 : ℤ) ^ (k - 1) := by
  intro reflV
  let shift : Equiv.Perm (Fin (2 * k)) :=
    { toFun := fun v => ⟨(v.1 + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩
      invFun := fun v => ⟨(v.1 + 2 * k - 1) % (2 * k), Nat.mod_lt _ (by omega)⟩
      left_inv := fun v => by
        ext; dsimp; have hv := v.2
        by_cases hlast : v.1 + 1 < 2 * k
        · have h1 : (v.1 + 1) % (2 * k) = v.1 + 1 := Nat.mod_eq_of_lt hlast
          rw [h1, show v.1 + 1 + 2 * k - 1 = v.1 + 2 * k by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt hv]
        · have heq : v.1 + 1 = 2 * k := by omega
          have h1 : (v.1 + 1) % (2 * k) = 0 := by rw [heq, Nat.mod_self]
          rw [h1, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
      right_inv := fun v => by
        ext; dsimp; have hv := v.2
        by_cases hv0 : v.1 = 0
        · have h1 : (v.1 + 2 * k - 1) % (2 * k) = 2 * k - 1 := by
            rw [hv0, zero_add]; exact Nat.mod_eq_of_lt (by omega)
          rw [h1, show 2 * k - 1 + 1 = 2 * k by omega, Nat.mod_self, hv0]
        · have h1 : (v.1 + 2 * k - 1) % (2 * k) = v.1 - 1 := by
            rw [show v.1 + 2 * k - 1 = (v.1 - 1) + 2 * k by omega, Nat.add_mod_right]
            exact Nat.mod_eq_of_lt (by omega)
          rw [h1, show v.1 - 1 + 1 = v.1 by omega, Nat.mod_eq_of_lt hv] }
  have hcomp : reflV = shift * Fin.revPerm := by
    ext v
    dsimp [reflV, shift, Fin.revPerm]
    have hv := v.2
    have h1 : 2 * k - (v.1 + 1) + 1 = 2 * k - v.1 := by omega
    rw [h1]
  have hshift_sign : (Equiv.Perm.sign shift : ℤ) = (-1 : ℤ) := by
    have hs := sign_cyclicShift (2 * k) (by omega)
    dsimp only at hs
    have hodd : Odd (2 * k - 1) := ⟨k - 1, by omega⟩
    rw [hodd.neg_one_pow] at hs
    exact hs
  rw [hcomp, map_mul, Units.val_mul, hshift_sign, sign_fin_revPerm]
  have hchoose : Nat.choose (2 * k) 2 = k * (2 * k - 1) := by
    have h2 := two_mul_choose_two (2 * k)
    have h2' : 2 * Nat.choose (2 * k) 2 = 2 * (k * (2 * k - 1)) := by
      rw [h2]; ring
    exact Nat.mul_left_cancel (by omega : 0 < 2) h2'
  rw [hchoose]
  have hpar : (-1 : ℤ) * (-1 : ℤ) ^ (k * (2 * k - 1)) = (-1 : ℤ) ^ (k - 1) := by
    have heq : 1 + k * (2 * k - 1) = (k - 1) + 2 * (k * k - k + 1) := by
      have : k ≤ k * k := Nat.le_mul_self k
      zify [show 1 ≤ 2 * k by omega, show 1 ≤ k by omega, this]
      ring
    rw [← pow_succ', show k * (2 * k - 1) + 1 = 1 + k * (2 * k - 1) by omega, heq,
      pow_add, pow_mul]
    norm_num
  exact hpar

/-- Theorem 2.3(1) for ALL even cycles `C_{2k}` (`k ≥ 2`):
Antipodal vertex reflection has `sgn(α_V) · sgn(α_E) = (-1)^{k-1} · (-1)^k = -1`,
forcing `c_box(C_{2k}) = 0` unconditionally for every `k ≥ 2` and every edge enumeration `e`. -/
theorem evenCycle_hefetzBoxCoeff_eq_zero (k : ℕ) (hk : 2 ≤ k)
    (e : Fin (2 * k) ≃ (cycleGraph (2 * k)).edgeSet) :
    hefetzBoxCoeff (2 * k) (vertexDiffPoly (cycleGraph (2 * k)) e) = 0 := by
  let reflV : Equiv.Perm (Fin (2 * k)) :=
    { toFun := fun v => ⟨(2 * k - v.1) % (2 * k), Nat.mod_lt _ (by omega)⟩
      invFun := fun v => ⟨(2 * k - v.1) % (2 * k), Nat.mod_lt _ (by omega)⟩
      left_inv := fun v => by
        ext; dsimp; have hv := v.2
        by_cases hv0 : v.1 = 0
        · simp [hv0]
        · have h1 : (2 * k - v.1) % (2 * k) = 2 * k - v.1 := Nat.mod_eq_of_lt (by omega)
          rw [h1, show 2 * k - (2 * k - v.1) = v.1 by omega, Nat.mod_eq_of_lt hv]
      right_inv := fun v => by
        ext; dsimp; have hv := v.2
        by_cases hv0 : v.1 = 0
        · simp [hv0]
        · have h1 : (2 * k - v.1) % (2 * k) = 2 * k - v.1 := Nat.mod_eq_of_lt (by omega)
          rw [h1, show 2 * k - (2 * k - v.1) = v.1 by omega, Nat.mod_eq_of_lt hv] }
  have hstep : ∀ v : Fin (2 * k),
      ((reflV v).1 + 1) % (2 * k) = (reflV ⟨(v.1 + 2 * k - 1) % (2 * k), Nat.mod_lt _ (by omega)⟩).1 := by
    intro v
    change ((2 * k - v.1) % (2 * k) + 1) % (2 * k) =
      (2 * k - (v.1 + 2 * k - 1) % (2 * k)) % (2 * k)
    have hv := v.2
    by_cases hv0 : v.1 = 0
    · have h1 : (2 * k - 0) % (2 * k) = 0 := by simp
      have h2 : (0 + 2 * k - 1) % (2 * k) = 2 * k - 1 := by
        rw [zero_add]; exact Nat.mod_eq_of_lt (by omega)
      rw [hv0, h1, h2, zero_add, show 2 * k - (2 * k - 1) = 1 by omega]
    · by_cases hv1 : v.1 = 1
      · have h1 : (2 * k - 1) % (2 * k) = 2 * k - 1 := Nat.mod_eq_of_lt (by omega)
        have h2 : (1 + 2 * k - 1) % (2 * k) = 0 := by
          rw [show 1 + 2 * k - 1 = 2 * k by omega, Nat.mod_self]
        rw [hv1, h1, h2, show 2 * k - 1 + 1 = 2 * k by omega, Nat.mod_self, Nat.sub_zero,
          Nat.mod_self]
      · have h1 : (2 * k - v.1) % (2 * k) = 2 * k - v.1 := Nat.mod_eq_of_lt (by omega)
        have h2 : (v.1 + 2 * k - 1) % (2 * k) = v.1 - 1 := by
          rw [show v.1 + 2 * k - 1 = (v.1 - 1) + 2 * k by omega, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt (by omega)
        rw [h1, h2, show 2 * k - v.1 + 1 = 2 * k - (v.1 - 1) by omega]
  have hadj_map : ∀ u v : Fin (2 * k),
      (cycleGraph (2 * k)).Adj u v → (cycleGraph (2 * k)).Adj (reflV u) (reflV v) := by
    intro u v ⟨h1, hne⟩
    refine ⟨?_, fun h => hne (reflV.injective h)⟩
    have hsucc : ∀ a b : Fin (2 * k), (a.1 + 1) % (2 * k) = b.1 →
        ((reflV b).1 + 1) % (2 * k) = (reflV a).1 := by
      intro a b hab
      have hs := hstep b
      rw [hs]
      refine congrArg (fun x => (reflV x).1) (Fin.ext ?_)
      dsimp
      have ha := a.2
      rw [← hab]
      by_cases ha' : a.1 + 1 < 2 * k
      · rw [Nat.mod_eq_of_lt ha']
        have : a.1 + 1 + 2 * k - 1 = a.1 + 2 * k := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
      · have hae : a.1 + 1 = 2 * k := by omega
        rw [hae, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
    rcases h1 with h | h
    · exact Or.inr (hsucc u v h)
    · exact Or.inl (hsucc v u h)
  let φ : cycleGraph (2 * k) ≃g cycleGraph (2 * k) :=
    { toEquiv := reflV
      map_rel_iff' := by
        intro u v
        constructor
        · intro h
          have hback := hadj_map (reflV u) (reflV v) h
          have hinv : ∀ x : Fin (2 * k), reflV (reflV x) = x := reflV.left_inv
          simpa [hinv] using hback
        · exact hadj_map u v }
  -- Under canonical edge enumeration e0 = cycleEdgeEquiv (2*k), the induced edge perm is Fin.revPerm!
  let e0 := cycleEdgeEquiv (2 * k) (by omega)
  let αE0 : Equiv.Perm (Fin (2 * k)) := e0.trans ((Iso.edgeEquiv φ).trans e0.symm)
  have hαE0 : αE0 = Fin.revPerm := by
    ext j
    have heq : e0 (αE0 j) = e0 (Fin.revPerm j) := by
      simp only [αE0, Equiv.trans_apply, Equiv.apply_symm_apply]
      apply Subtype.ext
      change s(reflV j, reflV ⟨(j.1 + 1) % (2 * k), _⟩) =
        s(Fin.revPerm j, ⟨((Fin.revPerm j).1 + 1) % (2 * k), _⟩)
      have hj := j.2
      have hfst : reflV ⟨(j.1 + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ = Fin.revPerm j := by
        ext
        dsimp [reflV, Fin.revPerm]
        by_cases hjlast : j.1 + 1 < 2 * k
        · have h1 : (j.1 + 1) % (2 * k) = j.1 + 1 := Nat.mod_eq_of_lt hjlast
          rw [h1, Nat.mod_eq_of_lt (by omega)]
        · have hje : j.1 + 1 = 2 * k := by omega
          have h1 : (j.1 + 1) % (2 * k) = 0 := by rw [hje, Nat.mod_self]
          rw [h1, Nat.sub_zero, Nat.mod_self]; omega
      have hsnd : reflV j = ⟨((Fin.revPerm j).1 + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ := by
        ext
        dsimp [reflV, Fin.revPerm]
        rw [show 2 * k - (j.1 + 1) + 1 = 2 * k - j.1 by omega]
      rw [hfst, hsnd, Sym2.eq_swap]
    exact congrArg Fin.val (e0.injective heq)
  -- Conjugation invariance: sign(αE) = sign(αE0) = sign(Fin.revPerm)!
  have hconj : e.trans ((Iso.edgeEquiv φ).trans e.symm) =
      (e0.trans e.symm) * αE0 * (e0.trans e.symm)⁻¹ := by
    ext j
    simp [αE0]
  have hsignE : (Equiv.Perm.sign (e.trans ((Iso.edgeEquiv φ).trans e.symm)) : ℤ) =
      (-1 : ℤ) ^ Nat.choose (2 * k) 2 := by
    rw [hconj, map_mul, map_mul, map_inv, hαE0]
    have hmul : (Equiv.Perm.sign (e0.trans e.symm) * Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin (2 * k))) *
        (Equiv.Perm.sign (e0.trans e.symm))⁻¹ : ℤˣ) = Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin (2 * k))) := by
      rw [mul_comm (Equiv.Perm.sign (e0.trans e.symm)), mul_assoc, mul_inv_cancel, mul_one]
    rw [hmul, sign_fin_revPerm]
  have hsignV : (Equiv.Perm.sign φ.toEquiv : ℤ) = (-1 : ℤ) ^ (k - 1) := sign_evenCycle_reflV k hk
  refine hefetzBoxCoeff_eq_zero_of_signReversingAut (cycleGraph (2 * k)) e φ ?_
  rw [hsignV, hsignE]
  have hchoose : Nat.choose (2 * k) 2 = k * (2 * k - 1) := by
    have h2 := two_mul_choose_two (2 * k)
    have h2' : 2 * Nat.choose (2 * k) 2 = 2 * (k * (2 * k - 1)) := by
      rw [h2]; ring
    exact Nat.mul_left_cancel (by omega : 0 < 2) h2'
  rw [hchoose, ← pow_add]
  have hodd : Odd ((k - 1) + k * (2 * k - 1)) := by
    refine ⟨k * k - 1, ?_⟩
    have : 1 ≤ k * k := by nlinarith
    zify [show 1 ≤ k by omega, show 1 ≤ 2 * k by omega, this]
    ring
  exact hodd.neg_one_pow

/-- Helper to build a `SimpleGraph (Fin n)` from an explicit list of `m` edge endpoints. -/
def graphOfEdges {n m : ℕ} (edges : Fin m → Fin n × Fin n) : SimpleGraph (Fin n) where
  Adj u v := (∃ i : Fin m, (edges i = (u, v) ∨ edges i = (v, u))) ∧ u ≠ v
  symm := ⟨fun _ _ ⟨⟨i, hi⟩, hne⟩ => ⟨⟨i, hi.symm⟩, hne.symm⟩⟩
  loopless := ⟨fun _ ⟨_, hne⟩ => hne rfl⟩

instance instDecidableRelGraphOfEdges {n m : ℕ} (edges : Fin m → Fin n × Fin n) :
    DecidableRel (graphOfEdges edges).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

/-- Canonical edge equivalence `Fin m ≃ (graphOfEdges edges).edgeSet` when all edges are
distinct strictly increasing pairs `u < v`. -/
noncomputable def edgeEquivOfEdges {n m : ℕ} (edges : Fin m → Fin n × Fin n)
    (hstrict : ∀ i : Fin m, (edges i).1 < (edges i).2)
    (hinj : Function.Injective edges) :
    Fin m ≃ (graphOfEdges edges).edgeSet :=
  Equiv.ofBijective
    (fun i => ⟨s((edges i).1, (edges i).2),
      (graphOfEdges edges).mem_edgeSet.mpr ⟨⟨i, Or.inl rfl⟩, (hstrict i).ne⟩⟩)
    (by
      constructor
      · intro i j hij
        have hval := congrArg Subtype.val hij
        rcases Sym2.eq_iff.mp hval with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hinj (Prod.ext h1 h2)
        · exfalso
          have hi := hstrict i; have hj := hstrict j
          rw [h1, h2] at hi
          exact lt_asymm hi hj
      · rintro ⟨e, he⟩
        induction e using Sym2.ind with
        | _ u v =>
          rcases ((graphOfEdges edges).mem_edgeSet.mp he).1 with ⟨i, hi | hi⟩
          · refine ⟨i, Subtype.ext ?_⟩; dsimp; rw [hi]
          · refine ⟨i, Subtype.ext ?_⟩; dsimp; rw [hi, Sym2.eq_swap])

@[simp]
theorem edgeEquivOfEdges_val {n m : ℕ} (edges : Fin m → Fin n × Fin n)
    (hstrict : ∀ i : Fin m, (edges i).1 < (edges i).2)
    (hinj : Function.Injective edges) (i : Fin m) :
    ((edgeEquivOfEdges edges hstrict hinj i : (graphOfEdges edges).edgeSet) : Sym2 (Fin n)) =
      s((edges i).1, (edges i).2) := rfl

/-- Canonical edge lists for all 8 unicyclic graphs on `3 ≤ n ≤ 5` (`m1-report.md` lines 140–142). -/
def c3Edges : Fin 3 → Fin 3 × Fin 3 := ![(0, 1), (0, 2), (1, 2)]
def c4Edges : Fin 4 → Fin 4 × Fin 4 := ![(0, 1), (0, 3), (1, 2), (2, 3)]
def pawEdges : Fin 4 → Fin 4 × Fin 4 := ![(0, 1), (0, 2), (1, 2), (2, 3)]
def c5Edges : Fin 5 → Fin 5 × Fin 5 := ![(0, 1), (0, 4), (1, 2), (2, 3), (3, 4)]
def bannerEdges : Fin 5 → Fin 5 × Fin 5 := ![(0, 1), (0, 3), (1, 2), (2, 3), (3, 4)]
def tadpole32Edges : Fin 5 → Fin 5 × Fin 5 := ![(0, 1), (0, 2), (1, 2), (2, 3), (3, 4)]
def bullEdges : Fin 5 → Fin 5 × Fin 5 := ![(0, 1), (0, 2), (1, 2), (1, 3), (2, 4)]
def cricketEdges : Fin 5 → Fin 5 × Fin 5 := ![(0, 1), (0, 2), (1, 2), (2, 3), (2, 4)]

abbrev c3Graph : SimpleGraph (Fin 3) := graphOfEdges c3Edges
abbrev c4Graph : SimpleGraph (Fin 4) := graphOfEdges c4Edges
abbrev pawGraph : SimpleGraph (Fin 4) := graphOfEdges pawEdges
abbrev c5Graph : SimpleGraph (Fin 5) := graphOfEdges c5Edges
abbrev bannerGraph : SimpleGraph (Fin 5) := graphOfEdges bannerEdges
abbrev tadpole32Graph : SimpleGraph (Fin 5) := graphOfEdges tadpole32Edges
abbrev bullGraph : SimpleGraph (Fin 5) := graphOfEdges bullEdges
abbrev cricketGraph : SimpleGraph (Fin 5) := graphOfEdges cricketEdges

noncomputable abbrev c3EdgeEquiv : Fin 3 ≃ c3Graph.edgeSet :=
  edgeEquivOfEdges c3Edges (by decide) (by decide)
noncomputable abbrev c4EdgeEquiv : Fin 4 ≃ c4Graph.edgeSet :=
  edgeEquivOfEdges c4Edges (by decide) (by decide)
noncomputable abbrev pawEdgeEquiv : Fin 4 ≃ pawGraph.edgeSet :=
  edgeEquivOfEdges pawEdges (by decide) (by decide)
noncomputable abbrev c5EdgeEquiv : Fin 5 ≃ c5Graph.edgeSet :=
  edgeEquivOfEdges c5Edges (by decide) (by decide)
noncomputable abbrev bannerEdgeEquiv : Fin 5 ≃ bannerGraph.edgeSet :=
  edgeEquivOfEdges bannerEdges (by decide) (by decide)
noncomputable abbrev tadpole32EdgeEquiv : Fin 5 ≃ tadpole32Graph.edgeSet :=
  edgeEquivOfEdges tadpole32Edges (by decide) (by decide)
noncomputable abbrev bullEdgeEquiv : Fin 5 ≃ bullGraph.edgeSet :=
  edgeEquivOfEdges bullEdges (by decide) (by decide)
noncomputable abbrev cricketEdgeEquiv : Fin 5 ≃ cricketGraph.edgeSet :=
  edgeEquivOfEdges cricketEdges (by decide) (by decide)

/-- Theorem 2.3(1): `Banner` (`Tadpole_{4,1}`) has a parity-reversing automorphism
(`swap 0 2`: `sgn(α_V) = -1`, `sgn(α_E) = +1`), hence `c_box(Banner) = 0`. -/
theorem banner_hefetzBoxCoeff_eq_zero :
    hefetzBoxCoeff 5 (vertexDiffPoly bannerGraph bannerEdgeEquiv) = 0 := by
  let φ : bannerGraph ≃g bannerGraph :=
    { toEquiv := Equiv.swap (0 : Fin 5) 2
      map_rel_iff' := by
        intro u v
        fin_cases u <;> fin_cases v <;> decide }
  have hαE : bannerEdgeEquiv.trans ((Iso.edgeEquiv φ).trans bannerEdgeEquiv.symm) =
      Equiv.swap (0 : Fin 5) 2 * Equiv.swap (1 : Fin 5) 3 := by
    ext i
    have heq : bannerEdgeEquiv ((bannerEdgeEquiv.trans ((Iso.edgeEquiv φ).trans bannerEdgeEquiv.symm)) i) =
        bannerEdgeEquiv ((Equiv.swap (0 : Fin 5) 2 * Equiv.swap (1 : Fin 5) 3) i) := by
      simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
      apply Subtype.ext
      change Sym2.map φ (bannerEdgeEquiv i).1 = (bannerEdgeEquiv _).1
      rw [edgeEquivOfEdges_val, edgeEquivOfEdges_val]
      fin_cases i <;> decide
    exact congrArg Fin.val (bannerEdgeEquiv.injective heq)
  refine hefetzBoxCoeff_eq_zero_of_signReversingAut bannerGraph bannerEdgeEquiv φ ?_
  rw [hαE]
  have hV : (Equiv.Perm.sign φ.toEquiv : ℤ) = -1 := by
    change (Equiv.Perm.sign (Equiv.swap (0 : Fin 5) 2) : ℤ) = -1
    rw [Equiv.Perm.sign_swap (by decide)]
    rfl
  have hE : (Equiv.Perm.sign (Equiv.swap (0 : Fin 5) 2 * Equiv.swap (1 : Fin 5) 3) : ℤ) = 1 := by
    rw [map_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]
    rfl
  rw [hV, hE]
  norm_num

/-- Theorem 2.3(2): Exact algebraic factorization of `P_Paw` (`m1-report.md` line 125):
`P_Paw(x_0, x_1, x_2, x_3) = -(x_2^2 - x_1^2) ((x_3 - x_0)^2 - x_1^2) ((x_3 - x_0)^2 - x_2^2)`. -/
theorem paw_vertexDiffPoly_factorization :
    vertexDiffPoly pawGraph pawEdgeEquiv =
      -(X 2 ^ 2 - X 1 ^ 2) * ((X 3 - X 0) ^ 2 - X 1 ^ 2) * ((X 3 - X 0) ^ 2 - X 2 ^ 2) := by
  have hs0 : vertexSumPoly pawGraph pawEdgeEquiv 0 = X 0 + X 1 := by
    unfold vertexSumPoly; rw [Fin.sum_univ_four]
    simp [edgeEquivOfEdges_val, pawEdges]
  have hs1 : vertexSumPoly pawGraph pawEdgeEquiv 1 = X 0 + X 2 := by
    unfold vertexSumPoly; rw [Fin.sum_univ_four]
    simp [edgeEquivOfEdges_val, pawEdges]
  have hs2 : vertexSumPoly pawGraph pawEdgeEquiv 2 = X 1 + X 2 + X 3 := by
    unfold vertexSumPoly; rw [Fin.sum_univ_four]
    simp [edgeEquivOfEdges_val, pawEdges, add_assoc]
  have hs3 : vertexSumPoly pawGraph pawEdgeEquiv 3 = X 3 := by
    unfold vertexSumPoly; rw [Fin.sum_univ_four]
    simp [edgeEquivOfEdges_val, pawEdges]
  unfold vertexDiffPoly
  rw [Fin.prod_univ_four]
  have hI0 : (Finset.Ioi (0 : Fin 4)) = {1, 2, 3} := by decide
  have hI1 : (Finset.Ioi (1 : Fin 4)) = {2, 3} := by decide
  have hI2 : (Finset.Ioi (2 : Fin 4)) = {3} := by decide
  have hI3 : (Finset.Ioi (3 : Fin 4)) = ∅ := by decide
  rw [hI0, hI1, hI2, hI3]
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
    Finset.prod_empty, mul_one, show (1 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 3 by decide,
    show (2 : Fin 4) ≠ 3 by decide, or_self, not_false_eq_true]
  rw [hs0, hs1, hs2, hs3]
  ring

/-- Theorem 2.3(2): `P_Paw` is invariant under the non-automorphism matching swap `x_0 ↔ x_3`. -/
theorem paw_matchingSwap_invariant :
    rename (Equiv.swap (0 : Fin 4) 3) (vertexDiffPoly pawGraph pawEdgeEquiv) =
      vertexDiffPoly pawGraph pawEdgeEquiv := by
  rw [paw_vertexDiffPoly_factorization]
  simp only [map_mul, map_neg, map_sub, map_pow, rename_X]
  have h0 : Equiv.swap (0 : Fin 4) 3 0 = 3 := by decide
  have h1 : Equiv.swap (0 : Fin 4) 3 1 = 1 := by decide
  have h2 : Equiv.swap (0 : Fin 4) 3 2 = 2 := by decide
  have h3 : Equiv.swap (0 : Fin 4) 3 3 = 0 := by decide
  rw [h0, h1, h2, h3]
  ring

/-- Theorem 2.3(2): Internal matching-swap cancellation forces `c_box(Paw) = 0`. -/
theorem paw_hefetzBoxCoeff_eq_zero :
    hefetzBoxCoeff 4 (vertexDiffPoly pawGraph pawEdgeEquiv) = 0 := by
  let τ : Equiv.Perm (Fin 4) := Equiv.swap 0 3
  have hQ : rename τ (edgeVandermondePoly 4 * vertexDiffPoly pawGraph pawEdgeEquiv) =
      -(edgeVandermondePoly 4 * vertexDiffPoly pawGraph pawEdgeEquiv) := by
    rw [map_mul, rename_edgeVandermondePoly, paw_matchingSwap_invariant,
      Equiv.Perm.sign_swap (by decide)]
    simp
  have hbox : Finsupp.mapDomain τ (boxMonomial 4) = boxMonomial 4 := by
    ext i; rw [Finsupp.mapDomain_equiv_apply]; simp
  have hcoeff := coeff_rename_mapDomain τ τ.injective
    (edgeVandermondePoly 4 * vertexDiffPoly pawGraph pawEdgeEquiv) (boxMonomial 4)
  rw [hQ, hbox, coeff_neg] at hcoeff
  unfold hefetzBoxCoeff
  omega

/-- Theorem 2.3(2): Every automorphism of `Paw` is parity-preserving (`sgn(α_V) · sgn(α_E) = +1`),
proving that `c_box(Paw) = 0` is NOT caused by a sign-reversing graph automorphism. -/
theorem paw_all_aut_sign_preserving (φ : pawGraph ≃g pawGraph) :
    (Equiv.Perm.sign φ.toEquiv : ℤ) *
      (Equiv.Perm.sign (pawEdgeEquiv.trans ((Iso.edgeEquiv φ).trans pawEdgeEquiv.symm)) : ℤ) = 1 := by
  -- Determine φ(2) = 2 (unique degree-3 vertex) and φ(3) = 3 (unique degree-1 vertex)
  have hdeg : ∀ v : Fin 4, pawGraph.degree (φ v) = pawGraph.degree v := fun v =>
    SimpleGraph.Iso.degree_eq φ v
  have hd0 : pawGraph.degree 0 = 2 := by decide
  have hd1 : pawGraph.degree 1 = 2 := by decide
  have hd2 : pawGraph.degree 2 = 3 := by decide
  have hd3 : pawGraph.degree 3 = 1 := by decide
  have hφ2 : φ 2 = 2 := by
    have h := hdeg 2; rw [hd2] at h
    generalize hx : φ 2 = x at h ⊢
    fin_cases x <;> simp_all
  have hφ3 : φ 3 = 3 := by
    have h := hdeg 3; rw [hd3] at h
    generalize hx : φ 3 = x at h ⊢
    fin_cases x <;> simp_all
  have hφ0_cases : φ 0 = 0 ∨ φ 0 = 1 := by
    have h := hdeg 0; rw [hd0] at h
    generalize hx : φ 0 = x at h ⊢
    fin_cases x <;> simp_all
  rcases hφ0_cases with hφ0 | hφ0
  · -- φ = id
    have hφ1 : φ 1 = 1 := by
      have hne0 : φ 1 ≠ 0 := fun h => (by decide : (1 : Fin 4) ≠ 0) (φ.injective (h.trans hφ0.symm))
      have hne2 : φ 1 ≠ 2 := fun h => (by decide : (1 : Fin 4) ≠ 2) (φ.injective (h.trans hφ2.symm))
      have hne3 : φ 1 ≠ 3 := fun h => (by decide : (1 : Fin 4) ≠ 3) (φ.injective (h.trans hφ3.symm))
      generalize hx : φ 1 = x at hne0 hne2 hne3 ⊢
      fin_cases x <;> simp_all
    have hidV : φ.toEquiv = 1 := by ext x; fin_cases x <;> simp [hφ0, hφ1, hφ2, hφ3]
    have hidE : pawEdgeEquiv.trans ((Iso.edgeEquiv φ).trans pawEdgeEquiv.symm) = 1 := by
      ext i
      have heq : pawEdgeEquiv ((pawEdgeEquiv.trans ((Iso.edgeEquiv φ).trans pawEdgeEquiv.symm)) i) =
          pawEdgeEquiv i := by
        simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
        apply Subtype.ext
        change Sym2.map φ (pawEdgeEquiv i).1 = (pawEdgeEquiv i).1
        rw [edgeEquivOfEdges_val]
        fin_cases i <;> simp [pawEdges, hφ0, hφ1, hφ2, hφ3]
      exact congrArg Fin.val (pawEdgeEquiv.injective heq)
    rw [hidV, hidE]; simp
  · -- φ = swap 0 1
    have hφ1 : φ 1 = 0 := by
      have hne1 : φ 1 ≠ 1 := fun h => (by decide : (1 : Fin 4) ≠ 0) (φ.injective (h.trans hφ0.symm))
      have hne2 : φ 1 ≠ 2 := fun h => (by decide : (1 : Fin 4) ≠ 2) (φ.injective (h.trans hφ2.symm))
      have hne3 : φ 1 ≠ 3 := fun h => (by decide : (1 : Fin 4) ≠ 3) (φ.injective (h.trans hφ3.symm))
      generalize hx : φ 1 = x at hne1 hne2 hne3 ⊢
      fin_cases x <;> simp_all
    have hswV : φ.toEquiv = Equiv.swap (0 : Fin 4) 1 := by
      ext x
      fin_cases x
      · change (φ 0).1 = (Equiv.swap (0 : Fin 4) 1 0).1; rw [hφ0]; decide
      · change (φ 1).1 = (Equiv.swap (0 : Fin 4) 1 1).1; rw [hφ1]; decide
      · change (φ 2).1 = (Equiv.swap (0 : Fin 4) 1 2).1; rw [hφ2]; decide
      · change (φ 3).1 = (Equiv.swap (0 : Fin 4) 1 3).1; rw [hφ3]; decide
    have hswE : pawEdgeEquiv.trans ((Iso.edgeEquiv φ).trans pawEdgeEquiv.symm) =
        Equiv.swap (1 : Fin 4) 2 := by
      ext i
      have heq : pawEdgeEquiv ((pawEdgeEquiv.trans ((Iso.edgeEquiv φ).trans pawEdgeEquiv.symm)) i) =
          pawEdgeEquiv (Equiv.swap (1 : Fin 4) 2 i) := by
        simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
        apply Subtype.ext
        change Sym2.map φ (pawEdgeEquiv i).1 = (pawEdgeEquiv (Equiv.swap (1 : Fin 4) 2 i)).1
        rw [edgeEquivOfEdges_val, edgeEquivOfEdges_val]
        have hs0 : Equiv.swap (1 : Fin 4) 2 0 = 0 := by decide
        have hs1 : Equiv.swap (1 : Fin 4) 2 1 = 2 := by decide
        have hs2 : Equiv.swap (1 : Fin 4) 2 2 = 1 := by decide
        have hs3 : Equiv.swap (1 : Fin 4) 2 3 = 3 := by decide
        fin_cases i
        · simp [pawEdges, hs0, hφ0, hφ1, Sym2.eq_swap]
        · simp [pawEdges, hs1, hφ0, hφ2]
        · simp [pawEdges, hs2, hφ1, hφ2]
        · simp [pawEdges, hs3, hφ2, hφ3]
      exact congrArg Fin.val (pawEdgeEquiv.injective heq)
    rw [hswV, hswE, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]
    decide

end AutomorphismAndPaw

/-! ## Section 6: Pure-Kernel Sparse Box-Truncated Polynomial Engine & Exact Unicyclic Audit Table -/

section SparseBoxPolyEngine

/-- Two polynomials in `ℤ[x_0, ..., x_{n-1}]` are box-equivalent if all their monomials
in the box `{0, ..., n - 1}^n` have identical coefficients. -/
def IsBoxEquiv (n : ℕ) (A B : MvPolynomial (Fin n) ℤ) : Prop :=
  ∀ d : Fin n →₀ ℕ, (∀ i : Fin n, d i ≤ n - 1) → A.coeff d = B.coeff d

theorem IsBoxEquiv.refl {n : ℕ} (A : MvPolynomial (Fin n) ℤ) : IsBoxEquiv n A A :=
  fun _ _ => rfl

theorem IsBoxEquiv.symm {n : ℕ} {A B : MvPolynomial (Fin n) ℤ} (h : IsBoxEquiv n A B) :
    IsBoxEquiv n B A :=
  fun d hd => (h d hd).symm

theorem IsBoxEquiv.trans {n : ℕ} {A B C : MvPolynomial (Fin n) ℤ}
    (h1 : IsBoxEquiv n A B) (h2 : IsBoxEquiv n B C) : IsBoxEquiv n A C :=
  fun d hd => (h1 d hd).trans (h2 d hd)

theorem IsBoxEquiv.add {n : ℕ} {A₁ A₂ B₁ B₂ : MvPolynomial (Fin n) ℤ}
    (hA : IsBoxEquiv n A₁ A₂) (hB : IsBoxEquiv n B₁ B₂) :
    IsBoxEquiv n (A₁ + B₁) (A₂ + B₂) := by
  intro d hd
  have h1 := (lcoeff ℤ d).map_add A₁ B₁
  have h2 := (lcoeff ℤ d).map_add A₂ B₂
  change (A₁ + B₁).coeff d = (A₂ + B₂).coeff d
  change (A₁ + B₁).coeff d = A₁.coeff d + B₁.coeff d at h1
  change (A₂ + B₂).coeff d = A₂.coeff d + B₂.coeff d at h2
  rw [h1, h2, hA d hd, hB d hd]

theorem IsBoxEquiv.mul {n : ℕ} {A₁ A₂ B₁ B₂ : MvPolynomial (Fin n) ℤ}
    (hA : IsBoxEquiv n A₁ A₂) (hB : IsBoxEquiv n B₁ B₂) :
    IsBoxEquiv n (A₁ * B₁) (A₂ * B₂) := by
  intro d hd
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hxsum : x.1 + x.2 = d := Finset.mem_antidiagonal.mp hx
  have h1 : ∀ i : Fin n, x.1 i ≤ n - 1 := fun i => by
    have := hd i; rw [← hxsum, Finsupp.add_apply] at this; omega
  have h2 : ∀ i : Fin n, x.2 i ≤ n - 1 := fun i => by
    have := hd i; rw [← hxsum, Finsupp.add_apply] at this; omega
  rw [hA x.1 h1, hB x.2 h2]

/-- Decode a base-16 packed exponent code into a `Finsupp` on `Fin n`. -/
noncomputable def decodeExp16 (n code : ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (code / 16 ^ i.1) % 16)

@[simp]
theorem decodeExp16_apply (n code : ℕ) (i : Fin n) :
    decodeExp16 n code i = (code / 16 ^ i.1) % 16 := rfl

/-- Encode a box-bounded exponent tuple into base-16 (pure structural list sum for kernel reduction). -/
def encodeExp16 (n : ℕ) (f : Fin n → ℕ) : ℕ :=
  ((List.finRange n).map fun i => f i * 16 ^ i.1).sum

theorem encodeExp16_eq_sum (n : ℕ) (f : Fin n → ℕ) :
    encodeExp16 n f = ∑ i : Fin n, f i * 16 ^ i.1 := by
  unfold encodeExp16
  rw [← Fin.sum_univ_def]

/-- Adding `16^i` to a code whose `i`-th base-16 digit is `< 15` increments ONLY digit `i`. -/
theorem decodeExp16_add_pow (n code : ℕ) (i : Fin n)
    (hdig : (code / 16 ^ i.1) % 16 < 15) :
    decodeExp16 n (code + 16 ^ i.1) = decodeExp16 n code + Finsupp.single i 1 := by
  ext j
  simp only [decodeExp16_apply, Finsupp.add_apply, Finsupp.single_apply]
  rcases lt_trichotomy j.1 i.1 with hlt | heq | hgt
  · have hne : i ≠ j := fun h => by omega
    rw [ite_eq_right hne, add_zero]
    have hdvd : 16 ^ j.1 ∣ 16 ^ i.1 := pow_dvd_pow 16 (le_of_lt hlt)
    rcases hdvd with ⟨q, hq⟩
    have hq16 : 16 ∣ q := by
      have h16 : 16 ^ (j.1 + 1) ∣ 16 ^ i.1 := pow_dvd_pow 16 hlt
      rw [pow_succ, hq] at h16
      exact (Nat.mul_dvd_mul_iff_left (pow_pos (by omega : 0 < 16) j.1)).mp h16
    rw [hq, Nat.add_mul_div_left _ _ (pow_pos (by omega : 0 < 16) j.1)]
    rcases hq16 with ⟨r, rfl⟩
    rw [Nat.add_mul_mod_self_left]
  · have hij : i = j := Fin.ext heq.symm
    subst hij
    rw [ite_eq_left rfl, Nat.add_div_right _ (pow_pos (by omega : 0 < 16) i.1)]
    omega
  · have hne : i ≠ j := fun h => by omega
    rw [ite_eq_right hne, add_zero]
    have h16 : 16 ^ i.1 * 16 ∣ 16 ^ j.1 := by
      rw [← pow_succ]
      exact pow_dvd_pow 16 hgt
    rcases h16 with ⟨q, hq⟩
    have hdiv_eq : (code + 16 ^ i.1) / 16 ^ j.1 = code / 16 ^ j.1 := by
      have hbase : 16 ^ i.1 > 0 := pow_pos (by omega) i.1
      have hqpos : q > 0 := by
        by_contra hq0
        have : q = 0 := by omega
        rw [this, mul_zero] at hq
        have : 0 < 16 ^ j.1 := pow_pos (by omega) j.1
        omega
      have hmodlt : code % (16 ^ i.1 * 16) + 16 ^ i.1 < 16 ^ i.1 * 16 := by
        have hdecomp : code % (16 ^ i.1 * 16) =
            (code / 16 ^ i.1 % 16) * 16 ^ i.1 + code % 16 ^ i.1 := by
          have h1 := Nat.div_add_mod code (16 ^ i.1)
          have h2 := Nat.div_add_mod (code / 16 ^ i.1) 16
          have hrem : code % 16 ^ i.1 < 16 ^ i.1 := Nat.mod_lt _ hbase
          have hlt2 : (code / 16 ^ i.1 % 16) * 16 ^ i.1 + code % 16 ^ i.1 < 16 ^ i.1 * 16 := by
            nlinarith
          have hmod : code = (16 ^ i.1 * 16) * (code / 16 ^ i.1 / 16) +
              ((code / 16 ^ i.1 % 16) * 16 ^ i.1 + code % 16 ^ i.1) := by
            nlinarith
          conv_lhs => rw [hmod]
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt2]
        have hrem : code % 16 ^ i.1 < 16 ^ i.1 := Nat.mod_lt _ hbase
        rw [hdecomp]
        nlinarith
      have hquot : (code + 16 ^ i.1) / (16 ^ i.1 * 16) = code / (16 ^ i.1 * 16) := by
        have h := Nat.div_add_mod code (16 ^ i.1 * 16)
        have hpos : 0 < 16 ^ i.1 * 16 := by positivity
        have heq1 : code + 16 ^ i.1 =
            (16 ^ i.1 * 16) * (code / (16 ^ i.1 * 16)) + (code % (16 ^ i.1 * 16) + 16 ^ i.1) := by
          omega
        conv_lhs => rw [heq1]
        rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt hmodlt, add_zero]
      rw [hq, ← Nat.div_div_eq_div_mul (code + 16 ^ i.1) (16 ^ i.1 * 16) q,
        ← Nat.div_div_eq_div_mul code (16 ^ i.1 * 16) q, hquot]
    rw [hdiv_eq]

/-- Base-16 decoding recovers `encodeExp16` for digits `< 16`. -/
theorem decodeExp16_encodeExp16 (n : ℕ) (f : Fin n → ℕ) (hf : ∀ i : Fin n, f i < 16) :
    decodeExp16 n (encodeExp16 n f) = Finsupp.equivFunOnFinite.symm f := by
  ext j
  change (encodeExp16 n f / 16 ^ j.1) % 16 = f j
  rw [encodeExp16_eq_sum]
  have hsplit : (∑ i : Fin n, f i * 16 ^ i.1) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < j.1), f i * 16 ^ i.1) +
      f j * 16 ^ j.1 +
      (∑ i ∈ Finset.univ.filter (fun i : Fin n => j.1 < i.1), f i * 16 ^ i.1) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => i.1 < j.1)
      (fun i => f i * 16 ^ i.1)).symm
    rw [h1, add_assoc]
    congr 1
    have h2 := (Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter (fun i : Fin n => ¬i.1 < j.1)) (fun i : Fin n => i.1 = j.1)
      (fun i => f i * 16 ^ i.1)).symm
    rw [h2]
    congr 1
    · rw [Finset.sum_eq_single j]
      · intro i hi hij
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact False.elim (hij (Fin.ext hi.2))
      · intro hj; exfalso; apply hj; simp
    · congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
  have hlow : (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < j.1), f i * 16 ^ i.1) < 16 ^ j.1 := by
    have hbound : ∀ m : ℕ, (∑ k ∈ Finset.range m, 15 * 16 ^ k) + 1 = 16 ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, pow_succ]; omega
    have hle : (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < j.1), f i * 16 ^ i.1) ≤
        ∑ k ∈ Finset.range j.1, 15 * 16 ^ k := by
      calc (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < j.1), f i * 16 ^ i.1)
          ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < j.1), 15 * 16 ^ i.1 := by
            refine Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (by have := hf i; omega)
        _ = ∑ k ∈ (Finset.univ.filter (fun i : Fin n => i.1 < j.1)).image Fin.val, 15 * 16 ^ k := by
            rw [Finset.sum_image (fun a _ b _ h => Fin.ext h)]
        _ ≤ ∑ k ∈ Finset.range j.1, 15 * 16 ^ k := by
            refine Finset.sum_le_sum_of_subset fun k hk => ?_
            rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
            rw [Finset.mem_range]
            exact (Finset.mem_filter.mp hi).2
    have hb := hbound j.1
    omega
  have hhigh_dvd : 16 ^ (j.1 + 1) ∣
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => j.1 < i.1), f i * 16 ^ i.1 := by
    refine Finset.dvd_sum fun i hi => ?_
    have hlt : j.1 + 1 ≤ i.1 := (Finset.mem_filter.mp hi).2
    exact dvd_mul_of_dvd_right (pow_dvd_pow 16 hlt) _
  rcases hhigh_dvd with ⟨q, hq⟩
  rw [hsplit, hq, pow_succ]
  have hpos : 0 < 16 ^ j.1 := pow_pos (by omega) j.1
  have hre : (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < j.1), f i * 16 ^ i.1) +
      f j * 16 ^ j.1 + 16 ^ j.1 * 16 * q =
      16 ^ j.1 * (f j + 16 * q) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < j.1), f i * 16 ^ i.1) := by ring
  rw [hre, Nat.mul_add_div hpos, Nat.div_eq_of_lt hlow, add_zero, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (hf j)]

/-- Interpret a sparse base-16 list `p : List (ℕ × ℤ)` as an `MvPolynomial (Fin n) ℤ`. -/
noncomputable def sparseToMvPoly (n : ℕ) (p : List (ℕ × ℤ)) : MvPolynomial (Fin n) ℤ :=
  (p.map fun t => monomial (decodeExp16 n t.1) t.2).sum

@[simp]
theorem sparseToMvPoly_nil (n : ℕ) : sparseToMvPoly n [] = 0 := rfl

@[simp]
theorem sparseToMvPoly_cons (n : ℕ) (t : ℕ × ℤ) (p : List (ℕ × ℤ)) :
    sparseToMvPoly n (t :: p) = monomial (decodeExp16 n t.1) t.2 + sparseToMvPoly n p := rfl

/-- Structural inner merge helper: inserts `(c₁, a₁)` with tail-merger `mergeTail` into sorted `q`.
Pure structural recursion on `q` guarantees full kernel reducibility under `decide`. -/
def mergeAddStep (c₁ : ℕ) (a₁ : ℤ) (p' : List (ℕ × ℤ))
    (mergeTail : List (ℕ × ℤ) → List (ℕ × ℤ)) : List (ℕ × ℤ) → List (ℕ × ℤ)
  | [] => (c₁, a₁) :: p'
  | (c₂, a₂) :: q' =>
      if c₁ < c₂ then (c₁, a₁) :: mergeTail ((c₂, a₂) :: q')
      else if c₂ < c₁ then (c₂, a₂) :: mergeAddStep c₁ a₁ p' mergeTail q'
      else
        let s := a₁ + a₂
        if s = 0 then mergeTail q' else (c₁, s) :: mergeTail q'

/-- Linear-time merge-addition of two sorted sparse polynomials (pure structural recursion). -/
def mergeAdd : List (ℕ × ℤ) → List (ℕ × ℤ) → List (ℕ × ℤ)
  | [], q => q
  | (c₁, a₁) :: p', q => mergeAddStep c₁ a₁ p' (mergeAdd p') q

/-- `mergeAddStep` faithfully adds `(c₁, a₁) :: p'` and `q` given a faithful `mergeTail`. -/
theorem sparseToMvPoly_mergeAddStep (n c₁ : ℕ) (a₁ : ℤ) (p' : List (ℕ × ℤ))
    (mergeTail : List (ℕ × ℤ) → List (ℕ × ℤ))
    (htail : ∀ q, sparseToMvPoly n (mergeTail q) = sparseToMvPoly n p' + sparseToMvPoly n q)
    (q : List (ℕ × ℤ)) :
    sparseToMvPoly n (mergeAddStep c₁ a₁ p' mergeTail q) =
      sparseToMvPoly n ((c₁, a₁) :: p') + sparseToMvPoly n q := by
  induction q with
  | nil => simp [mergeAddStep]
  | cons hd q' ih =>
    rcases hd with ⟨c₂, a₂⟩
    unfold mergeAddStep
    dsimp only
    split_ifs with hlt1 hlt2 hs
    · simp only [sparseToMvPoly_cons, htail]
      ring
    · simp only [sparseToMvPoly_cons, ih]
      ring
    · have hc : c₁ = c₂ := by omega
      subst hc
      simp only [sparseToMvPoly_cons, htail]
      have hmon : monomial (decodeExp16 n c₁) a₁ + monomial (decodeExp16 n c₁) a₂ = 0 := by
        rw [← map_add, hs, map_zero]
      calc sparseToMvPoly n p' + sparseToMvPoly n q'
          = (monomial (decodeExp16 n c₁) a₁ + monomial (decodeExp16 n c₁) a₂) +
              (sparseToMvPoly n p' + sparseToMvPoly n q') := by rw [hmon, zero_add]
        _ = (monomial (decodeExp16 n c₁) a₁ + sparseToMvPoly n p') +
              (monomial (decodeExp16 n c₁) a₂ + sparseToMvPoly n q') := by ring
    · have hc : c₁ = c₂ := by omega
      subst hc
      simp only [sparseToMvPoly_cons, htail]
      rw [map_add]
      ring

/-- `mergeAdd` faithfully computes polynomial addition. -/
theorem sparseToMvPoly_mergeAdd (n : ℕ) (p q : List (ℕ × ℤ)) :
    sparseToMvPoly n (mergeAdd p q) = sparseToMvPoly n p + sparseToMvPoly n q := by
  induction p generalizing q with
  | nil => simp [mergeAdd]
  | cons hd p' ih =>
    rcases hd with ⟨c₁, a₁⟩
    exact sparseToMvPoly_mergeAddStep n c₁ a₁ p' (mergeAdd p') ih q

/-- Box-truncated multiplication of a sparse polynomial by a single signed variable `a * X i`:
drops any term whose `i`-th exponent would reach `n` (since `n ≤ 15`, no base-16 carry occurs). -/
def shiftScaleTrunc (n : ℕ) (i : Fin n) (a : ℤ) : List (ℕ × ℤ) → List (ℕ × ℤ)
  | [] => []
  | (c, v) :: rest =>
      let dig := (c / 16 ^ i.1) % 16
      if dig + 1 < n then
        let prod := a * v
        if prod = 0 then shiftScaleTrunc n i a rest
        else (c + 16 ^ i.1, prod) :: shiftScaleTrunc n i a rest
      else shiftScaleTrunc n i a rest

/-- `shiftScaleTrunc` is box-equivalent to exact multiplication by `C a * X i` (for `n ≤ 15`). -/
theorem isBoxEquiv_shiftScaleTrunc (n : ℕ) (hn : n ≤ 15) (i : Fin n) (a : ℤ)
    (p : List (ℕ × ℤ)) :
    IsBoxEquiv n (sparseToMvPoly n (shiftScaleTrunc n i a p))
      (C a * X i * sparseToMvPoly n p) := by
  induction p with
  | nil => simp [shiftScaleTrunc]; exact IsBoxEquiv.refl 0
  | cons t rest ih =>
    rcases t with ⟨c, v⟩
    simp only [shiftScaleTrunc, sparseToMvPoly_cons, mul_add]
    have hmul_mon : C a * X i * monomial (decodeExp16 n c) v =
        monomial (decodeExp16 n c + Finsupp.single i 1) (a * v) := by
      have hX : (X i : MvPolynomial (Fin n) ℤ) = monomial (Finsupp.single i 1) 1 := rfl
      rw [hX, C_mul_monomial, mul_one, monomial_mul_monomial, add_comm]
    split_ifs with hlt hzero
    · have hzero_term : C a * X i * monomial (decodeExp16 n c) v = 0 := by
        rw [hmul_mon, hzero, map_zero]
      rw [hzero_term, zero_add]
      exact ih
    · rw [sparseToMvPoly_cons, hmul_mon, decodeExp16_add_pow n c i (by omega)]
      exact (IsBoxEquiv.refl _).add ih
    · have hdrop : IsBoxEquiv n 0 (C a * X i * monomial (decodeExp16 n c) v) := by
        intro d hd
        have hne : decodeExp16 n c + Finsupp.single i 1 ≠ d := by
          intro heq
          have hi := congrArg (fun f : Fin n →₀ ℕ => f i) heq
          simp only [Finsupp.add_apply, decodeExp16_apply, Finsupp.single_eq_same] at hi
          have hdi := hd i
          omega
        have hz : (0 : MvPolynomial (Fin n) ℤ).coeff d = 0 := (lcoeff ℤ d).map_zero
        rw [hz, hmul_mon, coeff_monomial]
        simp [hne]
      simpa using hdrop.add ih

/-- Box-truncated multiplication of a sparse polynomial by a linear form `∑ (i, a) ∈ lin, C a * X i`. -/
def mulLinearTrunc (n : ℕ) (lin : List (Fin n × ℤ)) (p : List (ℕ × ℤ)) : List (ℕ × ℤ) :=
  lin.foldl (fun acc (ia : Fin n × ℤ) => mergeAdd acc (shiftScaleTrunc n ia.1 ia.2 p)) []

/-- Interpret a linear-form list `lin` as an `MvPolynomial (Fin n) ℤ`. -/
noncomputable def linearToMvPoly (n : ℕ) (lin : List (Fin n × ℤ)) : MvPolynomial (Fin n) ℤ :=
  (lin.map fun ia => C ia.2 * X ia.1).sum

/-- `mulLinearTrunc` is box-equivalent to exact multiplication by `linearToMvPoly`. -/
theorem isBoxEquiv_mulLinearTrunc (n : ℕ) (hn : n ≤ 15) (lin : List (Fin n × ℤ))
    (p : List (ℕ × ℤ)) :
    IsBoxEquiv n (sparseToMvPoly n (mulLinearTrunc n lin p))
      (linearToMvPoly n lin * sparseToMvPoly n p) := by
  unfold mulLinearTrunc linearToMvPoly
  suffices ∀ (acc : List (ℕ × ℤ)) (L : List (Fin n × ℤ)),
      IsBoxEquiv n
        (sparseToMvPoly n (L.foldl (fun a ia => mergeAdd a (shiftScaleTrunc n ia.1 ia.2 p)) acc))
        (sparseToMvPoly n acc + (L.map fun ia => C ia.2 * X ia.1).sum * sparseToMvPoly n p) by
    simpa using this [] lin
  intro acc L
  induction L generalizing acc with
  | nil => simp; exact IsBoxEquiv.refl _
  | cons ia tail ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, add_mul]
    refine (ih (mergeAdd acc (shiftScaleTrunc n ia.1 ia.2 p))).trans ?_
    rw [sparseToMvPoly_mergeAdd, add_assoc]
    refine (IsBoxEquiv.refl _).add ?_
    exact (isBoxEquiv_shiftScaleTrunc n hn ia.1 ia.2 p).add (IsBoxEquiv.refl _)

/-- Box-truncated product of a list of linear forms. -/
def prodLinearTrunc (n : ℕ) (factors : List (List (Fin n × ℤ))) : List (ℕ × ℤ) :=
  factors.foldl (fun acc lin => mulLinearTrunc n lin acc) [(0, 1)]

/-- `prodLinearTrunc` is box-equivalent to the exact product of the linear forms. -/
theorem isBoxEquiv_prodLinearTrunc (n : ℕ) (hn : n ≤ 15)
    (factors : List (List (Fin n × ℤ))) :
    IsBoxEquiv n (sparseToMvPoly n (prodLinearTrunc n factors))
      (factors.map (linearToMvPoly n)).prod := by
  unfold prodLinearTrunc
  suffices ∀ (acc : List (ℕ × ℤ)) (F : List (List (Fin n × ℤ))),
      IsBoxEquiv n
        (sparseToMvPoly n (F.foldl (fun a lin => mulLinearTrunc n lin a) acc))
        (sparseToMvPoly n acc * (F.map (linearToMvPoly n)).prod) by
    have h0 : sparseToMvPoly n [(0, 1)] = 1 := by
      simp only [sparseToMvPoly_cons, sparseToMvPoly_nil, add_zero]
      have hdec : decodeExp16 n 0 = 0 := by ext i; simp
      rw [hdec]; rfl
    simpa [h0] using this [(0, 1)] factors
  intro acc F
  induction F generalizing acc with
  | nil => simp; exact IsBoxEquiv.refl _
  | cons lin tail ih =>
    simp only [List.foldl_cons, List.map_cons, List.prod_cons]
    refine (ih (mulLinearTrunc n lin acc)).trans ?_
    have hmul := (isBoxEquiv_mulLinearTrunc n hn lin acc).mul
      (IsBoxEquiv.refl (tail.map (linearToMvPoly n)).prod)
    simpa [mul_assoc, mul_left_comm, mul_comm] using hmul

/-- Linear lookup of the coefficient of a target packed code (summing all matching codes). -/
def lookupCodeSum (target : ℕ) : List (ℕ × ℤ) → ℤ
  | [] => 0
  | (c, a) :: rest => (if c = target then a else 0) + lookupCodeSum target rest

/-- Check that every code in `p` is `< 16 ^ n` (so `decodeExp16 n` is injective on `p`). -/
def allCodesLt (bound : ℕ) : List (ℕ × ℤ) → Bool
  | [] => true
  | (c, _) :: rest => decide (c < bound) && allCodesLt bound rest

/-- Base-16 decoding is injective on codes `< 16 ^ n`. -/
theorem decodeExp16_inj {n c₁ c₂ : ℕ} (h₁ : c₁ < 16 ^ n) (h₂ : c₂ < 16 ^ n)
    (heq : decodeExp16 n c₁ = decodeExp16 n c₂) : c₁ = c₂ := by
  have hrec : ∀ k c : ℕ, c < 16 ^ k →
      c = ∑ i : Fin k, ((c / 16 ^ i.1) % 16) * 16 ^ i.1 := by
    intro k
    induction k with
    | zero => intro c hc; simp at hc ⊢; omega
    | succ k ih =>
      intro c hc
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, Nat.div_one, mul_one, Fin.val_succ, pow_succ']
      have hdiv_lt : c / 16 < 16 ^ k := by
        rw [pow_succ'] at hc
        exact Nat.div_lt_of_lt_mul hc
      have hih := ih (c / 16) hdiv_lt
      have hterm : ∀ i : Fin k,
          (c / (16 * 16 ^ i.1) % 16) * (16 * 16 ^ i.1) =
            16 * (((c / 16) / 16 ^ i.1 % 16) * 16 ^ i.1) := by
        intro i
        rw [← Nat.div_div_eq_div_mul]
        ring
      simp_rw [hterm, ← Finset.mul_sum, ← hih]
      omega
  rw [hrec n c₁ h₁, hrec n c₂ h₂]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := congrArg (fun f : Fin n →₀ ℕ => f i) heq
  simp only [decodeExp16_apply] at hi
  rw [hi]

/-- When all codes in `p` and `target` are `< 16 ^ n`, `(sparseToMvPoly n p).coeff (decodeExp16 n target)`
equals the computable `lookupCodeSum target p`. -/
theorem coeff_sparseToMvPoly (n target : ℕ) (htarget : target < 16 ^ n)
    (p : List (ℕ × ℤ)) (hp : allCodesLt (16 ^ n) p = true) :
    (sparseToMvPoly n p).coeff (decodeExp16 n target) = lookupCodeSum target p := by
  induction p with
  | nil => simp [lookupCodeSum]
  | cons t rest ih =>
    rcases t with ⟨c, a⟩
    simp only [allCodesLt, Bool.and_eq_true, decide_eq_true_eq] at hp
    have hadd := (lcoeff ℤ (decodeExp16 n target)).map_add (monomial (decodeExp16 n c) a)
      (sparseToMvPoly n rest)
    change (monomial (decodeExp16 n c) a + sparseToMvPoly n rest).coeff (decodeExp16 n target) =
      (monomial (decodeExp16 n c) a).coeff (decodeExp16 n target) +
      (sparseToMvPoly n rest).coeff (decodeExp16 n target) at hadd
    simp only [sparseToMvPoly_cons, hadd, coeff_monomial, lookupCodeSum, ih hp.2]
    congr 1
    by_cases hct : c = target
    · subst hct; simp
    · have hneq : decodeExp16 n c ≠ decodeExp16 n target := fun h =>
        hct (decodeExp16_inj hp.1 htarget h)
      simp [hct, hneq]

/-- List of linear factors for `P_G(x)` alone (for inspecting raw staircase coefficients). -/
def vDiffFactors {n : ℕ} (edges : Fin n → Fin n × Fin n) : List (List (Fin n × ℤ)) :=
  (List.finRange n).flatMap fun u =>
    ((List.finRange n).filter fun v => u < v).map fun v =>
      (List.finRange n).flatMap fun i =>
        let incV : ℤ := if v = (edges i).1 ∨ v = (edges i).2 then 1 else 0
        let incU : ℤ := if u = (edges i).1 ∨ u = (edges i).2 then 1 else 0
        let c : ℤ := incV - incU
        if c = 0 then [] else [(i, c)]

/-- Construct the list of linear factors for `Δ_E(x) · P_G(x)` for a `graphOfEdges` with `m = n`. -/
def hefetzFactors {n : ℕ} (edges : Fin n → Fin n × Fin n) : List (List (Fin n × ℤ)) :=
  let deltaFactors : List (List (Fin n × ℤ)) :=
    (List.finRange n).flatMap fun i =>
      ((List.finRange n).filter fun j => i < j).map fun j => [(j, 1), (i, -1)]
  vDiffFactors edges ++ deltaFactors

/-- Packed base-16 code for `boxMonomial n`. -/
def boxCode (n : ℕ) : ℕ :=
  encodeExp16 n (fun _ => n - 1)

theorem boxCode_lt (n : ℕ) (hn : n ≤ 15) : boxCode n < 16 ^ n := by
  have hbound : ∀ m : ℕ, (∑ k ∈ Finset.range m, 15 * 16 ^ k) + 1 = 16 ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, pow_succ]; omega
  unfold boxCode
  rw [encodeExp16_eq_sum]
  have hle : (∑ i : Fin n, (n - 1) * 16 ^ i.1) ≤ ∑ k ∈ Finset.range n, 15 * 16 ^ k := by
    rw [Fin.sum_univ_eq_sum_range (fun k => (n - 1) * 16 ^ k) n]
    refine Finset.sum_le_sum fun k _ => Nat.mul_le_mul_right _ (by omega)
  have hb := hbound n
  omega

theorem decodeExp16_boxCode (n : ℕ) (hn : n ≤ 15) :
    decodeExp16 n (boxCode n) = boxMonomial n := by
  unfold boxCode boxMonomial
  exact decodeExp16_encodeExp16 n (fun _ => n - 1) (fun _ => by omega)

private theorem list_sum_flatMap {α β : Type*} [AddCommMonoid β] (l : List α) (f : α → List β) :
    (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, ih]

private theorem list_prod_flatMap {α β : Type*} [CommMonoid β] (l : List α) (f : α → List β) :
    (l.flatMap f).prod = (l.map fun a => (f a).prod).prod := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, ih]

private theorem list_map_prod_eq_finset_prod {α β : Type*} [DecidableEq α] [CommMonoid β]
    (l : List α) (hl : l.Nodup) (f : α → β) :
    (l.map f).prod = ∏ x ∈ l.toFinset, f x := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.prod_cons, List.toFinset_cons,
      Finset.prod_insert (by simpa using hl.1), ih hl.2]

/-- Product of `vDiffFactors` equals `vertexDiffPoly (graphOfEdges edges) _`. -/
theorem prod_vDiffFactors_eq_vertexDiffPoly {n : ℕ} (edges : Fin n → Fin n × Fin n)
    (hstrict : ∀ i : Fin n, (edges i).1 < (edges i).2)
    (hinj : Function.Injective edges) :
    ((vDiffFactors edges).map (linearToMvPoly n)).prod =
      vertexDiffPoly (graphOfEdges edges) (edgeEquivOfEdges edges hstrict hinj) := by
  have hlin : ∀ u v : Fin n,
      linearToMvPoly n ((List.finRange n).flatMap fun i =>
        let incV : ℤ := if v = (edges i).1 ∨ v = (edges i).2 then 1 else 0
        let incU : ℤ := if u = (edges i).1 ∨ u = (edges i).2 then 1 else 0
        let c : ℤ := incV - incU
        if c = 0 then [] else [(i, c)]) =
      vertexSumPoly (graphOfEdges edges) (edgeEquivOfEdges edges hstrict hinj) v -
        vertexSumPoly (graphOfEdges edges) (edgeEquivOfEdges edges hstrict hinj) u := by
    intro u v
    unfold linearToMvPoly vertexSumPoly
    rw [List.map_flatMap, list_sum_flatMap]
    rw [← Finset.sum_sub_distrib]
    have hsum_finRange : ∀ f : Fin n → MvPolynomial (Fin n) ℤ,
        ((List.finRange n).map f).sum = ∑ i : Fin n, f i := fun f =>
      (Fin.sum_univ_def f).symm
    rw [hsum_finRange]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hmemV : v ∈ ((edgeEquivOfEdges edges hstrict hinj i :
        (graphOfEdges edges).edgeSet) : Sym2 (Fin n)) ↔
        v = (edges i).1 ∨ v = (edges i).2 := by
      rw [edgeEquivOfEdges_val]
      simp [Sym2.mem_iff]
    have hmemU : u ∈ ((edgeEquivOfEdges edges hstrict hinj i :
        (graphOfEdges edges).edgeSet) : Sym2 (Fin n)) ↔
        u = (edges i).1 ∨ u = (edges i).2 := by
      rw [edgeEquivOfEdges_val]
      simp [Sym2.mem_iff]
    simp only [hmemV, hmemU]
    by_cases hv : v = (edges i).1 ∨ v = (edges i).2 <;>
    by_cases hu : u = (edges i).1 ∨ u = (edges i).2 <;>
      simp [hv, hu]
  unfold vDiffFactors vertexDiffPoly
  rw [List.map_flatMap, list_prod_flatMap]
  have hprod_finRange : ∀ f : Fin n → MvPolynomial (Fin n) ℤ,
      ((List.finRange n).map f).prod = ∏ u : Fin n, f u := fun f =>
    (Fin.prod_univ_def f).symm
  rw [hprod_finRange]
  refine Finset.prod_congr rfl fun u _ => ?_
  rw [List.map_map]
  have hnodup : ((List.finRange n).filter (fun v => decide (u < v))).Nodup :=
    (List.nodup_finRange n).filter _
  have hfinset : ((List.finRange n).filter (fun v => decide (u < v))).toFinset = Finset.Ioi u := by
    ext v
    simp [Finset.mem_Ioi]
  rw [list_map_prod_eq_finset_prod _ hnodup, hfinset]
  refine Finset.prod_congr rfl fun v _ => ?_
  exact hlin u v

/-- Product of `hefetzFactors` equals `hefetzPoly (graphOfEdges edges) _`. -/
theorem prod_hefetzFactors_eq_hefetzPoly {n : ℕ} (edges : Fin n → Fin n × Fin n)
    (hstrict : ∀ i : Fin n, (edges i).1 < (edges i).2)
    (hinj : Function.Injective edges) :
    ((hefetzFactors edges).map (linearToMvPoly n)).prod =
      hefetzPoly (graphOfEdges edges) (edgeEquivOfEdges edges hstrict hinj) := by
  unfold hefetzFactors hefetzPoly
  rw [List.map_append, List.prod_append, prod_vDiffFactors_eq_vertexDiffPoly edges hstrict hinj,
    mul_comm]
  congr 1
  unfold edgeVandermondePoly
  rw [List.map_flatMap, list_prod_flatMap]
  have hprod_finRange : ∀ f : Fin n → MvPolynomial (Fin n) ℤ,
      ((List.finRange n).map f).prod = ∏ i : Fin n, f i := fun f =>
    (Fin.prod_univ_def f).symm
  rw [hprod_finRange]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [List.map_map]
  have hnodup : ((List.finRange n).filter (fun j => decide (i < j))).Nodup :=
    (List.nodup_finRange n).filter _
  have hfinset : ((List.finRange n).filter (fun j => decide (i < j))).toFinset = Finset.Ioi i := by
    ext j
    simp [Finset.mem_Ioi]
  rw [list_map_prod_eq_finset_prod _ hnodup, hfinset]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [linearToMvPoly, sub_eq_add_neg]

/-- Master pure-kernel certification theorem for `hefetzBoxCoeff` on any `n ≤ 15` edge-listed graph! -/
theorem hefetzBoxCoeff_eq_compute {n : ℕ} (hn : n ≤ 15) (edges : Fin n → Fin n × Fin n)
    (hstrict : ∀ i : Fin n, (edges i).1 < (edges i).2)
    (hinj : Function.Injective edges)
    (hcodes : allCodesLt (16 ^ n) (prodLinearTrunc n (hefetzFactors edges)) = true) :
    hefetzBoxCoeff n (vertexDiffPoly (graphOfEdges edges) (edgeEquivOfEdges edges hstrict hinj)) =
      lookupCodeSum (boxCode n) (prodLinearTrunc n (hefetzFactors edges)) := by
  have heqv := isBoxEquiv_prodLinearTrunc n hn (hefetzFactors edges)
  rw [prod_hefetzFactors_eq_hefetzPoly edges hstrict hinj] at heqv
  have hbox := heqv (boxMonomial n) (fun _ => le_rfl)
  unfold hefetzBoxCoeff
  rw [← hefetzPoly, ← hbox, ← decodeExp16_boxCode n hn,
    coeff_sparseToMvPoly n (boxCode n) (boxCode_lt n hn) _ hcodes]

/-- Master pure-kernel certification theorem for `rawStaircaseCoeff` on any `n ≤ 15` edge-listed graph. -/
theorem rawStaircaseCoeff_eq_compute {n : ℕ} (hn : n ≤ 15) (edges : Fin n → Fin n × Fin n)
    (hstrict : ∀ i : Fin n, (edges i).1 < (edges i).2)
    (hinj : Function.Injective edges)
    (π : Equiv.Perm (Fin n))
    (hcodes : allCodesLt (16 ^ n) (prodLinearTrunc n (vDiffFactors edges)) = true) :
    rawStaircaseCoeff n (vertexDiffPoly (graphOfEdges edges) (edgeEquivOfEdges edges hstrict hinj)) π =
      lookupCodeSum (encodeExp16 n (fun i => (π i : ℕ)))
        (prodLinearTrunc n (vDiffFactors edges)) := by
  have heqv := isBoxEquiv_prodLinearTrunc n hn (vDiffFactors edges)
  rw [prod_vDiffFactors_eq_vertexDiffPoly edges hstrict hinj] at heqv
  have hst := heqv (staircaseMonomial n π) (fun i => by have := (π i).2; simp; omega)
  have hlt : encodeExp16 n (fun i => (π i : ℕ)) < 16 ^ n := by
    have hbound : ∀ m : ℕ, (∑ k ∈ Finset.range m, 15 * 16 ^ k) + 1 = 16 ^ m := by
      intro m; induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, pow_succ]; omega
    rw [encodeExp16_eq_sum]
    have hle : (∑ i : Fin n, (π i : ℕ) * 16 ^ i.1) ≤ ∑ k ∈ Finset.range n, 15 * 16 ^ k := by
      calc (∑ i : Fin n, (π i : ℕ) * 16 ^ i.1)
          ≤ ∑ i : Fin n, 15 * 16 ^ i.1 :=
            Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (by have := (π i).2; omega)
        _ = ∑ k ∈ Finset.range n, 15 * 16 ^ k :=
            Fin.sum_univ_eq_sum_range (fun k => 15 * 16 ^ k) n
    have hb := hbound n
    omega
  have hdec : decodeExp16 n (encodeExp16 n (fun i => (π i : ℕ))) = staircaseMonomial n π :=
    decodeExp16_encodeExp16 n (fun i => (π i : ℕ)) (fun i => by have := (π i).2; omega)
  unfold rawStaircaseCoeff
  rw [← hst, ← hdec, coeff_sparseToMvPoly n _ hlt _ hcodes]

/-! ### Exact Pure-Kernel Unicyclic Audit Certificates (`3 ≤ n ≤ 5`, `m1-report.md` §2 Table) -/

/-- `c_box(C_3) = -6` (exact pure-kernel certificate). -/
theorem c3_hefetzBoxCoeff :
    hefetzBoxCoeff 3 (vertexDiffPoly c3Graph c3EdgeEquiv) = -6 := by
  rw [hefetzBoxCoeff_eq_compute (by omega) c3Edges (by decide) (by decide) (by decide)]
  decide

/-- `C_3` is antimagic via Alon's Combinatorial Nullstellensatz (`c_box(C_3) = -6 ≠ 0`). -/
theorem c3_isAntimagic_via_CN : IsAntimagic c3Graph :=
  isAntimagic_of_hefetzBoxCoeff_ne_zero c3Graph c3EdgeEquiv (by rw [c3_hefetzBoxCoeff]; omega)

/-- `c_box(C_4) = 0` (exact pure-kernel certificate matching Theorem 2.3(1)). -/
theorem c4_hefetzBoxCoeff :
    hefetzBoxCoeff 4 (vertexDiffPoly c4Graph c4EdgeEquiv) = 0 := by
  rw [hefetzBoxCoeff_eq_compute (by omega) c4Edges (by decide) (by decide) (by decide)]
  decide

/-- `Paw` has nonzero raw staircase summand `+4` (at `(0,1,2,3) ↦ (1,0,2,3)`) despite
`c_box(Paw) = 0` (`Theorem 2.3(2)`). -/
theorem paw_rawStaircaseCoeff_swap01 :
    rawStaircaseCoeff 4 (vertexDiffPoly pawGraph pawEdgeEquiv) (Equiv.swap 0 1) = 4 := by
  rw [rawStaircaseCoeff_eq_compute (by omega) pawEdges (by decide) (by decide) _ (by decide)]
  decide

set_option maxRecDepth 4096 in
/-- `c_box(C_5) = -980` (exact pure-kernel certificate). -/
theorem c5_hefetzBoxCoeff :
    hefetzBoxCoeff 5 (vertexDiffPoly c5Graph c5EdgeEquiv) = -980 := by
  rw [hefetzBoxCoeff_eq_compute (by omega) c5Edges (by decide) (by decide) (by decide)]
  decide

/-- `C_5` is antimagic via Alon's Combinatorial Nullstellensatz (`c_box(C_5) = -980 ≠ 0`). -/
theorem c5_isAntimagic_via_CN : IsAntimagic c5Graph :=
  isAntimagic_of_hefetzBoxCoeff_ne_zero c5Graph c5EdgeEquiv (by rw [c5_hefetzBoxCoeff]; omega)

set_option maxRecDepth 4096 in
/-- `c_box(Tadpole_{3,2}) = -400` (exact pure-kernel certificate). -/
theorem tadpole32_hefetzBoxCoeff :
    hefetzBoxCoeff 5 (vertexDiffPoly tadpole32Graph tadpole32EdgeEquiv) = -400 := by
  rw [hefetzBoxCoeff_eq_compute (by omega) tadpole32Edges (by decide) (by decide) (by decide)]
  decide

/-- `Tadpole_{3,2}` is antimagic via Alon's Combinatorial Nullstellensatz (`c_box = -400 ≠ 0`). -/
theorem tadpole32_isAntimagic_via_CN : IsAntimagic tadpole32Graph :=
  isAntimagic_of_hefetzBoxCoeff_ne_zero tadpole32Graph tadpole32EdgeEquiv
    (by rw [tadpole32_hefetzBoxCoeff]; omega)

set_option maxRecDepth 4096 in
/-- `c_box(Bull) = +180` (exact pure-kernel certificate). -/
theorem bull_hefetzBoxCoeff :
    hefetzBoxCoeff 5 (vertexDiffPoly bullGraph bullEdgeEquiv) = 180 := by
  rw [hefetzBoxCoeff_eq_compute (by omega) bullEdges (by decide) (by decide) (by decide)]
  decide

/-- `Bull` is antimagic via Alon's Combinatorial Nullstellensatz (`c_box(Bull) = +180 ≠ 0`). -/
theorem bull_isAntimagic_via_CN : IsAntimagic bullGraph :=
  isAntimagic_of_hefetzBoxCoeff_ne_zero bullGraph bullEdgeEquiv (by rw [bull_hefetzBoxCoeff]; omega)

set_option maxRecDepth 4096 in
/-- `c_box(Cricket) = +40` (exact pure-kernel certificate). -/
theorem cricket_hefetzBoxCoeff :
    hefetzBoxCoeff 5 (vertexDiffPoly cricketGraph cricketEdgeEquiv) = 40 := by
  rw [hefetzBoxCoeff_eq_compute (by omega) cricketEdges (by decide) (by decide) (by decide)]
  decide

/-- `Cricket` is antimagic via Alon's Combinatorial Nullstellensatz (`c_box(Cricket) = +40 ≠ 0`). -/
theorem cricket_isAntimagic_via_CN : IsAntimagic cricketGraph :=
  isAntimagic_of_hefetzBoxCoeff_ne_zero cricketGraph cricketEdgeEquiv
    (by rw [cricket_hefetzBoxCoeff]; omega)

end SparseBoxPolyEngine

end HartsfieldAntimagic
