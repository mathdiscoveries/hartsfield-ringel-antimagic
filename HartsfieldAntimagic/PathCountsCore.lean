/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import HartsfieldAntimagic.Basic
public import HartsfieldAntimagic.RegularDeletion

import Mathlib.Tactic.Linarith
import HartsfieldAntimagic.StarUniqueness

/-!
# Pure-Kernel Fast Path Antimagic Counter (`P_7`, `P_8`, `P_9`, and `P_10` infrastructure)

Formalizes Proposition `prop:small` (a) in pure-kernel Lean 4 (`0 sorry`, `0 native_decide`,
standard 3 axioms):
- Defines a structurally recursive, unrolled-tail `List ℕ` DFS (`pathDfs`, `pathPair`,
  `pathPairsSum`) exploiting path-reversal symmetry (`p ↦ p.reverse`, halving the search to
  `p.head < p.getLast`).
- Proves exact equivalence `antimagicCount (pathGraph n) = 2 * pathPairsSum n` for all `n ≥ 4`.
- Certifies `A(P_7) = 92`, `A(P_8) = 352`, `A(P_9) = 1910` (and `A(C_7) = 644`,
  `A(C_8) = 2816`, `A(C_9) = 17190` via Theorem `thm:deletion` / `antimagicCount_cycleGraph`).
  The 36 endpoint pairs of `P_10` are certified in parallel modules `PathCount10A..D` and
  assembled in `HartsfieldAntimagic.PathCounts`.
-/

@[expose] public section

namespace HartsfieldAntimagic

/-! ## Section 1: Pure Structural List-Split Permutation Decomposition -/

section ListSplits

/-- Enumerate all `(x, rem)` splits of `l` (prepended with reversed `revPre`). -/
def splitsAux {α : Type*} (revPre : List α) : List α → List (α × List α)
  | [] => []
  | x :: rest => (x, revPre.reverseAux rest) :: splitsAux (x :: revPre) rest

/-- All single-element removals `(x, l \ {x})` of `l` in order. -/
def splits {α : Type*} (l : List α) : List (α × List α) :=
  splitsAux [] l

/-- Sum `f x rem` over all single-element removals `(x, rem)` of `l` without allocating
the intermediate pair list. -/
def forEachSplit {α : Type*} (f : α → List α → ℕ) (revPre : List α) : List α → ℕ
  | [] => 0
  | x :: rest => f x (revPre.reverseAux rest) + forEachSplit f (x :: revPre) rest

theorem forEachSplit_eq {α : Type*} (f : α → List α → ℕ) (revPre l : List α) :
    forEachSplit f revPre l = ((splitsAux revPre l).map fun p => f p.1 p.2).sum := by
  induction l generalizing revPre with
  | nil => rfl
  | cons x rest ih =>
    simp only [forEachSplit, splitsAux, List.map_cons, List.sum_cons, ih]

theorem splitsAux_map_fst {α : Type*} (revPre l : List α) :
    (splitsAux revPre l).map Prod.fst = l := by
  induction l generalizing revPre with
  | nil => rfl
  | cons x rest ih => simp [splitsAux, ih]

theorem splits_map_fst {α : Type*} (l : List α) : (splits l).map Prod.fst = l :=
  splitsAux_map_fst [] l

theorem mem_splitsAux_iff {α : Type*} (revPre l : List α) (x : α) (rem : List α) :
    (x, rem) ∈ splitsAux revPre l ↔
      ∃ l₁ l₂, l = l₁ ++ x :: l₂ ∧ rem = revPre.reverse ++ l₁ ++ l₂ := by
  induction l generalizing revPre with
  | nil => simp [splitsAux]
  | cons y ys ih =>
    simp only [splitsAux, List.mem_cons, Prod.mk.injEq, List.reverseAux_eq, ih]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨l₁, l₂, rfl, rfl⟩)
      · exact ⟨[], ys, rfl, by simp⟩
      · exact ⟨y :: l₁, l₂, rfl, by simp [List.append_assoc]⟩
    · rintro ⟨l₁, l₂, h1, h2⟩
      cases l₁ with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at h1
        rcases h1 with ⟨rfl, rfl⟩
        left; exact ⟨rfl, by simpa using h2⟩
      | cons a l₁' =>
        simp only [List.cons_append, List.cons.injEq] at h1
        rcases h1 with ⟨rfl, rfl⟩
        right
        refine ⟨l₁', l₂, rfl, ?_⟩
        simpa [List.append_assoc] using h2

theorem mem_splits_iff {α : Type*} (l : List α) (x : α) (rem : List α) :
    (x, rem) ∈ splits l ↔ ∃ l₁ l₂, l = l₁ ++ x :: l₂ ∧ rem = l₁ ++ l₂ := by
  simpa [splits] using mem_splitsAux_iff [] l x rem

theorem splits_perm {α : Type*} {l : List α} {x : α} {rem : List α}
    (h : (x, rem) ∈ splits l) : (x :: rem).Perm l := by
  rcases (mem_splits_iff l x rem).mp h with ⟨l₁, l₂, rfl, rfl⟩
  exact List.perm_middle.symm

/-- Decomposing `permsOf l` by its first element yields a permutation of `permsOf l`. -/
theorem permsOf_perm_splits_flatMap {α : Type*} (l : List α) (hnd : l.Nodup) (hne : l ≠ []) :
    (permsOf l).Perm ((splits l).flatMap fun p => (permsOf p.2).map (p.1 :: ·)) := by
  have hndL : (permsOf l).Nodup := nodup_permsOf l hnd
  have hndR : ((splits l).flatMap fun p => (permsOf p.2).map (p.1 :: ·)).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro ⟨x, rem⟩ hmem
      have hperm := splits_perm hmem
      have hrem_nd : rem.Nodup := (List.nodup_cons.mp (hperm.nodup_iff.mpr hnd)).2
      exact (nodup_permsOf rem hrem_nd).map (fun _ _ h => (List.cons.inj h).2)
    · have hpw : (splits l).Pairwise (fun p q => p.1 ≠ q.1) := by
        have h1 : ((splits l).map Prod.fst).Nodup := by rw [splits_map_fst]; exact hnd
        rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at h1
        exact h1
      refine hpw.imp fun {p q} hpq => ?_
      refine List.disjoint_left.mpr fun ys hys1 hys2 => ?_
      rcases List.mem_map.mp hys1 with ⟨t1, _, rfl⟩
      rcases List.mem_map.mp hys2 with ⟨t2, _, heq⟩
      exact hpq (List.cons.inj heq).1.symm
  refine (List.perm_ext_iff_of_nodup hndL hndR).mpr fun ys => ?_
  simp only [mem_permsOf_iff, List.mem_flatMap, List.mem_map]
  constructor
  · intro hperm
    cases ys with
    | nil =>
      exact False.elim (hne (List.Perm.nil_eq hperm).symm)
    | cons x t =>
      have hx : x ∈ l := hperm.mem_iff.mp List.mem_cons_self
      rcases List.append_of_mem hx with ⟨l₁, l₂, rfl⟩
      refine ⟨(x, l₁ ++ l₂), (mem_splits_iff _ _ _).mpr ⟨l₁, l₂, rfl, rfl⟩, t, ?_, rfl⟩
      exact (List.perm_cons x).mp (hperm.trans List.perm_middle)
  · rintro ⟨⟨x, rem⟩, hmem, t, ht, rfl⟩
    exact (List.Perm.cons x ht).trans (splits_perm hmem)

/-- Filtered-permutation count decomposes via `forEachSplit`. -/
theorem permsOf_filter_length_eq_forEachSplit {α : Type*} (l : List α)
    (hnd : l.Nodup) (hne : l ≠ []) (P : List α → Bool) :
    ((permsOf l).filter P).length =
      forEachSplit (fun x rem => ((permsOf rem).filter fun t => P (x :: t)).length) [] l := by
  rw [((permsOf_perm_splits_flatMap l hnd hne).filter P).length_eq, List.filter_flatMap,
    List.length_flatMap, forEachSplit_eq]
  congr 1
  refine List.map_congr_left fun ⟨x, rem⟩ _ => ?_
  rw [List.filter_map, List.length_map]
  rfl

end ListSplits

/-! ## Section 2: Path Vertex Sums, Reversal Symmetry, and Fast Unrolled DFS -/

section FastPathCounter

/-- Auxiliary inner sums `[prev + x₀, x₀ + x₁, ..., last]` along a path. -/
def pathSumsAux (prev : ℕ) : List ℕ → List ℕ
  | [] => [prev]
  | x :: xs => (prev + x) :: pathSumsAux x xs

/-- Vertex sums along `P_{m+1}` for edge-label list `p` of length `m`. -/
def pathSums : List ℕ → List ℕ
  | [] => []
  | a :: xs => a :: pathSumsAux a xs

/-- Inner sums `[prev + x₀, x₀ + x₁, ..., x_{k-1} + last]` between fixed endpoint labels. -/
def pathMidInner (prev last : ℕ) : List ℕ → List ℕ
  | [] => [prev + last]
  | x :: xs => (prev + x) :: pathMidInner x last xs

/-- Pure-kernel structural DFS counting permutations `mid` of `rem` whose inner path sums
`pathMidInner prev last mid` are pairwise distinct and disjoint from `seen`, with the last
two edges unrolled for fast kernel reduction. -/
def pathDfs : ℕ → ℕ → ℕ → List ℕ → List ℕ → ℕ
  | 0, _, _, _, _ => 0
  | _ + 1, prev, last, seen, [] =>
      if !(seen.elem (prev + last)) then 1 else 0
  | _ + 1, prev, last, seen, [x] =>
      let s1 := prev + x
      let s2 := x + last
      if s1 != s2 && !(seen.elem s1) && !(seen.elem s2) then 1 else 0
  | _ + 1, prev, last, seen, [x, y] =>
      let s12 := x + y
      if seen.elem s12 then 0
      else
        let s1 := prev + x
        let s3 := y + last
        let c1 := if s1 != s12 && s1 != s3 && s12 != s3 &&
            !(seen.elem s1) && !(seen.elem s3) then 1 else 0
        let t1 := prev + y
        let t3 := x + last
        let c2 := if t1 != s12 && t1 != t3 && s12 != t3 &&
            !(seen.elem t1) && !(seen.elem t3) then 1 else 0
        c1 + c2
  | fuel + 1, prev, last, seen, x0 :: x1 :: x2 :: xs =>
      forEachSplit (fun x rem' =>
        let s := prev + x
        if seen.elem s then 0
        else pathDfs fuel x last (s :: seen) rem') [] (x0 :: x1 :: x2 :: xs)

/-- Ordered pairs `(a, b)` with `a` appearing strictly before `b` in `l`. -/
def orderedPairsFrom : List ℕ → List (ℕ × ℕ)
  | [] => []
  | a :: rest => rest.map (fun b => (a, b)) ++ orderedPairsFrom rest

/-- Exact count of antimagic labelings of `P_n` with first edge `a` and last edge `b`. -/
def pathPair (n a b : ℕ) : ℕ :=
  let m := n - 1
  let rem := ((List.range' 1 m).erase a).erase b
  pathDfs (m - 1) a b [a, b] rem

/-- Half-count of antimagic labelings of `P_n` (summed over all endpoint pairs `1 ≤ a < b ≤ n-1`). -/
def pathPairsSum (n : ℕ) : ℕ :=
  ((orderedPairsFrom (List.range' 1 (n - 1))).map fun p => pathPair n p.1 p.2).sum

/-! ### Exact Soundness of `pathDfs` -/

theorem elem_nat_eq_true_iff (x : ℕ) (l : List ℕ) : l.elem x = true ↔ x ∈ l := by
  simp

theorem elem_nat_eq_false_iff (x : ℕ) (l : List ℕ) : l.elem x = false ↔ x ∉ l := by
  simp

theorem pathDfs_eq (fuel prev last : ℕ) (seen rem : List ℕ)
    (hfuel : rem.length < fuel) (hnd : rem.Nodup) (hseen : seen.Nodup) :
    pathDfs fuel prev last seen rem =
      ((permsOf rem).filter fun mid =>
        listNodupBool (pathMidInner prev last mid ++ seen)).length := by
  induction fuel generalizing prev last seen rem with
  | zero => omega
  | succ fuel ih =>
    match rem with
    | [] =>
      simp only [pathDfs, permsOf, List.filter_cons, List.filter_nil, pathMidInner,
        List.singleton_append]
      by_cases h : seen.elem (prev + last) = true
      · have hmem : prev + last ∈ seen := (elem_nat_eq_true_iff _ _).mp h
        have hf : listNodupBool ((prev + last) :: seen) = false := by
          rw [Bool.eq_false_iff]; intro ht
          exact (List.nodup_cons.mp ((listNodupBool_eq_true_iff _).mp ht)).1 hmem
        simp only [h, hf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_nil]
      · have hmf : seen.elem (prev + last) = false := Bool.eq_false_iff.mpr h
        have hmem : prev + last ∉ seen := (elem_nat_eq_false_iff _ _).mp hmf
        have ht : listNodupBool ((prev + last) :: seen) = true :=
          (listNodupBool_eq_true_iff _).mpr (List.nodup_cons.mpr ⟨hmem, hseen⟩)
        simp only [hmf, ht, Bool.not_false, ↓reduceIte, List.length_singleton]
    | [x] =>
      simp only [pathDfs, permsOf, insertEverywhere, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.filter_cons, List.filter_nil, pathMidInner, List.cons_append,
        List.nil_append]
      have hiff :
          ((prev + x != x + last && !(seen.elem (prev + x)) && !(seen.elem (x + last))) = true) ↔
          listNodupBool ((prev + x) :: (x + last) :: seen) = true := by
        rw [listNodupBool_eq_true_iff, List.nodup_cons, List.nodup_cons, List.mem_cons]
        simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', elem_nat_eq_false_iff,
          not_or, hseen, and_true]
      by_cases h : (prev + x != x + last && !(seen.elem (prev + x)) && !(seen.elem (x + last))) = true
      · simp only [h, hiff.mp h, ↓reduceIte, List.length_singleton]
      · have hf : listNodupBool ((prev + x) :: (x + last) :: seen) = false :=
          Bool.eq_false_iff.mpr (fun ht => h (hiff.mpr ht))
        simp only [Bool.eq_false_iff.mpr h, hf, Bool.false_eq_true, ↓reduceIte, List.length_nil]
    | [x, y] =>
      have hperms : permsOf [x, y] = [[x, y], [y, x]] := rfl
      rw [hperms]
      simp only [pathDfs, List.filter_cons, List.filter_nil, pathMidInner, List.cons_append,
        List.nil_append]
      have hiff1 :
          ((!(seen.elem (x + y)) &&
            (prev + x != x + y && prev + x != y + last && x + y != y + last &&
             !(seen.elem (prev + x)) && !(seen.elem (y + last)))) = true) ↔
          listNodupBool ((prev + x) :: (x + y) :: (y + last) :: seen) = true := by
        rw [listNodupBool_eq_true_iff, List.nodup_cons, List.nodup_cons, List.nodup_cons]
        simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', elem_nat_eq_false_iff,
          List.mem_cons, not_or, hseen, and_true]
        tauto
      have hiff2 :
          ((!(seen.elem (x + y)) &&
            (prev + y != x + y && prev + y != x + last && x + y != x + last &&
             !(seen.elem (prev + y)) && !(seen.elem (x + last)))) = true) ↔
          listNodupBool ((prev + y) :: (y + x) :: (x + last) :: seen) = true := by
        rw [listNodupBool_eq_true_iff, List.nodup_cons, List.nodup_cons, List.nodup_cons,
          Nat.add_comm y x]
        simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', elem_nat_eq_false_iff,
          List.mem_cons, not_or, hseen, and_true]
        tauto
      by_cases h12 : seen.elem (x + y) = true
      · have hf1 : listNodupBool ((prev + x) :: (x + y) :: (y + last) :: seen) = false :=
          Bool.eq_false_iff.mpr (fun ht => by
            have := hiff1.mpr ht
            rw [h12] at this; exact Bool.false_ne_true this)
        have hf2 : listNodupBool ((prev + y) :: (y + x) :: (x + last) :: seen) = false :=
          Bool.eq_false_iff.mpr (fun ht => by
            have := hiff2.mpr ht
            rw [h12] at this; exact Bool.false_ne_true this)
        simp only [h12, hf1, hf2, Bool.false_eq_true, ↓reduceIte, List.length_nil]
      · have h12f : seen.elem (x + y) = false := Bool.eq_false_iff.mpr h12
        simp only [h12f, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and] at hiff1 hiff2 ⊢
        by_cases h1 : (prev + x != x + y && prev + x != y + last && x + y != y + last &&
            !(seen.elem (prev + x)) && !(seen.elem (y + last))) = true <;>
        by_cases h2 : (prev + y != x + y && prev + y != x + last && x + y != x + last &&
            !(seen.elem (prev + y)) && !(seen.elem (x + last))) = true
        · simp only [h1, h2, hiff1.mp h1, hiff2.mp h2, ↓reduceIte, List.length_cons, List.length_nil]
        · have hf2 : listNodupBool ((prev + y) :: (y + x) :: (x + last) :: seen) = false :=
            Bool.eq_false_iff.mpr (fun ht => h2 (hiff2.mpr ht))
          simp only [h1, Bool.eq_false_iff.mpr h2, hiff1.mp h1, hf2, Bool.false_eq_true,
            ↓reduceIte, List.length_cons, List.length_nil]
        · have hf1 : listNodupBool ((prev + x) :: (x + y) :: (y + last) :: seen) = false :=
            Bool.eq_false_iff.mpr (fun ht => h1 (hiff1.mpr ht))
          simp only [Bool.eq_false_iff.mpr h1, h2, hf1, hiff2.mp h2, Bool.false_eq_true,
            ↓reduceIte, List.length_cons, List.length_nil]
        · have hf1 : listNodupBool ((prev + x) :: (x + y) :: (y + last) :: seen) = false :=
            Bool.eq_false_iff.mpr (fun ht => h1 (hiff1.mpr ht))
          have hf2 : listNodupBool ((prev + y) :: (y + x) :: (x + last) :: seen) = false :=
            Bool.eq_false_iff.mpr (fun ht => h2 (hiff2.mpr ht))
          simp only [Bool.eq_false_iff.mpr h1, Bool.eq_false_iff.mpr h2, hf1, hf2,
            Bool.false_eq_true, ↓reduceIte, List.length_nil]
    | x0 :: x1 :: x2 :: xs =>
      change forEachSplit (fun x rem' =>
          let s := prev + x
          if seen.elem s then 0
          else pathDfs fuel x last (s :: seen) rem') [] (x0 :: x1 :: x2 :: xs) = _
      rw [permsOf_filter_length_eq_forEachSplit (x0 :: x1 :: x2 :: xs) hnd (List.cons_ne_nil _ _),
        forEachSplit_eq, forEachSplit_eq]
      congr 1
      refine List.map_congr_left fun ⟨x, rem'⟩ hmem => ?_
      dsimp only
      have hperm := splits_perm hmem
      have hlen' : rem'.length < fuel := by
        have := hperm.length_eq
        simp only [List.length_cons] at this hfuel
        omega
      have hnd' : rem'.Nodup := (List.nodup_cons.mp (hperm.nodup_iff.mpr hnd)).2
      by_cases hs : seen.elem (prev + x) = true
      · simp only [hs, ↓reduceIte]
        have hmem_s : prev + x ∈ seen := (elem_nat_eq_true_iff _ _).mp hs
        symm
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro t _
        rw [Bool.not_eq_true]
        refine Bool.eq_false_iff.mpr fun ht => ?_
        have hnd_t := (listNodupBool_eq_true_iff _).mp ht
        simp only [pathMidInner, List.cons_append, List.nodup_cons] at hnd_t
        exact hnd_t.1 (List.mem_append_right _ hmem_s)
      · have hsf : seen.elem (prev + x) = false := Bool.eq_false_iff.mpr hs
        have hnot_s : prev + x ∉ seen := (elem_nat_eq_false_iff _ _).mp hsf
        have hseen' : ((prev + x) :: seen).Nodup := List.nodup_cons.mpr ⟨hnot_s, hseen⟩
        simp only [hsf, Bool.false_eq_true, ↓reduceIte]
        rw [ih x last ((prev + x) :: seen) rem' hlen' hnd' hseen']
        congr 1
        refine List.filter_congr fun t _ => ?_
        have hiff : listNodupBool (pathMidInner x last t ++ (prev + x) :: seen) = true ↔
            listNodupBool (pathMidInner prev last (x :: t) ++ seen) = true := by
          rw [listNodupBool_eq_true_iff, listNodupBool_eq_true_iff]
          simp only [pathMidInner, List.cons_append]
          exact List.perm_middle.nodup_iff
        cases h1 : listNodupBool (pathMidInner x last t ++ (prev + x) :: seen) <;>
        cases h2 : listNodupBool (pathMidInner prev last (x :: t) ++ seen) <;> simp_all

/-! ### Connecting `vertexSumList (pathEdges n)` to `pathSums` and Reversal Symmetry -/

theorem pathSumsAux_length (prev : ℕ) (xs : List ℕ) :
    (pathSumsAux prev xs).length = xs.length + 1 := by
  induction xs generalizing prev with
  | nil => rfl
  | cons x xs ih => simp [pathSumsAux, ih]

theorem pathSums_length (p : List ℕ) (hp : p ≠ []) :
    (pathSums p).length = p.length + 1 := by
  cases p with
  | nil => exact False.elim (hp rfl)
  | cons a xs => simp [pathSums, pathSumsAux_length]

theorem pathSumsAux_getElem (prev : ℕ) (xs : List ℕ) (i : ℕ) (hi : i < (pathSumsAux prev xs).length) :
    (pathSumsAux prev xs)[i] =
      if h0 : i = 0 then
        if hxs : xs = [] then prev else prev + xs[0]'(List.length_pos_of_ne_nil hxs)
      else if hlast : i = xs.length then
        xs[xs.length - 1]'(by
          have := pathSumsAux_length prev xs; omega)
      else
        xs[i - 1]'(by have := pathSumsAux_length prev xs; omega) +
        xs[i]'(by have := pathSumsAux_length prev xs; omega) := by
  induction xs generalizing prev i with
  | nil =>
    have hi0 : i = 0 := by simp [pathSumsAux] at hi; omega
    subst hi0; rfl
  | cons x xs ih =>
    cases i with
    | zero => simp [pathSumsAux]
    | succ j =>
      have hj : j < (pathSumsAux x xs).length := by
        simp [pathSumsAux_length] at hi ⊢; omega
      simp only [pathSumsAux, List.getElem_cons_succ, ih x j hj]
      have hlen : (pathSumsAux x xs).length = xs.length + 1 := pathSumsAux_length x xs
      by_cases hj0 : j = 0
      · subst hj0
        cases xs with
        | nil => simp
        | cons y ys => simp
      · by_cases hjlast : j = xs.length
        · subst hjlast
          have hxs_ne : xs ≠ [] := by intro h; simp [h] at hj0
          simp [hj0]
          cases xs with
          | nil => exact False.elim (hxs_ne rfl)
          | cons y ys => simp
        · simp [hj0, hjlast]
          cases j with
          | zero => exact False.elim (hj0 rfl)
          | succ j' => simp

theorem vertexSumList_pathEdges_eq (n : ℕ) (hn : 2 ≤ n) (p : List ℕ) (hp : p.length = n - 1) :
    (List.finRange n).map (vertexSumList (pathEdges n) p) = pathSums p := by
  have hp_ne : p ≠ [] := by intro h; simp [h] at hp; omega
  cases p with
  | nil => exact False.elim (hp_ne rfl)
  | cons a xs =>
    have hxs_len : xs.length = n - 2 := by simp at hp; omega
    apply List.ext_getElem
    · simp [pathSums, pathSumsAux_length, hxs_len]; omega
    · intro k hk1 hk2
      simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
      have hk_lt : k < n := by simpa using hk1
      -- Evaluate vertexSumList directly as a sum over Fin (n - 1)
      have hsum : vertexSumList (pathEdges n) (a :: xs) ⟨k, hk_lt⟩ =
          ∑ i : Fin (n - 1),
            if (⟨k, hk_lt⟩ : Fin n) = (pathEdges n i).1 ∨ (⟨k, hk_lt⟩ : Fin n) = (pathEdges n i).2
            then (a :: xs).getD i.1 0 else 0 := by
        unfold vertexSumList
        rw [Fin.sum_univ_def]
      rw [hsum]
      cases k with
      | zero =>
        rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (n - 1))]
        · simp [pathEdges, pathSums]
        · intro i _ hi
          have hival : i.1 ≠ 0 := fun h => hi (Fin.ext h)
          simp [pathEdges, Fin.ext_iff, Ne.symm hival]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      | succ j =>
        simp only [pathSums, List.getElem_cons_succ]
        rw [pathSumsAux_getElem a xs j (by simp [pathSumsAux_length, hxs_len]; omega)]
        by_cases hjlast : j + 1 = n - 1
        · -- last vertex: only edge j = n - 2 touches vertex j + 1 = n - 1
          rw [Finset.sum_eq_single (⟨j, by omega⟩ : Fin (n - 1))]
          · simp only [pathEdges, Fin.ext_iff, show ¬(j + 1 = j) by omega, false_or, ↓reduceIte]
            have hget : (a :: xs).getD j 0 = (a :: xs)[j]'(by simp; omega) :=
              List.getD_eq_getElem _ _ (by simp; omega)
            rw [hget]
            by_cases hj0 : j = 0
            · subst hj0
              have hnil : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
              simp [hnil]
            · have hjlen : j = xs.length := by omega
              have hxs_ne : xs ≠ [] := by intro h; simp [h] at hjlen; omega
              cases j with
              | zero => exact False.elim (hj0 rfl)
              | succ j' =>
                simp only [List.getElem_cons_succ, hxs_ne, ↓reduceDIte, hj0]
                have hj' : xs.length - 1 = j' := by omega
                simp [hjlen, hj']
          · intro i _ hi
            have hival : i.1 ≠ j := fun h => hi (Fin.ext h)
            have hilt := i.2
            simp [pathEdges, Fin.ext_iff, show ¬(j + 1 = i.1) by omega, show ¬(j = i.1) by omega]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        · -- internal vertex j + 1: edges j and j + 1 touch it
          have hne_pair : (⟨j, by omega⟩ : Fin (n - 1)) ≠ ⟨j + 1, by omega⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          have hsum2 : (∑ i : Fin (n - 1),
              if (⟨j + 1, hk_lt⟩ : Fin n) = (pathEdges n i).1 ∨
                  (⟨j + 1, hk_lt⟩ : Fin n) = (pathEdges n i).2
              then (a :: xs).getD i.1 0 else 0) =
              ∑ i ∈ ({⟨j, by omega⟩, ⟨j + 1, by omega⟩} : Finset (Fin (n - 1))),
              if (⟨j + 1, hk_lt⟩ : Fin n) = (pathEdges n i).1 ∨
                  (⟨j + 1, hk_lt⟩ : Fin n) = (pathEdges n i).2
              then (a :: xs).getD i.1 0 else 0 := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff] at hi
            simp [pathEdges, Fin.ext_iff, show ¬(j + 1 = i.1) by omega, show ¬(j = i.1) by omega]
          rw [hsum2, Finset.sum_pair hne_pair]
          simp only [pathEdges, Fin.ext_iff, show ¬(j + 1 = j) by omega, false_or, true_or,
            ↓reduceIte]
          rw [List.getD_eq_getElem _ _ (by simp; omega),
            List.getD_eq_getElem _ _ (by simp; omega)]
          by_cases hj0 : j = 0
          · subst hj0
            have hxs_ne : xs ≠ [] := by intro h; simp [h] at hxs_len; omega
            simp [hxs_ne]
          · have hjne_len : j ≠ xs.length := by omega
            simp [hj0, hjne_len]
            cases j with
            | zero => exact False.elim (hj0 rfl)
            | succ j' => simp

theorem pathSumsAux_append_singleton (prev b : ℕ) (mid : List ℕ) :
    pathSumsAux prev (mid ++ [b]) = pathMidInner prev b mid ++ [b] := by
  induction mid generalizing prev with
  | nil => rfl
  | cons x xs ih => simp [pathSumsAux, pathMidInner, ih]

theorem pathSums_cons_append_singleton_perm (a b : ℕ) (mid : List ℕ) :
    (pathSums (a :: (mid ++ [b]))).Perm (pathMidInner a b mid ++ [a, b]) := by
  rw [pathSums, pathSumsAux_append_singleton]
  have h1 : (a :: (pathMidInner a b mid ++ [b])).Perm (pathMidInner a b mid ++ a :: [b]) :=
    List.perm_middle.symm
  exact h1

theorem pathSumsAux_ne_nil (prev : ℕ) (xs : List ℕ) : pathSumsAux prev xs ≠ [] := by
  cases xs <;> simp [pathSumsAux]

theorem pathSumsAux_append_singleton_dropLast (prev y : ℕ) (xs : List ℕ) :
    pathSumsAux prev (xs ++ [y]) =
      (pathSumsAux prev xs).dropLast ++ [(prev :: xs).getLast (List.cons_ne_nil _ _) + y, y] := by
  induction xs generalizing prev with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, pathSumsAux, ih x, List.dropLast_cons_of_ne_nil
      (pathSumsAux_ne_nil x xs), List.cons_append]
    rfl

theorem pathSums_append_singleton (p : List ℕ) (hp : p ≠ []) (y : ℕ) :
    pathSums (p ++ [y]) = (pathSums p).dropLast ++ [p.getLast hp + y, y] := by
  cases p with
  | nil => exact False.elim (hp rfl)
  | cons a xs =>
    simp only [List.cons_append, pathSums, pathSumsAux_append_singleton_dropLast,
      List.dropLast_cons_of_ne_nil (pathSumsAux_ne_nil a xs), List.cons_append]

theorem pathSums_reverse (p : List ℕ) : pathSums p.reverse = (pathSums p).reverse := by
  match p with
  | [] => rfl
  | [a] => rfl
  | a :: b :: xs =>
    have hq_ne : (b :: xs).reverse ≠ [] := by simp
    have ih := pathSums_reverse (b :: xs)
    have hrev : (a :: b :: xs).reverse = (b :: xs).reverse ++ [a] := by simp
    rw [hrev, pathSums_append_singleton _ hq_ne a, ih]
    have hgl : (b :: xs).reverse.getLast hq_ne = b := by simp
    rw [hgl]
    simp [pathSums, pathSumsAux, Nat.add_comm b a]

theorem headD_eq_getLastD_reverse (p : List ℕ) : p.reverse.headD 0 = p.getLastD 0 := by
  cases p with
  | nil => rfl
  | cons a xs =>
    rw [List.headD_eq_head?, List.getLastD_eq_getLast?, List.head?_reverse]

theorem getLastD_eq_headD_reverse (p : List ℕ) : p.reverse.getLastD 0 = p.headD 0 := by
  simp

theorem headD_ne_getLastD_of_nodup {p : List ℕ} (hnd : p.Nodup) (hlen : 2 ≤ p.length) :
    p.headD 0 ≠ p.getLastD 0 := by
  cases p with
  | nil => simp at hlen
  | cons a xs =>
    cases xs with
    | nil => simp at hlen
    | cons b ys =>
      have hne : (b :: ys) ≠ [] := List.cons_ne_nil _ _
      have h1 : (a :: b :: ys).headD 0 = a := rfl
      have h2 : (a :: b :: ys).getLastD 0 = (b :: ys).getLast hne := by
        rw [List.getLastD_eq_getLast?, List.getLast?_eq_getLast_of_ne_nil (List.cons_ne_nil _ _)]
        rfl
      rw [h1, h2]
      have ha : a ∉ b :: ys := (List.nodup_cons.mp hnd).1
      intro heq
      exact ha (heq ▸ List.getLast_mem hne)

theorem mem_orderedPairsFrom_iff {l : List ℕ} (hsort : l.Pairwise (· < ·)) (a b : ℕ) :
    (a, b) ∈ orderedPairsFrom l ↔ a ∈ l ∧ b ∈ l ∧ a < b := by
  induction l with
  | nil => simp [orderedPairsFrom]
  | cons x xs ih =>
    rw [List.pairwise_cons] at hsort
    simp only [orderedPairsFrom, List.mem_append, List.mem_map, Prod.mk.injEq,
      ih hsort.2, List.mem_cons]
    constructor
    · rintro (⟨b', hb', rfl, rfl⟩ | ⟨ha, hb, hab⟩)
      · exact ⟨Or.inl rfl, Or.inr hb', hsort.1 b' hb'⟩
      · exact ⟨Or.inr ha, Or.inr hb, hab⟩
    · rintro ⟨rfl | ha, rfl | hb, hab⟩
      · omega
      · left; exact ⟨b, hb, rfl, rfl⟩
      · have := hsort.1 a ha; omega
      · right; exact ⟨ha, hb, hab⟩

theorem nodup_orderedPairsFrom {l : List ℕ} (hsort : l.Pairwise (· < ·)) :
    (orderedPairsFrom l).Nodup := by
  induction l with
  | nil => simp [orderedPairsFrom]
  | cons x xs ih =>
    rw [List.pairwise_cons] at hsort
    have hnd_xs : xs.Nodup := hsort.2.imp (fun h => ne_of_lt h)
    rw [orderedPairsFrom, List.nodup_append]
    refine ⟨hnd_xs.map (fun _ _ h => (Prod.mk.inj h).2), ih hsort.2, ?_⟩
    intro p1 hp1 p2 hp2 heq
    subst heq
    rcases List.mem_map.mp hp1 with ⟨b, _, rfl⟩
    have hmem := (mem_orderedPairsFrom_iff hsort.2 x b).mp hp2
    have hlt := hsort.1 x hmem.1
    omega

theorem range'_pairwise_lt (s m : ℕ) : (List.range' s m).Pairwise (· < ·) := by
  induction m generalizing s with
  | zero => simp
  | succ m ih =>
    rw [List.range'_succ, List.pairwise_cons]
    refine ⟨fun y hy => ?_, ih (s + 1)⟩
    rw [List.mem_range'] at hy
    rcases hy with ⟨k, _, rfl⟩
    omega

/-- Master Pure-Kernel Path Counter Soundness Theorem:
for every `n ≥ 4`, `antimagicCount (pathGraph n) = 2 * pathPairsSum n`. -/
theorem antimagicCount_pathGraph_eq_two_mul_pathPairsSum (n : ℕ) (hn : 4 ≤ n) :
    antimagicCount (pathGraph n) = 2 * pathPairsSum n := by
  have hstrict : ∀ i : Fin (n - 1), (pathEdges n i).1 < (pathEdges n i).2 := by
    intro i; simp [pathEdges, Fin.lt_def]
  have hinj : Function.Injective (pathEdges n) := by
    intro i j hij
    have h1 := congrArg (fun p : Fin n × Fin n => p.1.1) hij
    dsimp [pathEdges] at h1
    exact Fin.ext h1
  rw [antimagicCount_congr (pathGraphIsoGraphOfEdges n (by omega)),
    antimagicCount_graphOfEdges_eq (pathEdges n) hstrict hinj, countAntimagicEdges]
  set m := n - 1 with hm_def
  set R := List.range' 1 m with hR_def
  have hR_sort : R.Pairwise (· < ·) := range'_pairwise_lt 1 m
  have hR_nd : R.Nodup := List.nodup_range'
  -- Step 1: Replace `isAntimagicList (pathEdges n)` with `listNodupBool (pathSums p)`
  have hfilt_eq : (permsOf R).filter (isAntimagicList (pathEdges n)) =
      (permsOf R).filter (fun p => listNodupBool (pathSums p)) := by
    refine List.filter_congr fun p hp => ?_
    have hperm : p.Perm R := (mem_permsOf_iff R p).mp hp
    have hlen : p.length = m := by rw [hperm.length_eq, List.length_range']
    unfold isAntimagicList
    rw [vertexSumList_pathEdges_eq n (by omega) p hlen]
  rw [hfilt_eq]
  set S := (permsOf R).filter (fun p => listNodupBool (pathSums p))
  have hS_nd : S.Nodup := (nodup_permsOf R hR_nd).filter _
  -- Step 2: Reversal symmetry splits S into two equal halves `headD < getLastD` and `getLastD < headD`
  set S_lt := S.filter (fun p => decide (p.headD 0 < p.getLastD 0))
  set S_gt := S.filter (fun p => decide (p.getLastD 0 < p.headD 0))
  have hS_split : S.length = S_lt.length + S_gt.length := by
    have hpart : S_gt = S.filter (fun p => !(decide (p.headD 0 < p.getLastD 0))) := by
      refine List.filter_congr fun p hp => ?_
      have hperm : p.Perm R := (mem_permsOf_iff R p).mp (List.mem_filter.mp hp).1
      have hne := headD_ne_getLastD_of_nodup (hperm.nodup_iff.mpr hR_nd)
        (by rw [hperm.length_eq, List.length_range']; omega)
      by_cases hlt : p.headD 0 < p.getLastD 0
      · have hngt : ¬(p.getLastD 0 < p.headD 0) := by omega
        simp only [hlt, hngt, decide_true, decide_false, Bool.not_true]
      · have hgt : p.getLastD 0 < p.headD 0 := by omega
        simp only [hlt, hgt, decide_true, decide_false, Bool.not_false]
    rw [hpart]
    have hsum := List.length_eq_length_filter_add (f := fun p : List ℕ => decide (p.headD 0 < p.getLastD 0)) (l := S)
    simpa [S_lt] using hsum
  have hS_rev : S_gt.length = S_lt.length := by
    have hperm_rev : S_gt.Perm (S_lt.map List.reverse) := by
      have hnd1 : S_gt.Nodup := hS_nd.filter _
      have hnd2 : (S_lt.map List.reverse).Nodup :=
        (hS_nd.filter _).map (fun _ _ h => by simpa using congrArg List.reverse h)
      refine (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr fun p => ?_
      simp only [S_gt, S_lt, S, List.mem_map, List.mem_filter, mem_permsOf_iff, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨hperm, ham⟩, hgt⟩
        refine ⟨p.reverse, ⟨⟨(List.reverse_perm p).trans hperm, ?_⟩, ?_⟩, List.reverse_reverse p⟩
        · rw [listNodupBool_eq_true_iff, pathSums_reverse, List.nodup_reverse]
          exact (listNodupBool_eq_true_iff _).mp ham
        · rw [headD_eq_getLastD_reverse, getLastD_eq_headD_reverse]; exact hgt
      · rintro ⟨q, ⟨⟨hperm, ham⟩, hlt⟩, rfl⟩
        refine ⟨⟨(List.reverse_perm q).trans hperm, ?_⟩, ?_⟩
        · rw [listNodupBool_eq_true_iff, pathSums_reverse, List.nodup_reverse]
          exact (listNodupBool_eq_true_iff _).mp ham
        · rw [headD_eq_getLastD_reverse, getLastD_eq_headD_reverse]; exact hlt
    rw [hperm_rev.length_eq, List.length_map]
  -- Step 3: Decompose `S_lt` over ordered endpoint pairs `(a, b) ∈ orderedPairsFrom R`
  set F := (orderedPairsFrom R).flatMap fun ab =>
    ((permsOf ((R.erase ab.1).erase ab.2)).filter fun mid =>
      listNodupBool (pathMidInner ab.1 ab.2 mid ++ [ab.1, ab.2])).map
      (fun mid => ab.1 :: (mid ++ [ab.2]))
  have hS_lt_perm_F : S_lt.Perm F := by
    have hnd1 : S_lt.Nodup := hS_nd.filter _
    have hnd2 : F.Nodup := by
      rw [List.nodup_flatMap]
      refine ⟨?_, ?_⟩
      · rintro ⟨a, b⟩ _
        have hrem_nd : ((R.erase a).erase b).Nodup := (hR_nd.erase a).erase b
        refine ((nodup_permsOf _ hrem_nd).filter _).map fun m1 m2 hm => ?_
        have ht := (List.cons.inj hm).2
        exact List.append_inj_left' ht rfl
      · refine (List.nodup_iff_pairwise_ne.mp (nodup_orderedPairsFrom hR_sort)).imp fun {p q} hpq => ?_
        refine List.disjoint_left.mpr fun l hl1 hl2 => ?_
        rcases List.mem_map.mp hl1 with ⟨m1, _, rfl⟩
        rcases List.mem_map.mp hl2 with ⟨m2, _, heq⟩
        have ha : p.1 = q.1 := (List.cons.inj heq).1.symm
        have hlast : (m1 ++ [p.2]).getLast (by simp) = (m2 ++ [q.2]).getLast (by simp) := by
          have ht := (List.cons.inj heq).2
          simp [ht]
        simp only [List.getLast_append_singleton] at hlast
        exact hpq (Prod.ext ha hlast)
    refine (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr fun p => ?_
    simp only [S_lt, S, F, List.mem_filter, mem_permsOf_iff, decide_eq_true_eq,
      List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨⟨hperm, ham⟩, hlt⟩
      have hlen : p.length = m := by rw [hperm.length_eq, List.length_range']
      cases p with
      | nil => simp at hlen; omega
      | cons a rest =>
        have hrest_ne : rest ≠ [] := by intro h; simp [h] at hlen; omega
        set b := rest.getLast hrest_ne
        set mid := rest.dropLast
        have hrest_eq : rest = mid ++ [b] := (List.dropLast_append_getLast hrest_ne).symm
        have ha_head : (a :: rest).headD 0 = a := rfl
        have hb_last : (a :: rest).getLastD 0 = b := by
          rw [List.getLastD_eq_getLast?, List.getLast?_eq_getLast_of_ne_nil (List.cons_ne_nil _ _)]
          simp [List.getLast_cons hrest_ne, b]
        rw [ha_head, hb_last] at hlt
        have ha_mem : a ∈ R := hperm.mem_iff.mp List.mem_cons_self
        have hb_mem : b ∈ R := hperm.mem_iff.mp (List.mem_cons_of_mem a (List.getLast_mem hrest_ne))
        refine ⟨(a, b), (mem_orderedPairsFrom_iff hR_sort a b).mpr ⟨ha_mem, hb_mem, hlt⟩, mid, ⟨?_, ?_⟩, ?_⟩
        · have h1 : (a :: (mid ++ [b])).Perm R := hrest_eq ▸ hperm
          have h2 : (mid ++ [b]).Perm (R.erase a) := by
            have hRa : (a :: R.erase a).Perm R := (List.perm_cons_erase ha_mem).symm
            exact (List.perm_cons a).mp (h1.trans hRa.symm)
          have hb_era : b ∈ R.erase a := h2.mem_iff.mp (by simp)
          have h3 : (b :: mid).Perm (R.erase a) :=
            (List.perm_append_singleton b mid).symm.trans h2
          have hRab : (b :: (R.erase a).erase b).Perm (R.erase a) :=
            (List.perm_cons_erase hb_era).symm
          exact (List.perm_cons b).mp (h3.trans hRab.symm)
        · rw [hrest_eq] at ham
          rw [listNodupBool_eq_true_iff] at ham ⊢
          exact (pathSums_cons_append_singleton_perm a b mid).nodup_iff.mp ham
        · rw [hrest_eq]
    · rintro ⟨⟨a, b⟩, hab, mid, ⟨hmid_perm, hmid_am⟩, rfl⟩
      rcases (mem_orderedPairsFrom_iff hR_sort a b).mp hab with ⟨ha_mem, hb_mem, hlt⟩
      have hb_era : b ∈ R.erase a :=
        (List.mem_erase_of_ne (ne_of_gt hlt)).mpr hb_mem
      have hperm : (a :: (mid ++ [b])).Perm R := by
        have h1 : (b :: mid).Perm (R.erase a) :=
          (List.Perm.cons b hmid_perm).trans (List.perm_cons_erase hb_era).symm
        have h2 : (mid ++ [b]).Perm (R.erase a) :=
          (List.perm_append_singleton b mid).trans h1
        exact (List.Perm.cons a h2).trans (List.perm_cons_erase ha_mem).symm
      refine ⟨⟨hperm, ?_⟩, ?_⟩
      · rw [listNodupBool_eq_true_iff] at hmid_am ⊢
        exact (pathSums_cons_append_singleton_perm a b mid).nodup_iff.mpr hmid_am
      · have h1 : (a :: (mid ++ [b])).headD 0 = a := rfl
        have h2 : (a :: (mid ++ [b])).getLastD 0 = b := by
          rw [List.getLastD_eq_getLast?, List.getLast?_eq_getLast_of_ne_nil (List.cons_ne_nil _ _)]
          simp
        rw [h1, h2]; exact hlt
  have hS_lt_eq : S_lt.length = pathPairsSum n := by
    rw [hS_lt_perm_F.length_eq, List.length_flatMap, pathPairsSum]
    congr 1
    refine List.map_congr_left fun ⟨a, b⟩ hab => ?_
    rcases (mem_orderedPairsFrom_iff hR_sort a b).mp hab with ⟨ha_mem, hb_mem, hlt⟩
    rw [List.length_map, pathPair]
    have hb_era : b ∈ R.erase a := (List.mem_erase_of_ne (ne_of_gt hlt)).mpr hb_mem
    have hrem_len : ((R.erase a).erase b).length < m - 1 := by
      have h1 : (R.erase a).length = m - 1 := by
        rw [List.length_erase_of_mem ha_mem, List.length_range']
      rw [List.length_erase_of_mem hb_era, h1]
      omega
    have hrem_nd : ((R.erase a).erase b).Nodup := (hR_nd.erase a).erase b
    have hseen_nd : ([a, b] : List ℕ).Nodup := by simp [ne_of_lt hlt]
    exact (pathDfs_eq (m - 1) a b [a, b] ((R.erase a).erase b) hrem_len hrem_nd hseen_nd).symm
  omega

/-! ## Section 3: Pure-Kernel Certifications for `P_7`, `P_8`, `P_9` and `C_7`, `C_8`, `C_9` -/

theorem pathPairsSum_7 : pathPairsSum 7 = 46 := rfl

theorem pathPairsSum_8 : pathPairsSum 8 = 176 := rfl

theorem pathPairsSum_9 : pathPairsSum 9 = 955 := rfl

/-- `A(P_7) = 92` (exact pure-kernel certificate). -/
theorem antimagicCount_pathGraph_7 : antimagicCount (pathGraph 7) = 92 := by
  rw [antimagicCount_pathGraph_eq_two_mul_pathPairsSum 7 (by omega), pathPairsSum_7]

/-- `A(P_8) = 352` (exact pure-kernel certificate). -/
theorem antimagicCount_pathGraph_8 : antimagicCount (pathGraph 8) = 352 := by
  rw [antimagicCount_pathGraph_eq_two_mul_pathPairsSum 8 (by omega), pathPairsSum_8]

/-- `A(P_9) = 1910` (exact pure-kernel certificate). -/
theorem antimagicCount_pathGraph_9 : antimagicCount (pathGraph 9) = 1910 := by
  rw [antimagicCount_pathGraph_eq_two_mul_pathPairsSum 9 (by omega), pathPairsSum_9]

/-- `A(C_7) = 644` (`= 7 · A(P_7)`, exact via Theorem `thm:deletion`). -/
theorem antimagicCount_cycleGraph_7 : antimagicCount (cycleGraph 7) = 644 := by
  rw [antimagicCount_cycleGraph 7 (by omega), antimagicCount_pathGraph_7]

/-- `A(C_8) = 2816` (`= 8 · A(P_8)`, exact via Theorem `thm:deletion`). -/
theorem antimagicCount_cycleGraph_8 : antimagicCount (cycleGraph 8) = 2816 := by
  rw [antimagicCount_cycleGraph 8 (by omega), antimagicCount_pathGraph_8]

/-- `A(C_9) = 17190` (`= 9 · A(P_9)`, exact via Theorem `thm:deletion`). -/
theorem antimagicCount_cycleGraph_9 : antimagicCount (cycleGraph 9) = 17190 := by
  rw [antimagicCount_cycleGraph 9 (by omega), antimagicCount_pathGraph_9]

end FastPathCounter

end HartsfieldAntimagic

