/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import HartsfieldAntimagic.Basic
public import HartsfieldAntimagic.NullstellensatzObstructions
public import HartsfieldAntimagic.RegularDeletion
public import HartsfieldAntimagic.SmallGraphCensusData

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Small Connected Graph Census (`3 ≤ n ≤ 6`, Proposition `prop:small` (b)) and Table `tab:cbox` Completion

Pure-kernel Lean 4 formalization (`0 sorry`, `0 native_decide`, standard 3 axioms):
1. Completes Table `tab:cbox` (`A(Bull) = 48`, `A(Cricket) = 64`), bringing all 8 unicyclic
   graphs in Table `tab:cbox` into pure-kernel Lean 4.
2. Proves Proposition `prop:small` (b) (and strictly stronger: `2 ≤ antimagicCount G` for ALL
   141 connected graphs on `3 ≤ n ≤ 6` vertices, not only the 89 with `n ≤ 5` or `m ≤ 8`):
   for every `n ∈ {3, 4, 5, 6}` and every connected `G : SimpleGraph (Fin n)`,
   `IsAntimagic G ∧ 2 ≤ antimagicCount G`.
   The proof normalizes `G` by vertex permutation into one of 16 small complete binary tries,
   maps each connected normalized graph via an explicit isomorphism to one of the 141 canonical
   representatives (`2 + 6 + 21 + 112 = 141`), and verifies two distinct antimagic labelings on
   every canonical representative purely inside the Lean 4 kernel.
-/

@[expose] public section

namespace HartsfieldAntimagic

set_option maxRecDepth 4096

/-! ## Section 1: Table `tab:cbox` Completion (`Bull` and `Cricket`) -/

/-- `A(Bull) = 48` (exact pure-kernel certificate, completing Table `tab:cbox`). -/
theorem antimagicCount_bullGraph : antimagicCount bullGraph = 48 := by
  rw [antimagicCount_graphOfEdges_eq bullEdges (by decide) (by decide)]
  decide

/-- `A(Cricket) = 64` (exact pure-kernel certificate, completing Table `tab:cbox`). -/
theorem antimagicCount_cricketGraph : antimagicCount cricketGraph = 64 := by
  rw [antimagicCount_graphOfEdges_eq cricketEdges (by decide) (by decide)]
  decide

/-! ## Section 2: Pair-List Graphs and Pure-Kernel 2-Witness Lower Bound Checker -/

section TwoWitnessChecker

/-- Boolean undirected edge membership in a pair list `es : List (ℕ × ℕ)`. -/
def hasPair (es : List (ℕ × ℕ)) (a b : ℕ) : Bool :=
  es.any fun e => (e.1 == a && e.2 == b) || (e.1 == b && e.2 == a)

theorem hasPair_comm (es : List (ℕ × ℕ)) (a b : ℕ) : hasPair es a b = hasPair es b a := by
  unfold hasPair
  congr 1; funext e
  exact Bool.or_comm _ _

/-- Simple graph on `Fin n` determined by an undirected pair list `es`. -/
def simpleGraphOfPairs (n : ℕ) (es : List (ℕ × ℕ)) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ hasPair es u.1 v.1 = true
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [hasPair_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance instDecidableRelSimpleGraphOfPairs (n : ℕ) (es : List (ℕ × ℕ)) :
    DecidableRel (simpleGraphOfPairs n es).Adj := fun u v =>
  decidable_of_iff (u ≠ v ∧ hasPair es u.1 v.1 = true) Iff.rfl

/-- Check that every edge `(u, v)` in `es` satisfies `u < v < n` and all edges are distinct. -/
def isStrictEdgeList (n : ℕ) (es : List (ℕ × ℕ)) : Bool :=
  es.all (fun e => decide (e.1 < e.2 ∧ e.2 < n)) &&
  (es.Nodup |> decide)

/-- Check that `p` is a permutation of `1 .. m` without invoking `permsOf`. -/
def isValidEdgePerm (m : ℕ) (p : List ℕ) : Bool :=
  (p.length == m) && listNodupBool p && p.all (fun x => decide (1 ≤ x ∧ x ≤ m))

/-- Vertex sum of `v` under edge list `es` and label list `p`. -/
def edgeListVertexSum (es : List (ℕ × ℕ)) (p : List ℕ) (v : ℕ) : ℕ :=
  ((es.zip p).map fun ep => if ep.1.1 == v || ep.1.2 == v then ep.2 else 0).sum

/-- Boolean antimagic check on an edge list `es` and edge-label list `p`. -/
def isAntimagicEdgeList (n : ℕ) (es : List (ℕ × ℕ)) (p : List ℕ) : Bool :=
  listNodupBool ((List.range n).map (edgeListVertexSum es p))

/-- Pure-kernel check that a `CanonGraphSpec` is a valid `n`-vertex graph with two distinct
antimagic labelings. -/
def checkCanonSpec (n : ℕ) (spec : CanonGraphSpec) : Bool :=
  let m := spec.edges.length
  isStrictEdgeList n spec.edges &&
  (spec.wit1 != spec.wit2) &&
  isValidEdgePerm m spec.wit1 &&
  isValidEdgePerm m spec.wit2 &&
  isAntimagicEdgeList n spec.edges spec.wit1 &&
  isAntimagicEdgeList n spec.edges spec.wit2

theorem isValidEdgePerm_sound {m : ℕ} {p : List ℕ} (h : isValidEdgePerm m p = true) :
    p.Perm (List.range' 1 m) := by
  simp only [isValidEdgePerm, Bool.and_eq_true, beq_iff_eq, listNodupBool_eq_true_iff,
    List.all_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hlen, hnd⟩, hrange⟩
  have hsub : p.toFinset ⊆ (List.range' 1 m).toFinset := by
    intro x hx
    rw [List.mem_toFinset] at hx ⊢
    rcases hrange x hx with ⟨h1, h2⟩
    rw [List.mem_range']
    exact ⟨x - 1, by omega, by omega⟩
  have hcard : p.toFinset.card = (List.range' 1 m).toFinset.card := by
    rw [List.toFinset_card_of_nodup hnd, List.toFinset_card_of_nodup List.nodup_range',
      hlen, List.length_range']
  have heq : p.toFinset = (List.range' 1 m).toFinset :=
    Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
  refine (List.perm_ext_iff_of_nodup hnd List.nodup_range').mpr fun x => ?_
  rw [← List.mem_toFinset, ← List.mem_toFinset, heq]

/-- Soundness of `checkCanonSpec`: any passing specification yields `2 ≤ antimagicCount`. -/
theorem two_le_antimagicCount_of_checkCanonSpec (n : ℕ) (spec : CanonGraphSpec)
    (h : checkCanonSpec n spec = true) :
    2 ≤ antimagicCount (simpleGraphOfPairs n spec.edges) := by
  simp only [checkCanonSpec, isStrictEdgeList, Bool.and_eq_true, bne_iff_ne,
    List.all_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hbounds, hnd⟩, hne⟩, hp1⟩, hp2⟩, ham1⟩, ham2⟩
  set es := spec.edges
  set m := es.length
  let edges : Fin m → Fin n × Fin n := fun i =>
    let e := es[i.1]'i.2
    let hb := hbounds e (List.getElem_mem i.2)
    (⟨e.1, Nat.lt_trans hb.1 hb.2⟩, ⟨e.2, hb.2⟩)
  have hstrict : ∀ i : Fin m, (edges i).1 < (edges i).2 := by
    intro i
    exact (hbounds (es[i.1]'i.2) (List.getElem_mem i.2)).1
  have hinj : Function.Injective edges := by
    intro i j hij
    have h1 := congrArg (fun p : Fin n × Fin n => p.1.1) hij
    have h2 := congrArg (fun p : Fin n × Fin n => p.2.1) hij
    dsimp [edges] at h1 h2
    have he : es[i.1]'i.2 = es[j.1]'j.2 := Prod.ext h1 h2
    exact Fin.ext (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
      (a₁ := ⟨i.1, i.2⟩) (a₂ := ⟨j.1, j.2⟩) he))
  have hiso : simpleGraphOfPairs n es ≃g graphOfEdges edges :=
    { toEquiv := Equiv.refl (Fin n)
      map_rel_iff' := fun {u v} => by
        simp only [Equiv.refl_apply, simpleGraphOfPairs, graphOfEdges, hasPair, List.any_eq_true,
          Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
        constructor
        · rintro ⟨⟨i, hi | hi⟩, huv⟩
          · refine ⟨huv, es[i.1]'i.2, List.getElem_mem i.2, Or.inl ?_⟩
            have h1 := congrArg (fun p : Fin n × Fin n => p.1.1) hi
            have h2 := congrArg (fun p : Fin n × Fin n => p.2.1) hi
            dsimp [edges] at h1 h2
            exact ⟨h1, h2⟩
          · refine ⟨huv, es[i.1]'i.2, List.getElem_mem i.2, Or.inr ?_⟩
            have h1 := congrArg (fun p : Fin n × Fin n => p.1.1) hi
            have h2 := congrArg (fun p : Fin n × Fin n => p.2.1) hi
            dsimp [edges] at h1 h2
            exact ⟨h1, h2⟩
        · rintro ⟨huv, e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
          · rcases List.mem_iff_getElem.mp he with ⟨idx, hidx, rfl⟩
            refine ⟨⟨⟨idx, hidx⟩, Or.inl ?_⟩, huv⟩
            exact Prod.ext (Fin.ext h1) (Fin.ext h2)
          · rcases List.mem_iff_getElem.mp he with ⟨idx, hidx, rfl⟩
            refine ⟨⟨⟨idx, hidx⟩, Or.inr ?_⟩, huv⟩
            exact Prod.ext (Fin.ext h1) (Fin.ext h2) }
  rw [antimagicCount_congr hiso, antimagicCount_graphOfEdges_eq edges hstrict hinj,
    countAntimagicEdges]
  have ham_conv : ∀ p : List ℕ, p.length = m → isAntimagicEdgeList n es p = true →
      isAntimagicList edges p = true := by
    intro p hplen ham
    have hmap : (List.finRange n).map (vertexSumList edges p) =
        (List.range n).map (edgeListVertexSum es p) := by
      apply List.ext_getElem (by simp)
      intro k hk1 hk2
      simp only [List.getElem_map, List.getElem_finRange, List.getElem_range, Fin.cast_mk]
      unfold vertexSumList edgeListVertexSum
      congr 1
      apply List.ext_getElem (by simp [m, hplen])
      intro idx hidx1 hidx2
      have hidx_lt : idx < m := by simpa using hidx1
      simp only [List.getElem_map, List.getElem_finRange, List.getElem_zip, Fin.cast_mk,
        List.getD_eq_getElem _ _ (by omega : idx < p.length)]
      dsimp [edges]
      by_cases hcond : k = (es[idx]'hidx_lt).1 ∨ k = (es[idx]'hidx_lt).2
      · rcases hcond with h1 | h2
        · simp [Fin.ext_iff, h1]
        · simp [Fin.ext_iff, h2]
      · push Not at hcond
        have h1 : ¬((es[idx]'hidx_lt).1 = k) := Ne.symm hcond.1
        have h2 : ¬((es[idx]'hidx_lt).2 = k) := Ne.symm hcond.2
        simp [Fin.ext_iff, hcond.1, hcond.2, h1, h2]
    unfold isAntimagicList
    rw [hmap]
    exact ham
  have hperm1 := isValidEdgePerm_sound hp1
  have hperm2 := isValidEdgePerm_sound hp2
  have hmem1 : spec.wit1 ∈ (permsOf (List.range' 1 m)).filter (isAntimagicList edges) :=
    List.mem_filter.mpr ⟨(mem_permsOf_iff _ _).mpr hperm1,
      ham_conv spec.wit1 (by rw [hperm1.length_eq, List.length_range']) ham1⟩
  have hmem2 : spec.wit2 ∈ (permsOf (List.range' 1 m)).filter (isAntimagicList edges) :=
    List.mem_filter.mpr ⟨(mem_permsOf_iff _ _).mpr hperm2,
      ham_conv spec.wit2 (by rw [hperm2.length_eq, List.length_range']) ham2⟩
  set L := (permsOf (List.range' 1 m)).filter (isAntimagicList edges)
  have hsub : ({spec.wit1, spec.wit2} : Finset (List ℕ)) ⊆ L.toFinset := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact List.mem_toFinset.mpr hmem1
    · exact List.mem_toFinset.mpr hmem2
  have hcard2 : 2 ≤ L.toFinset.card := by
    have := Finset.card_le_card hsub
    rwa [Finset.card_pair hne] at this
  exact hcard2.trans (List.toFinset_card_le L)

/-- Positive `antimagicCount` implies `IsAntimagic`. -/
theorem isAntimagic_of_pos_antimagicCount {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h : 0 < antimagicCount G) :
    IsAntimagic G := by
  unfold antimagicCount at h
  obtain ⟨⟨f, hf⟩⟩ := Nat.card_pos_iff.mp h |>.1
  exact ⟨f, hf⟩

end TwoWitnessChecker

/-! ## Section 3: Pure-Kernel Binary Trie Isomorphism Verification -/

section TrieVerification

/-- Lookup a boolean key in a `BTrie`. -/
def BTrie.lookup {α : Type} : BTrie α → List Bool → Option α
  | .leaf v, [] => some v
  | .node f t, b :: bs => if b then t.lookup bs else f.lookup bs
  | _, _ => none

/-- Check that `tr` is a complete binary trie of exact depth `k`. -/
def BTrie.isComplete {α : Type} : ℕ → BTrie α → Bool
  | 0, .leaf _ => true
  | k + 1, .node f t => f.isComplete k && t.isComplete k
  | _, _ => false

/-- Check predicate `P` on every `(key, val)` pair stored in `tr`. -/
def BTrie.allCheck {α : Type} (P : List Bool → α → Bool) : List Bool → BTrie α → Bool
  | revPre, .leaf v => P revPre.reverse v
  | revPre, .node f t =>
      f.allCheck P (false :: revPre) && t.allCheck P (true :: revPre)

theorem BTrie.lookup_isSome_of_isComplete {α : Type} (k : ℕ) (tr : BTrie α)
    (hc : tr.isComplete k = true) (bs : List Bool) (hlen : bs.length = k) :
    ∃ v, tr.lookup bs = some v := by
  induction k generalizing tr bs with
  | zero =>
    cases tr with
    | leaf v =>
      cases bs with
      | nil => exact ⟨v, rfl⟩
      | cons _ _ => simp at hlen
    | node _ _ => simp [BTrie.isComplete] at hc
  | succ k ih =>
    cases tr with
    | leaf _ => simp [BTrie.isComplete] at hc
    | node f t =>
      cases bs with
      | nil => simp at hlen
      | cons b rest =>
        simp only [BTrie.isComplete, Bool.and_eq_true] at hc
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        cases b
        · exact ih f hc.1 rest hlen
        · exact ih t hc.2 rest hlen

theorem BTrie.allCheck_sound {α : Type} (P : List Bool → α → Bool)
    (revPre : List Bool) (tr : BTrie α) (h : tr.allCheck P revPre = true)
    (bs : List Bool) (v : α) (hl : tr.lookup bs = some v) :
    P (revPre.reverse ++ bs) v = true := by
  induction tr generalizing revPre bs with
  | leaf w =>
    cases bs with
    | nil =>
      simp only [BTrie.lookup, Option.some.injEq] at hl
      subst hl
      simpa [BTrie.allCheck] using h
    | cons _ _ => simp [BTrie.lookup] at hl
  | node f t ihf iht =>
    cases bs with
    | nil => simp [BTrie.lookup] at hl
    | cons b rest =>
      simp only [BTrie.allCheck, Bool.and_eq_true] at h
      cases b
      · simp only [BTrie.lookup, Bool.false_eq_true, ↓reduceIte] at hl
        have := ihf (false :: revPre) h.1 rest hl
        simpa [List.append_assoc] using this
      · simp only [BTrie.lookup, ↓reduceIte] at hl
        have := iht (true :: revPre) h.2 rest hl
        simpa [List.append_assoc] using this

/-- One BFS step propagating reached vertices along pair list `es`. -/
def reachStep (es : List (ℕ × ℕ)) (seen : List ℕ) : List ℕ :=
  es.foldl (fun s e =>
    let s1 := if s.elem e.1 && !(s.elem e.2) then e.2 :: s else s
    if s1.elem e.2 && !(s1.elem e.1) then e.1 :: s1 else s1) seen

def reachIter : ℕ → List (ℕ × ℕ) → List ℕ → List ℕ
  | 0, _, seen => seen
  | fuel + 1, es, seen => reachIter fuel es (reachStep es seen)

def isConnectedPairs (n : ℕ) (es : List (ℕ × ℕ)) : Bool :=
  let r := reachIter n es [0]
  (List.range n).all (fun v => r.elem v)

theorem mem_reachStep_of_mem (es : List (ℕ × ℕ)) (seen : List ℕ) {x : ℕ} (hx : x ∈ seen) :
    x ∈ reachStep es seen := by
  unfold reachStep
  induction es generalizing seen with
  | nil => exact hx
  | cons e rest ih =>
    simp only [List.foldl_cons]
    let s1 := if seen.elem e.1 && !(seen.elem e.2) then e.2 :: seen else seen
    have hx1 : x ∈ s1 := by
      dsimp [s1]; split_ifs
      · exact List.mem_cons_of_mem _ hx
      · exact hx
    have hx2 : x ∈ (if s1.elem e.2 && !(s1.elem e.1) then e.1 :: s1 else s1) := by
      split_ifs
      · exact List.mem_cons_of_mem _ hx1
      · exact hx1
    exact ih _ hx2

theorem mem_reachStep_of_pair (es : List (ℕ × ℕ)) (seen : List ℕ) {a b : ℕ}
    (ha : a ∈ seen) (hp : hasPair es a b = true) : b ∈ reachStep es seen := by
  unfold reachStep
  simp only [hasPair, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hp
  rcases hp with ⟨e, he, hcond⟩
  induction es generalizing seen with
  | nil => simp at he
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    let s1 := if seen.elem hd.1 && !(seen.elem hd.2) then hd.2 :: seen else seen
    let s2 := if s1.elem hd.2 && !(s1.elem hd.1) then hd.1 :: s1 else s1
    have ha1 : a ∈ s1 := by
      dsimp [s1]; split_ifs
      · exact List.mem_cons_of_mem _ ha
      · exact ha
    have ha2 : a ∈ s2 := by
      dsimp [s2]; split_ifs
      · exact List.mem_cons_of_mem _ ha1
      · exact ha1
    rcases List.mem_cons.mp he with rfl | htl
    · have hb2 : b ∈ s2 := by
        rcases hcond with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hb1 : e.2 ∈ s1 := by
            dsimp [s1]
            by_cases hm : e.2 ∈ seen
            · split_ifs
              · exact List.mem_cons_self
              · exact hm
            · have h1 : seen.elem e.1 = true := by simp [ha]
              have h2 : seen.elem e.2 = false := by simp [hm]
              simp only [h1, h2, Bool.not_false, Bool.and_self, ↓reduceIte, List.mem_cons_self]
          dsimp [s2]; split_ifs
          · exact List.mem_cons_of_mem _ hb1
          · exact hb1
        · dsimp [s2]
          by_cases hm : e.1 ∈ s1
          · split_ifs
            · exact List.mem_cons_self
            · exact hm
          · have h1 : s1.elem e.2 = true := by simp [ha1]
            have h2 : s1.elem e.1 = false := by simp [hm]
            simp only [h1, h2, Bool.not_false, Bool.and_self, ↓reduceIte, List.mem_cons_self]
      exact mem_reachStep_of_mem tl s2 hb2
    · exact ih s2 ha2 htl

theorem mem_reachIter_mono (k : ℕ) (es : List (ℕ × ℕ)) (seen : List ℕ) {x : ℕ}
    (hx : x ∈ seen) : x ∈ reachIter k es seen := by
  induction k generalizing seen with
  | zero => exact hx
  | succ k ih => exact ih (reachStep es seen) (mem_reachStep_of_mem es seen hx)

theorem mem_reachIter_of_walk {n : ℕ} {es : List (ℕ × ℕ)} {u v : Fin n}
    (w : (simpleGraphOfPairs n es).Walk u v) (seen : List ℕ) (hu : u.1 ∈ seen) :
    v.1 ∈ reachIter w.length es seen := by
  induction w generalizing seen with
  | nil => exact hu
  | @cons a b c hadj rest ih =>
    simp only [SimpleGraph.Walk.length_cons]
    have hb : b.1 ∈ reachStep es seen := mem_reachStep_of_pair es seen hu hadj.2
    exact ih (reachStep es seen) hb

theorem isConnectedPairs_of_connected {n : ℕ} (hn : 1 ≤ n) {es : List (ℕ × ℕ)}
    (hconn : (simpleGraphOfPairs n es).Connected) :
    isConnectedPairs n es = true := by
  unfold isConnectedPairs
  rw [List.all_eq_true]
  intro v hv
  rw [List.mem_range] at hv
  rcases hconn ⟨0, by omega⟩ ⟨v, hv⟩ with ⟨w⟩
  let p := w.toPath
  have hlen : p.1.length ≤ n := by
    have hnd := p.2.support_nodup
    have hsub : p.1.support.toFinset ⊆ (Finset.univ : Finset (Fin n)) := Finset.subset_univ _
    have hc := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnd, Finset.card_fin, SimpleGraph.Walk.length_support] at hc
    omega
  have hv_mem : v ∈ reachIter p.1.length es [0] :=
    mem_reachIter_of_walk p.1 [0] List.mem_cons_self
  have hv_n : v ∈ reachIter n es [0] := by
    have hsplit : ∀ a b : ℕ, ∀ s, reachIter (a + b) es s = reachIter b es (reachIter a es s) := by
      intro a b s
      induction a generalizing s with
      | zero => simp [reachIter]
      | succ a iha =>
        rw [Nat.succ_add]
        exact iha (reachStep es s)
    rw [show n = p.1.length + (n - p.1.length) by omega, hsplit]
    exact mem_reachIter_mono (n - p.1.length) es _ hv_mem
  simp [hv_n]

/-- Check that `perm : List ℕ` represents a bijection `Fin n → Fin n`. -/
def isPermFin (n : ℕ) (perm : List ℕ) : Bool :=
  (perm.length == n) && listNodupBool perm && perm.all (· < n)

/-- Check that `perm` is a graph isomorphism from `simpleGraphOfPairs n es1` to
`simpleGraphOfPairs n es2`. -/
def isIsoPairs (n : ℕ) (es1 es2 : List (ℕ × ℕ)) (perm : List ℕ) : Bool :=
  isPermFin n perm &&
  (List.range n).all fun u =>
    (List.range n).all fun v =>
      if u == v then true
      else hasPair es1 u v == hasPair es2 (perm.getD u 0) (perm.getD v 0)

/-- Build the edge list selected by `bs` from `base` and `free`. -/
def selectEdges (base free : List (ℕ × ℕ)) (bs : List Bool) : List (ℕ × ℕ) :=
  base ++ (free.zip bs).filterMap (fun pb => if pb.2 then some pb.1 else none)

/-- Check a single trie leaf `(bs, val)` against canonical list `canons`. -/
def checkTrieLeaf (n : ℕ) (base free : List (ℕ × ℕ)) (canons : List CanonGraphSpec)
    (bs : List Bool) (val : Option (ℕ × List ℕ)) : Bool :=
  let es := selectEdges base free bs
  match val with
  | none => !(isConnectedPairs n es)
  | some (cid, perm) =>
      match canons[cid]? with
      | none => false
      | some spec => isIsoPairs n es spec.edges perm

/-- Build an actual `SimpleGraph.Iso` from `isIsoPairs = true`. -/
noncomputable def isoOfIsIsoPairs {n : ℕ} {es1 es2 : List (ℕ × ℕ)} {perm : List ℕ}
    (h : isIsoPairs n es1 es2 perm = true) :
    simpleGraphOfPairs n es1 ≃g simpleGraphOfPairs n es2 := by
  simp only [isIsoPairs, isPermFin, Bool.and_eq_true, beq_iff_eq, listNodupBool_eq_true_iff,
    List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hlen, hnd⟩, hlt⟩, hadj⟩
  let f : Fin n → Fin n := fun i =>
    ⟨perm[i.1]'(by omega), hlt (perm[i.1]'(by omega)) (List.getElem_mem _)⟩
  have hfinj : Function.Injective f := by
    intro a b hab
    have hval : perm[a.1]'(by omega) = perm[b.1]'(by omega) := congrArg Fin.val hab
    have hidx := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
      (a₁ := ⟨a.1, by omega⟩) (a₂ := ⟨b.1, by omega⟩) hval)
    exact Fin.ext hidx
  let eqv : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
  refine { toEquiv := eqv, map_rel_iff' := fun {u v} => ?_ }
  change (eqv u ≠ eqv v ∧ hasPair es2 (eqv u).1 (eqv v).1 = true) ↔
    (u ≠ v ∧ hasPair es1 u.1 v.1 = true)
  have hne_iff : eqv u ≠ eqv v ↔ u ≠ v := eqv.injective.ne_iff
  by_cases huv : u = v
  · subst huv; simp
  · have huv_ne : u.1 ≠ v.1 := fun heq => huv (Fin.ext heq)
    have hpair := hadj u.1 u.2 v.1 v.2
    simp only [huv_ne, ↓reduceIte, beq_iff_eq] at hpair
    have hu_get : perm.getD u.1 0 = (eqv u).1 :=
      List.getD_eq_getElem perm 0 (by omega)
    have hv_get : perm.getD v.1 0 = (eqv v).1 :=
      List.getD_eq_getElem perm 0 (by omega)
    rw [hu_get, hv_get] at hpair
    simp [hne_iff, huv, hpair]

/-- Master Trie Soundness Theorem: if `tr` is complete of depth `free.length`, passes
`allCheck (checkTrieLeaf ...)`, and every canonical spec in `canons` passes `checkCanonSpec`,
then every connected `G` matching `base` + `free` satisfies `IsAntimagic G ∧ 2 ≤ antimagicCount G`. -/
theorem connected_antimagic_of_trie {n : ℕ} (hn : 1 ≤ n)
    (base free : List (ℕ × ℕ)) (canons : List CanonGraphSpec)
    (tr : BTrie (Option (ℕ × List ℕ)))
    (hcomp : tr.isComplete free.length = true)
    (htrie : tr.allCheck (checkTrieLeaf n base free canons) [] = true)
    (hcanons : canons.all (checkCanonSpec n) = true)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hconn : G.Connected)
    (hmatch : ∀ u v : Fin n, G.Adj u v ↔
      (simpleGraphOfPairs n (selectEdges base free
        (free.map fun e =>
          if h1 : e.1 < n then
            if h2 : e.2 < n then decide (G.Adj ⟨e.1, h1⟩ ⟨e.2, h2⟩) else false
          else false))).Adj u v) :
    IsAntimagic G ∧ 2 ≤ antimagicCount G := by
  let bs := free.map fun e =>
    if h1 : e.1 < n then
      if h2 : e.2 < n then decide (G.Adj ⟨e.1, h1⟩ ⟨e.2, h2⟩) else false
    else false
  have hGeq : G = simpleGraphOfPairs n (selectEdges base free bs) := by
    ext u v; exact hmatch u v
  have hconn' : (simpleGraphOfPairs n (selectEdges base free bs)).Connected := by
    rwa [← hGeq]
  obtain ⟨val, hlook⟩ := tr.lookup_isSome_of_isComplete free.length hcomp bs (by simp [bs])
  have hleaf := tr.allCheck_sound (checkTrieLeaf n base free canons) [] htrie bs val hlook
  simp only [List.reverse_nil, List.nil_append, checkTrieLeaf] at hleaf
  cases val with
  | none =>
    have hc := isConnectedPairs_of_connected hn hconn'
    simp [hc] at hleaf
  | some p =>
    rcases p with ⟨cid, perm⟩
    cases hget : canons[cid]? with
    | none => simp [hget] at hleaf
    | some spec =>
      simp only [hget] at hleaf
      have hiso : G ≃g simpleGraphOfPairs n spec.edges := by
        rw [hGeq]; exact isoOfIsIsoPairs hleaf
      have hspec_mem : spec ∈ canons := List.mem_of_getElem? hget
      have hspec_ok : checkCanonSpec n spec = true := (List.all_eq_true.mp hcanons) spec hspec_mem
      have h2 : 2 ≤ antimagicCount G := by
        rw [antimagicCount_congr hiso]
        exact two_le_antimagicCount_of_checkCanonSpec n spec hspec_ok
      exact ⟨isAntimagic_of_pos_antimagicCount (by omega), h2⟩

end TrieVerification

/-! ## Section 4: Pure-Kernel Verification of All 141 Canonical Graphs and All 16 Tries -/

section KernelCertificates

theorem canonConnected3_valid : canonConnected3.all (checkCanonSpec 3) = true := rfl
theorem canonConnected4_valid : canonConnected4.all (checkCanonSpec 4) = true := rfl
theorem canonConnected5_valid : canonConnected5.all (checkCanonSpec 5) = true := rfl
theorem canonConnected6_valid : canonConnected6.all (checkCanonSpec 6) = true := rfl

theorem trie3_complete : trie3.isComplete freePairs3.length = true := rfl
theorem trie3_valid : trie3.allCheck (checkTrieLeaf 3 baseEdges3 freePairs3 canonConnected3) [] = true := rfl

theorem trie4_complete : trie4.isComplete freePairs4.length = true := rfl
theorem trie4_valid : trie4.allCheck (checkTrieLeaf 4 baseEdges4 freePairs4 canonConnected4) [] = true := rfl

theorem trie5_d2_complete : trie5_d2.isComplete freePairs5_d2.length = true := rfl
theorem trie5_d2_valid : trie5_d2.allCheck (checkTrieLeaf 5 baseEdges5_d2 freePairs5_d2 canonConnected5) [] = true := rfl

theorem trie5_d3_complete : trie5_d3.isComplete freePairs5_d3.length = true := rfl
theorem trie5_d3_valid : trie5_d3.allCheck (checkTrieLeaf 5 baseEdges5_d3 freePairs5_d3 canonConnected5) [] = true := rfl

theorem trie5_d4_complete : trie5_d4.isComplete freePairs5_d4.length = true := rfl
theorem trie5_d4_valid : trie5_d4.allCheck (checkTrieLeaf 5 baseEdges5_d4 freePairs5_d4 canonConnected5) [] = true := rfl

theorem trie6_d2_complete : trie6_d2.isComplete freePairs6_d2.length = true := rfl
theorem trie6_d2_valid : trie6_d2.allCheck (checkTrieLeaf 6 baseEdges6_d2 freePairs6_d2 canonConnected6) [] = true := rfl

theorem trie6_d3_complete : trie6_d3.isComplete freePairs6_d3.length = true := rfl
theorem trie6_d3_valid : trie6_d3.allCheck (checkTrieLeaf 6 baseEdges6_d3 freePairs6_d3 canonConnected6) [] = true := rfl

theorem trie6_d4_1_complete : trie6_d4_1.isComplete freePairs6_d4_1.length = true := rfl
theorem trie6_d4_1_valid : trie6_d4_1.allCheck (checkTrieLeaf 6 baseEdges6_d4_1 freePairs6_d4_1 canonConnected6) [] = true := rfl

theorem trie6_d4_2_complete : trie6_d4_2.isComplete freePairs6_d4_2.length = true := rfl
theorem trie6_d4_2_valid : trie6_d4_2.allCheck (checkTrieLeaf 6 baseEdges6_d4_2 freePairs6_d4_2 canonConnected6) [] = true := rfl

theorem trie6_d4_3_complete : trie6_d4_3.isComplete freePairs6_d4_3.length = true := rfl
theorem trie6_d4_3_valid : trie6_d4_3.allCheck (checkTrieLeaf 6 baseEdges6_d4_3 freePairs6_d4_3 canonConnected6) [] = true := rfl

theorem trie6_d4_4_complete : trie6_d4_4.isComplete freePairs6_d4_4.length = true := rfl
theorem trie6_d4_4_valid : trie6_d4_4.allCheck (checkTrieLeaf 6 baseEdges6_d4_4 freePairs6_d4_4 canonConnected6) [] = true := rfl

theorem trie6_d5_0_complete : trie6_d5_0.isComplete freePairs6_d5_0.length = true := rfl
theorem trie6_d5_0_valid : trie6_d5_0.allCheck (checkTrieLeaf 6 baseEdges6_d5_0 freePairs6_d5_0 canonConnected6) [] = true := rfl

theorem trie6_d5_1_complete : trie6_d5_1.isComplete freePairs6_d5_1.length = true := rfl
theorem trie6_d5_1_valid : trie6_d5_1.allCheck (checkTrieLeaf 6 baseEdges6_d5_1 freePairs6_d5_1 canonConnected6) [] = true := rfl

theorem trie6_d5_2_complete : trie6_d5_2.isComplete freePairs6_d5_2.length = true := rfl
theorem trie6_d5_2_valid : trie6_d5_2.allCheck (checkTrieLeaf 6 baseEdges6_d5_2 freePairs6_d5_2 canonConnected6) [] = true := rfl

theorem trie6_d5_3_complete : trie6_d5_3.isComplete freePairs6_d5_3.length = true := rfl
theorem trie6_d5_3_valid : trie6_d5_3.allCheck (checkTrieLeaf 6 baseEdges6_d5_3 freePairs6_d5_3 canonConnected6) [] = true := rfl

theorem trie6_d5_4_complete : trie6_d5_4.isComplete freePairs6_d5_4.length = true := rfl
theorem trie6_d5_4_valid : trie6_d5_4.allCheck (checkTrieLeaf 6 baseEdges6_d5_4 freePairs6_d5_4 canonConnected6) [] = true := rfl

end KernelCertificates

/-! ## Section 5: Vertex-Permutation Normalization & Complete Connected Graph Theorems (`n = 3..6`) -/

section ConnectedGraphTheorems

/-- Given a finite type `α` and two subsets `S, T : Finset α` of equal cardinality, there exists
a permutation `σ : Equiv.Perm α` mapping `S` onto `T` (`∀ x, σ x ∈ T ↔ x ∈ S`). -/
theorem exists_perm_map_finset {α : Type*} [Fintype α] [DecidableEq α]
    (S T : Finset α) (hcard : S.card = T.card) :
    ∃ σ : Equiv.Perm α, ∀ x : α, σ x ∈ T ↔ x ∈ S := by
  have hcomp : Sᶜ.card = Tᶜ.card := by
    rw [Finset.card_compl, Finset.card_compl, hcard]
  let e1 := Finset.equivOfCardEq hcard
  let e2 := Finset.equivOfCardEq hcomp
  let f : α → α := fun x =>
    if hx : x ∈ S then (e1 ⟨x, hx⟩).1
    else (e2 ⟨x, Finset.mem_compl.mpr hx⟩).1
  let g : α → α := fun y =>
    if hy : y ∈ T then (e1.symm ⟨y, hy⟩).1
    else (e2.symm ⟨y, Finset.mem_compl.mpr hy⟩).1
  have hfg : ∀ x, g (f x) = x := by
    intro x; dsimp [f, g]
    by_cases hx : x ∈ S
    · simp only [hx, ↓reduceDIte]
      have hmem : (e1 ⟨x, hx⟩).1 ∈ T := (e1 ⟨x, hx⟩).2
      simp [hmem]
    · simp only [hx, ↓reduceDIte]
      have hmem : (e2 ⟨x, Finset.mem_compl.mpr hx⟩).1 ∉ T :=
        Finset.mem_compl.mp (e2 ⟨x, Finset.mem_compl.mpr hx⟩).2
      simp [hmem]
  have hgf : ∀ y, f (g y) = y := by
    intro y; dsimp [f, g]
    by_cases hy : y ∈ T
    · simp only [hy, ↓reduceDIte]
      have hmem : (e1.symm ⟨y, hy⟩).1 ∈ S := (e1.symm ⟨y, hy⟩).2
      simp [hmem]
    · simp only [hy, ↓reduceDIte]
      have hmem : (e2.symm ⟨y, Finset.mem_compl.mpr hy⟩).1 ∉ S :=
        Finset.mem_compl.mp (e2.symm ⟨y, Finset.mem_compl.mpr hy⟩).2
      simp [hmem]
  refine ⟨⟨f, g, hfg, hgf⟩, fun x => ?_⟩
  change f x ∈ T ↔ x ∈ S
  dsimp [f]
  split_ifs with hx
  · exact iff_of_true (e1 ⟨x, hx⟩).2 hx
  · exact iff_of_false (Finset.mem_compl.mp (e2 ⟨x, Finset.mem_compl.mpr hx⟩).2) hx

/-- Permuting a subset `U ⊆ Finset.univ` (fixing all elements outside `U`) so that `S ⊆ U` maps
onto `T ⊆ U` when `S.card = T.card`. -/
theorem exists_perm_map_finset_fixing {α : Type*} [Fintype α] [DecidableEq α]
    (U S T : Finset α) (hSU : S ⊆ U) (hTU : T ⊆ U) (hcard : S.card = T.card) :
    ∃ σ : Equiv.Perm α, (∀ x ∉ U, σ x = x) ∧ (∀ x ∈ U, σ x ∈ U) ∧
      (∀ x : α, σ x ∈ T ↔ x ∈ S) := by
  have hUS : (U \ S).card = (U \ T).card := by
    rw [Finset.card_sdiff_of_subset hSU, Finset.card_sdiff_of_subset hTU, hcard]
  let e1 := Finset.equivOfCardEq hcard
  let e2 := Finset.equivOfCardEq hUS
  let f : α → α := fun x =>
    if hx : x ∈ S then (e1 ⟨x, hx⟩).1
    else if hxU : x ∈ U then (e2 ⟨x, Finset.mem_sdiff.mpr ⟨hxU, hx⟩⟩).1
    else x
  let g : α → α := fun y =>
    if hy : y ∈ T then (e1.symm ⟨y, hy⟩).1
    else if hyU : y ∈ U then (e2.symm ⟨y, Finset.mem_sdiff.mpr ⟨hyU, hy⟩⟩).1
    else y
  have hfg : ∀ x, g (f x) = x := by
    intro x; dsimp [f, g]
    by_cases hx : x ∈ S
    · have hmem : (e1 ⟨x, hx⟩).1 ∈ T := (e1 ⟨x, hx⟩).2
      simp only [hx, ↓reduceDIte, hmem]
      exact congrArg Subtype.val (e1.symm_apply_apply ⟨x, hx⟩)
    · by_cases hxU : x ∈ U
      · simp only [hx, hxU, ↓reduceDIte]
        have hmem := Finset.mem_sdiff.mp (e2 ⟨x, Finset.mem_sdiff.mpr ⟨hxU, hx⟩⟩).2
        simp [hmem.1, hmem.2]
      · have hnotT : x ∉ T := fun h => hxU (hTU h)
        simp [hx, hxU, hnotT]
  have hgf : ∀ y, f (g y) = y := by
    intro y; dsimp [f, g]
    by_cases hy : y ∈ T
    · have hmem : (e1.symm ⟨y, hy⟩).1 ∈ S := (e1.symm ⟨y, hy⟩).2
      simp only [hy, ↓reduceDIte, hmem]
      exact congrArg Subtype.val (e1.apply_symm_apply ⟨y, hy⟩)
    · by_cases hyU : y ∈ U
      · simp only [hy, hyU, ↓reduceDIte]
        have hmem := Finset.mem_sdiff.mp (e2.symm ⟨y, Finset.mem_sdiff.mpr ⟨hyU, hy⟩⟩).2
        simp [hmem.1, hmem.2]
      · have hnotS : y ∉ S := fun h => hyU (hSU h)
        simp [hy, hyU, hnotS]
  refine ⟨⟨f, g, hfg, hgf⟩, ?_, ?_, ?_⟩
  · intro x hxU
    have hnotS : x ∉ S := fun h => hxU (hSU h)
    change f x = x; simp [f, hnotS, hxU]
  · intro x hxU
    change f x ∈ U; dsimp [f]
    split_ifs with hx
    · exact hTU (e1 ⟨x, hx⟩).2
    · exact (Finset.mem_sdiff.mp (e2 ⟨x, Finset.mem_sdiff.mpr ⟨hxU, hx⟩⟩).2).1
  · intro x
    change f x ∈ T ↔ x ∈ S; dsimp [f]
    split_ifs with hx hxU
    · exact iff_of_true (e1 ⟨x, hx⟩).2 hx
    · exact iff_of_false (Finset.mem_sdiff.mp (e2 ⟨x, Finset.mem_sdiff.mpr ⟨hxU, hx⟩⟩).2).2 hx
    · exact iff_of_false (fun h => hxU (hTU h)) hx

/-- Transport a graph `G` along a vertex permutation `σ : Equiv.Perm (Fin n)` (`H = G.map σ`). -/
def permGraph {n : ℕ} (G : SimpleGraph (Fin n)) (σ : Equiv.Perm (Fin n)) : SimpleGraph (Fin n) where
  Adj u v := G.Adj (σ.symm u) (σ.symm v)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h⟩

theorem iso_connected {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) : G.Connected ↔ H.Connected := by
  constructor
  · intro h
    have : Nonempty W := ⟨φ h.nonempty.some⟩
    refine SimpleGraph.Connected.mk fun u v => ?_
    rcases h (φ.symm u) (φ.symm v) with ⟨w⟩
    exact ⟨(w.map φ.toHom).copy (φ.apply_symm_apply u) (φ.apply_symm_apply v)⟩
  · intro h
    have : Nonempty V := ⟨φ.symm h.nonempty.some⟩
    refine SimpleGraph.Connected.mk fun u v => ?_
    rcases h (φ u) (φ v) with ⟨w⟩
    exact ⟨(w.map φ.symm.toHom).copy (φ.symm_apply_apply u) (φ.symm_apply_apply v)⟩

instance instDecidableRelPermGraph {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (σ : Equiv.Perm (Fin n)) : DecidableRel (permGraph G σ).Adj := fun u v =>
  inferInstanceAs (Decidable (G.Adj (σ.symm u) (σ.symm v)))

def isoPermGraph {n : ℕ} (G : SimpleGraph (Fin n)) (σ : Equiv.Perm (Fin n)) :
    G ≃g permGraph G σ where
  toEquiv := σ
  map_rel_iff' := by intro u v; simp [permGraph]

theorem permGraph_degree {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (σ : Equiv.Perm (Fin n)) (v : Fin n) :
    (permGraph G σ).degree v = G.degree (σ.symm v) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ => σ.symm w) ?_ ?_ ?_
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw ⊢
    exact hw
  · intro a _ b _ hab; exact σ.symm.injective hab
  · intro w hw
    refine ⟨σ w, ?_, σ.symm_apply_apply w⟩
    rw [SimpleGraph.mem_neighborFinset] at hw ⊢
    simpa [permGraph] using hw

/-- Normalize a connected graph `G` on `Fin n` (`n ≥ 3`) via a vertex permutation so that
vertex `0` attains the maximum degree `d0` (`2 ≤ d0 ≤ n - 1`) and has neighbors `{1, ..., d0}`. -/
theorem exists_maxDeg_normalized {n : ℕ} (hn : 3 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hconn : G.Connected) :
    ∃ (σ : Equiv.Perm (Fin n)) (d0 : ℕ),
      2 ≤ d0 ∧ d0 ≤ n - 1 ∧
      (∀ v : Fin n, (permGraph G σ).degree v ≤ d0) ∧
      (∀ v : Fin n, (permGraph G σ).Adj ⟨0, by omega⟩ v ↔ 1 ≤ v.1 ∧ v.1 ≤ d0) := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
  obtain ⟨v0, _, hv0_max⟩ := Finset.exists_max_image Finset.univ (fun v => G.degree v) hne
  set d0 := G.degree v0
  have hd0_le : d0 ≤ n - 1 := by
    have := G.degree_lt_card_verts v0
    rw [Fintype.card_fin] at this
    omega
  have hd0_ge2 : 2 ≤ d0 := by
    by_contra hlt
    have hall1 : ∀ v : Fin n, G.degree v ≤ 1 := fun v => by
      have := hv0_max v (Finset.mem_univ v); omega
    -- A connected graph on ≥ 3 vertices cannot have max degree ≤ 1
    let a0 : Fin n := ⟨0, by omega⟩
    let a1 : Fin n := ⟨1, by omega⟩
    let a2 : Fin n := ⟨2, by omega⟩
    rcases hconn a0 a1 with ⟨w1⟩
    rcases hconn a0 a2 with ⟨w2⟩
    have hdeg_pos : ∀ x : Fin n, 1 ≤ G.degree x := by
      intro x
      obtain ⟨y, hy⟩ : ∃ y : Fin n, y ≠ x := by
        by_cases hx : x = a0
        · exact ⟨a1, by rw [hx]; intro h; have := congrArg Fin.val h; dsimp [a0, a1] at this; omega⟩
        · exact ⟨a0, Ne.symm hx⟩
      rcases hconn x y with ⟨wx⟩
      cases wx with
      | nil => exact False.elim (hy rfl)
      | @cons _ z _ hadj _ =>
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨z, (G.mem_neighborFinset x z).mpr hadj⟩
    -- Let z be the unique neighbor of a0; then every walk from a0 stays inside {a0, z}
    have hcard0 : (G.neighborFinset a0).card = 1 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]
      have h1 := hdeg_pos a0; have h2 := hall1 a0; omega
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard0
    have hcardz : (G.neighborFinset z).card = 1 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]
      have h1 := hdeg_pos z; have h2 := hall1 z; omega
    have ha0z : G.Adj a0 z := (G.mem_neighborFinset a0 z).mp (by rw [hz]; exact Finset.mem_singleton_self z)
    have hnz : G.neighborFinset z = {a0} := by
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcardz
      have hmem : a0 ∈ G.neighborFinset z := (G.mem_neighborFinset z a0).mpr ha0z.symm
      rw [hu, Finset.mem_singleton] at hmem
      rw [← hmem] at hu; exact hu
    -- Clean closed-component proof via generalizing start in {a0, z}
    have hcomp2 : ∀ (s t : Fin n) (w : G.Walk s t), (s = a0 ∨ s = z) → (t = a0 ∨ t = z) := by
      intro s t w hs
      induction w with
      | nil => exact hs
      | @cons u v _ huv _ ih =>
        apply ih
        rcases hs with hs | hs
        · rw [hs] at huv
          have hv : v ∈ G.neighborFinset a0 := (G.mem_neighborFinset a0 v).mpr huv
          rw [hz, Finset.mem_singleton] at hv; exact Or.inr hv
        · rw [hs] at huv
          have hv : v ∈ G.neighborFinset z := (G.mem_neighborFinset z v).mpr huv
          rw [hnz, Finset.mem_singleton] at hv; exact Or.inl hv
    have h1 := hcomp2 a0 a1 w1 (Or.inl rfl)
    have h2 := hcomp2 a0 a2 w2 (Or.inl rfl)
    have h01 : a1 ≠ a0 := by intro h; have := congrArg Fin.val h; dsimp [a0, a1] at this; omega
    have h02 : a2 ≠ a0 := by intro h; have := congrArg Fin.val h; dsimp [a0, a2] at this; omega
    have h12 : a1 ≠ a2 := by intro h; have := congrArg Fin.val h; dsimp [a1, a2] at this; omega
    rcases h1 with h1 | h1
    · exact h01 h1
    · rcases h2 with h2 | h2
      · exact h02 h2
      · exact h12 (h1.trans h2.symm)
  -- Step 1: Swap v0 to 0
  let σ1 : Equiv.Perm (Fin n) := Equiv.swap v0 ⟨0, by omega⟩
  let G1 := permGraph G σ1
  have hdeg1_0 : G1.degree ⟨0, by omega⟩ = d0 := by
    rw [permGraph_degree]
    exact congrArg (fun v => G.degree v) (show σ1.symm ⟨0, by omega⟩ = v0 by simp [σ1])
  -- Step 2: Permute Finset.univ.erase 0 so G1.neighborFinset 0 maps onto {1, ..., d0}
  let U : Finset (Fin n) := Finset.univ.erase ⟨0, by omega⟩
  let S : Finset (Fin n) := G1.neighborFinset ⟨0, by omega⟩
  let T : Finset (Fin n) := Finset.univ.filter fun v : Fin n => 1 ≤ v.1 ∧ v.1 ≤ d0
  have hSU : S ⊆ U := by
    intro x hx
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ x⟩
    exact (G1.ne_of_adj ((G1.mem_neighborFinset _ _).mp hx)).symm
  have hTU : T ⊆ U := by
    intro x hx
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ x⟩
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have hTcard : T.card = d0 := by
    refine (Finset.card_bij (fun (v : Fin n) hv => (⟨v.1 - 1, by
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hv; omega⟩ : Fin d0))
        ?_ ?_ ?_).trans (Finset.card_fin d0)
    · intro v hv; exact Finset.mem_univ _
    · intro a ha b hb hab
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      have hval := congrArg Fin.val hab; dsimp at hval
      exact Fin.ext (by omega)
    · intro i _
      refine ⟨⟨i.1 + 1, by omega⟩, ?_, ?_⟩
      · simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · ext; rfl
  have hcard : S.card = T.card := by
    rw [hTcard, SimpleGraph.card_neighborFinset_eq_degree, hdeg1_0]
  obtain ⟨σ2, hσ2_fix, _, hσ2_map⟩ := exists_perm_map_finset_fixing U S T hSU hTU hcard
  have hσ2_0 : σ2 ⟨0, by omega⟩ = ⟨0, by omega⟩ := hσ2_fix _ (Finset.notMem_erase _ _)
  let σ : Equiv.Perm (Fin n) := σ1.trans σ2
  refine ⟨σ, d0, hd0_ge2, hd0_le, ?_, ?_⟩
  · intro v
    rw [permGraph_degree]
    exact hv0_max _ (Finset.mem_univ _)
  · intro v
    have h0 : σ.symm ⟨0, by omega⟩ = v0 := by
      simp [σ, σ1, show σ2.symm ⟨0, by omega⟩ = ⟨0, by omega⟩ from
        σ2.symm_apply_eq.mpr hσ2_0.symm]
    have hv_iff : (permGraph G σ).Adj ⟨0, by omega⟩ v ↔ G1.Adj ⟨0, by omega⟩ (σ2.symm v) := by
      simp only [permGraph, G1, σ, Equiv.symm_trans_apply]
      rw [show σ2.symm ⟨0, by omega⟩ = ⟨0, by omega⟩ from σ2.symm_apply_eq.mpr hσ2_0.symm]
    rw [hv_iff, ← G1.mem_neighborFinset]
    have hmem := hσ2_map (σ2.symm v)
    rw [Equiv.apply_symm_apply] at hmem
    rw [← hmem]
    simp [T]

/-- In a connected graph `G` on `Fin n` where vertex `0` has neighbors `{1, ..., d0}` (`1 ≤ d0 < n - 1`),
there is an edge between `{1, ..., d0}` and `{d0 + 1, ..., n - 1}`, hence a permutation fixing `0`
and preserving `{1, ..., d0}` setwise makes vertex `1` adjacent to vertex `d0 + 1`. -/
theorem exists_bridge_perm {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hconn : G.Connected) {d0 : ℕ} (hd1 : 1 ≤ d0) (hd2 : d0 + 1 < n)
    (h0 : ∀ v : Fin n, G.Adj ⟨0, by omega⟩ v ↔ 1 ≤ v.1 ∧ v.1 ≤ d0) :
    ∃ σ : Equiv.Perm (Fin n),
      (∀ v : Fin n, (permGraph G σ).Adj ⟨0, by omega⟩ v ↔ 1 ≤ v.1 ∧ v.1 ≤ d0) ∧
      (permGraph G σ).Adj ⟨1, by omega⟩ ⟨d0 + 1, hd2⟩ := by
  -- Find a vertex in {1..d0} adjacent to some vertex in {d0+1..n-1}
  have hex : ∃ u w : Fin n, (1 ≤ u.1 ∧ u.1 ≤ d0) ∧ d0 + 1 ≤ w.1 ∧ G.Adj u w := by
    by_contra hno
    push Not at hno
    -- Then any walk from 0 stays in {0..d0}
    have hstay : ∀ (s t : Fin n) (w : G.Walk s t), s.1 ≤ d0 → t.1 ≤ d0 := by
      intro s t w hs
      induction w with
      | nil => exact hs
      | @cons a b _ hab _ ih =>
        apply ih
        by_cases ha0 : a.1 = 0
        · have haeq : a = ⟨0, by omega⟩ := Fin.ext ha0
          rw [haeq] at hab
          exact ((h0 b).mp hab).2
        · by_contra hgt
          exact hno a b ⟨by omega, hs⟩ (by omega) hab
    rcases hconn ⟨0, by omega⟩ ⟨d0 + 1, hd2⟩ with ⟨w⟩
    have := hstay ⟨0, by omega⟩ ⟨d0 + 1, hd2⟩ w (by dsimp; omega)
    dsimp at this; omega
  rcases hex with ⟨u, w, ⟨hu1, hu2⟩, hw1, huw⟩
  let σ : Equiv.Perm (Fin n) :=
    (Equiv.swap u ⟨1, by omega⟩).trans (Equiv.swap w ⟨d0 + 1, hd2⟩)
  have hσ_0 : σ.symm ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
    have h1 : (⟨0, by omega⟩ : Fin n) ≠ w := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    have h2 : (⟨0, by omega⟩ : Fin n) ≠ ⟨d0 + 1, hd2⟩ := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    have h3 : (⟨0, by omega⟩ : Fin n) ≠ u := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    have h4 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    simp [σ, Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4]
  have hσ_1 : σ.symm ⟨1, by omega⟩ = u := by
    have h1 : (⟨1, by omega⟩ : Fin n) ≠ w := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    have h2 : (⟨1, by omega⟩ : Fin n) ≠ ⟨d0 + 1, hd2⟩ := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    simp [σ, Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hσ_d : σ.symm ⟨d0 + 1, hd2⟩ = w := by
    have h1 : w ≠ u := fun h => by have := congrArg Fin.val h; omega
    have h2 : w ≠ ⟨1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
    simp [σ, Equiv.swap_apply_of_ne_of_ne h1 h2]
  refine ⟨σ, fun v => ?_, ?_⟩
  · change G.Adj (σ.symm ⟨0, by omega⟩) (σ.symm v) ↔ 1 ≤ v.1 ∧ v.1 ≤ d0
    rw [hσ_0, h0]
    -- σ.symm preserves {1..d0} setwise
    have hpres : ∀ x : Fin n, (1 ≤ (σ.symm x).1 ∧ (σ.symm x).1 ≤ d0) ↔ 1 ≤ x.1 ∧ x.1 ≤ d0 := by
      intro x
      dsimp [σ]
      have hsw2 : ∀ y : Fin n, (1 ≤ (Equiv.swap w ⟨d0 + 1, hd2⟩ y).1 ∧
          (Equiv.swap w ⟨d0 + 1, hd2⟩ y).1 ≤ d0) ↔ 1 ≤ y.1 ∧ y.1 ≤ d0 := by
        intro y
        by_cases hyw : y = w
        · subst hyw; simp only [Equiv.swap_apply_left]; constructor <;> (intro h; omega)
        · by_cases hyd : y = ⟨d0 + 1, hd2⟩
          · subst hyd; simp only [Equiv.swap_apply_right]; constructor <;> (intro h; omega)
          · rw [Equiv.swap_apply_of_ne_of_ne hyw hyd]
      have hsw1 : ∀ y : Fin n, (1 ≤ (Equiv.swap u ⟨1, by omega⟩ y).1 ∧
          (Equiv.swap u ⟨1, by omega⟩ y).1 ≤ d0) ↔ 1 ≤ y.1 ∧ y.1 ≤ d0 := by
        intro y
        by_cases hyu : y = u
        · subst hyu; simp only [Equiv.swap_apply_left]; constructor <;> (intro h; omega)
        · by_cases hy1 : y = ⟨1, by omega⟩
          · subst hy1; simp only [Equiv.swap_apply_right]; constructor <;> (intro h; omega)
          · rw [Equiv.swap_apply_of_ne_of_ne hyu hy1]
      rw [hsw1, hsw2]
    exact hpres v
  · change G.Adj (σ.symm ⟨1, by omega⟩) (σ.symm ⟨d0 + 1, hd2⟩)
    rw [hσ_1, hσ_d]; exact huw

/-- Generic fast matching lemma connecting `G` to `simpleGraphOfPairs n (selectEdges base free bs)`. -/
theorem adj_iff_selectEdges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (base free : List (ℕ × ℕ))
    (hbase : ∀ e ∈ base, ∃ h1 : e.1 < n, ∃ h2 : e.2 < n, G.Adj ⟨e.1, h1⟩ ⟨e.2, h2⟩)
    (hfree_lt : ∀ e ∈ free, e.1 < n ∧ e.2 < n)
    (hcover : ∀ u v : Fin n, G.Adj u v →
      hasPair base u.1 v.1 = true ∨ hasPair free u.1 v.1 = true) :
    ∀ u v : Fin n, G.Adj u v ↔
      (simpleGraphOfPairs n (selectEdges base free
        (free.map fun e =>
          if h1 : e.1 < n then
            if h2 : e.2 < n then decide (G.Adj ⟨e.1, h1⟩ ⟨e.2, h2⟩) else false
          else false))).Adj u v := by
  let f : ℕ × ℕ → Bool := fun e =>
    if h1 : e.1 < n then
      if h2 : e.2 < n then decide (G.Adj ⟨e.1, h1⟩ ⟨e.2, h2⟩) else false
    else false
  have hmem_fm : ∀ e : ℕ × ℕ,
      e ∈ (free.zip (free.map f)).filterMap (fun pb => if pb.2 then some pb.1 else none) ↔
      e ∈ free ∧ f e = true := by
    intro e
    have hzip : ∀ l : List (ℕ × ℕ),
        (l.zip (l.map f)).filterMap (fun pb => if pb.2 then some pb.1 else none) = l.filter f := by
      intro l
      induction l with
      | nil => rfl
      | cons hd tl ih =>
        simp only [List.map_cons, List.zip_cons_cons, List.filterMap_cons, List.filter_cons]
        cases f hd <;> simp [ih]
    rw [hzip free, List.mem_filter]
  dsimp only [f] at hmem_fm
  intro u v
  simp only [simpleGraphOfPairs, selectEdges, hasPair, List.any_append, List.any_eq_true,
    Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, hmem_fm]
  constructor
  · intro huv
    refine ⟨G.ne_of_adj huv, ?_⟩
    rcases hcover u v huv with hb | hf
    · left
      simp only [hasPair, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hb
      exact hb
    · right
      simp only [hasPair, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hf
      rcases hf with ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · refine ⟨e, ⟨he, ?_⟩, Or.inl ⟨h1, h2⟩⟩
        rcases hfree_lt e he with ⟨he1, he2⟩
        simp only [he1, he2, ↓reduceDIte, decide_eq_true_eq]
        have hu' : (⟨e.1, he1⟩ : Fin n) = u := Fin.ext h1
        have hv' : (⟨e.2, he2⟩ : Fin n) = v := Fin.ext h2
        rw [hu', hv']; exact huv
      · refine ⟨e, ⟨he, ?_⟩, Or.inr ⟨h1, h2⟩⟩
        rcases hfree_lt e he with ⟨he1, he2⟩
        simp only [he1, he2, ↓reduceDIte, decide_eq_true_eq]
        have hv' : (⟨e.1, he1⟩ : Fin n) = v := Fin.ext h1
        have hu' : (⟨e.2, he2⟩ : Fin n) = u := Fin.ext h2
        rw [hv', hu']; exact huv.symm
  · rintro ⟨_, ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨e, ⟨he, hfe⟩, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩⟩
    · rcases hbase e he with ⟨he1, he2, hadj⟩
      have hu' : (⟨e.1, he1⟩ : Fin n) = u := Fin.ext h1
      have hv' : (⟨e.2, he2⟩ : Fin n) = v := Fin.ext h2
      rwa [hu', hv'] at hadj
    · rcases hbase e he with ⟨he1, he2, hadj⟩
      have hv' : (⟨e.1, he1⟩ : Fin n) = v := Fin.ext h1
      have hu' : (⟨e.2, he2⟩ : Fin n) = u := Fin.ext h2
      rw [hv', hu'] at hadj; exact hadj.symm
    · rcases hfree_lt e he with ⟨he1, he2⟩
      simp only [he1, he2, ↓reduceDIte, decide_eq_true_eq] at hfe
      have hu' : (⟨e.1, he1⟩ : Fin n) = u := Fin.ext h1
      have hv' : (⟨e.2, he2⟩ : Fin n) = v := Fin.ext h2
      rwa [hu', hv'] at hfe
    · rcases hfree_lt e he with ⟨he1, he2⟩
      simp only [he1, he2, ↓reduceDIte, decide_eq_true_eq] at hfe
      have hv' : (⟨e.1, he1⟩ : Fin n) = v := Fin.ext h1
      have hu' : (⟨e.2, he2⟩ : Fin n) = u := Fin.ext h2
      rw [hv', hu'] at hfe; exact hfe.symm

/-- Pure-kernel helper: if every unordered pair `(a, b)` with `a < b < n` lies in
`base`, `free`, or `forbid`, and `G` has no edge in `forbid`, then every edge of `G`
lies in `base` or `free`. -/
theorem cover_of_forbid {n : ℕ} (G : SimpleGraph (Fin n)) (base free forbid : List (ℕ × ℕ))
    (hpart : ((List.range n).all fun a => (List.range n).all fun b =>
      if a < b then hasPair base a b || hasPair free a b || hasPair forbid a b else true) = true)
    (hforbid : ∀ e ∈ forbid, ∀ (h1 : e.1 < n) (h2 : e.2 < n), ¬G.Adj ⟨e.1, h1⟩ ⟨e.2, h2⟩) :
    ∀ u v : Fin n, G.Adj u v → hasPair base u.1 v.1 = true ∨ hasPair free u.1 v.1 = true := by
  intro u v huv
  have hne : u.1 ≠ v.1 := fun h => G.loopless.irrefl u (Fin.ext h ▸ huv)
  simp only [List.all_eq_true, List.mem_range] at hpart
  have hcheck : ∀ a b : Fin n, a.1 < b.1 → G.Adj a b →
      hasPair base a.1 b.1 = true ∨ hasPair free a.1 b.1 = true := by
    intro a b hab hadj
    have hp := hpart a.1 a.2 b.1 b.2
    simp only [hab, ↓reduceIte, Bool.or_eq_true] at hp
    rcases hp with (hb | hf) | hfb
    · exact Or.inl hb
    · exact Or.inr hf
    · simp only [hasPair, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hfb
      rcases hfb with ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · have ha : (⟨e.1, h1 ▸ a.2⟩ : Fin n) = a := Fin.ext h1
        have hb : (⟨e.2, h2 ▸ b.2⟩ : Fin n) = b := Fin.ext h2
        exact False.elim (hforbid e he (h1 ▸ a.2) (h2 ▸ b.2) (by rw [ha, hb]; exact hadj))
      · have ha : (⟨e.1, h1 ▸ b.2⟩ : Fin n) = b := Fin.ext h1
        have hb : (⟨e.2, h2 ▸ a.2⟩ : Fin n) = a := Fin.ext h2
        exact False.elim (hforbid e he (h1 ▸ b.2) (h2 ▸ a.2) (by rw [ha, hb]; exact hadj.symm))
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hcheck u v hlt huv
  · have := hcheck v u hgt huv.symm
    rwa [hasPair_comm base v.1 u.1, hasPair_comm free v.1 u.1] at this

/-- Every connected graph on `Fin 3` is antimagic with `antimagicCount G ≥ 2`. -/
theorem connected_fin3_antimagic (G : SimpleGraph (Fin 3)) [DecidableRel G.Adj]
    (hconn : G.Connected) : IsAntimagic G ∧ 2 ≤ antimagicCount G := by
  refine connected_antimagic_of_trie (by omega) baseEdges3 freePairs3 canonConnected3 trie3
    trie3_complete trie3_valid canonConnected3_valid G hconn ?_
  refine adj_iff_selectEdges G baseEdges3 freePairs3 (by simp [baseEdges3]) (by decide)
    (cover_of_forbid G baseEdges3 freePairs3 [] (by decide) (by simp))

/-- Every connected graph on `Fin 4` is antimagic with `antimagicCount G ≥ 2`. -/
theorem connected_fin4_antimagic (G : SimpleGraph (Fin 4)) [DecidableRel G.Adj]
    (hconn : G.Connected) : IsAntimagic G ∧ 2 ≤ antimagicCount G := by
  refine connected_antimagic_of_trie (by omega) baseEdges4 freePairs4 canonConnected4 trie4
    trie4_complete trie4_valid canonConnected4_valid G hconn ?_
  refine adj_iff_selectEdges G baseEdges4 freePairs4 (by simp [baseEdges4]) (by decide)
    (cover_of_forbid G baseEdges4 freePairs4 [] (by decide) (by simp))

/-- Helper transferring `IsAntimagic ∧ 2 ≤ antimagicCount` back along a graph isomorphism. -/
theorem antimagic_ge2_of_iso {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (φ : G ≃g H) (h : IsAntimagic H ∧ 2 ≤ antimagicCount H) :
    IsAntimagic G ∧ 2 ≤ antimagicCount G := by
  have h2 : 2 ≤ antimagicCount G := by rw [antimagicCount_congr φ]; exact h.2
  exact ⟨isAntimagic_of_pos_antimagicCount (by omega), h2⟩

/-- Every connected graph on `Fin 5` is antimagic with `antimagicCount G ≥ 2`. -/
theorem connected_fin5_antimagic (G : SimpleGraph (Fin 5)) [DecidableRel G.Adj]
    (hconn : G.Connected) : IsAntimagic G ∧ 2 ≤ antimagicCount G := by
  obtain ⟨σ, d0, hd2, hd4, _, h0⟩ := exists_maxDeg_normalized (by omega) G hconn
  let H := permGraph G σ
  have hHconn : H.Connected := (iso_connected (isoPermGraph G σ)).mp hconn
  refine antimagic_ge2_of_iso (isoPermGraph G σ) ?_
  have hd_cases : d0 = 2 ∨ d0 = 3 ∨ d0 = 4 := by omega
  rcases hd_cases with rfl | rfl | rfl
  · obtain ⟨τ, h0', h13⟩ := exists_bridge_perm H hHconn (by omega) (by omega) h0
    let H' := permGraph H τ
    have hH'conn : H'.Connected := (iso_connected (isoPermGraph H τ)).mp hHconn
    refine antimagic_ge2_of_iso (isoPermGraph H τ) ?_
    refine connected_antimagic_of_trie (by omega) baseEdges5_d2 freePairs5_d2 canonConnected5
      trie5_d2 trie5_d2_complete trie5_d2_valid canonConnected5_valid H' hH'conn ?_
    have h01 : H'.Adj 0 1 := (h0' 1).mpr (by decide)
    have h02 : H'.Adj 0 2 := (h0' 2).mpr (by decide)
    have h03 : ¬H'.Adj 0 3 := fun h => by have := (h0' 3).mp h; omega
    have h04 : ¬H'.Adj 0 4 := fun h => by have := (h0' 4).mp h; omega
    refine adj_iff_selectEdges H' baseEdges5_d2 freePairs5_d2 ?_ (by decide)
      (cover_of_forbid H' baseEdges5_d2 freePairs5_d2 [(0, 3), (0, 4)] (by decide) ?_)
    · intro e he; simp only [baseEdges5_d2, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact ⟨by omega, by omega, h01⟩
      · exact ⟨by omega, by omega, h02⟩
      · exact ⟨by omega, by omega, h13⟩
    · intro e he h1 h2; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact h03
      · exact h04
  · obtain ⟨τ, h0', h14⟩ := exists_bridge_perm H hHconn (by omega) (by omega) h0
    let H' := permGraph H τ
    have hH'conn : H'.Connected := (iso_connected (isoPermGraph H τ)).mp hHconn
    refine antimagic_ge2_of_iso (isoPermGraph H τ) ?_
    refine connected_antimagic_of_trie (by omega) baseEdges5_d3 freePairs5_d3 canonConnected5
      trie5_d3 trie5_d3_complete trie5_d3_valid canonConnected5_valid H' hH'conn ?_
    have h01 : H'.Adj 0 1 := (h0' 1).mpr (by decide)
    have h02 : H'.Adj 0 2 := (h0' 2).mpr (by decide)
    have h03 : H'.Adj 0 3 := (h0' 3).mpr (by decide)
    have h04 : ¬H'.Adj 0 4 := fun h => by have := (h0' 4).mp h; omega
    refine adj_iff_selectEdges H' baseEdges5_d3 freePairs5_d3 ?_ (by decide)
      (cover_of_forbid H' baseEdges5_d3 freePairs5_d3 [(0, 4)] (by decide) ?_)
    · intro e he; simp only [baseEdges5_d3, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact ⟨by omega, by omega, h01⟩
      · exact ⟨by omega, by omega, h02⟩
      · exact ⟨by omega, by omega, h03⟩
      · exact ⟨by omega, by omega, h14⟩
    · intro e he h1 h2; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl; exact h04
  · refine connected_antimagic_of_trie (by omega) baseEdges5_d4 freePairs5_d4 canonConnected5
      trie5_d4 trie5_d4_complete trie5_d4_valid canonConnected5_valid H hHconn ?_
    have h01 : H.Adj 0 1 := (h0 1).mpr (by decide)
    have h02 : H.Adj 0 2 := (h0 2).mpr (by decide)
    have h03 : H.Adj 0 3 := (h0 3).mpr (by decide)
    have h04 : H.Adj 0 4 := (h0 4).mpr (by decide)
    refine adj_iff_selectEdges H baseEdges5_d4 freePairs5_d4 ?_ (by decide)
      (cover_of_forbid H baseEdges5_d4 freePairs5_d4 [] (by decide) (by simp))
    intro e he; simp only [baseEdges5_d4, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact ⟨by omega, by omega, h01⟩
    · exact ⟨by omega, by omega, h02⟩
    · exact ⟨by omega, by omega, h03⟩
    · exact ⟨by omega, by omega, h04⟩

/-- Every connected graph on `Fin 6` is antimagic with `antimagicCount G ≥ 2`. -/
theorem connected_fin6_antimagic (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj]
    (hconn : G.Connected) : IsAntimagic G ∧ 2 ≤ antimagicCount G := by
  obtain ⟨σ, d0, hd2, hd5, hmax, h0⟩ := exists_maxDeg_normalized (by omega) G hconn
  let H := permGraph G σ
  have hHconn : H.Connected := (iso_connected (isoPermGraph G σ)).mp hconn
  refine antimagic_ge2_of_iso (isoPermGraph G σ) ?_
  have hd_cases : d0 = 2 ∨ d0 = 3 ∨ d0 = 4 ∨ d0 = 5 := by omega
  rcases hd_cases with rfl | rfl | rfl | rfl
  · -- d0 = 2: normalize bridge 1 ~ 3; since deg(1) ≤ 2, 1 has ONLY neighbors 0 and 3!
    obtain ⟨τ, h0', h13⟩ := exists_bridge_perm H hHconn (by omega) (by omega) h0
    let H' := permGraph H τ
    have hH'conn : H'.Connected := (iso_connected (isoPermGraph H τ)).mp hHconn
    refine antimagic_ge2_of_iso (isoPermGraph H τ) ?_
    have h01 : H'.Adj 0 1 := (h0' 1).mpr (by decide)
    have h02 : H'.Adj 0 2 := (h0' 2).mpr (by decide)
    have h03 : ¬H'.Adj 0 3 := fun h => by have := (h0' 3).mp h; omega
    have h04 : ¬H'.Adj 0 4 := fun h => by have := (h0' 4).mp h; omega
    have h05 : ¬H'.Adj 0 5 := fun h => by have := (h0' 5).mp h; omega
    have hdeg1 : H'.degree 1 ≤ 2 := by
      rw [permGraph_degree]; exact hmax _
    have h1_only : ∀ w : Fin 6, H'.Adj 1 w → w = 0 ∨ w = 3 := by
      intro w hw
      by_contra hne
      push Not at hne
      have hsub : ({(0 : Fin 6), 3, w} : Finset (Fin 6)) ⊆ H'.neighborFinset 1 := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | hx
        · exact (H'.mem_neighborFinset 1 0).mpr h01.symm
        · exact (H'.mem_neighborFinset 1 3).mpr h13
        · rw [hx]; exact (H'.mem_neighborFinset 1 w).mpr hw
      have hc3 : ({(0 : Fin 6), 3, w} : Finset (Fin 6)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair]
        · exact Ne.symm hne.2
        · simp [Ne.symm hne.1]
      have hle := Finset.card_le_card hsub
      rw [SimpleGraph.card_neighborFinset_eq_degree, hc3] at hle
      omega
    have h12 : ¬H'.Adj 1 2 := fun h => by rcases h1_only 2 h with h' | h' <;> cases h'
    have h14 : ¬H'.Adj 1 4 := fun h => by rcases h1_only 4 h with h' | h' <;> cases h'
    have h15 : ¬H'.Adj 1 5 := fun h => by rcases h1_only 5 h with h' | h' <;> cases h'
    refine connected_antimagic_of_trie (by omega) baseEdges6_d2 freePairs6_d2 canonConnected6
      trie6_d2 trie6_d2_complete trie6_d2_valid canonConnected6_valid H' hH'conn ?_
    refine adj_iff_selectEdges H' baseEdges6_d2 freePairs6_d2 ?_ (by decide)
      (cover_of_forbid H' baseEdges6_d2 freePairs6_d2
        [(0, 3), (0, 4), (0, 5), (1, 2), (1, 4), (1, 5)] (by decide) ?_)
    · intro e he; simp only [baseEdges6_d2, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact ⟨by omega, by omega, h01⟩
      · exact ⟨by omega, by omega, h02⟩
      · exact ⟨by omega, by omega, h13⟩
    · intro e he h1 h2; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl
      · exact h03
      · exact h04
      · exact h05
      · exact h12
      · exact h14
      · exact h15
  · -- d0 = 3: normalize bridge 1 ~ 4
    obtain ⟨τ, h0', h14⟩ := exists_bridge_perm H hHconn (by omega) (by omega) h0
    let H' := permGraph H τ
    have hH'conn : H'.Connected := (iso_connected (isoPermGraph H τ)).mp hHconn
    refine antimagic_ge2_of_iso (isoPermGraph H τ) ?_
    have h01 : H'.Adj 0 1 := (h0' 1).mpr (by decide)
    have h02 : H'.Adj 0 2 := (h0' 2).mpr (by decide)
    have h03 : H'.Adj 0 3 := (h0' 3).mpr (by decide)
    have h04 : ¬H'.Adj 0 4 := fun h => by have := (h0' 4).mp h; omega
    have h05 : ¬H'.Adj 0 5 := fun h => by have := (h0' 5).mp h; omega
    refine connected_antimagic_of_trie (by omega) baseEdges6_d3 freePairs6_d3 canonConnected6
      trie6_d3 trie6_d3_complete trie6_d3_valid canonConnected6_valid H' hH'conn ?_
    refine adj_iff_selectEdges H' baseEdges6_d3 freePairs6_d3 ?_ (by decide)
      (cover_of_forbid H' baseEdges6_d3 freePairs6_d3 [(0, 4), (0, 5)] (by decide) ?_)
    · intro e he; simp only [baseEdges6_d3, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact ⟨by omega, by omega, h01⟩
      · exact ⟨by omega, by omega, h02⟩
      · exact ⟨by omega, by omega, h03⟩
      · exact ⟨by omega, by omega, h14⟩
    · intro e he h1 h2; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact h04
      · exact h05
  · -- d0 = 4: normalize neighbors of vertex 5 inside {1, 2, 3, 4} to {1 .. d5}
    let U : Finset (Fin 6) := {1, 2, 3, 4}
    let S : Finset (Fin 6) := H.neighborFinset 5
    have hSU : S ⊆ U := by
      intro x hx
      have hadj := (H.mem_neighborFinset 5 x).mp hx
      have hx5 : x ≠ 5 := (H.ne_of_adj hadj).symm
      have hx0 : x ≠ 0 := by
        intro h; subst h
        have := (h0 5).mp hadj.symm; omega
      fin_cases x <;> simp_all [U]
    have hS_pos : 1 ≤ S.card := by
      rcases hHconn 5 0 with ⟨w⟩
      cases w with
      | @cons _ z _ hadj _ =>
        exact Finset.card_pos.mpr ⟨z, (H.mem_neighborFinset 5 z).mpr hadj⟩
    have hS_le : S.card ≤ 4 := (Finset.card_le_card hSU).trans (by decide)
    set d5 := S.card
    let T : Finset (Fin 6) := Finset.univ.filter fun v : Fin 6 => 1 ≤ v.1 ∧ v.1 ≤ d5
    have hTU : T ⊆ U := by
      intro x hx
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      fin_cases x <;> (simp [U] at hx ⊢; try omega)
    have hTcard : T.card = d5 := by
      have hd_cases5 : d5 = 1 ∨ d5 = 2 ∨ d5 = 3 ∨ d5 = 4 := by omega
      rcases hd_cases5 with h | h | h | h <;> (dsimp [T]; rw [h]; decide)
    obtain ⟨τ, hτ_fix, hτ_U, hτ_map⟩ := exists_perm_map_finset_fixing U S T hSU hTU hTcard.symm
    have hτ0 : τ 0 = 0 := hτ_fix 0 (by decide)
    have hτ5 : τ 5 = 5 := hτ_fix 5 (by decide)
    let H' := permGraph H τ
    have hH'conn : H'.Connected := (iso_connected (isoPermGraph H τ)).mp hHconn
    refine antimagic_ge2_of_iso (isoPermGraph H τ) ?_
    have hτ0s : τ.symm 0 = 0 := τ.symm_apply_eq.mpr hτ0.symm
    have hτ5s : τ.symm 5 = 5 := τ.symm_apply_eq.mpr hτ5.symm
    have h0'_iff : ∀ v : Fin 6, H'.Adj 0 v ↔ 1 ≤ v.1 ∧ v.1 ≤ 4 := by
      intro v
      change H.Adj (τ.symm 0) (τ.symm v) ↔ 1 ≤ v.1 ∧ v.1 ≤ 4
      rw [hτ0s]
      have h0v : H.Adj 0 (τ.symm v) ↔ 1 ≤ (τ.symm v).1 ∧ (τ.symm v).1 ≤ 4 := h0 (τ.symm v)
      rw [h0v]
      have hU_iff : ∀ x : Fin 6, (1 ≤ x.1 ∧ x.1 ≤ 4) ↔ x ∈ U := by
        intro x; fin_cases x <;> decide
      rw [hU_iff, hU_iff]
      constructor
      · intro hv; have := hτ_U (τ.symm v) hv; rwa [Equiv.apply_symm_apply] at this
      · intro hv
        by_contra hnot
        have hfix := hτ_fix (τ.symm v) hnot
        rw [Equiv.apply_symm_apply] at hfix
        exact hnot (hfix ▸ hv)
    have h5'_iff : ∀ v : Fin 6, H'.Adj 5 v ↔ 1 ≤ v.1 ∧ v.1 ≤ d5 := by
      intro v
      change H.Adj (τ.symm 5) (τ.symm v) ↔ 1 ≤ v.1 ∧ v.1 ≤ d5
      rw [hτ5s, ← H.mem_neighborFinset]
      have hm := hτ_map (τ.symm v)
      rw [Equiv.apply_symm_apply] at hm
      rw [← hm]; simp [T]
    have h01 : H'.Adj 0 1 := (h0'_iff 1).mpr (by decide)
    have h02 : H'.Adj 0 2 := (h0'_iff 2).mpr (by decide)
    have h03 : H'.Adj 0 3 := (h0'_iff 3).mpr (by decide)
    have h04 : H'.Adj 0 4 := (h0'_iff 4).mpr (by decide)
    have h05 : ¬H'.Adj 0 5 := fun h => by have := (h0'_iff 5).mp h; omega
    have hd_cases5 : d5 = 1 ∨ d5 = 2 ∨ d5 = 3 ∨ d5 = 4 := by omega
    rcases hd_cases5 with hd5 | hd5 | hd5 | hd5
    · rw [hd5] at h5'_iff
      have h15 : H'.Adj 1 5 := ((h5'_iff 1).mpr (by decide)).symm
      have h25 : ¬H'.Adj 2 5 := fun h => by have := (h5'_iff 2).mp h.symm; omega
      have h35 : ¬H'.Adj 3 5 := fun h => by have := (h5'_iff 3).mp h.symm; omega
      have h45 : ¬H'.Adj 4 5 := fun h => by have := (h5'_iff 4).mp h.symm; omega
      refine connected_antimagic_of_trie (by omega) baseEdges6_d4_1 freePairs6_d4_1 canonConnected6
        trie6_d4_1 trie6_d4_1_complete trie6_d4_1_valid canonConnected6_valid H' hH'conn ?_
      refine adj_iff_selectEdges H' baseEdges6_d4_1 freePairs6_d4_1 ?_ (by decide)
        (cover_of_forbid H' baseEdges6_d4_1 freePairs6_d4_1
          [(0, 5), (2, 5), (3, 5), (4, 5)] (by decide) ?_)
      · intro e he; simp only [baseEdges6_d4_1, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl
        · exact ⟨by omega, by omega, h01⟩
        · exact ⟨by omega, by omega, h02⟩
        · exact ⟨by omega, by omega, h03⟩
        · exact ⟨by omega, by omega, h04⟩
        · exact ⟨by omega, by omega, h15⟩
      · intro e he h1 h2; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl
        · exact h05
        · exact h25
        · exact h35
        · exact h45
    · rw [hd5] at h5'_iff
      have h15 : H'.Adj 1 5 := ((h5'_iff 1).mpr (by decide)).symm
      have h25 : H'.Adj 2 5 := ((h5'_iff 2).mpr (by decide)).symm
      have h35 : ¬H'.Adj 3 5 := fun h => by have := (h5'_iff 3).mp h.symm; omega
      have h45 : ¬H'.Adj 4 5 := fun h => by have := (h5'_iff 4).mp h.symm; omega
      refine connected_antimagic_of_trie (by omega) baseEdges6_d4_2 freePairs6_d4_2 canonConnected6
        trie6_d4_2 trie6_d4_2_complete trie6_d4_2_valid canonConnected6_valid H' hH'conn ?_
      refine adj_iff_selectEdges H' baseEdges6_d4_2 freePairs6_d4_2 ?_ (by decide)
        (cover_of_forbid H' baseEdges6_d4_2 freePairs6_d4_2
          [(0, 5), (3, 5), (4, 5)] (by decide) ?_)
      · intro e he; simp only [baseEdges6_d4_2, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨by omega, by omega, h01⟩
        · exact ⟨by omega, by omega, h02⟩
        · exact ⟨by omega, by omega, h03⟩
        · exact ⟨by omega, by omega, h04⟩
        · exact ⟨by omega, by omega, h15⟩
        · exact ⟨by omega, by omega, h25⟩
      · intro e he h1 h2; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl
        · exact h05
        · exact h35
        · exact h45
    · rw [hd5] at h5'_iff
      have h15 : H'.Adj 1 5 := ((h5'_iff 1).mpr (by decide)).symm
      have h25 : H'.Adj 2 5 := ((h5'_iff 2).mpr (by decide)).symm
      have h35 : H'.Adj 3 5 := ((h5'_iff 3).mpr (by decide)).symm
      have h45 : ¬H'.Adj 4 5 := fun h => by have := (h5'_iff 4).mp h.symm; omega
      refine connected_antimagic_of_trie (by omega) baseEdges6_d4_3 freePairs6_d4_3 canonConnected6
        trie6_d4_3 trie6_d4_3_complete trie6_d4_3_valid canonConnected6_valid H' hH'conn ?_
      refine adj_iff_selectEdges H' baseEdges6_d4_3 freePairs6_d4_3 ?_ (by decide)
        (cover_of_forbid H' baseEdges6_d4_3 freePairs6_d4_3 [(0, 5), (4, 5)] (by decide) ?_)
      · intro e he; simp only [baseEdges6_d4_3, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨by omega, by omega, h01⟩
        · exact ⟨by omega, by omega, h02⟩
        · exact ⟨by omega, by omega, h03⟩
        · exact ⟨by omega, by omega, h04⟩
        · exact ⟨by omega, by omega, h15⟩
        · exact ⟨by omega, by omega, h25⟩
        · exact ⟨by omega, by omega, h35⟩
      · intro e he h1 h2; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact h05
        · exact h45
    · rw [hd5] at h5'_iff
      have h15 : H'.Adj 1 5 := ((h5'_iff 1).mpr (by decide)).symm
      have h25 : H'.Adj 2 5 := ((h5'_iff 2).mpr (by decide)).symm
      have h35 : H'.Adj 3 5 := ((h5'_iff 3).mpr (by decide)).symm
      have h45 : H'.Adj 4 5 := ((h5'_iff 4).mpr (by decide)).symm
      refine connected_antimagic_of_trie (by omega) baseEdges6_d4_4 freePairs6_d4_4 canonConnected6
        trie6_d4_4 trie6_d4_4_complete trie6_d4_4_valid canonConnected6_valid H' hH'conn ?_
      refine adj_iff_selectEdges H' baseEdges6_d4_4 freePairs6_d4_4 ?_ (by decide)
        (cover_of_forbid H' baseEdges6_d4_4 freePairs6_d4_4 [(0, 5)] (by decide) ?_)
      · intro e he; simp only [baseEdges6_d4_4, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨by omega, by omega, h01⟩
        · exact ⟨by omega, by omega, h02⟩
        · exact ⟨by omega, by omega, h03⟩
        · exact ⟨by omega, by omega, h04⟩
        · exact ⟨by omega, by omega, h15⟩
        · exact ⟨by omega, by omega, h25⟩
        · exact ⟨by omega, by omega, h35⟩
        · exact ⟨by omega, by omega, h45⟩
      · intro e he h1 h2; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl; exact h05
  · -- d0 = 5: 0 is universal; normalize neighbors of vertex 1 inside {2, 3, 4, 5} to {2 .. d1+1}
    let U : Finset (Fin 6) := {2, 3, 4, 5}
    let S : Finset (Fin 6) := (H.neighborFinset 1).erase 0
    have hSU : S ⊆ U := by
      intro x hx
      rcases Finset.mem_erase.mp hx with ⟨hx0, hxN⟩
      have hx1 : x ≠ 1 := (H.ne_of_adj ((H.mem_neighborFinset 1 x).mp hxN)).symm
      fin_cases x <;> simp_all [U]
    have hS_le : S.card ≤ 4 := (Finset.card_le_card hSU).trans (by decide)
    set d1 := S.card
    let T : Finset (Fin 6) := Finset.univ.filter fun v : Fin 6 => 2 ≤ v.1 ∧ v.1 ≤ d1 + 1
    have hTU : T ⊆ U := by
      intro x hx
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      fin_cases x <;> simp [U] at hx ⊢
    have hTcard : T.card = d1 := by
      have hd_cases1 : d1 = 0 ∨ d1 = 1 ∨ d1 = 2 ∨ d1 = 3 ∨ d1 = 4 := by omega
      rcases hd_cases1 with h | h | h | h | h <;> (dsimp [T]; rw [h]; decide)
    obtain ⟨τ, hτ_fix, _, hτ_map⟩ := exists_perm_map_finset_fixing U S T hSU hTU hTcard.symm
    have hτ0 : τ 0 = 0 := hτ_fix 0 (by decide)
    have hτ1 : τ 1 = 1 := hτ_fix 1 (by decide)
    let H' := permGraph H τ
    have hH'conn : H'.Connected := (iso_connected (isoPermGraph H τ)).mp hHconn
    refine antimagic_ge2_of_iso (isoPermGraph H τ) ?_
    have hτ0s : τ.symm 0 = 0 := τ.symm_apply_eq.mpr hτ0.symm
    have hτ1s : τ.symm 1 = 1 := τ.symm_apply_eq.mpr hτ1.symm
    have h0'_iff : ∀ v : Fin 6, H'.Adj 0 v ↔ v ≠ 0 := by
      intro v
      change H.Adj (τ.symm 0) (τ.symm v) ↔ v ≠ 0
      rw [hτ0s]
      have h0v : H.Adj 0 (τ.symm v) ↔ 1 ≤ (τ.symm v).1 ∧ (τ.symm v).1 ≤ 5 := h0 (τ.symm v)
      rw [h0v]
      have hne0 : τ.symm v ≠ 0 ↔ v ≠ 0 := by
        constructor
        · intro h heq; subst heq; exact h hτ0s
        · intro h heq; exact h (by rw [← hτ0s] at heq; exact τ.symm.injective heq)
      have hv_pos : (1 ≤ (τ.symm v).1 ∧ (τ.symm v).1 ≤ 5) ↔ τ.symm v ≠ 0 := by
        have := (τ.symm v).2
        constructor
        · intro h heq; rw [heq] at h; omega
        · intro h; refine ⟨?_, by omega⟩; by_contra h0'; exact h (Fin.ext (by omega))
      exact hv_pos.trans hne0
    have h1'_iff : ∀ v : Fin 6, v ≠ 0 → (H'.Adj 1 v ↔ 2 ≤ v.1 ∧ v.1 ≤ d1 + 1) := by
      intro v hv0
      change H.Adj (τ.symm 1) (τ.symm v) ↔ 2 ≤ v.1 ∧ v.1 ≤ d1 + 1
      rw [hτ1s]
      have hne0 : τ.symm v ≠ 0 := fun heq => hv0 (by rw [← hτ0s] at heq; exact τ.symm.injective heq)
      have hmemS : H.Adj 1 (τ.symm v) ↔ τ.symm v ∈ S := by
        simp [S, Finset.mem_erase, hne0, H.mem_neighborFinset]
      rw [hmemS]
      have hm := hτ_map (τ.symm v)
      rw [Equiv.apply_symm_apply] at hm
      rw [← hm]; simp [T]
    have h01 : H'.Adj 0 1 := (h0'_iff 1).mpr (by decide)
    have h02 : H'.Adj 0 2 := (h0'_iff 2).mpr (by decide)
    have h03 : H'.Adj 0 3 := (h0'_iff 3).mpr (by decide)
    have h04 : H'.Adj 0 4 := (h0'_iff 4).mpr (by decide)
    have h05 : H'.Adj 0 5 := (h0'_iff 5).mpr (by decide)
    have hd_cases1 : d1 = 0 ∨ d1 = 1 ∨ d1 = 2 ∨ d1 = 3 ∨ d1 = 4 := by omega
    rcases hd_cases1 with hd1 | hd1 | hd1 | hd1 | hd1
    · rw [hd1] at h1'_iff
      have h12 : ¬H'.Adj 1 2 := fun h => by have := (h1'_iff 2 (by decide)).mp h; omega
      have h13 : ¬H'.Adj 1 3 := fun h => by have := (h1'_iff 3 (by decide)).mp h; omega
      have h14 : ¬H'.Adj 1 4 := fun h => by have := (h1'_iff 4 (by decide)).mp h; omega
      have h15 : ¬H'.Adj 1 5 := fun h => by have := (h1'_iff 5 (by decide)).mp h; omega
      refine connected_antimagic_of_trie (by omega) baseEdges6_d5_0 freePairs6_d5_0 canonConnected6
        trie6_d5_0 trie6_d5_0_complete trie6_d5_0_valid canonConnected6_valid H' hH'conn ?_
      refine adj_iff_selectEdges H' baseEdges6_d5_0 freePairs6_d5_0 ?_ (by decide)
        (cover_of_forbid H' baseEdges6_d5_0 freePairs6_d5_0
          [(1, 2), (1, 3), (1, 4), (1, 5)] (by decide) ?_)
      · intro e he; simp only [baseEdges6_d5_0, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl
        · exact ⟨by omega, by omega, h01⟩
        · exact ⟨by omega, by omega, h02⟩
        · exact ⟨by omega, by omega, h03⟩
        · exact ⟨by omega, by omega, h04⟩
        · exact ⟨by omega, by omega, h05⟩
      · intro e he h1 h2; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl
        · exact h12
        · exact h13
        · exact h14
        · exact h15
    · rw [hd1] at h1'_iff
      have h12 : H'.Adj 1 2 := (h1'_iff 2 (by decide)).mpr (by decide)
      have h13 : ¬H'.Adj 1 3 := fun h => by have := (h1'_iff 3 (by decide)).mp h; omega
      have h14 : ¬H'.Adj 1 4 := fun h => by have := (h1'_iff 4 (by decide)).mp h; omega
      have h15 : ¬H'.Adj 1 5 := fun h => by have := (h1'_iff 5 (by decide)).mp h; omega
      refine connected_antimagic_of_trie (by omega) baseEdges6_d5_1 freePairs6_d5_1 canonConnected6
        trie6_d5_1 trie6_d5_1_complete trie6_d5_1_valid canonConnected6_valid H' hH'conn ?_
      refine adj_iff_selectEdges H' baseEdges6_d5_1 freePairs6_d5_1 ?_ (by decide)
        (cover_of_forbid H' baseEdges6_d5_1 freePairs6_d5_1
          [(1, 3), (1, 4), (1, 5)] (by decide) ?_)
      · intro e he; simp only [baseEdges6_d5_1, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨by omega, by omega, h01⟩
        · exact ⟨by omega, by omega, h02⟩
        · exact ⟨by omega, by omega, h03⟩
        · exact ⟨by omega, by omega, h04⟩
        · exact ⟨by omega, by omega, h05⟩
        · exact ⟨by omega, by omega, h12⟩
      · intro e he h1 h2; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl
        · exact h13
        · exact h14
        · exact h15
    · rw [hd1] at h1'_iff
      have h12 : H'.Adj 1 2 := (h1'_iff 2 (by decide)).mpr (by decide)
      have h13 : H'.Adj 1 3 := (h1'_iff 3 (by decide)).mpr (by decide)
      have h14 : ¬H'.Adj 1 4 := fun h => by have := (h1'_iff 4 (by decide)).mp h; omega
      have h15 : ¬H'.Adj 1 5 := fun h => by have := (h1'_iff 5 (by decide)).mp h; omega
      refine connected_antimagic_of_trie (by omega) baseEdges6_d5_2 freePairs6_d5_2 canonConnected6
        trie6_d5_2 trie6_d5_2_complete trie6_d5_2_valid canonConnected6_valid H' hH'conn ?_
      refine adj_iff_selectEdges H' baseEdges6_d5_2 freePairs6_d5_2 ?_ (by decide)
        (cover_of_forbid H' baseEdges6_d5_2 freePairs6_d5_2 [(1, 4), (1, 5)] (by decide) ?_)
      · intro e he; simp only [baseEdges6_d5_2, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨by omega, by omega, h01⟩
        · exact ⟨by omega, by omega, h02⟩
        · exact ⟨by omega, by omega, h03⟩
        · exact ⟨by omega, by omega, h04⟩
        · exact ⟨by omega, by omega, h05⟩
        · exact ⟨by omega, by omega, h12⟩
        · exact ⟨by omega, by omega, h13⟩
      · intro e he h1 h2; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact h14
        · exact h15
    · rw [hd1] at h1'_iff
      have h12 : H'.Adj 1 2 := (h1'_iff 2 (by decide)).mpr (by decide)
      have h13 : H'.Adj 1 3 := (h1'_iff 3 (by decide)).mpr (by decide)
      have h14 : H'.Adj 1 4 := (h1'_iff 4 (by decide)).mpr (by decide)
      have h15 : ¬H'.Adj 1 5 := fun h => by have := (h1'_iff 5 (by decide)).mp h; omega
      refine connected_antimagic_of_trie (by omega) baseEdges6_d5_3 freePairs6_d5_3 canonConnected6
        trie6_d5_3 trie6_d5_3_complete trie6_d5_3_valid canonConnected6_valid H' hH'conn ?_
      refine adj_iff_selectEdges H' baseEdges6_d5_3 freePairs6_d5_3 ?_ (by decide)
        (cover_of_forbid H' baseEdges6_d5_3 freePairs6_d5_3 [(1, 5)] (by decide) ?_)
      · intro e he; simp only [baseEdges6_d5_3, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨by omega, by omega, h01⟩
        · exact ⟨by omega, by omega, h02⟩
        · exact ⟨by omega, by omega, h03⟩
        · exact ⟨by omega, by omega, h04⟩
        · exact ⟨by omega, by omega, h05⟩
        · exact ⟨by omega, by omega, h12⟩
        · exact ⟨by omega, by omega, h13⟩
        · exact ⟨by omega, by omega, h14⟩
      · intro e he h1 h2; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl; exact h15
    · rw [hd1] at h1'_iff
      have h12 : H'.Adj 1 2 := (h1'_iff 2 (by decide)).mpr (by decide)
      have h13 : H'.Adj 1 3 := (h1'_iff 3 (by decide)).mpr (by decide)
      have h14 : H'.Adj 1 4 := (h1'_iff 4 (by decide)).mpr (by decide)
      have h15 : H'.Adj 1 5 := (h1'_iff 5 (by decide)).mpr (by decide)
      refine connected_antimagic_of_trie (by omega) baseEdges6_d5_4 freePairs6_d5_4 canonConnected6
        trie6_d5_4 trie6_d5_4_complete trie6_d5_4_valid canonConnected6_valid H' hH'conn ?_
      refine adj_iff_selectEdges H' baseEdges6_d5_4 freePairs6_d5_4 ?_ (by decide)
        (cover_of_forbid H' baseEdges6_d5_4 freePairs6_d5_4 [] (by decide) (by simp))
      intro e he; simp only [baseEdges6_d5_4, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by omega, by omega, h01⟩
      · exact ⟨by omega, by omega, h02⟩
      · exact ⟨by omega, by omega, h03⟩
      · exact ⟨by omega, by omega, h04⟩
      · exact ⟨by omega, by omega, h05⟩
      · exact ⟨by omega, by omega, h12⟩
      · exact ⟨by omega, by omega, h13⟩
      · exact ⟨by omega, by omega, h14⟩
      · exact ⟨by omega, by omega, h15⟩

/-- Proposition `prop:small` (b) (and stronger): every finite connected graph `G` on `3 ≤ |V| ≤ 6`
vertices is antimagic and admits at least `2` distinct antimagic labelings (`A(G) ≥ 2`). -/
theorem prop_small_b_connected_le_6 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hlo : 3 ≤ Fintype.card V) (hhi : Fintype.card V ≤ 6) (hconn : G.Connected) :
    IsAntimagic G ∧ 2 ≤ antimagicCount G := by
  have hcast : ∀ m : ℕ, Fintype.card V = m →
      (∀ (H : SimpleGraph (Fin m)) [DecidableRel H.Adj], H.Connected →
        IsAntimagic H ∧ 2 ≤ antimagicCount H) →
      IsAntimagic G ∧ 2 ≤ antimagicCount G := by
    intro m hm hfin
    let e : V ≃ Fin m := (Fintype.equivFin V).trans (finCongr hm)
    let H : SimpleGraph (Fin m) :=
      { Adj := fun u v => G.Adj (e.symm u) (e.symm v)
        symm := ⟨fun _ _ h => h.symm⟩
        loopless := ⟨fun _ h => G.loopless.irrefl _ h⟩ }
    let _ : DecidableRel H.Adj := fun u v => inferInstanceAs (Decidable (G.Adj (e.symm u) (e.symm v)))
    let φ : G ≃g H := { toEquiv := e, map_rel_iff' := by intro u v; simp [H] }
    have hHconn : H.Connected := (iso_connected φ).mp hconn
    exact antimagic_ge2_of_iso φ (hfin H hHconn)
  have hcases : Fintype.card V = 3 ∨ Fintype.card V = 4 ∨ Fintype.card V = 5 ∨ Fintype.card V = 6 := by omega
  rcases hcases with h | h | h | h
  · exact hcast 3 h (fun H _ hc => connected_fin3_antimagic H hc)
  · exact hcast 4 h (fun H _ hc => connected_fin4_antimagic H hc)
  · exact hcast 5 h (fun H _ hc => connected_fin5_antimagic H hc)
  · exact hcast 6 h (fun H _ hc => connected_fin6_antimagic H hc)

end ConnectedGraphTheorems

end HartsfieldAntimagic
