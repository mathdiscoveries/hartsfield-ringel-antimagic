/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module
import HartsfieldAntimagic.TreeCatalog

/-!
# Pure-Kernel Witness-Trie Evaluator for Tree Antimagic Lower Bounds (`4 ≤ n ≤ 10`)

Zero-Mathlib, zero-typeclass-overhead evaluator (`Nat.add`, `Nat.beq`, `Nat.blt` primitives only)
for verifying pruned witness tries certifying `A(T) > A(P_n)` on all 191 non-path canonical trees
of order `4 ≤ n ≤ 10`.

Soundness connecting `evalRoot` to `antimagicCount (simpleGraphOfPairs n es)` is proved purely
inside Lean 4's kernel in `HartsfieldAntimagic.TreeMinCore`. Keeping this module free of Mathlib
imports makes every certificate chunk compile with ~0.1s startup time.
-/

@[expose] public section

namespace HartsfieldAntimagic

/-- Tail-leaf structure of a tree plan: every tail edge connects a parent vertex `p < nv`
to a distinct pendant leaf `l` (`nv ≤ l < n`) that appears nowhere else in the tree. -/
inductive TreeTail where
  | cherry (p : Nat) (ls : List Nat)
  | cherryPair (p1 : Nat) (ls1 : List Nat) (p2 : Nat) (ls2 : List Nat)
  | leaf2_1_1 (p1 l1 l2 p2 l3 p3 l4 : Nat)
  | leaf3 (p1 l1 p2 l2 p3 l3 : Nat)
  | leaf4 (p1 l1 p2 l2 p3 l3 p4 l4 : Nat)

/-- Pruned witness trie over strictly increasing edge-label choices at each step.
`.lf` evaluates all tail splits (`cherry`, `cherryPair`); `.lft tags` evaluates only the
strictly increasing list of valid permutation tags (`leaf2_1_1`, `leaf3`, `leaf4`). -/
inductive WNode where
  | br (cs : List (Nat × WNode))
  | lf
  | lft (tags : List Nat)

/-- Full structural plan for certifying a lower bound on `antimagicCount` of a canonical tree. -/
structure TreePlan where
  nv : Nat
  pre : List (Nat × Nat × Bool × Bool)
  tail : TreeTail
  perm : List Nat
  swapAut : Option (List Nat)

/-- Directed tail edge list `(parent, leaf)` for a `TreeTail`. -/
def TreeTail.edges : TreeTail → List (Nat × Nat)
  | .cherry p ls => ls.map fun l => (p, l)
  | .cherryPair p1 ls1 p2 ls2 => (ls1.map fun l => (p1, l)) ++ (ls2.map fun l => (p2, l))
  | .leaf2_1_1 p1 l1 l2 p2 l3 p3 l4 => [(p1, l1), (p1, l2), (p2, l3), (p3, l4)]
  | .leaf3 p1 l1 p2 l2 p3 l3 => [(p1, l1), (p2, l2), (p3, l3)]
  | .leaf4 p1 l1 p2 l2 p3 l3 p4 l4 => [(p1, l1), (p2, l2), (p3, l3), (p4, l4)]

/-- All vertices finalized in the tail (tail parents followed by tail leaves). -/
def TreeTail.verts : TreeTail → List Nat
  | .cherry p ls => p :: ls
  | .cherryPair p1 ls1 p2 ls2 => p1 :: p2 :: (ls1 ++ ls2)
  | .leaf2_1_1 p1 l1 l2 p2 l3 p3 l4 => [p1, p2, p3, l1, l2, l3, l4]
  | .leaf3 p1 l1 p2 l2 p3 l3 => [p1, p2, p3, l1, l2, l3]
  | .leaf4 p1 l1 p2 l2 p3 l3 p4 l4 => [p1, p2, p3, p4, l1, l2, l3, l4]

/-- Tail parents only. -/
def TreeTail.parents : TreeTail → List Nat
  | .cherry p _ => [p]
  | .cherryPair p1 _ p2 _ => [p1, p2]
  | .leaf2_1_1 p1 _ _ p2 _ p3 _ => [p1, p2, p3]
  | .leaf3 p1 _ p2 _ p3 _ => [p1, p2, p3]
  | .leaf4 p1 _ p2 _ p3 _ p4 _ => [p1, p2, p3, p4]

/-- Tail leaves only. -/
def TreeTail.leaves : TreeTail → List Nat
  | .cherry _ ls => ls
  | .cherryPair _ ls1 _ ls2 => ls1 ++ ls2
  | .leaf2_1_1 _ l1 l2 _ l3 _ l4 => [l1, l2, l3, l4]
  | .leaf3 _ l1 _ l2 _ l3 => [l1, l2, l3]
  | .leaf4 _ l1 _ l2 _ l3 _ l4 => [l1, l2, l3, l4]

/-- Full ordered edge list of a `TreePlan`. -/
def TreePlan.allEdges (plan : TreePlan) : List (Nat × Nat) :=
  (plan.pre.map fun s => (s.1, s.2.1)) ++ plan.tail.edges

/-- Zero-typeclass list lookup. -/
def getAt : Nat → List Nat → Nat
  | 0, a :: _ => a
  | k + 1, _ :: rest => getAt k rest
  | _, [] => 0

/-- Zero-typeclass single-index addition (linear, no struct duplication). -/
def addAt : Nat → Nat → List Nat → List Nat
  | 0, x, a :: rest => Nat.add a x :: rest
  | k + 1, x, a :: rest => a :: addAt k x rest
  | _, _, [] => []

/-- Zero-typeclass membership test using raw `Nat.beq`. -/
def inList (s : Nat) : List Nat → Bool
  | [] => false
  | a :: rest =>
    match Nat.beq s a with
    | true => true
    | false => inList s rest

/-- Zero-typeclass list sum using raw `Nat.add`. -/
def sumNatList : List Nat → Nat
  | [] => 0
  | a :: rest => Nat.add a (sumNatList rest)

/-- Zero-typeclass factorial using raw `Nat.mul`. -/
def factNat : Nat → Nat
  | 0 => 1
  | k + 1 => Nat.mul (k + 1) (factNat k)

/-- Zero-typeclass single-element removal from `rem`. -/
def removeOne (x : Nat) : List Nat → Option (List Nat)
  | [] => none
  | a :: rest =>
    match Nat.beq a x with
    | true => some rest
    | false =>
      match removeOne x rest with
      | none => none
      | some r => some (a :: r)

/-- All `k`-subsets of `l` paired with their complements `(compl, subset)` in order. -/
def chooseSplits : Nat → List Nat → List (List Nat × List Nat)
  | 0, l => [(l, [])]
  | _ + 1, [] => []
  | k + 1, a :: rest =>
    ((chooseSplits k rest).map fun p => (p.1, a :: p.2)) ++
    ((chooseSplits (k + 1) rest).map fun p => (a :: p.1, p.2))

/-- Check that `s` is distinct from every element of `rem` and every element of `seen`. -/
def okFresh (rem seen : List Nat) (s : Nat) : Bool :=
  match inList s rem with
  | true => false
  | false =>
    match inList s seen with
    | true => false
    | false => true

/-- Check that no element of `xs` appears in `seen`. -/
def allDisjSeen (seen : List Nat) : List Nat → Bool
  | [] => true
  | x :: xs =>
    match inList x seen with
    | true => false
    | false => allDisjSeen seen xs

/-- Sum `f t` over a strictly increasing tag list `tags` (with lower bound `prev`, initial `0`
via `t + 1 > prev`, i.e., `Nat.blt prev (Nat.add t 1)` so tag `0` is allowed!). -/
def evalTags (f : Nat → Nat) (prevPlus1 : Nat) : List Nat → Nat
  | [] => 0
  | t :: rest =>
    match Nat.blt prevPlus1 (Nat.add t 1) with
    | false => 0
    | true => Nat.add (f t) (evalTags f (Nat.add t 1) rest)

/-- Check `s` distinct from `a, b, c` and not in `seen`. -/
def ok3 (a b c : Nat) (seen : List Nat) (s : Nat) : Bool :=
  match Nat.beq s a with
  | true => false
  | false =>
    match Nat.beq s b with
    | true => false
    | false =>
      match Nat.beq s c with
      | true => false
      | false =>
        match inList s seen with
        | true => false
        | false => true

/-- Check `s` distinct from `a, b, c, d` and not in `seen`. -/
def ok4 (a b c d : Nat) (seen : List Nat) (s : Nat) : Bool :=
  match Nat.beq s a with
  | true => false
  | false =>
    match Nat.beq s b with
    | true => false
    | false =>
      match Nat.beq s c with
      | true => false
      | false =>
        match Nat.beq s d with
        | true => false
        | false =>
          match inList s seen with
          | true => false
          | false => true

/-- Check 3 sums `(s1, s2, s3)` pairwise distinct and fresh w.r.t. `(a, b, c)` and `seen`. -/
def chk3Sums (a b c : Nat) (seen : List Nat) (s1 s2 s3 : Nat) : Nat :=
  match Nat.beq s1 s2 with
  | true => 0
  | false =>
    match Nat.beq s1 s3 with
    | true => 0
    | false =>
      match Nat.beq s2 s3 with
      | true => 0
      | false =>
        match ok3 a b c seen s1 with
        | false => 0
        | true =>
          match ok3 a b c seen s2 with
          | false => 0
          | true =>
            match ok3 a b c seen s3 with
            | false => 0
            | true => 1

/-- Check 3 sums `(s1, s2, s3)` pairwise distinct and fresh w.r.t. `(a, b, c, d)` and `seen`,
returning `2` (for `leaf2_1_1`). -/
def chk211Sums (a b c d : Nat) (seen : List Nat) (s1 s2 s3 : Nat) : Nat :=
  match Nat.beq s1 s2 with
  | true => 0
  | false =>
    match Nat.beq s1 s3 with
    | true => 0
    | false =>
      match Nat.beq s2 s3 with
      | true => 0
      | false =>
        match ok4 a b c d seen s1 with
        | false => 0
        | true =>
          match ok4 a b c d seen s2 with
          | false => 0
          | true =>
            match ok4 a b c d seen s3 with
            | false => 0
            | true => 2

/-- Check 4 sums `(s1, s2, s3, s4)` pairwise distinct and fresh w.r.t. `(a, b, c, d)` and `seen`. -/
def chk4Sums (a b c d : Nat) (seen : List Nat) (s1 s2 s3 s4 : Nat) : Nat :=
  match Nat.beq s1 s2 with
  | true => 0
  | false =>
    match Nat.beq s1 s3 with
    | true => 0
    | false =>
      match Nat.beq s1 s4 with
      | true => 0
      | false =>
        match Nat.beq s2 s3 with
        | true => 0
        | false =>
          match Nat.beq s2 s4 with
          | true => 0
          | false =>
            match Nat.beq s3 s4 with
            | true => 0
            | false =>
              match ok4 a b c d seen s1 with
              | false => 0
              | true =>
                match ok4 a b c d seen s2 with
                | false => 0
                | true =>
                  match ok4 a b c d seen s3 with
                  | false => 0
                  | true =>
                    match ok4 a b c d seen s4 with
                    | false => 0
                    | true => 1

/-- Select permutation `t ∈ 0..5` of `[a, b, c]` for `leaf3`. -/
def evalLeaf3Tag (v1 v2 v3 a b c : Nat) (seen : List Nat) : Nat → Nat
  | 0 => chk3Sums a b c seen (Nat.add v1 a) (Nat.add v2 b) (Nat.add v3 c)
  | 1 => chk3Sums a b c seen (Nat.add v1 a) (Nat.add v2 c) (Nat.add v3 b)
  | 2 => chk3Sums a b c seen (Nat.add v1 b) (Nat.add v2 a) (Nat.add v3 c)
  | 3 => chk3Sums a b c seen (Nat.add v1 b) (Nat.add v2 c) (Nat.add v3 a)
  | 4 => chk3Sums a b c seen (Nat.add v1 c) (Nat.add v2 a) (Nat.add v3 b)
  | 5 => chk3Sums a b c seen (Nat.add v1 c) (Nat.add v2 b) (Nat.add v3 a)
  | _ => 0

/-- Select split `t ∈ 0..11` of `[a, b, c, d]` for `leaf2_1_1` (`(p1: 2 leaves, p2: 1, p3: 1)`). -/
def evalLeaf211Tag (v1 v2 v3 a b c d : Nat) (seen : List Nat) : Nat → Nat
  | 0  => chk211Sums a b c d seen (Nat.add v1 (Nat.add a b)) (Nat.add v2 c) (Nat.add v3 d)
  | 1  => chk211Sums a b c d seen (Nat.add v1 (Nat.add a b)) (Nat.add v2 d) (Nat.add v3 c)
  | 2  => chk211Sums a b c d seen (Nat.add v1 (Nat.add a c)) (Nat.add v2 b) (Nat.add v3 d)
  | 3  => chk211Sums a b c d seen (Nat.add v1 (Nat.add a c)) (Nat.add v2 d) (Nat.add v3 b)
  | 4  => chk211Sums a b c d seen (Nat.add v1 (Nat.add a d)) (Nat.add v2 b) (Nat.add v3 c)
  | 5  => chk211Sums a b c d seen (Nat.add v1 (Nat.add a d)) (Nat.add v2 c) (Nat.add v3 b)
  | 6  => chk211Sums a b c d seen (Nat.add v1 (Nat.add b c)) (Nat.add v2 a) (Nat.add v3 d)
  | 7  => chk211Sums a b c d seen (Nat.add v1 (Nat.add b c)) (Nat.add v2 d) (Nat.add v3 a)
  | 8  => chk211Sums a b c d seen (Nat.add v1 (Nat.add b d)) (Nat.add v2 a) (Nat.add v3 c)
  | 9  => chk211Sums a b c d seen (Nat.add v1 (Nat.add b d)) (Nat.add v2 c) (Nat.add v3 a)
  | 10 => chk211Sums a b c d seen (Nat.add v1 (Nat.add c d)) (Nat.add v2 a) (Nat.add v3 b)
  | 11 => chk211Sums a b c d seen (Nat.add v1 (Nat.add c d)) (Nat.add v2 b) (Nat.add v3 a)
  | _  => 0

/-- Select permutation `t ∈ 0..23` of `[a, b, c, d]` for `leaf4`. -/
def evalLeaf4Tag (v1 v2 v3 v4 a b c d : Nat) (seen : List Nat) : Nat → Nat
  | 0  => chk4Sums a b c d seen (Nat.add v1 a) (Nat.add v2 b) (Nat.add v3 c) (Nat.add v4 d)
  | 1  => chk4Sums a b c d seen (Nat.add v1 a) (Nat.add v2 b) (Nat.add v3 d) (Nat.add v4 c)
  | 2  => chk4Sums a b c d seen (Nat.add v1 a) (Nat.add v2 c) (Nat.add v3 b) (Nat.add v4 d)
  | 3  => chk4Sums a b c d seen (Nat.add v1 a) (Nat.add v2 c) (Nat.add v3 d) (Nat.add v4 b)
  | 4  => chk4Sums a b c d seen (Nat.add v1 a) (Nat.add v2 d) (Nat.add v3 b) (Nat.add v4 c)
  | 5  => chk4Sums a b c d seen (Nat.add v1 a) (Nat.add v2 d) (Nat.add v3 c) (Nat.add v4 b)
  | 6  => chk4Sums a b c d seen (Nat.add v1 b) (Nat.add v2 a) (Nat.add v3 c) (Nat.add v4 d)
  | 7  => chk4Sums a b c d seen (Nat.add v1 b) (Nat.add v2 a) (Nat.add v3 d) (Nat.add v4 c)
  | 8  => chk4Sums a b c d seen (Nat.add v1 b) (Nat.add v2 c) (Nat.add v3 a) (Nat.add v4 d)
  | 9  => chk4Sums a b c d seen (Nat.add v1 b) (Nat.add v2 c) (Nat.add v3 d) (Nat.add v4 a)
  | 10 => chk4Sums a b c d seen (Nat.add v1 b) (Nat.add v2 d) (Nat.add v3 a) (Nat.add v4 c)
  | 11 => chk4Sums a b c d seen (Nat.add v1 b) (Nat.add v2 d) (Nat.add v3 c) (Nat.add v4 a)
  | 12 => chk4Sums a b c d seen (Nat.add v1 c) (Nat.add v2 a) (Nat.add v3 b) (Nat.add v4 d)
  | 13 => chk4Sums a b c d seen (Nat.add v1 c) (Nat.add v2 a) (Nat.add v3 d) (Nat.add v4 b)
  | 14 => chk4Sums a b c d seen (Nat.add v1 c) (Nat.add v2 b) (Nat.add v3 a) (Nat.add v4 d)
  | 15 => chk4Sums a b c d seen (Nat.add v1 c) (Nat.add v2 b) (Nat.add v3 d) (Nat.add v4 a)
  | 16 => chk4Sums a b c d seen (Nat.add v1 c) (Nat.add v2 d) (Nat.add v3 a) (Nat.add v4 b)
  | 17 => chk4Sums a b c d seen (Nat.add v1 c) (Nat.add v2 d) (Nat.add v3 b) (Nat.add v4 a)
  | 18 => chk4Sums a b c d seen (Nat.add v1 d) (Nat.add v2 a) (Nat.add v3 b) (Nat.add v4 c)
  | 19 => chk4Sums a b c d seen (Nat.add v1 d) (Nat.add v2 a) (Nat.add v3 c) (Nat.add v4 b)
  | 20 => chk4Sums a b c d seen (Nat.add v1 d) (Nat.add v2 b) (Nat.add v3 a) (Nat.add v4 c)
  | 21 => chk4Sums a b c d seen (Nat.add v1 d) (Nat.add v2 b) (Nat.add v3 c) (Nat.add v4 a)
  | 22 => chk4Sums a b c d seen (Nat.add v1 d) (Nat.add v2 c) (Nat.add v3 a) (Nat.add v4 b)
  | 23 => chk4Sums a b c d seen (Nat.add v1 d) (Nat.add v2 c) (Nat.add v3 b) (Nat.add v4 a)
  | _  => 0

/-- Sum `cherryPair` splits cleanly with zero typeclass overhead. -/
def evalCherrySplits (v1 v2 mult : Nat) (rem seen : List Nat) :
    List (List Nat × List Nat) → Nat
  | [] => 0
  | (s1L, s2L) :: rest =>
    let s1 := Nat.add v1 (sumNatList s1L)
    let s2 := Nat.add v2 (sumNatList s2L)
    let c :=
      match Nat.beq s1 s2 with
      | true => 0
      | false =>
        match okFresh rem seen s1 with
        | false => 0
        | true =>
          match okFresh rem seen s2 with
          | false => 0
          | true => mult
    Nat.add c (evalCherrySplits v1 v2 mult rem seen rest)

/-- Evaluate the tail of a `TreePlan` at a leaf of `WNode`. -/
def evalTail (tail : TreeTail) (vsums seen rem : List Nat) (tags : List Nat) : Nat :=
  match allDisjSeen seen rem with
  | false => 0
  | true =>
    match tail with
    | .cherry p ls =>
      let ps := Nat.add (getAt p vsums) (sumNatList rem)
      match okFresh rem seen ps with
      | false => 0
      | true => factNat ls.length
    | .cherryPair p1 ls1 p2 ls2 =>
      let v1 := getAt p1 vsums
      let v2 := getAt p2 vsums
      let mult := Nat.mul (factNat ls1.length) (factNat ls2.length)
      evalCherrySplits v1 v2 mult rem seen (chooseSplits ls2.length rem)
    | .leaf2_1_1 p1 _ _ p2 _ p3 _ =>
      match rem with
      | [a, b, c, d] =>
        evalTags (evalLeaf211Tag (getAt p1 vsums) (getAt p2 vsums) (getAt p3 vsums) a b c d seen) 0 tags
      | _ => 0
    | .leaf3 p1 _ p2 _ p3 _ =>
      match rem with
      | [a, b, c] =>
        evalTags (evalLeaf3Tag (getAt p1 vsums) (getAt p2 vsums) (getAt p3 vsums) a b c seen) 0 tags
      | _ => 0
    | .leaf4 p1 _ p2 _ p3 _ p4 _ =>
      match rem with
      | [a, b, c, d] =>
        evalTags (evalLeaf4Tag (getAt p1 vsums) (getAt p2 vsums) (getAt p3 vsums) (getAt p4 vsums) a b c d seen) 0 tags
      | _ => 0

mutual
/-- Evaluate a pruned witness trie `w` for remaining steps `steps` and `tail`. -/
def evalTrie (tail : TreeTail) :
    List (Nat × Nat × Bool × Bool) → List Nat → List Nat → List Nat → WNode → Nat
  | [], rem, vsums, seen, .lf => evalTail tail vsums seen rem []
  | [], rem, vsums, seen, .lft tags => evalTail tail vsums seen rem tags
  | (u, v, ud, vd) :: rest, rem, vsums, seen, .br cs =>
    evalChildren tail u v ud vd rest rem vsums seen 0 cs
  | _, _, _, _, _ => 0

/-- Evaluate strictly increasing children `(x, ch)` of a trie node (with `prev < x`). -/
def evalChildren (tail : TreeTail) (u v : Nat) (ud vd : Bool)
    (rest : List (Nat × Nat × Bool × Bool)) (rem vsums seen : List Nat) (prev : Nat) :
    List (Nat × WNode) → Nat
  | [] => 0
  | (x, ch) :: more =>
    match Nat.blt prev x with
    | false => 0
    | true =>
      match removeOne x rem with
      | none => 0
      | some rem' =>
        let su := Nat.add (getAt u vsums) x
        let sv := Nat.add (getAt v vsums) x
        let vsums' := addAt v x (addAt u x vsums)
        let r :=
          match ud with
          | true =>
            match inList su seen with
            | true => 0
            | false =>
              match vd with
              | true =>
                match Nat.beq sv su with
                | true => 0
                | false =>
                  match inList sv seen with
                  | true => 0
                  | false => evalTrie tail rest rem' vsums' (sv :: su :: seen) ch
              | false => evalTrie tail rest rem' vsums' (su :: seen) ch
          | false =>
            match vd with
            | true =>
              match inList sv seen with
              | true => 0
              | false => evalTrie tail rest rem' vsums' (sv :: seen) ch
            | false => evalTrie tail rest rem' vsums' seen ch
        Nat.add r (evalChildren tail u v ud vd rest rem vsums seen x more)
end

/-- Evaluate a single root-edge branch `(x, ch)` when `plan.pre = (u, v, ud, vd) :: rest`.
When `enforceLt = true`, the children at depth 1 (edge 1) must have label strictly greater than `x`
(used for the `2×` edge-swap automorphism symmetry `f(e_0) < f(e_1)`). -/
def evalRootBranch (plan : TreePlan) (rem : List Nat) (enforceLt : Bool) (x : Nat) (ch : WNode) : Nat :=
  match plan.pre with
  | [] => 0
  | (u, v, ud, vd) :: rest =>
    match removeOne x rem with
    | none => 0
    | some rem' =>
      let vsums := List.replicate plan.nv 0
      let su := Nat.add (getAt u vsums) x
      let sv := Nat.add (getAt v vsums) x
      let vsums' := addAt v x (addAt u x vsums)
      let seen1 := match ud with | true => [su] | false => []
      let seen2 := match vd with | true => sv :: seen1 | false => seen1
      let ok0 :=
        match ud, vd with
        | true, true => match Nat.beq sv su with | true => false | false => true
        | _, _ => true
      match ok0 with
      | false => 0
      | true =>
        match enforceLt with
        | false => evalTrie plan.tail rest rem' vsums' seen2 ch
        | true =>
          match rest, ch with
          | (u1, v1, ud1, vd1) :: rest1, .br cs1 =>
            evalChildren plan.tail u1 v1 ud1 vd1 rest1 rem' vsums' seen2 x cs1
          | _, _ => 0

/-- Check strictly increasing root keys `prev < x` on `cs : List (Nat × WNode)`. -/
def strictRootKeys (prev : Nat) : List (Nat × WNode) → Bool
  | [] => true
  | (x, _) :: rest =>
    match Nat.blt prev x with
    | false => false
    | true => strictRootKeys x rest

/-- Sum `evalRootBranch` across all root branches `cs`. -/
def sumRootBranches (plan : TreePlan) (rem : List Nat) (enforceLt : Bool) :
    List (Nat × WNode) → Nat
  | [] => 0
  | (x, ch) :: rest =>
    Nat.add (evalRootBranch plan rem enforceLt x ch) (sumRootBranches plan rem enforceLt rest)

/-- Total certified antimagic count from a `TreePlan` and root branch list `cs`
(or directly `.lf` when `plan.pre = []`, e.g. stars `K_{1,m}`). -/
def evalPlan (plan : TreePlan) (m : Nat) (w : WNode) : Nat :=
  let rem := List.range' 1 m
  match plan.pre with
  | [] => evalTrie plan.tail [] rem (List.replicate plan.nv 0) [] w
  | _ :: _ =>
    match w with
    | .br cs =>
      match strictRootKeys 0 cs with
      | false => 0
      | true =>
        match plan.swapAut with
        | none => sumRootBranches plan rem false cs
        | some _ => Nat.mul 2 (sumRootBranches plan rem true cs)
    | _ => 0

/-- Helper lemma unfolding `evalPlan` on a root `.br cs` with `swapAut = none` without
unfolding `plan` or `cs` subtrees inside `sumRootBranches`. -/
theorem evalPlan_br_none (plan : TreePlan) (m : Nat) (cs : List (Nat × WNode))
    (hpre : plan.pre.isEmpty = false) (hsw : plan.swapAut.isNone = true)
    (hsk : strictRootKeys 0 cs = true) :
    evalPlan plan m (.br cs) = sumRootBranches plan (List.range' 1 m) false cs := by
  unfold evalPlan
  cases h1 : plan.pre with
  | nil => rw [h1] at hpre; cases hpre
  | cons _ _ =>
    dsimp only
    rw [hsk]
    cases h2 : plan.swapAut with
    | none => rfl
    | some _ => rw [h2] at hsw; cases hsw

/-- Helper lemma unfolding `evalPlan` on a root `.br cs` with `swapAut = some _` without
unfolding `plan` or `cs` subtrees inside `sumRootBranches`. -/
theorem evalPlan_br_some (plan : TreePlan) (m : Nat) (cs : List (Nat × WNode))
    (hpre : plan.pre.isEmpty = false) (hsw : plan.swapAut.isSome = true)
    (hsk : strictRootKeys 0 cs = true) :
    evalPlan plan m (.br cs) = Nat.mul 2 (sumRootBranches plan (List.range' 1 m) true cs) := by
  unfold evalPlan
  cases h1 : plan.pre with
  | nil => rw [h1] at hpre; cases hpre
  | cons _ _ =>
    dsimp only
    rw [hsk]
    cases h2 : plan.swapAut with
    | none => rw [h2] at hsw; cases hsw
    | some _ => rfl

/-! ## Pure-Kernel Structural Plan Validator (`checkPlan`) -/

def hasVertPair (es : List (Nat × Nat)) (w : Nat) : Bool :=
  es.any fun e => Nat.beq e.1 w || Nat.beq e.2 w

/-- Check that every step `(u, v, ud, vd)` in `pre` satisfies `u < v < nv` and any vertex
marked `done` never appears in any subsequent edge (`rest` or `tailEdges`). -/
def checkSteps (nv : Nat) (tailEdges : List (Nat × Nat)) : List (Nat × Nat × Bool × Bool) → Bool
  | [] => true
  | (u, v, ud, vd) :: rest =>
    let restEdges := (rest.map fun s => (s.1, s.2.1)) ++ tailEdges
    Nat.blt u v && Nat.blt v nv &&
    (!ud || !(hasVertPair restEdges u)) &&
    (!vd || !(hasVertPair restEdges v)) &&
    checkSteps nv tailEdges rest

/-- Vertices finalized during `pre`. -/
def preDoneVerts : List (Nat × Nat × Bool × Bool) → List Nat
  | [] => []
  | (u, v, ud, vd) :: rest =>
    (if ud then [u] else []) ++ (if vd then [v] else []) ++ preDoneVerts rest

/-- Zero-typeclass nodup check on `List Nat`. -/
def nodupNat : List Nat → Bool
  | [] => true
  | x :: xs =>
    match inList x xs with
    | true => false
    | false => nodupNat xs

/-- Check that `tail` is well-formed (`parents` pairwise distinct and `< nv`, `leaves`
pairwise distinct and `nv ≤ l < n`, non-empty cherries). -/
def checkTail (n nv : Nat) (tail : TreeTail) : Bool :=
  let ps := tail.parents
  let ls := tail.leaves
  nodupNat ps && nodupNat ls &&
  ps.all (fun p => Nat.blt p nv) &&
  ls.all (fun l => Nat.ble nv l && Nat.blt l n) &&
  match tail with
  | .cherry _ cs => Nat.blt 0 cs.length
  | .cherryPair _ cs1 _ cs2 => Nat.blt 0 cs1.length && Nat.blt 0 cs2.length
  | _ => true

/-- Zero-typeclass nodup check on `List (Nat × Nat)`. -/
def inPairList (e : Nat × Nat) : List (Nat × Nat) → Bool
  | [] => false
  | x :: xs =>
    match Nat.beq e.1 x.1 with
    | true =>
      match Nat.beq e.2 x.2 with
      | true => true
      | false => inPairList e xs
    | false => inPairList e xs

def nodupPairs : List (Nat × Nat) → Bool
  | [] => true
  | e :: es =>
    match inPairList e es with
    | true => false
    | false => nodupPairs es

/-- Check undirected edge membership in a pair list (zero-typeclass). -/
def hasPairRaw (es : List (Nat × Nat)) (a b : Nat) : Bool :=
  es.any fun e => (Nat.beq e.1 a && Nat.beq e.2 b) || (Nat.beq e.1 b && Nat.beq e.2 a)

/-- Check `perm` is a bijection `Fin n → Fin n` (zero-typeclass). -/
def isPermRaw (n : Nat) (perm : List Nat) : Bool :=
  Nat.beq perm.length n && nodupNat perm && perm.all (fun x => Nat.blt x n)

/-- Check `perm` is a graph isomorphism `es1 ≃g es2` (zero-typeclass). -/
def isIsoRaw (n : Nat) (es1 es2 : List (Nat × Nat)) (perm : List Nat) : Bool :=
  isPermRaw n perm &&
  (List.range n).all fun u =>
    (List.range n).all fun v =>
      match Nat.beq u v with
      | true => true
      | false =>
        (hasPairRaw es1 u v == hasPairRaw es2 (getAt u perm) (getAt v perm))

/-- Check `aut` is an involution automorphism of `es'` swapping `es'[0]` and `es'[1]`. -/
def isSwapAutRaw (n : Nat) (es' : List (Nat × Nat)) (aut : List Nat) : Bool :=
  isIsoRaw n es' es' aut &&
  (List.range n).all (fun u => Nat.beq (getAt (getAt u aut) aut) u) &&
  match es' with
  | (u0, v0) :: (u1, v1) :: _ =>
    let a0 := getAt u0 aut
    let b0 := getAt v0 aut
    ((Nat.beq a0 u1 && Nat.beq b0 v1) || (Nat.beq a0 v1 && Nat.beq b0 u1))
  | _ => false

/-- Check that `plan` is a structurally valid lower-bound certificate plan for `es` on `n` vertices. -/
def checkPlan (n : Nat) (es : List (Nat × Nat)) (plan : TreePlan) : Bool :=
  let es' := plan.allEdges
  let allV := preDoneVerts plan.pre ++ plan.tail.verts
  Nat.ble 1 n &&
  Nat.ble plan.nv n &&
  Nat.beq es'.length (n - 1) &&
  es'.all (fun e => Nat.blt e.1 e.2 && Nat.blt e.2 n) &&
  nodupPairs es' &&
  checkSteps plan.nv plan.tail.edges plan.pre &&
  checkTail n plan.nv plan.tail &&
  Nat.beq allV.length n &&
  nodupNat allV &&
  allV.all (fun v => Nat.blt v n) &&
  isIsoRaw n es es' plan.perm &&
  match plan.swapAut with
  | none => true
  | some aut => Nat.ble 2 plan.pre.length && isSwapAutRaw n es' aut

end HartsfieldAntimagic
