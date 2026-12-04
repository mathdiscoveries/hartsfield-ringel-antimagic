# A Deletion Identity for Antimagic Labelings of Regular Graphs, Counts for Small Trees, and a Lean Check of Trees Grafted on S(6k, 2, 2)

Complete pure-kernel Lean 4 (`v4.35.0` + Mathlib) formalization packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes ([ORCID](https://orcid.org/0000-0001-6221-9014))
- **Companion page:** https://mathdiscoveries.org/results/hartsfield-ringel-antimagic
- **Repository:** https://github.com/mathdiscoveries/hartsfield-ringel-antimagic
- **License:** Apache-2.0

## Scope and Coverage

- **Main results:** 3 of 3 in pure-kernel Lean 4 (100%), 6 of 6 abstract claims (100%), and 24 of 24 numbered paper statements (100%), with 1,420 axiom-audited public declarations in `HartsfieldAntimagic/VerifyDraft2.lean` across 34 Lean modules (zero `sorry`, zero `native_decide`, standard axioms `propext`, `Classical.choice`, and `Quot.sound` only).
- **Compared headline theorems (`Challenge.lean` / `Solution.lean`, 25 statements):**
  1. Regular-graph deletion identity `A(G) = sum_e A(G - e)` (`regular_zero_shift_deletion`), edge-transitive corollary (`regular_edgeTransitive_deletion`), `A(C_n) = n A(P_n)` (`antimagicCount_cycleGraph`), `A(K_n) = C(n, 2) A(K_n - e_0)` (`antimagicCount_completeGraph`), and `A(K_{1,m}) = m!` (`antimagicCount_starGraph`).
  2. Complete small-tree extremal classification on `4 <= n <= 10` vertices (`prop_census_a_path_unique_min`, `star_unique_all_antimagic_le_10`, `prop_census_extremal_trees`): `P_n` uniquely minimizes `A(T)` (via leaf-peeling completeness of all 199 canonical trees and pruned witness-trie certificates for all 191 non-path trees) and `K_{1, n-1}` uniquely attains `(n - 1)!`.
  3. Exact path counts `A(P_4)..A(P_10)` (`prop_small_a_path_counts`) and `IsAntimagic G /\ 2 <= A(G)` for every finite connected graph on `3 <= n <= 6` vertices (`prop_small_b_connected_le_6`, `prop_small_paths_and_graphs`).
  4. Super edge-graceful (BSA) grafting and infinite families (`bsa_grafted_isAntimagic`, `even_order_zero_mod_leaf_extension`, `path_isBSACore`, `subdivStar_isBSACore`, `holeJumpStar_isBSACore`, `graftedHoleJump_odd_and_even_antimagic`, `graftedHoleJumpExtTree_isAntimagic`), exact structural invariants (`graftedHoleJump_invariants_all`), and exclusion of `T_k` and `T_k'` from all 10 listed prior antimagic tree classes (`graftedHoleJump_outside_all_classes_all`).
  5. Combinatorial Nullstellensatz degree-gap and box-coefficient theorems (`hefetzDegreeGap_le_zero_iff`, `no_box_monomial_of_degreeGap_pos`, `hefetzDegreeGap_isTree`, `isAntimagic_of_hefetzBoxCoeff_ne_zero`, `evenCycle_hefetzBoxCoeff_eq_zero`).
- **Open:** The general Hartsfield–Ringel antimagic conjecture (even for all trees) remains open.

## Build and Verification

```bash
lake build
lake env lean HartsfieldAntimagic/VerifyDraft2.lean
```

## Prior Work and Antecedents

- **John Mitchem and Andrew Simoson**, *"On edge-graceful and super-edge-graceful graphs"* (`https://mathscinet.ams.org/mathscinet-getitem?mr=1282552`) — Read in full. Introduces super edge-graceful labelings, pair grafting, and path/regular-spider cores.
- **Jonathan Keene and Andrew Simoson**, *"Balanced strands for asymmetric, edge-graceful spiders"* (`https://mathscinet.ams.org/mathscinet-getitem?mr=1387886`) — Read in full. Establishes edge-gracefulness of odd-order three-legged spiders via super edge-graceful labelings.
- **Antolin Lozano, Merce Mora, Carlos Seara, and Joaquin Tey**, *"Trees whose even-degree vertices induce a path are antimagic"* (`https://arxiv.org/abs/1905.06595`) — Read in full (arXiv:1905.06595). Zero-sum mod (m+1) tree labeling class excluded for T_k and T_k'.
- **Gil Kaplan, Arieh Lev, and Yehuda Roditty**, *"On zero-sum partitions and anti-magic trees"* (`https://mathscinet.ams.org/mathscinet-getitem?mr=2510327`) — Cited in BSAShellLifting.lean for odd-to-even leaf-extension context on zero-sum partitions.
- **Yu-Chang Liang, Tsai-Lien Wong, and Xuding Zhu**, *"Anti-magic labeling of trees"* (`https://mathscinet.ams.org/mathscinet-getitem?mr=3229119`) — Cited in BSAShellLifting.lean and excluded as a prior antimagic tree class for T_k and T_k'.
- **Dan Hefetz**, *"Anti-magic graphs via the combinatorial Nullstellensatz"* (`https://mathscinet.ams.org/mathscinet-getitem?mr=2174979`) — Cited in NullstellensatzObstructions.lean for the Combinatorial Nullstellensatz box-coefficient criterion (docstring cites Theorem 2.1 [to check]; primary PDF unread).
- **Matthias Beck and Thomas Zaslavsky**, *"Inside-out polytopes"* (`https://doi.org/10.1016/j.aim.2005.07.006`) — Cited in RegularDeletion.lean for geometric context on antimagic labeling counts.

## Provenance and Review Status

AI research agents built and directed by Tyler B. Hughes generated and checked this work. No human mathematician has yet refereed the proof.
