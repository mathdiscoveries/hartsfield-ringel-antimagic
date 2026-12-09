# `HartsfieldAntimagic` — Pure-Kernel Lean 4 Formalization of BSA Shell Lifting, Combinatorial Nullstellensatz Obstructions, and Regular-Graph Deletion

Pure-kernel Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) formalization of the original four library modules behind the companion paper (https://mathdiscoveries.org/results/hartsfield-ringel-antimagic). The root `README.md` describes the full library, including the census and family modules added later.

## Authorship & Review Status

This Lean 4 formalization was generated and mechanically verified by AI systems. No human mathematician has yet refereed the proof. The public theorems and lemmas of these four modules are among the 1,449 declarations explicitly listed in `HartsfieldAntimagic/Verify.lean`; they compile cleanly with zero warnings and depend solely on standard Lean 4 kernel axioms (`propext`, `Classical.choice`, `Quot.sound`) — with zero `sorry`, zero `admit`, zero custom `axiom`, zero `unsafe`/`opaque`/`implemented_by`/`extern`, and zero `native_decide` (`allow_native_decide: false`).

## Scope & Classical Literature Attribution

These modules formalize three groups of results (numbered below as in the module docstrings), building on and citing:
- **Hartsfield & Ringel (1990):** Antimagic graph labeling conjecture (`Pearls in Graph Theory`).
- **Rosa (1967):** Graceful ($\beta$-valuation) labelings and path/tree structure.
- **Alon (1999):** Combinatorial Nullstellensatz (used directly via Mathlib's `MvPolynomial.combinatorial_nullstellensatz_exists_eval_nonzero`).
- **Beck & Zaslavsky (2006):** Uniform label-shift invariance (`Inside-out polytopes`, *Adv. Math.* 205).
- **Kaplan, Lev, & Roditty (2009):** Modular $\mathbb{Z}_n$-antimagic trees without degree-$2$ vertices.
- **Liang, Wong, & Zhu (2014) and Lozano, Mora, Seara, & Tey (2022):** Antimagic trees with restricted degree-$2$ vertices and caterpillars.

**Exact scope note:**
- All core definitions (`IsBijectiveEdgeLabeling`, `vertexSum`, `IsAntimagicLabeling`, `IsAntimagic`, `IsModAntimagicLabeling`, `antimagicCount`, `IsBSALabeling`, `IsBSACore`) act directly on finite `SimpleGraph V` instances without proxy abstractions.
- **Prong 1 (`BSAShellLifting.lean`)** proves unconditionally for all infinite parameter values: Theorem 1.2 (Recursive Modular Shell Lifting from any BSA core `T_0` with arbitrary finite even-children pair grafting `IsEvenChildrenGrafting`, which forbids self-loops and reverse parent-child edges without requiring acyclicity; forest/tree structure requires an additional depth or acyclicity condition such as `IsEvenChildrenGrafting.isTree_of_depth`), Corollary 1.3 (Even-Order Zero-Mod Leaf Extension), Proposition 1.4 (Odd Paths `P_{2q+1}` are BSA cores for all `q ≥ 1`), Theorem 1.5 (Uniform Subdivided Stars `S(2^{2s+1})` are BSA cores for all `s ≥ 1`), Theorem 1.6 (Non-Uniform Palindromic Hole-Jump Stars `S(6k, 2, 2)` are BSA cores for all `k ≥ 1`), and `graftedHoleJump_odd_and_even_antimagic` proving that `{T_k}` (order `6k + 15`) is an antimagic tree and admits an antimagic one-leaf tree extension (order `6k + 16`), while `FamilyStructure.lean` identifies the explicit midpoint extension `T_k' = graftedHoleJumpExtTree k` (`graftedHoleJumpExtTree_isAntimagic`) and `MaxLeanSummary.lean` proves separation of both families from the prior-work tree classes (`graftedHoleJump_both_outside_all_classes`).
- **Prong 2 (`NullstellensatzObstructions.lean`)** proves unconditionally: Theorem 2.1 (sharp CN degree-gap barrier $\Gamma(n, m) = \binom{n}{2} - \binom{m}{2} \le 0 \iff m \ge n$ for $n \ge 2$, $\Gamma(T) = n - 1 > 0$ on trees, zero box-admissible CN monomials whenever $\Gamma > 0$, and alternating Pigeonhole vanishing on stars $K_{1,m}$ for all $m \ge 3$), Theorem 2.2 (unicyclic Vandermonde antisymmetrization $c_{\mathrm{box}}(G) = (-1)^{\binom{n}{2}} \sum_{\pi \in S_n} \operatorname{sgn}(\pi)\, c_\pi(G)$ and Alon CN certification `c_box ≠ 0 → IsAntimagic G`), Proposition 2.4 ($F(x_1, x_2, x_3) = (x_1 + x_2 + x_3)^3 - 36 x_1 x_2 x_3$ refuting sequential-avoidance CN without $\Delta_E$), Theorem 2.3(1) (parity-reversing automorphism vanishing for all $m = n$ graphs, instantiated for all even cycles $C_{2k}$ ($k \ge 2$) and `Banner` $= \mathrm{Tadpole}_{4,1}$), Theorem 2.3(2) (`Paw` factorization, matching-swap $x_1 \leftrightarrow x_4$ vanishing $c_{\mathrm{box}}(\mathrm{Paw}) = 0$, proof that every $\alpha \in \mathrm{Aut}(\mathrm{Paw})$ is sign-preserving, and nonzero raw staircase summand $c_{(0\,1)}(\mathrm{Paw}) = 4$), and Theorem 2.3(3) (pure-kernel exact box coefficients for all $8$ unicyclic graphs on $3 \le n \le 5$, together with nonzero-coefficient Alon CN antimagic certificates for the $5$ non-vanishing graphs `C_3`, `C_5`, `Tadpole_{3,2}`, `Bull`, and `Cricket`, while `C_4`, `Paw`, and `Banner` have vanishing box coefficient $0$).
- **Prong 3 (`RegularDeletion.lean`)** proves unconditionally: Theorem 3.1 ($A(G) = \sum_{e \in E(G)} A(G - e)$ for every finite $r$-regular graph with $m \ge 1$), edge-transitive multiplicity and normalized-density invariance ($A(G) = m \cdot A(G - e)$ and $A(G)/m! = A(G - e)/(m - 1)!$), infinite family laws $A(C_n) = n \cdot A(P_n)$ ($n \ge 3$), $A(K_n) = \binom{n}{2} \cdot A(K_n - e)$ ($n \ge 2$), and $A(K_{1,m}) = m!$ ($m \ge 2$, normalized density $1$), plus pure-kernel exact multiplicity certifications on `15` finite benchmark graphs (`P_3`, `C_3`, `P_4`, `C_4`, `K_{1,3}`, `Paw`, `P_5`, `C_5`, `K_{1,4}`, `Tadpole_{3,2}`, `Banner`, `K_4 - e`, `K_4`, `P_6`, `C_6`) certifying all three regimes of the `H3b` normalized-density trichotomy and the `H3c` `P_3 → P_4` plateau (`A(P_3) = A(P_4) = 2`). The exhaustive tree and small-graph censuses are proved in the `TreeCensus` and `SmallGraphCensus` modules described in the root `README.md`.

## Module Layout

| File | Lines | Public Decls | Contents |
|---|---:|---:|---|
| `HartsfieldAntimagic.lean` | 6 | — | Root module importing all 4 library submodules |
| `HartsfieldAntimagic/Basic.lean` | 503 | 33 | Core definitions (`EdgeLabeling`, `IsBijectiveEdgeLabeling`, `vertexSum`, `IsAntimagicLabeling`, `IsAntimagic`, `IsModAntimagicLabeling`, `antimagicCount`, `signedShell`, `signedInterval`, `IsBSALabeling`, `IsBSACore`), permutation equivalences, isomorphism invariance `antimagicCount_congr` |
| `HartsfieldAntimagic/BSAShellLifting.lean` | 2,204 | 69 | Even-children grafting, Theorem 1.2 (`bsa_modular_shell_lifting`, `bsa_grafted_isAntimagic`), Corollary 1.3 (`even_order_zero_mod_leaf_extension`), Proposition 1.4 (`path_isBSACore`), Theorem 1.5 (`subdivStar_isBSACore`), Theorem 1.6 (`holeJumpStar_isBSALabeling`, `holeJumpStar_isBSACore`), 2-level grafted odd/even families (`graftedHoleJump_odd_and_even_antimagic`) |
| `HartsfieldAntimagic/NullstellensatzObstructions.lean` | 2,318 | 143 | Combinatorial Nullstellensatz polynomial machinery, Theorem 2.1 (degree gap $\Gamma(n, m)$ and star Pigeonhole vanishing), Theorem 2.2 (Vandermonde antisymmetrization and Mathlib Alon CN certification), Proposition 2.4 (sequential-avoidance counterexample), Theorem 2.3 (sign-reversing automorphisms, all $C_{2k}$, `Banner`, `Paw` factorization/matching-swap/automorphism audit), pure-kernel sparse base-16 box-truncated polynomial engine and exact unicyclic audit table ($3 \le n \le 5$) |
| `HartsfieldAntimagic/RegularDeletion.lean` | 1,217 | 59 | Theorem 3.1 (`regular_zero_shift_equiv`, `regular_zero_shift_deletion`), edge-transitive & normalized-density corollaries, infinite $C_n$, $K_n$, and $K_{1,m}$ multiplicity/density laws, pure-kernel permutation counter `countAntimagicEdges`, and `15` exact finite multiplicity certificates + `H3b`/`H3c` witnesses |
| `HartsfieldAntimagic/Verify.lean` | 1,805 | — | Standalone `#check` and `#print axioms` listing for the 1,449 explicitly listed declarations (mostly public theorems and lemmas, plus selected definitions) across the full library; enforcing the permitted-axiom policy is performed by a separate receipt-validation step on its output |

## Headline Formalized Results

| Result (module numbering) | Main Lean 4 Declarations | Module |
|---|---|---|
| Core definitions, finiteness, and isomorphism invariance | `IsAntimagic`, `IsModAntimagicLabeling`, `antimagicCount`, `antimagicCount_le_factorial`, `antimagicCount_congr`, `IsBSACore` | `Basic` |
| Theorem 1.2 — Recursive Modular Shell Lifting from any BSA core | `bsa_modular_shell_lifting`, `bsa_grafted_isAntimagic`, `bsa_core_isModAntimagic`, `bsa_core_isAntimagic` | `BSAShellLifting` |
| Corollary 1.3 — Even-Order Zero-Mod Leaf Extension | `leafExtendGraph_isTree`, `even_order_zero_mod_leaf_extension` | `BSAShellLifting` |
| Proposition 1.4 — Odd Paths $P_{2q+1}$ are BSA cores ($q \ge 1$) | `pathGraph_isTree`, `path_isBSALabeling`, `path_isBSACore`, `path_isAntimagic` | `BSAShellLifting` |
| Theorem 1.5 — Uniform Subdivided Stars $S(2^{2s+1})$ are BSA cores ($s \ge 1$) | `subdivStar_isTree`, `subdivStar_isBSALabeling`, `subdivStar_isBSACore`, `subdivStar_isAntimagic` | `BSAShellLifting` |
| Theorem 1.6 — Non-Uniform Hole-Jump Stars $S(6k, 2, 2)$ are BSA cores ($k \ge 1$) | `holeJumpStar_isTree`, `holeJumpStar_isBSALabeling`, `holeJumpStar_isBSACore`, `holeJumpStar_isAntimagic` | `BSAShellLifting` |
| 2-level grafted odd (`6k + 15`) and existential even (`6k + 16`) tree families (explicit `T_k'` in `FamilyStructure.lean`: `graftedHoleJumpExtTree_isAntimagic`) | `graftedHoleJumpTree`, `graftedHoleJump_odd_and_even_antimagic` | `BSAShellLifting` |
| Theorem 2.1 — Sharp CN degree gap $\Gamma(n, m) = \binom{n}{2} - \binom{m}{2}$ & star Pigeonhole vanishing | `hefetzDegreeGap_le_zero_iff`, `hefetzDegreeGap_eq_zero_iff`, `hefetzDegreeGap_isTree`, `no_box_monomial_of_degreeGap_pos`, `eval_ones_starReducedPoly`, `edgeVandermonde_mul_starReducedPoly`, `star_alternating_pigeonhole_vanishing` | `NullstellensatzObstructions` |
| Theorem 2.2 — Unicyclic Vandermonde antisymmetrization & Alon CN certification | `vandermonde_antisymmetrization`, `isAntimagic_of_hefetzBoxCoeff_ne_zero` | `NullstellensatzObstructions` |
| Proposition 2.4 — Sequential-avoidance CN counterexample $F(x_1, x_2, x_3)$ | `seqAvoidCounterexample_isHomogeneous`, `seqAvoidCounterexample_rawStaircaseCoeff`, `seqAvoidCounterexample_eval_perm`, `seqAvoidCounterexample_hefetzBoxCoeff` | `NullstellensatzObstructions` |
| Theorem 2.3(1) — Parity-reversing automorphism vanishing (general, all $C_{2k}$, `Banner`) | `hefetzBoxCoeff_eq_zero_of_signReversingAut`, `evenCycle_hefetzBoxCoeff_eq_zero`, `banner_hefetzBoxCoeff_eq_zero` | `NullstellensatzObstructions` |
| Theorem 2.3(2) — `Paw` factorization, matching-swap vanishing, automorphism audit, raw summand `+4` | `paw_vertexDiffPoly_factorization`, `paw_matchingSwap_invariant`, `paw_hefetzBoxCoeff_eq_zero`, `paw_all_aut_sign_preserving`, `paw_rawStaircaseCoeff_swap01` | `NullstellensatzObstructions` |
| Theorem 2.3(3) — Exact unicyclic box coefficients ($8$ graphs, $3 \le n \le 5$) & Alon CN certificates ($5$ non-vanishing) | `c3_hefetzBoxCoeff` (`-6`), `c4_hefetzBoxCoeff` (`0`), `paw_hefetzBoxCoeff_eq_zero` (`0`), `banner_hefetzBoxCoeff_eq_zero` (`0`), `c5_hefetzBoxCoeff` (`-980`), `tadpole32_hefetzBoxCoeff` (`-400`), `bull_hefetzBoxCoeff` (`180`), `cricket_hefetzBoxCoeff` (`40`), `*_isAntimagic_via_CN` (5 non-vanishing) | `NullstellensatzObstructions` |
| Theorem 3.1 — Regular-Graph Zero-Shift Deletion & edge-transitive density invariance | `regular_zero_shift_equiv`, `regular_zero_shift_deletion`, `regular_zero_shift_deletion_finset`, `regular_edgeTransitive_deletion`, `regular_edgeTransitive_density` | `RegularDeletion` |
| Infinite family laws for $C_n$ ($n \ge 3$), $K_n$ ($n \ge 2$), and $K_{1,m}$ ($m \ge 2$) | `antimagicCount_cycleGraph`, `normalizedAntimagicDensity_cycleGraph`, `antimagicCount_completeGraph`, `normalizedAntimagicDensity_completeGraph`, `antimagicCount_starGraph`, `normalizedAntimagicDensity_starGraph` | `RegularDeletion` |
| Exact pure-kernel finite multiplicities & `H3b`/`H3c` witnesses | `antimagicCount_graphOfEdges_eq`, `antimagicCount_pathGraph_3` (`2`), `antimagicCount_cycleGraph_3` (`6`), `antimagicCount_pathGraph_4` (`2`), `antimagicCount_cycleGraph_4` (`8`), `antimagicCount_starGraph_3` (`6`), `antimagicCount_pawGraph` (`8`), `antimagicCount_pathGraph_5` (`6`), `antimagicCount_cycleGraph_5` (`30`), `antimagicCount_starGraph_4` (`24`), `antimagicCount_tadpole32Graph` (`30`), `antimagicCount_bannerGraph` (`48`), `antimagicCount_K4_minus_e` (`40`), `antimagicCount_K4` (`240`), `antimagicCount_pathGraph_6` (`16`), `antimagicCount_cycleGraph_6` (`96`), `normalizedDensity_trichotomy_witnesses` | `RegularDeletion` |

## Verification

Run from `lean/`:

```bash
lake build HartsfieldAntimagic
lake env lean HartsfieldAntimagic/Verify.lean
```

The axiom receipt for this audit is `HartsfieldAntimagic/receipt.json` (`allow_native_decide: false`); the full-library audit is `HartsfieldAntimagic/VerifyDraft2.lean`.
