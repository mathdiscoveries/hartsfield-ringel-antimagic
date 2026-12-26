"""Hermetic pure-Python exact integer computation and verification script for the companion preprint."""

from __future__ import annotations

from collections import Counter
import itertools
from math import factorial

from ouropen_emit import Emitter


def check_box1() -> tuple[int, int, int]:
    """Execute the Section 1 Concept-in-Action code verbatim."""
    q, M = 5, 21            # T_1: core S(6,2,2), r = 5 pairs
    E = [(i, i + 1, x) for i, x in enumerate([4, -1, 2, -2, 1, -4])]
    E += [(0, 7, -3), (7, 8, 5), (0, 9, 3), (9, 10, -5)]
    for i, p in enumerate([6, 11, 12, 8, 10], 1):
        E += [(p, 9 + 2 * i, q + i), (p, 10 + 2 * i, M - q - i)]
    f = [(u, v, x % M) for u, v, x in E]   # the lifted labels
    s = [sum(x for u, v, x in f if w in (u, v)) for w in range(M)]
    assert sorted(x for u, v, x in f) == list(range(1, M))
    assert sorted(x % M for x in s) == list(range(M))
    assert s[3] % M == 0
    return len(s), len(f), s[3]


def sums_of(n: int, edges: list[tuple[int, int]], labels: list[int]) -> list[int]:
    out = [0] * n
    for (u, v), f in zip(edges, labels):
        out[u] += f
        out[v] += f
    return out


def degrees(n: int, edges: list[tuple[int, int]]) -> list[int]:
    out = [0] * n
    for u, v in edges:
        out[u] += 1
        out[v] += 1
    return out


def is_tree(n: int, edges: list[tuple[int, int]]) -> bool:
    if len(edges) != n - 1:
        return False
    adj: list[list[int]] = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    seen, stack = {0}, [0]
    while stack:
        x = stack.pop()
        for y in adj[x]:
            if y not in seen:
                seen.add(y)
                stack.append(y)
    return len(seen) == n


def components(vertices, edges: list[tuple[int, int]]) -> list[list[int]]:
    vs = set(vertices)
    adj: dict[int, list[int]] = {x: [] for x in vs}
    for u, v in edges:
        if u in vs and v in vs:
            adj[u].append(v)
            adj[v].append(u)
    seen: set[int] = set()
    out: list[list[int]] = []
    for x in sorted(vs):
        if x in seen:
            continue
        comp, stack = [], [x]
        seen.add(x)
        while stack:
            y = stack.pop()
            comp.append(y)
            for z in adj[y]:
                if z not in seen:
                    seen.add(z)
                    stack.append(z)
        out.append(sorted(comp))
    return out


def path_core(t: int) -> tuple[int, list[tuple[int, int]], list[int]]:
    z = [(t + 1 - (j + 2) // 2) if j % 2 == 0 else -((j + 1) // 2) for j in range(t)]
    labels = z + [-x for x in reversed(z)]
    edges = [(i, i + 1) for i in range(2 * t)]
    return 2 * t + 1, edges, labels


def star_core(s: int) -> tuple[int, list[tuple[int, int]], list[int]]:
    q = 2 * s + 1
    edges: list[tuple[int, int]] = []
    labels: list[int] = []
    for j in range(2 * s + 1):
        if j == 0:
            a, b = q, -q
        elif j % 2 == 1:
            i = (j + 1) // 2
            a, b = -(q - 2 * i), 2 * i
        else:
            i = j // 2
            a, b = q - 2 * i, -2 * i
        edges += [(0, 1 + 2 * j), (1 + 2 * j, 2 + 2 * j)]
        labels += [a, b]
    return 2 * q + 1, edges, labels


def hole_jump_core(k: int) -> tuple[int, list[tuple[int, int]], list[int]]:
    q = 3 * k + 2
    mu = [r for r in range(1, 3 * k + 2) if r != 2 * k + 1]
    z = [mu[-1 - j // 2] if j % 2 == 0 else -mu[j // 2] for j in range(3 * k)]
    leg0 = z + [-x for x in reversed(z)]
    edges = [(j, j + 1) for j in range(6 * k)]
    labels = list(leg0)
    edges += [(0, 6 * k + 1), (6 * k + 1, 6 * k + 2)]
    labels += [-(2 * k + 1), q]
    edges += [(0, 6 * k + 3), (6 * k + 3, 6 * k + 4)]
    labels += [2 * k + 1, -q]
    return 6 * k + 5, edges, labels


def is_bsa(n: int, edges: list[tuple[int, int]], labels: list[int]) -> bool:
    q = len(edges) // 2
    if len(edges) != 2 * q or n != 2 * q + 1 or not is_tree(n, edges):
        return False
    shell = [x for x in range(-q, q + 1) if x != 0]
    return (
        sorted(labels) == shell
        and sorted(sums_of(n, edges, labels)) == list(range(-q, q + 1))
    )


def grafted(k: int):
    n0, core, psi = hole_jump_core(k)
    nxt = n0
    a, b = nxt, nxt + 1
    pairs = [
        (6 * k, a, b),
        (a, nxt + 2, nxt + 3),
        (b, nxt + 4, nxt + 5),
        (6 * k + 2, nxt + 6, nxt + 7),
        (6 * k + 4, nxt + 8, nxt + 9),
    ]
    n = n0 + 10
    edges = list(core)
    for p, c1, c2 in pairs:
        edges += [(p, c1), (p, c2)]
    return n, edges, core, psi, pairs


def lift(k: int):
    n, edges, _core, psi, pairs = grafted(k)
    q, r = 3 * k + 2, len(pairs)
    big = 2 * q + 2 * r + 1
    lab = [x if x > 0 else big + x for x in psi]
    for i, _ in enumerate(pairs, start=1):
        lab += [q + i, big - q - i]
    return n, edges, lab, big


def max_dist_path(n: int, edges: list[tuple[int, int]], targets: list[int]) -> bool:
    adj: list[list[int]] = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)

    def path(a: int, b: int) -> set[int]:
        prev: dict[int, int | None] = {a: None}
        stack = [a]
        while stack:
            x = stack.pop()
            for y in adj[x]:
                if y not in prev:
                    prev[y] = x
                    stack.append(y)
        out: list[int] = []
        cur: int | None = b
        while cur is not None:
            out.append(cur)
            cur = prev[cur]
        return set(out)

    t = sorted(targets)
    return any(set(t) <= path(a, b) for a in t for b in t)


def diameter(n: int, edges: list[tuple[int, int]]) -> int:
    adj: list[list[int]] = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)

    def far(a: int) -> tuple[int, int]:
        dist = {a: 0}
        todo = [a]
        for x in todo:
            for y in adj[x]:
                if y not in dist:
                    dist[y] = dist[x] + 1
                    todo.append(y)
        b = max(dist, key=lambda v: dist[v])
        return b, dist[b]

    return far(far(0)[0])[1]


def invariants(n: int, edges: list[tuple[int, int]]) -> dict:
    deg = degrees(n, edges)
    v2 = [v for v in range(n) if deg[v] == 2]
    even = [v for v in range(n) if deg[v] % 2 == 0]
    big = [v for v in range(n) if deg[v] >= 3]
    leaves = {v for v in range(n) if deg[v] == 1}
    adj: list[set[int]] = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    return {
        "order": n,
        "max_deg": max(deg),
        "deg2": len(v2),
        "even_comps": sorted(len(c) for c in components(even, edges)),
        "deg3": len(big),
        "leaves": len(leaves),
        "adj_deg2": any(deg[u] == 2 and deg[v] == 2 for u, v in edges),
        "adj_deg3": any(deg[u] >= 3 and deg[v] >= 3 for u, v in edges),
        "c_no_leaf": deg[0] == 3 and not (adj[0] & leaves),
        "branch_on_path": max_dist_path(n, edges, big),
        "diameter": diameter(n, edges),
    }


def poly_mul_linear(
    poly: dict[tuple[int, ...], int], coeffs: list[int], cap: int
) -> dict[tuple[int, ...], int]:
    out: dict[tuple[int, ...], int] = {}
    for mono, c in poly.items():
        for i, a in enumerate(coeffs):
            if a == 0 or mono[i] == cap:
                continue
            m2 = mono[:i] + (mono[i] + 1,) + mono[i + 1 :]
            out[m2] = out.get(m2, 0) + c * a
    return {k: v for k, v in out.items() if v}


def box_coefficient(n: int, edges: list[tuple[int, int]]) -> int:
    m = len(edges)
    poly: dict[tuple[int, ...], int] = {(0,) * m: 1}
    for i in range(m):
        for j in range(i + 1, m):
            lin = [0] * m
            lin[j], lin[i] = 1, -1
            poly = poly_mul_linear(poly, lin, m - 1)
    for u in range(n):
        for v in range(u + 1, n):
            lin = [0] * m
            for t, (a, b) in enumerate(edges):
                lin[t] += (v in (a, b)) - (u in (a, b))
            poly = poly_mul_linear(poly, lin, m - 1)
    return poly.get((m - 1,) * m, 0)


def edge_automorphisms(n: int, edges: list[tuple[int, int]]) -> list[tuple[int, ...]]:
    """Compute distinct edge-index permutations induced by Aut(G) via backtracking."""
    m = len(edges)
    adj: list[set[int]] = [set() for _ in range(n)]
    edge_idx: dict[tuple[int, int], int] = {}
    for idx, (u, v) in enumerate(edges):
        a, b = (u, v) if u < v else (v, u)
        adj[a].add(b)
        adj[b].add(a)
        edge_idx[(a, b)] = idx

    # Iterative color refinement (1-WL) to prune vertex automorphism search
    colors = [len(adj[v]) for v in range(n)]
    for _ in range(n):
        sigs = [(colors[v], tuple(sorted(colors[w] for w in adj[v]))) for v in range(n)]
        uniq = {s: i for i, s in enumerate(sorted(set(sigs)))}
        new_c = [uniq[s] for s in sigs]
        if new_c == colors:
            break
        colors = new_c

    by_color: dict[int, list[int]] = {}
    for v, c in enumerate(colors):
        by_color.setdefault(c, []).append(v)

    order = sorted(range(n), key=lambda v: (len(by_color[colors[v]]), -len(adj[v]), v))
    pos = {v: i for i, v in enumerate(order)}
    prev_adj = [[w for w in adj[v] if pos[w] < pos[v]] for v in range(n)]

    mapping = [-1] * n
    used = [False] * n
    aut_e_set: set[tuple[int, ...]] = set()

    def search(k: int) -> None:
        if k == n:
            perm = []
            for u, v in edges:
                a, b = mapping[u], mapping[v]
                if a > b:
                    a, b = b, a
                perm.append(edge_idx[(a, b)])
            aut_e_set.add(tuple(perm))
            return
        v = order[k]
        p_nbrs = prev_adj[v]
        for cand in by_color[colors[v]]:
            if used[cand]:
                continue
            cand_adj = adj[cand]
            ok = True
            for w in p_nbrs:
                if mapping[w] not in cand_adj:
                    ok = False
                    break
            if not ok:
                continue
            mapping[v] = cand
            used[cand] = True
            search(k + 1)
            used[cand] = False
            mapping[v] = -1

    search(0)
    return sorted(aut_e_set)


def count_antimagic_naive(n: int, edges: list[tuple[int, int]]) -> int:
    """Direct brute-force enumeration over all m! bijections (for cross-check)."""
    m = len(edges)
    if m == 0:
        return 1 if n <= 1 else 0
    total = 0
    for perm in itertools.permutations(range(1, m + 1)):
        sums = [0] * n
        for (u, v), f in zip(edges, perm):
            sums[u] += f
            sums[v] += f
        if len(set(sums)) == n:
            total += 1
    return total


def count_antimagic(n: int, edges: list[tuple[int, int]]) -> int:
    """Exact count of antimagic labelings via Aut_E(G) stabilizer chain + DFS."""
    m = len(edges)
    if m == 0:
        return 1 if n <= 1 else 0
    deg = degrees(n, edges)
    isolated = sum(1 for d in deg if d == 0)
    if isolated >= 2:
        return 0
    if m == 1:
        return 0

    # Build a stabilizer chain on edge indices: because Aut_E(G) acts freely on
    # bijective edge labelings, constraining e_base < e_other for each orbit
    # divides every orbit by exactly |orbit|.
    group = edge_automorphisms(n, edges)
    mult = 1
    # must_gt[e] = list of already-placed edges whose label must be strictly smaller than label[e]
    # To respect DFS placement order, build the DFS edge order FIRST, then choose
    # the earliest-placed edge in each nontrivial orbit as the orbit minimum!
    rem_deg = list(deg)
    used_edge = [False] * m
    edge_order: list[int] = []
    finish_at: list[tuple[int, ...]] = []
    while len(edge_order) < m:
        # Pick vertex with minimum positive remaining degree
        v = min((x for x in range(n) if rem_deg[x] > 0), key=lambda x: rem_deg[x])
        for idx, (a, b) in enumerate(edges):
            if not used_edge[idx] and (a == v or b == v):
                used_edge[idx] = True
                rem_deg[a] -= 1
                rem_deg[b] -= 1
                fin = []
                if rem_deg[a] == 0:
                    fin.append(a)
                if rem_deg[b] == 0:
                    fin.append(b)
                edge_order.append(idx)
                finish_at.append(tuple(fin))

    rank = {e_idx: step for step, e_idx in enumerate(edge_order)}
    lower_bound_step: list[list[int]] = [[] for _ in range(m)]
    while len(group) > 1:
        # Pick the earliest edge in edge_order with a nontrivial orbit under current group
        chosen_e = -1
        chosen_orb: set[int] = set()
        for e_idx in edge_order:
            orb = {p[e_idx] for p in group}
            if len(orb) > 1:
                chosen_e = e_idx
                chosen_orb = orb
                break
        if chosen_e < 0:
            break
        mult *= len(chosen_orb)
        s_min = rank[chosen_e]
        for other_e in chosen_orb:
            if other_e != chosen_e:
                lower_bound_step[rank[other_e]].append(s_min)
        group = [p for p in group if p[chosen_e] == chosen_e]

    ordered_uv = [edges[e_idx] for e_idx in edge_order]
    placed_val = [0] * m
    sums = [0] * n
    used_sums = {0} if isolated == 1 else set()
    used_lab = [False] * (m + 1)

    def dfs(step: int) -> int:
        if step == m:
            return 1
        u, v = ordered_uv[step]
        fin = finish_at[step]
        lb = 1
        for prev_s in lower_bound_step[step]:
            pv = placed_val[prev_s] + 1
            if pv > lb:
                lb = pv
        total = 0
        n_fin = len(fin)
        if n_fin == 0:
            for lab in range(lb, m + 1):
                if used_lab[lab]:
                    continue
                used_lab[lab] = True
                placed_val[step] = lab
                sums[u] += lab
                sums[v] += lab
                total += dfs(step + 1)
                sums[u] -= lab
                sums[v] -= lab
                used_lab[lab] = False
        elif n_fin == 1:
            f0 = fin[0]
            for lab in range(lb, m + 1):
                if used_lab[lab]:
                    continue
                sums[u] += lab
                sums[v] += lab
                s0 = sums[f0]
                if s0 not in used_sums:
                    used_lab[lab] = True
                    placed_val[step] = lab
                    used_sums.add(s0)
                    total += dfs(step + 1)
                    used_sums.remove(s0)
                    used_lab[lab] = False
                sums[u] -= lab
                sums[v] -= lab
        else:
            f0, f1 = fin
            for lab in range(lb, m + 1):
                if used_lab[lab]:
                    continue
                sums[u] += lab
                sums[v] += lab
                s0, s1 = sums[f0], sums[f1]
                if s0 != s1 and s0 not in used_sums and s1 not in used_sums:
                    used_lab[lab] = True
                    placed_val[step] = lab
                    used_sums.add(s0)
                    used_sums.add(s1)
                    total += dfs(step + 1)
                    used_sums.remove(s0)
                    used_sums.remove(s1)
                    used_lab[lab] = False
                sums[u] -= lab
                sums[v] -= lab
        return total

    return dfs(0) * mult


def canon_tree(n: int, edges: list[tuple[int, int]]) -> str:
    adj: list[list[int]] = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    deg = [len(a) for a in adj]
    layer = [v for v in range(n) if deg[v] <= 1]
    left, removed = n, set()
    while left > 2:
        left -= len(layer)
        nxt = []
        for v in layer:
            removed.add(v)
            for w in adj[v]:
                if w not in removed:
                    deg[w] -= 1
                    if deg[w] == 1:
                        nxt.append(w)
        layer = nxt
    centres = [v for v in range(n) if v not in removed]

    def enc(v: int, p: int | None) -> str:
        return "(" + "".join(sorted(enc(w, v) for w in adj[v] if w != p)) + ")"

    return min(enc(c, None) for c in centres)


def all_trees(n: int) -> list[list[tuple[int, int]]]:
    if n == 1:
        return [[]]
    seen: set[str] = set()
    out: list[list[tuple[int, int]]] = []
    for t in all_trees(n - 1):
        for v in range(n - 1):
            e = t + [(v, n - 1)]
            c = canon_tree(n, e)
            if c not in seen:
                seen.add(c)
                out.append(e)
    return out


def all_connected(n: int) -> list[list[tuple[int, int]]]:
    """One edge list per isomorphism class of connected simple graphs on n vertices."""
    pairs = list(itertools.combinations(range(n), 2))
    num_pairs = len(pairs)
    index = {p: i for i, p in enumerate(pairs)}
    # Group vertices by degree sequence to canonicalize rapidly in pure Python
    seen_by_deg: dict[tuple[int, ...], set[int]] = {}
    out: list[list[tuple[int, int]]] = []
    perms_n = list(itertools.permutations(range(n)))
    edge_maps = [
        [1 << index[(p[a], p[b]) if p[a] < p[b] else (p[b], p[a])] for a, b in pairs]
        for p in perms_n
    ]

    for mask in range(1, 1 << num_pairs):
        # Quick degree + connectivity check
        deg = [0] * n
        adj_mask = [0] * n
        e_indices: list[int] = []
        tmp = mask
        while tmp:
            lsb = tmp & -tmp
            i = lsb.bit_length() - 1
            e_indices.append(i)
            a, b = pairs[i]
            deg[a] += 1
            deg[b] += 1
            adj_mask[a] |= 1 << b
            adj_mask[b] |= 1 << a
            tmp ^= lsb
        if 0 in deg:
            continue
        # BFS connectivity via bitmasks
        visited = 1
        frontier = 1
        while frontier:
            nxt = 0
            f = frontier
            while f:
                lsb = f & -f
                nxt |= adj_mask[lsb.bit_length() - 1]
                f ^= lsb
            frontier = nxt & ~visited
            visited |= frontier
        if visited != (1 << n) - 1:
            continue

        dsig = tuple(sorted(deg))
        bucket = seen_by_deg.setdefault(dsig, set())
        if mask in bucket:
            continue
        # Compute orbit minimum and mark all relabelings in bucket
        min_m = mask
        orbit = []
        for emap in edge_maps:
            nm = 0
            for idx in e_indices:
                nm |= emap[idx]
            orbit.append(nm)
            if nm < min_m:
                min_m = nm
        bucket.update(orbit)
        out.append([pairs[i] for i in e_indices])
    return out


def find_antimagic(n: int, edges: list[tuple[int, int]]) -> list[int] | None:
    """Find one antimagic labeling via vertex-completion backtracking DFS."""
    m = len(edges)
    rem_deg = degrees(n, edges)
    used_edge = [False] * m
    edge_order: list[int] = []
    finish_at: list[tuple[int, ...]] = []
    while len(edge_order) < m:
        v = min((x for x in range(n) if rem_deg[x] > 0), key=lambda x: rem_deg[x])
        for idx, (a, b) in enumerate(edges):
            if not used_edge[idx] and (a == v or b == v):
                used_edge[idx] = True
                rem_deg[a] -= 1
                rem_deg[b] -= 1
                fin = []
                if rem_deg[a] == 0:
                    fin.append(a)
                if rem_deg[b] == 0:
                    fin.append(b)
                edge_order.append(idx)
                finish_at.append(tuple(fin))

    ordered_uv = [edges[e_idx] for e_idx in edge_order]
    sums = [0] * n
    used_sums: set[int] = set()
    used_lab = [False] * (m + 1)
    chosen = [0] * m

    def dfs(step: int) -> bool:
        if step == m:
            return True
        u, v = ordered_uv[step]
        fin = finish_at[step]
        for lab in range(1, m + 1):
            if used_lab[lab]:
                continue
            sums[u] += lab
            sums[v] += lab
            ok = True
            added = []
            for fv in fin:
                sf = sums[fv]
                if sf in used_sums or sf in added:
                    ok = False
                    break
                added.append(sf)
            if ok:
                for sf in added:
                    used_sums.add(sf)
                used_lab[lab] = True
                chosen[step] = lab
                if dfs(step + 1):
                    return True
                used_lab[lab] = False
                for sf in added:
                    used_sums.remove(sf)
            sums[u] -= lab
            sums[v] -= lab
        return False

    if not dfs(0):
        return None
    ans = [0] * m
    for step, e_idx in enumerate(edge_order):
        ans[e_idx] = chosen[step]
    return ans


def find_bsa_labeling(n: int, edges: list[tuple[int, int]]) -> list[int] | None:
    """Find a super edge-graceful (BSA) labeling of an odd-order tree via DFS."""
    m = len(edges)
    q = m // 2
    shell = [x for x in range(-q, q + 1) if x != 0]
    rem_deg = degrees(n, edges)
    used_edge = [False] * m
    edge_order: list[int] = []
    finish_at: list[tuple[int, ...]] = []
    while len(edge_order) < m:
        v = min((x for x in range(n) if rem_deg[x] > 0), key=lambda x: rem_deg[x])
        for idx, (a, b) in enumerate(edges):
            if not used_edge[idx] and (a == v or b == v):
                used_edge[idx] = True
                rem_deg[a] -= 1
                rem_deg[b] -= 1
                fin = []
                if rem_deg[a] == 0:
                    fin.append(a)
                if rem_deg[b] == 0:
                    fin.append(b)
                edge_order.append(idx)
                finish_at.append(tuple(fin))

    ordered_uv = [edges[e_idx] for e_idx in edge_order]
    sums = [0] * n
    used_sums: set[int] = set()
    used_lab: set[int] = set()
    chosen = [0] * m

    def dfs(step: int) -> bool:
        if step == m:
            return True
        u, v = ordered_uv[step]
        fin = finish_at[step]
        for lab in shell:
            if lab in used_lab:
                continue
            sums[u] += lab
            sums[v] += lab
            ok = True
            added = []
            for fv in fin:
                sf = sums[fv]
                if sf < -q or sf > q or sf in used_sums or sf in added:
                    ok = False
                    break
                added.append(sf)
            if ok:
                for sf in added:
                    used_sums.add(sf)
                used_lab.add(lab)
                chosen[step] = lab
                if dfs(step + 1):
                    return True
                used_lab.remove(lab)
                for sf in added:
                    used_sums.remove(sf)
            sums[u] -= lab
            sums[v] -= lab
        return False

    if not dfs(0):
        return None
    ans = [0] * m
    for step, e_idx in enumerate(edge_order):
        ans[e_idx] = chosen[step]
    return ans


def is_regular(n: int, edges: list[tuple[int, int]]) -> bool:
    return len(set(degrees(n, edges))) == 1


UNICYCLIC = [
    (r"$C_3$", 3, [(0, 1), (0, 2), (1, 2)]),
    (r"$C_4$", 4, [(0, 1), (0, 3), (1, 2), (2, 3)]),
    ("paw", 4, [(0, 1), (0, 2), (1, 2), (2, 3)]),
    (r"$C_5$", 5, [(0, 1), (0, 4), (1, 2), (2, 3), (3, 4)]),
    ("banner", 5, [(0, 1), (0, 3), (1, 2), (2, 3), (3, 4)]),
    (r"tadpole $(3,2)$", 5, [(0, 1), (0, 2), (1, 2), (2, 3), (3, 4)]),
    ("bull", 5, [(0, 1), (0, 2), (1, 2), (1, 3), (2, 4)]),
    ("cricket", 5, [(0, 1), (0, 2), (1, 2), (2, 3), (2, 4)]),
]


def fmt_int_tex(v: int) -> str:
    if v < 0:
        return f"$-{-v}$"
    return f"${v}$"


def main() -> None:
    e = Emitter()

    # 1. Section 1 Concept-in-Action box
    b_order, b_edges, b_x3 = check_box1()
    e.check("box1_t1_check", b_order == 21 and b_edges == 20 and b_x3 % 21 == 0)

    # 2. Cores, grafting, leaf extension, and structural invariants
    t_max = 40
    s_max = 25
    k_max = 25
    e.emit("t_max", t_max, note="input_param: upper bound t for P_{2t+1} BSA replay")
    e.emit("s_max", s_max, note="input_param: upper bound s for S(2^{2s+1}) BSA replay")
    e.emit("k_max", k_max, note="input_param: upper bound k for S(6k,2,2), T_k, T_k' replay")

    e.check("path_bsa_1_to_40", all(is_bsa(*path_core(t)) for t in range(1, t_max + 1)))
    e.check("star_bsa_1_to_25", all(is_bsa(*star_core(s)) for s in range(1, s_max + 1)))
    e.check("hole_jump_bsa_1_to_25", all(is_bsa(*hole_jump_core(k)) for k in range(1, k_max + 1)))

    for k in range(1, k_max + 1):
        n, edges, lab, big = lift(k)
        m = len(edges)
        s = sums_of(n, edges, lab)
        v0 = [v for v in range(n) if s[v] % big == 0]
        e2 = edges + [(3 * k, n)]
        l2 = lab + [m + 1]
        s2 = sums_of(n + 1, e2, l2)
        e.check(
            f"lift_and_leaf_k{k}",
            n == 6 * k + 15
            and is_tree(n, edges)
            and sorted(lab) == list(range(1, m + 1))
            and sorted(x % big for x in s) == list(range(big))
            and v0 == [3 * k]
            and is_tree(n + 1, e2)
            and len(set(s2)) == n + 1,
        )
        inv_a = invariants(n, edges)
        inv_b = invariants(n + 1, e2)
        e.check(
            f"invariants_k{k}",
            inv_a["max_deg"] == 3
            and inv_b["max_deg"] == 3
            and inv_a["deg2"] == 6 * k + 1
            and inv_b["deg2"] == 6 * k
            and inv_a["deg3"] == 6
            and inv_b["deg3"] == 7
            and inv_a["leaves"] == 8
            and inv_b["leaves"] == 9
            and inv_a["even_comps"] == [1, 1, 6 * k - 1]
            and inv_b["even_comps"] == [1, 1, 3 * k - 1, 3 * k - 1]
            and inv_a["adj_deg2"]
            and inv_b["adj_deg2"]
            and inv_a["adj_deg3"]
            and inv_b["adj_deg3"]
            and inv_a["c_no_leaf"]
            and inv_b["c_no_leaf"]
            and not inv_a["branch_on_path"]
            and not inv_b["branch_on_path"]
            and inv_a["diameter"] == 6 * k + 5
            and inv_b["diameter"] == 6 * k + 5,
        )

    # 3. Combinatorial Nullstellensatz box coefficients + naive counter cross-check
    cbox_lines: list[str] = []
    decided = 0
    for idx_u, (label, n_u, edges_u) in enumerate(UNICYCLIC):
        cb = box_coefficient(n_u, edges_u)
        ag = count_antimagic(n_u, edges_u)
        e.check(f"naive_match_unicyclic_{idx_u}", ag == count_antimagic_naive(n_u, edges_u))
        if cb != 0:
            decided += 1
        edge_str = " ".join(f"{u}{v}" for u, v in edges_u)
        cbox_lines.append(f"    {label} & {n_u} & {edge_str} & {fmt_int_tex(cb)} & {ag}\\\\")
    e.emit_table("cbox_rows", "\n".join(cbox_lines))
    e.emit_ratio(
        "unicyclic_decided_ratio",
        decided,
        len(UNICYCLIC),
        note="Unicyclic graphs on 3..5 vertices with nonzero box coefficient",
    )

    coef: Counter[tuple[int, int, int]] = Counter()
    for t in itertools.product(range(3), repeat=3):
        coef[(t.count(0), t.count(1), t.count(2))] += 1
    coef[(1, 1, 1)] -= 36
    stairs = [coef[(p.index(0), p.index(1), p.index(2))] for p in itertools.permutations(range(3))]
    vals_f = [sum(p) ** 3 - 36 * p[0] * p[1] * p[2] for p in itertools.permutations((1, 2, 3))]
    delta: Counter[tuple[int, int, int]] = Counter({(0, 0, 0): 1})
    for i, j in itertools.combinations(range(3), 2):
        nxt_d: Counter[tuple[int, int, int]] = Counter()
        for ex, c in delta.items():
            for idx, sgn in ((j, 1), (i, -1)):
                f_ex = list(ex)
                f_ex[idx] += 1
                nxt_d[(f_ex[0], f_ex[1], f_ex[2])] += sgn * c
        delta = nxt_d
    box_f = sum(
        c * d
        for ex, c in coef.items()
        for fx, d in delta.items()
        if all(a + b == 2 for a, b in zip(ex, fx))
    )
    f_124 = sum(c * (1 ** a) * (2 ** b) * (4 ** d) for (a, b, d), c in coef.items())
    e.check(
        "example_F_all_three",
        stairs == [3] * 6 and vals_f == [0] * 6 and box_f == 0 and f_124 == (1 + 2 + 4) ** 3 - 36 * 1 * 2 * 4,
    )
    e.emit("example_f_124", f_124, note="Value F(1,2,4) = 7^3 - 36*8")

    # 4. Exact tree census (n = 3..10) and super edge-graceful check (n = 3, 5, 7, 9)
    tree_counts: list[int] = []
    census_lines: list[str] = []
    path_counts: list[int] = []
    for n_t in range(3, 11):
        trees = all_trees(n_t)
        tree_counts.append(len(trees))
        vals = [count_antimagic(n_t, edges_t) for edges_t in trees]
        if n_t <= 7:
            for idx_t, (edges_t, val_t) in enumerate(zip(trees, vals)):
                e.check(f"naive_match_tree_n{n_t}_{idx_t}", val_t == count_antimagic_naive(n_t, edges_t))
        a_path = count_antimagic(n_t, [(i, i + 1) for i in range(n_t - 1)])
        a_star = count_antimagic(n_t, [(0, i) for i in range(1, n_t)])
        path_counts.append(a_path)
        lo = min(vals)
        hi = max(vals)
        n_lo = sum(1 for v in vals if v == lo)
        n_hi = sum(1 for v in vals if v == hi)
        second = min((v for v in vals if v > lo), default=None)
        e.check(f"tree_antimagic_n{n_t}", all(v > 0 for v in vals))
        if n_t >= 4:
            e.check(
                f"tree_extremal_n{n_t}",
                n_lo == 1 and lo == a_path and n_hi == 1 and hi == a_star == factorial(n_t - 1),
            )
        sec_str = "--" if second is None else str(second)
        census_lines.append(f"    {n_t} & {len(trees)} & {a_path} & {sec_str} & {factorial(n_t - 1)}\\\\")

    e.emit_table("census_rows", "\n".join(census_lines))
    trees_total = sum(tree_counts)
    trees_nonpath = sum(c - 1 for c in tree_counts[1:])
    e.emit("trees_total", trees_total, note="Total canonical trees on 3..10 vertices")
    e.emit("trees_nonpath_4_10", trees_nonpath, note="Non-path canonical trees on 4..10 vertices")
    e.emit("trees_seq_3_10", ", ".join(str(x) for x in tree_counts), note="OEIS A000055 for n=3..10")

    odd_seg_counts: list[int] = []
    for n_o in (3, 5, 7, 9):
        trees_o = all_trees(n_o)
        cores = 0
        for edges_o in trees_o:
            lab_o = find_bsa_labeling(n_o, edges_o)
            if lab_o is not None and is_bsa(n_o, edges_o, lab_o):
                cores += 1
        e.check(f"odd_trees_seg_n{n_o}", cores == len(trees_o))
        odd_seg_counts.append(cores)
    e.emit("seg_odd_trees_2468", sum(odd_seg_counts), note="Super edge-graceful trees with 2, 4, 6, 8 edges")
    e.emit(
        "seg_odd_trees_sum",
        "+".join(str(x) for x in odd_seg_counts),
        note="Breakdown 1+3+11+47 of odd-order trees with 2, 4, 6, 8 edges",
    )

    # 5. Connected graphs (n = 3..6) and deletion identity checks
    graph_counts: list[int] = []
    found = 0
    exact: dict[tuple[int, tuple[tuple[int, int], ...]], int] = {}
    extra_dense_exact: dict[tuple[int, tuple[tuple[int, int], ...]], int] = {}
    regs: list[tuple[int, list[tuple[int, int]]]] = []
    for n_g in range(3, 7):
        gs = all_connected(n_g)
        graph_counts.append(len(gs))
        for edges_g in gs:
            lab = find_antimagic(n_g, edges_g)
            e.check(
                f"conn_found_n{n_g}_{len(edges_g)}_{found}",
                lab is not None
                and sorted(lab) == list(range(1, len(edges_g) + 1))
                and len(set(sums_of(n_g, edges_g, lab))) == n_g,
            )
            found += 1
            if n_g <= 5 or len(edges_g) <= 8:
                exact[(n_g, tuple(edges_g))] = count_antimagic(n_g, edges_g)
            elif n_g == 6 and is_regular(n_g, edges_g) and len(edges_g) == 9:
                extra_dense_exact[(n_g, tuple(edges_g))] = count_antimagic(n_g, edges_g)
            if is_regular(n_g, edges_g) and len(edges_g) <= 9:
                regs.append((n_g, edges_g))

    graphs_total = sum(graph_counts)
    graphs_exact_base = len(exact)
    graphs_dense_6 = graphs_total - graphs_exact_base
    graphs_search_only = graphs_dense_6 - len(extra_dense_exact)
    e.check("graphs_min_ge_2", min(exact.values()) >= 2 and found == graphs_total)
    e.emit("graphs_total", graphs_total, note="Connected graphs on 3..6 vertices")
    e.emit("graphs_seq_3_6", ", ".join(str(x) for x in graph_counts), note="OEIS A001349 for n=3..6")
    e.emit("graphs_exact_base", graphs_exact_base, note="Connected graphs with n<=5 or (n=6, m<=8)")
    e.emit("graphs_dense_6", graphs_dense_6, note="Denser order-6 connected graphs (m>=9)")
    e.emit("graphs_search_only", graphs_search_only, note="Order-6 graphs searched without full count")

    k4 = list(itertools.combinations(range(4), 2))
    k5 = list(itertools.combinations(range(5), 2))
    k33 = [(a, b) for a in range(3) for b in range(3, 6)]
    prism = [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5), (0, 3), (1, 4), (2, 5)]
    e.check("naive_match_k4", count_antimagic(4, k4) == count_antimagic_naive(4, k4))
    a_k33 = count_antimagic(6, k33)
    a_prism = count_antimagic(6, prism)
    e.check("extra_dense_exact_are_k33_and_prism", set(extra_dense_exact.values()) == {a_k33, a_prism} and len(extra_dense_exact) == 2)
    e.emit("a_k4", count_antimagic(4, k4), note="Exact A(K_4)")
    e.emit("a_k5", count_antimagic(5, k5), note="Exact A(K_5)")
    e.emit("a_k33", a_k33, note="Exact A(K_{3,3})")
    e.emit("a_prism", a_prism, note="Exact A(C_3 x K_2)")

    regs.append((5, k5))
    for idx, (n_r, edges_r) in enumerate(regs):
        lhs = count_antimagic(n_r, edges_r)
        rhs = sum(count_antimagic(n_r, edges_r[:i] + edges_r[i + 1 :]) for i in range(len(edges_r)))
        e.check(f"deletion_regular_{idx}", lhs == rhs)
    e.emit("regular_checked", len(regs), note="Regular graphs checked for deletion identity")

    cyc_counts = [
        count_antimagic(n_c, [(i, (i + 1) % n_c) for i in range(n_c)])
        for n_c in range(3, 11)
    ]
    e.check(
        "cycle_eq_n_path",
        all(c == n_c * p for n_c, c, p in zip(range(3, 11), cyc_counts, path_counts)),
    )
    e.emit(
        "cycle_counts_3_10",
        ", ".join(str(x) for x in cyc_counts),
        note="Exact A(C_n) for n=3..10",
    )

    e.save()


if __name__ == "__main__":
    main()
