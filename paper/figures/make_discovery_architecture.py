#!/usr/bin/env python3
"""Figure discovery_architecture: what was found, how, and on what basis.

Column (iii) uses flat tags (no outline), one per row; the unsettled row is a
question of the paper, not a claim.
"""
# Third Party
import matplotlib.patches as mp

# First Party
from figstyle import GOLD, GREY, NAVY, TEAL, TINT, plt, save

TAGS = {'Lean': NAVY, 'Certificate': TEAL, 'Written': GOLD,
        'Unsettled': GREY}
ROWS = (
    ('A(G) = sum of A(G - e), G regular with an edge',
     'shift every label by one', 'Lean'),
    ('fewest labelings: the path, n = 4 to 10',
     'leaf-peeling catalog + witness tries', 'Lean'),
    (r'$T_k$ and a one-leaf extension are antimagic',
     'grafting, then a leaf at residue zero', 'Lean'),
    (r"the leaf goes at $x_{3k}$, so $T_k'$ is antimagic",
     'unique zero residue mod 6k + 15', 'Lean'),
    ('explicit labeling of S(6k, 2, 2)',
     'alternating labels, one gap', 'Lean'),
    ('grafting on a super edge-graceful core',
     'for trees: Mitchem, Simoson', 'Lean'),
    (r"$T_k$, $T_k'$ outside the listed antimagic classes",
     'degree, forest, path, diameter invariants', 'Lean'),
    (r'no box monomial for trees ($n\geq 2$); $c_{\mathrm{box}}$ table',
     'degrees; Vandermonde sums', 'Lean'),
    ('is every tree of odd order super edge-graceful?',
     'open question (1)', 'Unsettled'),
)


def header(ax, x, text):
    ax.text(x, 0.955, text, ha='left', va='center', fontsize=8.5,
            fontweight='bold', color=NAVY)


def main():
    fig = plt.figure(figsize=(6.5, 2.35))
    ax = fig.add_axes((0, 0, 1, 1))
    ax.set_xlim(0, 1)
    ax.set_ylim(0, 1)
    ax.axis('off')
    cols = (0.010, 0.475, 0.855)
    header(ax, cols[0], '(i) What was found')
    header(ax, cols[1], '(ii) How it was found')
    header(ax, cols[2], '(iii) Basis')
    top = 0.865
    step = 0.885 / len(ROWS)
    for i, (what, how, tag) in enumerate(ROWS):
        y = top - i * step
        if i % 2 == 0:
            ax.add_patch(mp.Rectangle((0.005, y - step / 2), 0.99, step,
                                      color=TINT, lw=0))
        ax.text(cols[0], y, what, ha='left', va='center', fontsize=8)
        ax.text(cols[1], y, how, ha='left', va='center', fontsize=8,
                color='#333333')
        ax.add_patch(mp.Rectangle((cols[2], y - 0.030), 0.011, 0.060,
                                  color=TAGS[tag], lw=0))
        ax.text(cols[2] + 0.020, y, tag, ha='left', va='center',
                fontsize=8, color=TAGS[tag], fontweight='bold')
    ax.plot([0.005, 0.995], [top + step / 2] * 2, color=NAVY, lw=0.8)
    save(fig, 'discovery_architecture')


if __name__ == '__main__':
    main()
