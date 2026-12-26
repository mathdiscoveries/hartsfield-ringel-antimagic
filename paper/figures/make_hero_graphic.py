#!/usr/bin/env python3
"""Page-1 banner: four panels, one per family of results."""
# Third Party
import matplotlib.patches as mp

# First Party
from figstyle import GOLD, GREY, NAVY, TEAL, TINT, plt, save


def panel(ax, title, size=8.5):
    ax.set_xlim(0, 1)
    ax.set_ylim(0, 1)
    ax.axis('off')
    ax.add_patch(mp.FancyBboxPatch((0.01, 0.02), 0.98, 0.96,
                                   boxstyle='round,pad=0,rounding_size=0.03',
                                   fc=TINT, ec=NAVY, lw=0.8))
    ax.text(0.5, 0.9, title, ha='center', va='center', color=NAVY,
            fontsize=size, fontweight='bold')


def dot(ax, x, y, fc='white'):
    ax.add_patch(mp.Circle((x, y), 0.022, fc=fc, ec=NAVY, lw=0.8,
                           zorder=3))


def core(ax):
    """S(6,2,2) with the signed labels of Theorem 1.6 at k = 1."""
    panel(ax, 'Labels on S(6,2,2)')
    xs = [0.12 + 0.135 * i for i in range(7)]
    y = 0.50
    for i, lab in enumerate([4, -1, 2, -2, 1, -4]):
        ax.plot([xs[i], xs[i + 1]], [y, y], color=GREY, lw=1, zorder=1)
        ax.text((xs[i] + xs[i + 1]) / 2, y + 0.09, str(lab).replace(
            '-', '−'), ha='center', va='center', fontsize=8)
    for sgn, labs in ((1, ('−3', '5')), (-1, ('3', '−5'))):
        pts = [(xs[0], y), (xs[0] + 0.03, y + sgn * 0.15),
               (xs[0] + 0.06, y + sgn * 0.30)]
        for (a, b), (c, d), lab in zip(pts, pts[1:], labs):
            ax.plot([a, c], [b, d], color=GREY, lw=1, zorder=1)
            ax.text((a + c) / 2 - 0.065, (b + d) / 2, lab, ha='center',
                    va='center', fontsize=8)
        for a, b in pts[1:]:
            dot(ax, a, b)
    for i, x in enumerate(xs):
        dot(ax, x, y, fc=GOLD if i == 3 else 'white')
    ax.text(0.5, 0.10, 'sums ' + r'$-5,\dots,5$' + ' once each',
            ha='center', va='center', fontsize=8)


def lift(ax):
    panel(ax, 'Grafted pairs')
    px, py = 0.26, 0.68
    for cx, lab in ((0.10, r'$q+i$'), (0.44, r'$M-q-i$')):
        ax.plot([px, cx], [py, 0.36], color=GREY, lw=1, zorder=1)
        dot(ax, cx, 0.36)
        ax.text(cx, 0.22, lab, ha='center', va='center', fontsize=8)
    dot(ax, px, py)
    ax.text(0.78, 0.64, 'adds ' + r'$M$' + ' at\nits parent', ha='center',
            va='center', fontsize=8)
    ax.text(0.78, 0.32, 'sums are\ndistinct\nmod ' + r'$M$',
            ha='center',
            va='center', fontsize=8, color=TEAL)


def family(ax):
    panel(ax, 'Trees ' + r'$T_k$')
    ax.text(0.5, 0.62, r'$T_k$' + ' and a one-leaf\nextension are\n'
            'antimagic, ' + r'$k\geq 1$',
            ha='center', va='center', fontsize=8.5, color=NAVY)
    ax.text(0.5, 0.36, 'orders ' + r'$6k+15$' + ', ' + r'$6k+16$',
            ha='center', va='center', fontsize=8.5)
    ax.text(0.5, 0.16, 'proved in Lean',
            ha='center', va='center', fontsize=8, color=GOLD)


def counts(ax):
    panel(ax, 'Counting labelings')
    ax.text(0.5, 0.67, r'$A(G)=\sum_{e}A(G-e)$', ha='center', va='center',
            fontsize=9)
    ax.text(0.5, 0.45, 'G regular, ' + r'$m\geq 1$' + ';\n'
            + r'$A(C_n)=n\,A(P_n)$' + ', ' + r'$n\geq 3$',
            ha='center', va='center', fontsize=8)
    ax.text(0.5, 0.19, 'trees, ' + r'$4\leq n\leq 10$' + ':\nfewest on the '
            'path', ha='center', va='center', fontsize=8, color=TEAL)


def main():
    fig, axes = plt.subplots(1, 4, figsize=(6.3, 1.52))
    fig.subplots_adjust(left=0.005, right=0.995, top=0.98, bottom=0.02,
                        wspace=0.04)
    for ax, draw in zip(axes, (counts, core, lift, family)):
        draw(ax)
    save(fig, 'hero_graphic')


if __name__ == '__main__':
    main()
