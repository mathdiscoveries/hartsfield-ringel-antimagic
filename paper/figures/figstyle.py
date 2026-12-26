"""Shared style and receipt writer for the figures of this paper."""
# Standard Library
import pathlib

# Third Party
import matplotlib

matplotlib.use('Agg')
import matplotlib.pyplot as plt  # noqa: E402

NAVY, GOLD, GREY, TEAL, RED = '#1f3a5f', '#b8860b', '#6b7280', '#2a7f7f', '#9b2c2c'
TINT = '#eef2f7'
plt.rcParams.update({
    'font.family': 'DejaVu Sans',
    'font.size': 8.5,
    'axes.titlesize': 9,
    'axes.labelsize': 8.5,
    'xtick.labelsize': 8,
    'ytick.labelsize': 8,
    'svg.fonttype': 'none',
})


def labels(fig):
    """Every text drawn on the figure, in drawing order, with its size."""
    out = []
    for t in fig.findobj(matplotlib.text.Text):
        s = t.get_text().strip()
        if s:
            out.append((s.replace('\n', ' / '), t.get_fontsize()))
    return out


def save(fig, name, dpi=300):
    """Write <name>.png and the receipt <name>.out beside this script."""
    here = pathlib.Path(__file__).resolve().parent
    fig.savefig(here / f'{name}.png', dpi=dpi)
    w, h = fig.get_size_inches()
    rows = labels(fig)
    lines = [f'{name}.png: {w:.2f} in x {h:.2f} in at {dpi} dpi',
             f'smallest label {min(s for _, s in rows):.1f} pt; '
             f'{len(rows)} labels']
    lines += [f'label: {s}' for s, _ in rows]
    (here / f'{name}.out').write_text('\n'.join(lines) + '\n',
                                      encoding='utf-8')
    print(lines[0])
    print(lines[1])
