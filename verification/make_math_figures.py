#!/usr/bin/env python3
"""Visual proofs for "The Geometry of Certified Softmax Attention".

Ten figures, one idea each, numbered as in their file names (fig0 .. fig9; the paper
prints them as Figures 1 .. 10).  fig0 is the map of the paper; every other figure draws
an exact construction next to its exact quantitative consequence:

  0 dichotomy Theorems 1-12  masses against means, high against low intrinsic dimension
  1 gibbs     Theorem 1      two annealed parabolas tangent to one ray; participation exponent
  2 schatten  Theorem 3      support functions of enclosing envelopes; M* and its extremal law
  3 bennett   Theorem 4      two quadratics, two chords; cubic width of the bracket
  4 rope      Theorem 5      partial sums of unit phasors stay on a circle; dephasing front
  5 trap      Theorem 6      Frobenius energy against nuclear mass of a power-law spectrum
  6 tilt      Theorem 7      ESS and KL as two gaps of one convex function
  7 frozen    Theorem 9(iii) where mass and squared mass live; rows needed to halve each
  8 rmsnorm   Theorem 10(i)  the RMSNorm Jacobian as two similar triangles
  9 manifold  Theorem 12(b)  polar, thermal and geometric heights of the shell; crossover

Nothing is hand-placed that can be computed: curves, tangency points, ellipses,
supporting lines, brackets and frontiers come from the formulas, and each figure
function asserts the identities it depicts before it draws.  fig1-fig9 carry no
theorem numbers; the captions in geometry_certified_attention.tex do.  The map (fig0)
prints theorem and section numbers and checks them against the .aux file of the paper.

Typography: text and mathematics are set by LaTeX in Computer Modern (usetex,
Type-1 fonts embedded) at the size they are printed, so canvases are TEXTWIDTH
inches wide and carry real 7-8.5 pt type; the paper includes them unscaled.
PNG previews are rasterized from the PDF itself.  After drawing, every label is
checked to lie on the canvas and to overlap no other label; a failure aborts.
PDFs carry no dates and stable font-subset names, so a rebuild is byte-identical.

Inputs: fig9 uses verify_thm12.py (reference implementation of Algorithm 2, imported),
verify_thm12_results.json (lattice instances, panel c) and
../results/e2e_cpu_suite.json (panel d).  fig0 reads its three measured lines
from ../results/{dir1_results,e2e_cpu_suite}.json.  fig7 is a seeded Monte-Carlo
computation and reproduces exactly; all other figures are closed-form.

Usage:  make_math_figures.py              build every figure
        make_math_figures.py gibbs f3     build a subset (name, or f<number> as in the
                                          file name: f0 is the map, f9 the crossover)
"""
from __future__ import annotations

import hashlib
import json
import math
import string
import subprocess
import sys
import tempfile
from pathlib import Path
from statistics import NormalDist

sys.dont_write_bytecode = True      # importing verify_thm12 must not leave a __pycache__ behind

import numpy as np
import matplotlib

matplotlib.use("pdf")
import matplotlib.pyplot as plt
from matplotlib import patheffects
from matplotlib.backends import backend_pdf
from matplotlib.colors import LinearSegmentedColormap, to_rgb
from matplotlib.patches import Circle, Ellipse, FancyArrowPatch, Polygon, Rectangle



def _stable_subset_prefix(charset) -> str:
    """Six letters naming a font subset, a function of the glyphs used and of nothing else.

    Matplotlib derives the tag from hash() of a dict view, which is the address of the object
    and changes from run to run; with this replacement a rebuild gives the same bytes.
    """
    digest = hashlib.sha1(repr(sorted(map(repr, charset))).encode()).digest()
    n = int.from_bytes(digest[:8], "big")
    letters = []
    for _ in range(6):
        n, r = divmod(n, 26)
        letters.append(string.ascii_uppercase[r])
    return "".join(letters) + "+"


backend_pdf.PdfFile._get_subset_prefix = staticmethod(_stable_subset_prefix)

ROOT = Path(__file__).resolve().parents[1]
RES = ROOT / "results"
OUT = ROOT / "paper" / "figures"
OUT.mkdir(parents=True, exist_ok=True)

# ----------------------------------------------------------------------------
# House style
# ----------------------------------------------------------------------------
TEXTWIDTH = 6.30          # inches; figures are drawn at print size
PREVIEW_DPI = 320

INK = "#1A2233"           # text, axes, exact reference curves
NAVY = "#1B2A49"
COBALT = "#24509A"        # l2 / squared mass / Frobenius: the escape
CRIMSON = "#A23B48"       # l1 / ordinary mass / nuclear: the barrier
TEAL = "#1F7A74"          # lower bounds, constructions
PLUM = "#6E3A7C"          # derived gaps, brackets
GRAY = "#6C7480"
RULE = "#B9BFC9"          # hairlines
PALE = "#E9ECF1"


def tint(color: str, amount: float) -> tuple[float, float, float]:
    """Blend `color` towards white; amount = share of the colour kept."""
    r, g, b = to_rgb(color)
    return (1 - amount + amount * r, 1 - amount + amount * g, 1 - amount + amount * b)


plt.rcParams.update({
    "text.usetex": True,
    "text.latex.preamble": r"\usepackage{amsmath,amssymb}",
    "font.family": "serif",
    "font.size": 8.5,
    "axes.labelsize": 8.5,
    "axes.titlesize": 8.5,
    "xtick.labelsize": 7.5,
    "ytick.labelsize": 7.5,
    "legend.fontsize": 7.5,
    "text.color": INK,
    "axes.labelcolor": INK,
    "axes.edgecolor": INK,
    "xtick.color": INK,
    "ytick.color": INK,
    "axes.linewidth": 0.5,
    "axes.spines.top": False,
    "axes.spines.right": False,
    "axes.grid": False,
    "axes.labelpad": 3.0,
    "xtick.direction": "out",
    "ytick.direction": "out",
    "xtick.major.size": 2.6,
    "ytick.major.size": 2.6,
    "xtick.minor.size": 1.5,
    "ytick.minor.size": 1.5,
    "xtick.major.width": 0.5,
    "ytick.major.width": 0.5,
    "xtick.minor.width": 0.4,
    "ytick.minor.width": 0.4,
    "xtick.major.pad": 2.2,
    "ytick.major.pad": 2.2,
    "lines.linewidth": 1.2,
    "lines.solid_capstyle": "round",
    "lines.dash_capstyle": "butt",
    "patch.linewidth": 0.6,
    "legend.frameon": False,
    "pdf.fonttype": 42,
    "pdf.compression": 9,
    "savefig.transparent": False,
})

PROBLEMS: list[int] = []  # label problems found by check_text, per figure

# Symbols shared by several figures, as fixed by the text.
SYM = {
    "gamma": r"\gamma",        # REM dispersion sigma_n / sqrt(2 log n)   (Theorem 1)
    "keydim": "D",             # width of keys and queries
    "resdim": "D_r",           # width of the residual stream             (Theorem 10)
    "ropebase": r"\Theta",     # base of the rotary frequencies            (Theorem 5)
}

DASH = (0, (3.2, 2.0))    # continuations, bounds
DOT = (0, (1.0, 1.6))     # construction lines

FS_NOTE = 7.5     # annotations
FS_SMALL = 7.0    # secondary annotations
FS_TAG = 8.5      # panel tags


def new_figure(height: float, width: float = TEXTWIDTH):
    return plt.figure(figsize=(width, height))


def axes_in(fig, left: float, bottom: float, width: float, height: float, **kw):
    """Axes placed in inches from the lower-left corner of the canvas."""
    fw, fh = fig.get_size_inches()
    return fig.add_axes([left / fw, bottom / fh, width / fw, height / fh], **kw)


def panel_tag(ax, tag: str, title: str = "", dx: float = 0.0, dy: float = 7.0):
    """'(a) title' set flush left above an axes; (dx, dy) in points from its top-left corner
    to the baseline, so that tags of neighbouring panels share one baseline."""
    label = rf"\textbf{{({tag})}}" + (rf"\enspace {title}" if title else "")
    ax.annotate(label, xy=(0, 1), xycoords="axes fraction", xytext=(dx, dy),
                textcoords="offset points", ha="left", va="baseline", fontsize=FS_TAG)


def page_angle(ax, p0, p1) -> float:
    """Angle in degrees, on the page, of the segment p0 -> p1 given in data coordinates.
    Call after the limits and scales of `ax` are final."""
    (x0, y0), (x1, y1) = ax.transData.transform([p0, p1])
    return math.degrees(math.atan2(y1 - y0, x1 - x0))


def halo(width: float = 2.0, color: str = "white"):
    return [patheffects.withStroke(linewidth=width, foreground=color)]


def vec(ax, p0, p1, color=INK, lw=0.9, head=4.5, zorder=5, ls="-", shrinkA=0, shrinkB=0):
    """A vector with a small, sharp head."""
    a = FancyArrowPatch(p0, p1, arrowstyle="-|>,head_length=1.0,head_width=0.36",
                        mutation_scale=head, color=color, lw=lw, linestyle=ls,
                        shrinkA=shrinkA, shrinkB=shrinkB, zorder=zorder,
                        joinstyle="miter", capstyle="butt")
    ax.add_patch(a)
    return a


def leader(ax, p_text, p_target, color=GRAY, lw=0.45, zorder=4):
    ax.plot([p_text[0], p_target[0]], [p_text[1], p_target[1]], color=color, lw=lw,
            zorder=zorder, solid_capstyle="butt")


def check_text(fig, name: str, allow: tuple[tuple[str, str], ...] = ()) -> int:
    """Every label must lie on the canvas and no two labels may overlap.  Rotated labels
    are tested by their upright bounding boxes, hence the `allow` list of substring pairs
    for labels that run alongside each other at an angle."""
    fig.draw_without_rendering()               # axis labels are only placed by a draw
    renderer = fig._get_renderer()
    width, height = fig.bbox.width, fig.bbox.height
    items = []
    for ax in fig.axes:
        texts = list(ax.texts)
        if ax.axison:
            texts += [ax.xaxis.label, ax.yaxis.label]
            texts += ax.get_xticklabels() + ax.get_yticklabels()
        for t in texts:
            if t.get_visible() and t.get_text().strip():
                items.append((t.get_text(), t.get_window_extent(renderer)))
    bad = 0
    for text, bb in items:
        if bb.x0 < -0.5 or bb.y0 < -0.5 or bb.x1 > width + 0.5 or bb.y1 > height + 0.5:
            print(f"    !! {name}: label off the canvas: {text!r}")
            bad += 1
    for i, (ta, a) in enumerate(items):
        for tb, b_ in items[i + 1:]:
            if min(a.x1, b_.x1) - max(a.x0, b_.x0) > 0.4 and min(a.y1, b_.y1) - max(a.y0, b_.y0) > 0.4:
                if any((u in ta and v in tb) or (u in tb and v in ta) for u, v in allow):
                    continue
                print(f"    !! {name}: labels overlap: {ta!r} / {tb!r}")
                bad += 1
    return bad


def save(fig, name: str, dpi: int = 600, allow: tuple[tuple[str, str], ...] = ()):
    pdf = OUT / f"{name}.pdf"
    PROBLEMS.append(check_text(fig, name, allow))
    fig.savefig(pdf, dpi=dpi, metadata={"CreationDate": None, "ModDate": None,
                               "Creator": None, "Producer": None})
    plt.close(fig)
    subprocess.run(["pdftoppm", "-r", str(PREVIEW_DPI), "-png", "-singlefile",
                    str(pdf), str(OUT / name)], check=True)
    print(f"  {pdf.name:38s} {pdf.stat().st_size:7d} bytes")


# ----------------------------------------------------------------------------
# F0  The dichotomy: a typographic tree, hairlines only
# ----------------------------------------------------------------------------
THEOREMS = {            # label in the paper -> number printed on the map
    "thm:gibbs": 1, "thm:raw": 2, "thm:ell": 3, "thm:bennett": 4, "thm:rope": 5, "thm:gauge": 6,
    "thm:tilt": 7, "thm:ols": 8, "thm:spec": 9, "thm:rms": 10, "thm:frontier": 11,
    "thm:manifold": 12,
}
SECTIONS = {"sec:barrier": 3, "sec:values": 4, "sec:fmm": 5, "sec:numerics": 6}


def _check_numbers() -> str:
    """The map prints theorem and section numbers; compare them with the last TeX run."""
    aux = ROOT / "paper" / "geometry_certified_attention.aux"
    if not aux.exists():
        return "no .aux file, theorem and section numbers not checked"
    text = aux.read_text(errors="replace")
    for label, number in {**THEOREMS, **SECTIONS}.items():
        key = "\\newlabel{" + label + "}{{"
        assert key in text, f"label {label} is missing from {aux.name}"
        found = text.split(key, 1)[1].split("}", 1)[0]
        assert found == str(number), f"{label} is {found} in the paper, {number} on the map"
    return f"theorem and section numbers agree with {aux.name}"


def _map_measurements():
    """The measured lines of the map, read from the stored CPU runs (Section 6 of the paper)."""
    blocks = json.loads((RES / "dir1_results.json").read_text())
    floor, spread = [], []
    for model in ("qwen25", "qwen3"):
        parts = blocks[model]["exp1"]
        assert len(parts) == 5                                 # five partitions, blocks of 64 keys
        for part in parts.values():
            floor.append(part["geom_ell_lb_nats"])
            spread.append(part["leaf_sigma_med"])
    e2e = json.loads((RES / "e2e_cpu_suite.json").read_text())
    skipped, checks, violations = [], 0, 0
    for run in e2e["exp1_closed_loop_s2ra"]:
        for r in run["runs"]:
            if r["mode"] == "s2ra" and r["key_bits"] == 16:
                checks += r["cert_checks"]
                violations += r["cert_violations"]
                if run["n_total"] == 8192 and r["eps_res"] == 0.05:
                    skipped.append(r["v_skip_pct"])
    assert len(skipped) == 2 and violations == 0
    rows = e2e["exp2a_phase_diagram"]["rows"]
    assert all(r["violations"] == 0 for r in rows)
    alpha = {r["d_int"]: r["alpha"] for r in rows}
    return dict(floor=(min(floor), max(floor)), spread=(min(spread), max(spread)),
                skipped=sorted(skipped), checks=checks,
                dims=(min(alpha), max(alpha)), alpha=(alpha[min(alpha)], alpha[max(alpha)]))


def fig_dichotomy():
    """What must a certificate control?  O = sum_C pi_C mu_C: masses pi_C = Z_C / Z, which are
    exponentials of scores, and means mu_C, which are linear in the weights.  Keys split
    again by intrinsic dimension.  Three leaves: the barrier, escape II, escape I.

    Bold numerals are theorem numbers.  Each leaf lists its theorems with one formula each,
    then a consequence, then (grey) one measurement of Section 6 read from the stored runs.
    """
    status = _check_numbers()
    T = {k.split(":")[1]: v for k, v in THEOREMS.items()}
    meas = _map_measurements()

    W, H = TEXTWIDTH, 3.26
    fig = new_figure(H)
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set_xlim(0, W)
    ax.set_ylim(H, 0)                                          # inches, measured from the top
    ax.axis("off")
    hair = dict(color=INK, lw=0.45, solid_capstyle="butt", zorder=2)

    width, gutter = 2.0, 0.11
    left = 0.5 * (W - 3 * width - 2 * gutter)
    cols = {k: (left + i * (width + gutter), left + i * (width + gutter) + width)
            for i, k in enumerate("ACB")}
    mid = {k: 0.5 * (a + b) for k, (a, b) in cols.items()}
    x_keys = 0.5 * (mid["A"] + mid["C"])
    x_root = 0.5 * W

    # --- root ---------------------------------------------------------------------
    ax.text(x_root, 0.165, r"\textsc{certified softmax attention}", fontsize=9.0, ha="center",
            va="baseline")
    ax.text(x_root, 0.385, r"$O=\sum_j p_j\,v_j,\ \ p_j\propto e^{\langle q,k_j\rangle}$"
            r"\qquad read less, return $(\widehat O,\eta)$ with "
            r"$\|\widehat O-O\|_2\le\eta\le\varepsilon$", fontsize=FS_TAG, ha="center", va="baseline")
    ax.text(x_root, 0.565, rf"\textbf{{{T['raw']}}}\enspace without summaries, a worst case forces "
            r"every key read and all but an $\epsilon$-fraction of the value reads",
            fontsize=FS_SMALL, color=GRAY, ha="center", va="baseline")

    # --- first split: masses against means ------------------------------------------
    y_bar1, y_l1 = 0.755, 0.985
    ax.plot([x_root, x_root], [0.64, y_bar1], **hair)
    ax.plot([x_keys, mid["B"]], [y_bar1, y_bar1], **hair)
    for x0 in (x_keys, mid["B"]):
        ax.plot([x0, x0], [y_bar1, y_l1 - 0.13], **hair)
    ax.text(x_keys, y_l1, r"\textit{masses}\enspace $Z_C=\sum_{j\in C}e^{\langle q,k_j\rangle}$",
            fontsize=FS_TAG, ha="center", va="baseline")
    ax.text(x_keys, y_l1 + 0.15, r"keys: exponential in the scores", fontsize=FS_SMALL, color=GRAY,
            ha="center", va="baseline")
    ax.text(mid["B"], y_l1, r"\textit{means}\enspace $\mu_C=\sum_{j\in C}p_{j|C}\,v_j$",
            fontsize=FS_TAG, ha="center", va="baseline")
    ax.text(mid["B"], y_l1 + 0.15, r"values: linear in the weights", fontsize=FS_SMALL, color=GRAY,
            ha="center", va="baseline")

    # --- second split: intrinsic dimension of the keys --------------------------------
    y_bar2, y_head = 1.335, 1.60
    ax.plot([x_keys, x_keys], [y_l1 + 0.21, y_bar2], **hair)
    ax.plot([mid["A"], mid["C"]], [y_bar2, y_bar2], **hair)
    for k in ("A", "C"):
        ax.plot([mid[k], mid[k]], [y_bar2, y_head - 0.125], **hair)
    ax.plot([mid["B"], mid["B"]], [y_l1 + 0.21, y_head - 0.125], **hair)
    # --- leaves -----------------------------------------------------------------------
    f_lo, f_hi = meas["floor"]
    s_lo, s_hi = meas["spread"]
    d_lo, d_hi = meas["dims"]
    leaves = {
        "A": dict(
            color=CRIMSON, head=r"\textsc{barrier}", case=r"high intrinsic dimension",
            sec=SECTIONS["sec:barrier"],
            rows=[(T["ell"], r"ellipsoid floor", r"$\ge\|\Sigma_Q^{1/2}\Sigma_C^{1/2}\|_*$"),
                  (T["bennett"], r"mass bracket", r"sharp, cubic width"),
                  (T["rope"], r"rotation", r"rank $1\to2$ per plane"),
                  (T["gauge"], r"low-rank scores", r"pay $\sum_{i>r}\lambda_i$"),
                  (T["tilt"], r"query reuse", r"$\mathrm{ESS}=e^{2K(1)-K(2)}$")],
            then=(T["manifold"], [r"lattices, $n\le n_-(d)$: pruning and",
                                  r"order-$0$ closure read half the mass"]),
            data=[r"two frozen models, 64-key blocks:",
                  rf"floor ${f_lo:.1f}$--${f_hi:.1f}$, spread ${s_lo:.1f}$--${s_hi:.1f}$ nats"]),
        "C": dict(
            color=TEAL, head=r"\textsc{escape ii}", case=r"low intrinsic dimension $d$",
            sec=SECTIONS["sec:fmm"],
            rows=[(T["frontier"], r"frontier", r"$\|\widehat O-O\|_2\le\sum_{C}\eta(C)$"),
                  (T["manifold"], r"closure", r"$\theta^\star\asymp\varepsilon^{1/p}$,\ \ $p\in\{1,2,3\}$"),
                  (T["manifold"], r"pruning", r"reads one score shell"),
                  (T["manifold"], r"lattices", r"no read if $n\ge n_+(d)$")],
            then=(T["manifold"], [r"deep trees, any $n$: a frontier of",
                                  r"$O\bigl((\max\{1,\beta\}/\varepsilon^{1/p})^{d}\bigr)$ nodes"]),
            data=[r"Gaussian keys, rows opened $\propto n^{\alpha}$:",
                  rf"$\alpha={meas['alpha'][0]:.2f}$ at $d={d_lo}$, ${meas['alpha'][1]:.2f}$ at $d={d_hi}$"]),
        "B": dict(
            color=COBALT, head=r"\textsc{escape i}", case=r"exact scores",
            sec=SECTIONS["sec:values"],
            rows=[(T["gibbs"], r"phase II", r"only $\sum_jp_j^2$ is frozen"),
                  (T["ols"], r"least squares", r"$R^{\top}R\preceq R'^{\top}R'$"),
                  (T["spec"], r"value error", r"$\le\sum_c\varsigma_{c,h}\|p_c^\perp\|_2$"),
                  (T["rms"], r"tolerance", r"in units of $\|y\|_2$")],
            then=(T["spec"], [r"boundedly many reads give",
                              r"$\|p_{C_K}\|_2\le\varrho\,\|p\|_2$, yet $\|p_{C_K}\|_1\to1$"]),
            data=[r"two frozen models, no violation:",
                  rf"${meas['skipped'][0]:.1f}\%$, ${meas['skipped'][1]:.1f}\%$ of values skipped"]),
    }
    pitch = 0.152
    x_num, x_txt = 0.155, 0.225                                # numeral column, text column
    y_rows = y_head + 0.235
    y_rule1 = y_rows + 4 * pitch + 0.085
    y_then = y_rule1 + 0.145
    y_rule2 = y_then + pitch + 0.085
    y_data = y_rule2 + 0.135
    placed, pairs = [], []                                     # for the bounds and gap checks
    for key, leaf in leaves.items():
        x0, x1 = cols[key]
        col = leaf["color"]

        def put(x, y, text, **kw):
            placed.append((ax.text(x, y, text, va="baseline", **kw), key))

        put(x0, y_head, leaf["head"], color=col, fontsize=FS_TAG, ha="left")
        put(x1, y_head, leaf["case"] + rf"\enspace\S{leaf['sec']}", color=col, fontsize=FS_SMALL,
            ha="right")
        ax.plot([x0, x1], [y_head + 0.055, y_head + 0.055], color=col, lw=0.9, zorder=3,
                solid_capstyle="butt")
        last = None
        for i, (num, name, formula) in enumerate(leaf["rows"]):
            y0 = y_rows + i * pitch
            if num != last:                                    # a repeated numeral is left blank
                put(x0 + x_num, y0, rf"\textbf{{{num}}}", color=col, fontsize=FS_NOTE, ha="right")
            last = num
            put(x0 + x_txt, y0, name, fontsize=FS_NOTE, ha="left")
            put(x1, y0, formula, fontsize=FS_NOTE, ha="right")
            pairs.append((placed[-2][0], placed[-1][0]))
        ax.plot([x0, x1], [y_rule1, y_rule1], color=RULE, lw=0.45, zorder=2, solid_capstyle="butt")
        num, lines = leaf["then"]
        put(x0 + x_num, y_then, rf"\textbf{{{num}}}", color=col, fontsize=FS_NOTE, ha="right")
        for i, line in enumerate(lines):
            put(x0 + x_txt, y_then + i * pitch, line, fontsize=FS_NOTE, ha="left")
        ax.plot([x0, x1], [y_rule2, y_rule2], color=RULE, lw=0.45, zorder=2, solid_capstyle="butt")
        put(x0 + x_num, y_data, rf"\S{SECTIONS['sec:numerics']}", color=GRAY, fontsize=FS_SMALL,
            ha="right")
        for i, line in enumerate(leaf["data"]):
            put(x0 + x_txt, y_data + i * 0.138, line, color=GRAY, fontsize=FS_SMALL, ha="left")
    # every label of a leaf stays inside its column, and name and formula keep a clear gap
    fig.draw_without_rendering()
    renderer = fig._get_renderer()
    outside = []
    for text, key in placed:
        box = text.get_window_extent(renderer)
        lo, hi = box.x0 / fig.dpi, box.x1 / fig.dpi
        if not (cols[key][0] - 0.005 <= lo and hi <= cols[key][1] + 0.005):
            outside.append((text.get_text(), round(float(lo), 3), round(float(hi), 3)))
    assert not outside, f"labels outside their column {cols}: {outside}"
    for name, formula in pairs:                                # at least 0.09 in between the two
        gap = (formula.get_window_extent(renderer).x0 - name.get_window_extent(renderer).x1) / fig.dpi
        assert gap >= 0.09, (name.get_text(), formula.get_text(), round(float(gap), 3))
    assert y_data + 0.138 + 0.06 < H, (y_data, H)
    print(f"    dichotomy: {status}; floor {f_lo:.2f}-{f_hi:.2f} nats, spread {s_lo:.2f}-{s_hi:.2f} nats; "
          f"values skipped at 8K, eps_res 0.05: {meas['skipped']}; {meas['checks']} checks, no "
          f"violation; alpha {meas['alpha'][0]:.4f} (d = {d_lo}), {meas['alpha'][1]:.4f} (d = {d_hi})")
    save(fig, "fig0_dichotomy")


# ----------------------------------------------------------------------------
# F1  Double Gibbs transition: one ray, two tangencies
# ----------------------------------------------------------------------------
def fig_gibbs():
    """F(b) = 1 + b^2 (b <= 1), 2b (b >= 1); F(2b)/2 = 1/2 + 2b^2 (b <= 1/2), 2b after.

    Both annealed parabolas are tangent to the same ray y = 2b, the exponent of
    the largest weight, at b = 1 and b = 1/2.  log_n PR = 2F(b) - F(2b) is twice
    the gap between the two curves.
    """
    def F(b):
        b = np.asarray(b, dtype=float)
        return np.where(b <= 1.0, 1.0 + b**2, 2.0 * b)

    def H(b):                                   # F(2b) / 2
        b = np.asarray(b, dtype=float)
        return np.where(b <= 0.5, 0.5 + 2.0 * b**2, 2.0 * b)

    def PR(b):
        return 2.0 * F(b) - 2.0 * H(b)

    # the identities the picture relies on
    t = np.linspace(0, 1.4, 2801)
    assert np.allclose(PR(t[t <= 0.5]), 1 - 2 * t[t <= 0.5]**2)
    assert np.allclose(PR(t[(t >= 0.5) & (t <= 1)]), 2 * (1 - t[(t >= 0.5) & (t <= 1)])**2)
    assert np.allclose(PR(t[t >= 1]), 0)
    assert math.isclose(1 + 1.0**2, 2 * 1.0) and math.isclose(2 * 1.0, 2.0)          # contact at b = 1
    assert math.isclose(0.5 + 2 * 0.5**2, 2 * 0.5) and math.isclose(4 * 0.5, 2.0)    # contact at b = 1/2

    G = SYM["gamma"]
    bmax = 1.36
    fig = new_figure(2.68)
    ax = axes_in(fig, 0.42, 0.55, 3.34, 1.86)
    bx = axes_in(fig, 4.26, 0.55, 1.92, 1.86)

    b = np.linspace(0, bmax, 681)
    for a in (ax, bx):
        for x0 in (0.5, 1.0):
            a.axvline(x0, color=RULE, lw=0.5, zorder=0)

    # --- (a) free energies ---------------------------------------------------
    m = b <= 1.0
    ax.fill_between(b[m], H(b[m]), F(b[m]), color=tint(PLUM, 0.15), lw=0, zorder=1)
    # annealed continuations past the contact points (not attained)
    c1 = np.linspace(1.0, bmax, 80)
    ax.plot(c1, 1 + c1**2, color=CRIMSON, lw=0.6, ls=DASH, zorder=2)
    c2 = np.linspace(0.5, 0.95, 80)
    ax.plot(c2, 0.5 + 2 * c2**2, color=COBALT, lw=0.6, ls=DASH, zorder=2)
    # the common ray below its first contact
    ax.plot([0, 0.5], [0, 1.0], color=GRAY, lw=0.6, ls=DOT, zorder=2)
    ax.text(0.185, 0.29, r"$2" + G + r"$", color=GRAY, fontsize=FS_SMALL, ha="left", va="top")
    # true free energies; where they coincide the line alternates the two colours
    ax.plot(b, H(b), color=COBALT, lw=1.25, zorder=4, solid_capstyle="butt")
    mb = b <= 1.0
    ax.plot(b[mb], F(b[mb]), color=CRIMSON, lw=1.25, zorder=5, solid_capstyle="butt")
    ax.plot(b[~mb], F(b[~mb]), color=CRIMSON, lw=1.25, zorder=5, ls=(0, (4.5, 4.5)))
    ax.plot([0.5, 1.0], [1.0, 2.0], ls="none", marker="o", ms=3.4, mfc="white",
            mec=INK, mew=0.7, zorder=7)

    ax.set_xlim(0, bmax)
    ax.set_ylim(0, 2.95)
    ax.set_xticks([0, 0.5, 1.0])
    ax.set_xticklabels([r"$0$", r"$1/2$", r"$1$"])
    ax.set_yticks([0, 1, 2])
    ax.set_xlabel(r"$" + G + r"=\sigma_n/\sqrt{2\log n}$", labelpad=12.5)
    ax.set_ylabel(r"exponent of $n$")
    panel_tag(ax, "a", "two free energies, one frozen ray")
    for x0, lab in ((0.5, r"$" + G + r"^2=1/4$"), (1.0, r"$" + G + r"^2=1$")):
        ax.annotate(lab, xy=(x0, 0), xycoords=("data", "axes fraction"), xytext=(0, -14.5),
                    textcoords="offset points", ha="center", va="top", fontsize=FS_SMALL,
                    color=GRAY)

    ax.text(0.345, 1.215, r"$F(" + G + r")=1+" + G + r"^2$", color=CRIMSON, fontsize=FS_NOTE, ha="center",
            va="bottom", rotation=page_angle(ax, (0.2, 1.04), (0.5, 1.25)),
            rotation_mode="anchor")
    ax.text(0.325, 0.40, r"$\tfrac12F(2" + G + r")=\tfrac12+2" + G + r"^2$", color=COBALT, fontsize=FS_NOTE,
            ha="left", va="top")
    ax.text(0.215, 0.80, r"$\tfrac12\log_n\mathrm{PR}$", color=PLUM, fontsize=FS_NOTE,
            ha="center", va="center")
    ax.text(1.335, 2.08, r"both $=2" + G + r"$", color=INK, fontsize=FS_NOTE, ha="right", va="top")
    for x0, lab, sub in ((0.25, "I", "diffuse"), (0.75, "II", "squared mass frozen"),
                         (1.18, "III", "frozen")):
        ax.text(x0, 2.93, lab, ha="center", va="top", fontsize=FS_NOTE)
        ax.text(x0, 2.71, rf"\textit{{{sub}}}", ha="center", va="top", fontsize=FS_SMALL,
                color=GRAY)

    # --- (b) participation exponent -------------------------------------------
    bx.fill_between(b, 0, PR(b), color=tint(PLUM, 0.15), lw=0, zorder=1)
    for lo, hi, f in ((0.5, 0.63, lambda x: 1 - 2 * x**2),
                      (0.37, 0.5, lambda x: 2 * (1 - x)**2),
                      (1.0, 1.17, lambda x: 2 * (1 - x)**2)):
        e = np.linspace(lo, hi, 40)
        bx.plot(e, f(e), color=PLUM, lw=0.6, ls=DASH, zorder=2)
    bx.plot(b, PR(b), color=PLUM, lw=1.25, zorder=4, clip_on=False)
    bx.plot([0.5, 1.0], [0.5, 0.0], ls="none", marker="o", ms=3.4, mfc="white",
            mec=INK, mew=0.7, zorder=7, clip_on=False)
    bx.set_xlim(0, bmax)
    bx.set_ylim(0, 1.08)
    bx.set_xticks([0, 0.5, 1.0])
    bx.set_xticklabels([r"$0$", r"$1/2$", r"$1$"])
    bx.set_yticks([0, 0.5, 1.0])
    bx.set_yticklabels([r"$0$", r"$1/2$", r"$1$"])
    bx.set_xlabel(r"$" + G + r"$", labelpad=12.5)
    panel_tag(bx, "b", r"$\lim\,\log_n\mathrm{PR}=2F(" + G + r")-F(2" + G + r")$")
    bx.text(0.215, 0.44, r"$1-2" + G + r"^2$", color=PLUM, fontsize=FS_NOTE, ha="center", va="center")
    bx.text(0.70, 0.30, r"$2(1-" + G + r")^2$", color=PLUM, fontsize=FS_NOTE, ha="left", va="bottom")
    bx.text(1.25, 0.03, r"$0$", color=PLUM, fontsize=FS_NOTE, ha="center", va="bottom")
    for x0, lab in ((0.25, "I"), (0.75, "II"), (1.18, "III")):
        bx.text(x0, 1.07, lab, ha="center", va="top", fontsize=FS_NOTE)
    save(fig, "fig1_gibbs_transition")


# ----------------------------------------------------------------------------
# F2  Schatten-1 floor: support functions of enclosing envelopes
# ----------------------------------------------------------------------------
def _halton(n: int, base: int) -> np.ndarray:
    out = np.zeros(n)
    for i in range(n):
        f, r, k = 1.0, 0.0, i + 1
        while k > 0:
            f /= base
            r += f * (k % base)
            k //= base
        out[i] = r
    return out


def _slab_cloud(m=64, a=2.3, b=0.62, p=6.0, rot_deg=27.0, skip=0):
    """m low-discrepancy points in the rounded slab |x/a|^p + |y/b|^p <= 1, rotated.

    The block is point-symmetric (m/2 points and their reflections), so its mean is the
    origin and every envelope below is centred there: h(q) = h(-q) for all of them.
    """
    u, v = 2 * _halton(4000, 2) - 1, 2 * _halton(4000, 3) - 1
    keep = np.abs(u)**p + np.abs(v)**p <= 1.0
    half = np.column_stack([a * u[keep], b * v[keep]])[skip:skip + m // 2]
    pts = np.vstack([half, -half])
    t = math.radians(rot_deg)
    rot = np.array([[math.cos(t), -math.sin(t)], [math.sin(t), math.cos(t)]])
    return pts @ rot.T


def fig_schatten():
    """A block C of 64 keys in the plane and four envelopes that contain it.  The support
    function h_K(q) = max_{x in K} <q, x - mean> is the distance from the mean to the
    supporting line with normal q.  For an ellipsoid h_M(q)^2 = q'Mq, and over isotropic
    unit q:  E h_M^2 = tr(M)/2 >= (tr Sigma^{1/2})^2 / 2 = r_eff * E sigma_C(q)^2.

    The proof averages the containment: every enclosing ellipsoid has tr(M^{-1} Sigma) <= 1,
    and the least trace under that one constraint is attained by M0 = tr(Sigma^{1/2}) Sigma^{1/2}.
    M0 (shaded) holds the keys only on average, and its r.m.s. half-width is the floor.
    """
    def clearance(pts):                        # distance of the keys from the q-arrow
        c = np.array([pts[:, 0].min(), pts[:, 1].max()])
        qd = c / np.linalg.norm(c)
        along = np.clip(pts @ qd, 0.0, 0.78)
        d = np.linalg.norm(pts - np.outer(along, qd), axis=1)
        return np.sort(d)[2]                   # the two keys nearest the centre excepted

    skip = max(range(40), key=lambda k: clearance(_slab_cloud(skip=k)))
    K = _slab_cloud(skip=skip)
    m = len(K)
    assert np.allclose(K.mean(axis=0), 0.0)
    S = K.T @ K / m
    ew, ev = np.linalg.eigh(S)
    ew, ev = ew[::-1], ev[:, ::-1]                    # lambda_1 >= lambda_2
    if ev[0, 0] < 0:
        ev[:, 0] *= -1
    major_deg = math.degrees(math.atan2(ev[1, 0], ev[0, 0]))
    powm = lambda e: ev @ np.diag(ew**e) @ ev.T
    quad = lambda A: np.einsum("ij,jk,ik->i", K, A, K)
    R1, Rs = quad(powm(-1.0)).max(), quad(powm(-0.5)).max()
    M1, Ms = R1 * S, Rs * powm(0.5)                   # Mahalanobis and square-root shapes
    # M-star of the theorem for isotropic unit queries (Sigma_Q = I/2): the least trace under
    # the averaged containment tr(M^{-1} S) <= 1.  The extremal law sits on its four vertices.
    M0 = np.sqrt(ew).sum() * powm(0.5)
    assert math.isclose(np.trace(np.linalg.inv(M0) @ S), 1.0)
    outside = int((quad(np.linalg.inv(M0)) > 1.0).sum())
    atoms = np.array([sgn * math.sqrt(np.sqrt(ew).sum() * math.sqrt(ew[a])) * ev[:, a]
                      for a in (0, 1) for sgn in (1, -1)])
    mass = np.array([math.sqrt(ew[a]) / (2 * np.sqrt(ew).sum()) for a in (0, 1) for _ in (1, -1)])
    assert math.isclose(mass.sum(), 1.0) and np.allclose(mass @ atoms, 0.0)
    assert np.allclose(np.einsum("j,ja,jb->ab", mass, atoms, atoms), S)      # same covariance
    assert np.allclose(np.einsum("ij,jk,ik->i", atoms, np.linalg.inv(M0), atoms), 1.0)
    Rb = float(np.linalg.norm(K, axis=1).max())
    xmin, ymin = K.min(axis=0)
    xmax, ymax = K.max(axis=0)
    assert quad(np.linalg.inv(M1)).max() <= 1 + 1e-9 and quad(np.linalg.inv(Ms)).max() <= 1 + 1e-9

    phi = np.linspace(0.0, 180.0, 1441)               # angle of q from the major axis
    ang = np.radians(phi + major_deg)
    Q = np.column_stack([np.cos(ang), np.sin(ang)])
    qf = lambda A: np.sqrt(np.einsum("ij,jk,ik->i", Q, A, Q))
    h_m1, h_ms, h_m0, sig = qf(M1), qf(Ms), qf(M0), qf(S)
    h_box = (np.maximum(Q[:, 0] * xmax, Q[:, 0] * xmin)
             + np.maximum(Q[:, 1] * ymax, Q[:, 1] * ymin))
    h_ball = np.full_like(phi, Rb)
    rms = lambda h: math.sqrt(np.trapezoid(h**2, phi) / 180.0)
    assert math.isclose(xmin, -xmax) and math.isclose(ymin, -ymax)   # box centred at the mean
    rms_box = rms(h_box)
    spread = math.sqrt(ew.sum() / 2.0)
    floor = np.sqrt(ew).sum() / math.sqrt(2.0)
    reff = np.sqrt(ew).sum()**2 / ew.sum()
    levels = {"sqrt": rms(h_ms), "mahal": rms(h_m1), "ball": Rb, "box": rms_box}
    assert math.isclose(rms(sig), spread, rel_tol=1e-6)
    assert math.isclose(levels["sqrt"], math.sqrt(np.trace(Ms) / 2), rel_tol=1e-6)
    assert math.isclose(floor, math.sqrt(reff) * spread, rel_tol=1e-12)
    assert math.isclose(rms(h_m0), floor, rel_tol=1e-6)        # M0 attains the floor
    assert np.all(h_m0 > sig)
    assert floor < levels["sqrt"] < levels["mahal"] and floor < levels["ball"]
    # How far is the Sigma^{1/2} shape from the smallest-trace centred ellipse that contains
    # these 64 points?  (The theorem bounds all of them; this is only reported.)
    best = levels["sqrt"]
    for a_deg in np.linspace(major_deg - 6, major_deg + 6, 49):
        ca, sa = math.cos(math.radians(a_deg)), math.sin(math.radians(a_deg))
        xr, yr = K @ np.array([ca, sa]), K @ np.array([-sa, ca])
        for ratio in np.linspace(1.2, 4.0, 113):             # semi-axis ratio
            a2 = (xr**2 + ratio**2 * yr**2).max()            # x^2/a^2 + y^2/c^2 <= 1, a = ratio c
            best = min(best, math.sqrt((a2 + a2 / ratio**2) / 2))
    print("    schatten: r_eff = %.3f; RMS half-width / spread: floor %.3f, Sigma^1/2 %.3f, "
          "Sigma %.3f, box %.3f, ball %.3f" % (reff, floor / spread, levels["sqrt"] / spread,
                                              levels["mahal"] / spread, levels["box"] / spread,
                                              levels["ball"] / spread))
    print(f"    schatten: smallest centred enclosing ellipse found by search: {best / spread:.3f}"
          f" ({100 * (1 - best / levels['sqrt']):.1f}% below the Sigma^1/2 shape)")
    print(f"    schatten: M* leaves {outside} of {m} keys outside; dilation to enclose them all: "
          f"{levels['sqrt'] / floor:.3f}; masses of its extremal law: "
          + " ".join(f"{v:.3f}" for v in mass))

    fig = new_figure(2.56)
    ax = axes_in(fig, 0.02, 0.02, 3.02, 2.40)
    bx = axes_in(fig, 3.52, 0.44, 1.50, 1.80)
    cx = axes_in(fig, 5.06, 0.44, 1.20, 1.80)

    # --- (a) the block and its envelopes ----------------------------------------
    ax.set_aspect("equal")
    ax.axis("off")
    ax.add_patch(Rectangle((xmin, ymin), xmax - xmin, ymax - ymin, fc="none", ec=CRIMSON,
                           lw=0.8, zorder=2))
    ax.add_patch(Circle((0, 0), Rb, fc="none", ec=GRAY, lw=0.7, zorder=2))

    def ell(Mx, **kw):
        w, v = np.linalg.eigh(Mx)
        a_deg = math.degrees(math.atan2(v[1, 1], v[0, 1]))
        return Ellipse((0, 0), 2 * math.sqrt(w[1]), 2 * math.sqrt(w[0]), angle=a_deg, **kw)

    ax.add_patch(ell(M1, fc="none", ec=PLUM, lw=0.8, ls=DASH, zorder=3))
    ax.add_patch(ell(M0, fc=tint(TEAL, 0.20), ec="none", zorder=1))
    ax.add_patch(ell(M0, fc="none", ec=TEAL, lw=0.6, zorder=3))
    ax.add_patch(ell(Ms, fc="none", ec=COBALT, lw=1.2, zorder=4))
    ax.scatter(K[:, 0], K[:, 1], s=3.2, color=NAVY, lw=0, zorder=5)
    ax.scatter(atoms[:, 0], atoms[:, 1], s=62.0 * mass, color=TEAL, lw=0.5, edgecolor="white",
               zorder=6)                                  # area = probability, as in figure 3
    co = atoms[2] if atoms[2][1] < 0 else atoms[3]         # the lower co-vertex
    ax.text(*(co * (1.0 + 0.24 / np.linalg.norm(co)) + 0.33 * ev[:, 0]), r"$M^\star$", color=TEAL,
            fontsize=FS_NOTE, ha="center", va="center")

    # query direction: towards the empty corner of the box
    corner = np.array([xmin, ymax])
    qh = corner / np.linalg.norm(corner)
    hs_q = math.sqrt(qh @ Ms @ qh)
    hb_q = float(corner @ qh)
    foot = hs_q * qh
    touch = Ms @ qh / hs_q                               # contact point of the tangent line
    assert abs(touch @ qh - hs_q) < 1e-9
    e_t = (touch - foot) / np.linalg.norm(touch - foot)
    ax.plot([0, corner[0]], [0, corner[1]], color=INK, lw=0.45, zorder=6)
    ax.plot(*np.column_stack([touch + 0.42 * e_t, foot - 0.78 * e_t]), color=COBALT, lw=0.7,
            zorder=6)
    ax.plot(*np.column_stack([corner + 0.62 * e_t, corner - 0.78 * e_t]), color=CRIMSON, lw=0.7,
            zorder=6)
    ax.plot([touch[0]], [touch[1]], marker="o", ms=2.2, color=COBALT, zorder=7)
    for ft in (foot, corner):                            # right-angle marks
        e = 0.09
        ax.plot(*np.column_stack([ft - e * qh, ft - e * qh - e * e_t, ft - e * e_t]),
                color=INK, lw=0.4, zorder=6)
    vec(ax, (0, 0), tuple(0.66 * qh), color=INK, lw=0.9, head=4.2, zorder=8)
    ax.plot([0], [0], marker="o", ms=2.2, color=INK, zorder=9)
    ax.text(*(0.50 * qh - 0.19 * e_t), r"$q$", fontsize=FS_TAG, ha="center", va="center")
    ax.text(*(foot - 0.80 * e_t + np.array([0.06, 0.05])), r"$h_{M}(q)$", color=COBALT,
            fontsize=FS_NOTE, ha="left", va="center")
    ax.text(*(corner - 0.80 * e_t + np.array([-0.07, 0.04])), r"$h_{\mathrm{box}}(q)$",
            color=CRIMSON, fontsize=FS_NOTE, ha="right", va="center")
    # names on the shapes
    ax.text(xmax - 0.34, ymin + 0.07, r"box", color=CRIMSON, fontsize=FS_SMALL, ha="right",
            va="bottom")
    ba = math.radians(-58)
    ax.text(1.04 * Rb * math.cos(ba), 1.04 * Rb * math.sin(ba), r"ball", color=GRAY,
            fontsize=FS_SMALL, ha="left", va="top")
    w1 = math.sqrt(R1 * ew[0])
    ax.text(*(1.03 * w1 * ev[:, 0] + np.array([0.05, 0.02])), r"$M\propto\Sigma_C$", color=PLUM,
            fontsize=FS_SMALL, ha="left", va="bottom")
    ax.text(0.0, -0.5 * (math.sqrt(Rs * math.sqrt(ew[1])) + Rb) - 0.12,
            r"$M\propto\Sigma_C^{1/2}$", color=COBALT, fontsize=FS_SMALL, ha="center",
            va="center")
    ax.set_xlim(-3.50, 3.50)
    ax.set_ylim(-2.48, 2.48 + 0.60)
    panel_tag(ax, "a", r"64 keys, four envelopes, and $M^\star$", dx=3,
              dy=7.0 - 72 * (2.42 - 2.24))
    print(f"    schatten: q at {math.degrees(math.atan2(qh[1], qh[0])) - major_deg:.1f} deg from "
          f"the major axis; h_box(q) = {hb_q:.3f}, h_M*(q) = {hs_q:.3f}, sigma_C(q) = "
          f"{math.sqrt(qh @ S @ qh):.3f}")

    # --- (b) support functions over all query directions -------------------------
    u = 1.0 / spread
    bx.plot(phi, h_ball * u, color=GRAY, lw=0.7, zorder=2)
    bx.plot(phi, h_box * u, color=CRIMSON, lw=0.8, zorder=3)
    bx.plot(phi, h_m1 * u, color=PLUM, lw=0.8, ls=DASH, zorder=3)
    bx.plot(phi, h_ms * u, color=COBALT, lw=1.2, zorder=4)
    bx.plot(phi, h_m0 * u, color=TEAL, lw=0.6, zorder=3)   # no pointwise floor: curves may cross it
    bx.plot(phi, sig * u, color=INK, lw=0.8, zorder=4)
    q_phi = (math.degrees(math.atan2(qh[1], qh[0])) - major_deg) % 180.0
    bx.axvline(q_phi, color=RULE, lw=0.5, zorder=0)
    ymax_b = 3.2
    bx.set_xlim(0, 180)
    bx.set_ylim(0, ymax_b)
    bx.set_xticks([0, 90, 180])
    bx.set_xticklabels([r"$0^\circ$", r"$90^\circ$", r"$180^\circ$"])
    bx.set_yticks([0, 1, 2, 3])
    bx.set_xlabel(r"angle of $q$ from major axis")
    bx.set_ylabel(r"half-width $h(q)$ $\big/$ r.m.s.\ spread")
    panel_tag(bx, "b", r"every direction")
    bx.text(90, 0.17, r"$\sigma_C(q)$", fontsize=FS_NOTE, ha="center", va="center")
    assert (h_m1 < h_m0).any() and h_m1.min() < floor     # the floor is not pointwise in q
    bx.annotate(r"$q$ of (a)", xy=(q_phi, ymax_b), xytext=(2.5, -1.5), textcoords="offset points",
                fontsize=FS_SMALL, color=GRAY, ha="left", va="top")

    # --- (c) ledger: root mean square over directions ----------------------------
    cx.set_xlim(0, 1)
    cx.set_ylim(0, ymax_b)
    cx.axis("off")
    x0, x1 = 0.035, 0.145
    cx.add_patch(Rectangle((x0, 0.0), x1 - x0, floor * u, fc=tint(TEAL, 0.20), ec="none",
                           zorder=1))
    marks = [(levels["ball"] * u, GRAY, r"ball"),
             (levels["box"] * u, CRIMSON, r"box"),
             (levels["mahal"] * u, PLUM, r"$\Sigma_C$"),
             (levels["sqrt"] * u, COBALT, r"$\Sigma_C^{1/2}$")]
    marks.sort(key=lambda t: -t[0])
    lab_y = [t[0] for t in marks]
    gap = 0.215
    lab_y[0] += 0.5 * gap
    for i in range(1, len(lab_y)):                      # push labels apart, top to bottom
        lab_y[i] = min(lab_y[i], lab_y[i - 1] - gap)
    for (y, col, lab), ly in zip(marks, lab_y):
        cx.plot([x0, x1], [y, y], color=col, lw=1.1, zorder=3, solid_capstyle="butt")
        cx.plot([x1 + 0.02, 0.25, 0.29], [y, ly, ly], color=col, lw=0.4, zorder=2)
        cx.text(0.31, ly, lab, color=col, fontsize=FS_NOTE, ha="left", va="center")
        cx.text(0.99, ly, rf"${y:.2f}$", color=col, fontsize=FS_NOTE, ha="right", va="center")
    cx.plot([x0, x1], [floor * u, floor * u], color=TEAL, lw=1.1, zorder=3, solid_capstyle="butt")
    cx.plot([x0, x1], [1.0, 1.0], color=INK, lw=1.1, zorder=3, solid_capstyle="butt")
    cx.text(0.20, floor * u + 0.035, r"$\sqrt{r_{\mathrm{eff}}}$", color=TEAL, fontsize=FS_NOTE,
            ha="left", va="center")
    cx.text(0.99, floor * u + 0.035, rf"${floor * u:.2f}$", color=TEAL, fontsize=FS_NOTE,
            ha="right", va="center")
    cx.text(0.20, 0.965, r"spread", color=INK, fontsize=FS_NOTE, ha="left", va="center")
    cx.text(0.99, 0.965, r"$1$", color=INK, fontsize=FS_NOTE, ha="right", va="center")
    cx.text(0.20, 0.50, r"\textit{no enclosing}", color=TEAL, fontsize=FS_SMALL, ha="left",
            va="center")
    cx.text(0.20, 0.29, r"\textit{ellipsoid}", color=TEAL, fontsize=FS_SMALL, ha="left",
            va="center")
    panel_tag(cx, "c", r"r.m.s.\ over $q$", dx=1)
    save(fig, "fig2_schatten_floor")


# ----------------------------------------------------------------------------
# F3  Bennett-Chebyshev bracket: two parabolas, two chords
# ----------------------------------------------------------------------------
def _bennett_excess(a, s2):
    """e^{B(a)} - 1 for the two-point law on {a, -s2/a}; stable for small arguments."""
    p = s2 / (a * a + s2)
    return p * np.expm1(a) + (1.0 - p) * np.expm1(-s2 / a)


def fig_bennett():
    """X in [l, u], E X = 0, Var X = s2.  The quadratic Q+ touching e^x at x- = -s2/u and
    meeting it at u dominates e^x on [l, u]; Q- touching at x+ = -s2/l and meeting it at l
    is dominated.  Their means depend on two moments only and equal the chord values at 0.
    """
    lo, up, s2 = -2.0, 1.6, 1.0
    xm, xp = -s2 / up, -s2 / lo
    assert lo <= xm < 0 < xp <= up and s2 <= -lo * up

    def quad(touch, meet):
        c = (math.exp(meet) - math.exp(touch) * (1 + meet - touch)) / (meet - touch)**2
        return lambda x: math.exp(touch) * (1 + (x - touch)) + c * (x - touch)**2

    Qp, Qm = quad(xm, up), quad(xp, lo)
    Mp, Mm = 1 + _bennett_excess(up, s2), 1 + _bennett_excess(lo, s2)
    pu, pl = s2 / (up**2 + s2), s2 / (lo**2 + s2)       # masses of the atoms at u and at l
    xs = np.linspace(lo, up, 4001)
    assert np.all(Qp(xs) - np.exp(xs) > -1e-12) and np.all(np.exp(xs) - Qm(xs) > -1e-12)
    # chord through the two atoms, read at the mean 0, equals the two-point expectation
    chord = lambda x0, x1: (math.exp(x0) * x1 - math.exp(x1) * x0) / (x1 - x0)
    assert math.isclose(chord(xm, up), Mp) and math.isclose(chord(lo, xp), Mm)
    assert 1.0 < Mm < Mp
    # the mean of Q+ under any law with these two moments is e^{kappa+}
    c_p = (math.exp(up) - math.exp(xm) * (1 + up - xm)) / (up - xm)**2
    assert math.isclose(math.exp(xm) * (1 - xm) + c_p * (s2 + xm**2), Mp)

    fig = new_figure(2.72)
    ax = axes_in(fig, 0.36, 0.44, 3.52, 2.00)
    bx = axes_in(fig, 4.58, 0.44, 1.60, 2.00)

    # --- (a) the sandwich -----------------------------------------------------
    x_all = np.linspace(lo - 0.32, up + 0.2, 500)
    ax.fill_between(xs, np.exp(xs), Qp(xs), color=tint(CRIMSON, 0.13), lw=0, zorder=1)
    ax.fill_between(xs, Qm(xs), np.exp(xs), color=tint(TEAL, 0.15), lw=0, zorder=1)
    xq = np.linspace(lo - 0.32, up, 400)
    ax.plot(xq, Qp(xq), color=CRIMSON, lw=0.7, zorder=3)
    xq = np.linspace(lo, up + 0.2, 400)
    ax.plot(xq, Qm(xq), color=TEAL, lw=0.7, zorder=3)
    ax.plot([xm, up], [math.exp(xm), math.exp(up)], color=CRIMSON, lw=0.8, ls=DASH, zorder=4)
    ax.plot([lo, xp], [math.exp(lo), math.exp(xp)], color=TEAL, lw=0.8, ls=DASH, zorder=4)
    ax.plot(x_all, np.exp(x_all), color=INK, lw=1.3, zorder=5)
    for x0 in (lo, xm, xp, up):
        ax.plot([x0, x0], [0, math.exp(x0)], color=RULE, lw=0.5, zorder=0)
    ax.plot([0, 0], [0, Mp], color=RULE, lw=0.5, zorder=0)
    # atoms, area proportional to probability
    k_area = 62.0
    ax.scatter([xm, up], [math.exp(xm), math.exp(up)], s=[k_area * (1 - pu), k_area * pu],
               color=CRIMSON, zorder=7, lw=0.5, edgecolor="white")
    ax.scatter([lo, xp], [math.exp(lo), math.exp(xp)], s=[k_area * pl, k_area * (1 - pl)],
               color=TEAL, zorder=7, lw=0.5, edgecolor="white")
    # the bracket at the mean
    ax.plot([0, 0], [Mm, Mp], color=PLUM, lw=2.0, zorder=8, solid_capstyle="butt")
    for y0 in (Mm, Mp):
        ax.plot([-0.045, 0.045], [y0, y0], color=PLUM, lw=0.9, zorder=8, solid_capstyle="butt")
    ax.plot([0], [1.0], marker="o", ms=2.6, color=INK, zorder=8)

    ax.set_xlim(lo - 0.32, up + 0.2)
    ax.set_ylim(0, 5.45)
    ax.set_xticks([lo, xm, 0, xp, up])
    ax.set_xticklabels([r"$\ell_c$", r"$-\sigma^2/u_c$", r"$0$", r"$-\sigma^2/\ell_c$", r"$u_c$"])
    ax.set_yticks([0, 1, 2, 3, 4, 5])
    ax.set_xlabel(r"centred score $x$")
    panel_tag(ax, "a", r"$Q_-\le e^x\le Q_+$ on $[\ell_c,u_c]$; chords read at the mean")

    ax.text(1.715, 5.22, r"$e^x$", fontsize=FS_NOTE, ha="left", va="center")
    ax.text(-1.97, 1.20, r"$Q_+$", color=CRIMSON, fontsize=FS_NOTE, ha="left", va="bottom")
    ax.text(1.835, Qm(1.8), r"$Q_-$", color=TEAL, fontsize=FS_NOTE, ha="left", va="center")
    ax.text(-1.02, 3.02, r"$e^{B(\ell_c)}\le\ e^{\kappa_C}\le\ e^{B(u_c)}$", color=PLUM,
            fontsize=FS_TAG, ha="center", va="bottom")
    leader(ax, (-0.72, 2.93), (-0.035, Mp + 0.03), color=PLUM)
    on_chord = lambda x0, x1, x: math.exp(x0) + (math.exp(x1) - math.exp(x0)) * (x - x0) / (x1 - x0)
    ax.text(0.86, on_chord(xm, up, 0.86) + 0.07, r"upper law", color=CRIMSON, fontsize=FS_SMALL,
            ha="right", va="bottom", rotation_mode="anchor",
            rotation=page_angle(ax, (xm, math.exp(xm)), (up, math.exp(up))))
    ax.text(-0.75, on_chord(lo, xp, -0.75) + 0.07, r"lower law", color=TEAL, fontsize=FS_SMALL,
            ha="center", va="bottom", rotation_mode="anchor",
            rotation=page_angle(ax, (lo, math.exp(lo)), (xp, math.exp(xp))))

    # --- (b) width against scale ----------------------------------------------
    t = np.geomspace(0.02, 2.6, 300)
    delta = t * (up - lo)
    width = (np.log1p(_bennett_excess(t * up, t * t * s2))
             - np.log1p(_bennett_excess(t * lo, t * t * s2)))
    cubic = (t * t * s2) * delta / 6.0 * (1.0 - s2 / abs(lo * up))
    hoeff = delta**2 / 8.0
    small = t < 0.06
    assert np.allclose(width[small], cubic[small], rtol=0.03)
    assert np.all(width < hoeff)
    bx.loglog(delta, hoeff, color=GRAY, lw=0.9, zorder=2)
    bx.loglog(delta, cubic, color=PLUM, lw=0.7, ls=DASH, zorder=3)
    bx.loglog(delta, width, color=PLUM, lw=1.3, zorder=4)
    w1 = math.log(Mp) - math.log(Mm)
    bx.plot([up - lo], [w1], marker="o", ms=3.4, mfc="white", mec=INK, mew=0.7, zorder=6)
    bx.set_xlim(delta[0], delta[-1])
    bx.set_ylim(2e-6, 20)
    bx.set_xlabel(r"range $\Delta=u_c-\ell_c$")
    bx.set_yticks([1e-5, 1e-3, 1e-1, 1e1])
    bx.minorticks_off()
    bx.set_xticks([0.1, 1, 10][:2])
    panel_tag(bx, "b", r"width $B(u_c)-B(\ell_c)$")
    bx.text(0.115, 1.5 * 0.115**2 / 8, r"$\Delta^2/8$", color=GRAY, fontsize=FS_NOTE, ha="left",
            va="bottom", rotation=page_angle(bx, (0.1, 0.1**2 / 8), (1.0, 1 / 8)),
            rotation_mode="anchor")
    bx.text(8.6, 6.5e-6, r"$\dfrac{\sigma^2\Delta}{6}\Bigl(1-\dfrac{\sigma^2}{|\ell_cu_c|}\Bigr)$",
            color=PLUM, fontsize=FS_NOTE, ha="right", va="bottom")
    # slope marks: a run of one decade is too long here, so use a factor 2.2
    for x0, k, col, lab_dx in ((0.105, 3, PLUM, 1.13),):
        x1 = x0 * 2.2
        y0 = 0.82 * (x0 / (up - lo))**3 * s2 * (up - lo) / 6.0 * (1.0 - s2 / abs(lo * up))
        bx.plot([x0, x1, x1], [y0, y0, y0 * (x1 / x0)**k], color=col, lw=0.5, zorder=3)
        bx.text(x1 * lab_dx, y0 * (x1 / x0)**(k / 2), rf"${k}$", color=col, fontsize=FS_SMALL,
                ha="left", va="center")
    print(f"    bennett: e^k- = {Mm:.4f}, e^k+ = {Mp:.4f}, width = {w1:.4f}, "
          f"cubic term = {s2 * (up - lo) / 6 * (1 - s2 / abs(lo * up)):.4f}, "
          f"Hoeffding = {(up - lo)**2 / 8:.3f}")
    save(fig, "fig3_bennett_bracket")


# ----------------------------------------------------------------------------
# F4  Rotary dephasing: a sum of unit phasors never leaves a circle
# ----------------------------------------------------------------------------
def fig_rope():
    """S_m = sum_{j<m} e^{ij Omega} = c (1 - e^{im Omega}), c = 1/(1 - e^{i Omega}): every partial
    sum lies on the circle of centre c through 0, of diameter 1/|sin(Omega/2)|.  Hence
    |D_n(Omega)| = |S_n|/n = |sin(n Omega/2)| / (n |sin(Omega/2)|) <= 1/(n |sin(Omega/2)|).

    Panel (b): omega_f = Theta^{-2f/D}, f = 1..D/2.  D_n(2 omega_f) first vanishes at
    n omega_f = pi, where the Gram block of plane f is exactly isotropic (Theorem 5(iii)).
    """
    omega, n_steps, n_more = 0.56, 8, 3
    c = 1.0 / (1.0 - np.exp(1j * omega))
    rho = abs(c)
    S = c * (1.0 - np.exp(1j * omega * np.arange(n_steps + n_more + 1)))
    assert np.allclose(np.abs(np.diff(S)), 1.0)                       # unit steps
    assert np.allclose(np.abs(S - c), rho)                            # all on one circle
    assert math.isclose(2 * rho, 1 / math.sin(omega / 2))             # its diameter
    assert math.isclose(abs(S[n_steps]), abs(math.sin(n_steps * omega / 2)) / math.sin(omega / 2))

    fig = new_figure(2.62)
    ax = axes_in(fig, 0.04, 0.06, 2.50, 2.36)
    bx = axes_in(fig, 3.18, 0.44, 2.62, 1.90)
    cb = axes_in(fig, 5.93, 0.44, 0.075, 1.90)

    # --- (a) the phasor polygon ---------------------------------------------------
    ax.set_aspect("equal")
    ax.axis("off")
    ax.add_patch(Circle((c.real, c.imag), rho, fc=tint(COBALT, 0.05), ec=RULE, lw=0.6, zorder=1))
    far = 2 * c                                                       # antipode of the origin
    ax.plot([0, far.real], [0, far.imag], color=TEAL, lw=0.7, ls=DASH, zorder=3)
    ax.plot([c.real, S[1].real], [c.imag, S[1].imag], color=RULE, lw=0.5, zorder=2)
    a0 = math.degrees(math.atan2(S[0].imag - c.imag, S[0].real - c.real))
    a1 = math.degrees(math.atan2(S[1].imag - c.imag, S[1].real - c.real))
    arc = np.radians(np.linspace(a0, a1, 30))
    ax.plot(c.real + 0.42 * np.cos(arc), c.imag + 0.42 * np.sin(arc), color=GRAY, lw=0.5, zorder=2)
    mid = math.radians(0.5 * (a0 + a1))
    ax.text(c.real + 0.62 * math.cos(mid), c.imag + 0.62 * math.sin(mid), r"$\Omega$",
            fontsize=FS_NOTE, color=GRAY, ha="center", va="center")
    for k in range(n_steps, n_steps + n_more):                        # the walk goes on
        ax.plot([S[k].real, S[k + 1].real], [S[k].imag, S[k + 1].imag], color=RULE, lw=0.8,
                zorder=3)
    ax.plot(S[n_steps + 1:].real, S[n_steps + 1:].imag, ls="none", marker="o", ms=1.8,
            color=RULE, zorder=3)
    ax.plot([0, S[n_steps].real], [0, S[n_steps].imag], color=PLUM, lw=1.3, zorder=4,
            solid_capstyle="butt")
    for k in range(n_steps):
        vec(ax, (S[k].real, S[k].imag), (S[k + 1].real, S[k + 1].imag), color=INK, lw=0.9,
            head=3.6, zorder=5)
    ax.plot(S[:n_steps + 1].real, S[:n_steps + 1].imag, ls="none", marker="o", ms=2.2, color=INK,
            zorder=6)
    ax.plot([c.real], [c.imag], marker="o", ms=1.6, color=GRAY, zorder=3)

    ax.text(-0.10, -0.06, r"$0$", fontsize=FS_NOTE, ha="right", va="top")
    ax.text(0.5, -0.11, r"$1$", fontsize=FS_SMALL, ha="center", va="top")
    sn = S[n_steps]
    ax.text(0.72 * sn.real + 0.10, 0.72 * sn.imag, r"$n\,D_n(\Omega)$", fontsize=FS_NOTE,
            color=PLUM, ha="left", va="center")
    ax.text(0.62 * far.real + 0.13, 0.62 * far.imag, r"$\dfrac{1}{|\sin(\Omega/2)|}$", color=TEAL,
            fontsize=FS_NOTE, ha="left", va="center")
    ax.set_xlim(c.real - rho - 0.42, c.real + rho + 0.42)
    ax.set_ylim(-0.45, c.imag + rho + 0.62)
    panel_tag(ax, "a", r"$n\,D_n(\Omega)=\sum_{j<n}e^{\mathrm{i}j\Omega}$ stays on one circle", dx=2,
              dy=7.0 - 72 * (2.42 - 2.34))

    # --- (b) coherence left in plane f at context length n --------------------------
    d, theta = 64, 1.0e6
    TH, KD = SYM["ropebase"], SYM["keydim"]
    f = np.arange(1, d // 2 + 1)
    w = theta ** (-2.0 * f / d)
    x = np.linspace(4.0, 20.0, 1280)
    n = np.round(2.0 ** x)
    N, W = np.meshgrid(n, w)
    D = np.abs(np.sin(N * W)) / (N * np.abs(np.sin(W)))               # |D_n(2 omega_f)|
    assert D.max() <= 1 + 1e-9 and np.all(D <= 1.0 / (N * np.abs(np.sin(W))) + 1e-12)
    cmap = LinearSegmentedColormap.from_list("ink", ["#FFFFFF", tint(COBALT, 0.55), NAVY])
    im = bx.imshow(D, origin="lower", aspect="auto", cmap=cmap, vmin=0, vmax=1,
                   extent=(x[0], x[-1], 0.5, d // 2 + 0.5), interpolation="nearest",
                   rasterized=True, zorder=1)
    slope = d * math.log(2) / (2 * math.log(theta))                   # planes per doubling
    front = lambda xx: (d / 2) * (xx * math.log(2) - math.log(math.pi)) / math.log(theta)
    for xx in (6.0, 12.0, 18.0):                                      # n omega_f = pi on the line
        assert math.isclose(2.0**xx * theta ** (-2.0 * front(xx) / d), math.pi)
    bx.plot(x, front(x), color=INK, lw=0.8, zorder=3)
    bx.set_xlim(x[0], x[-1])
    bx.set_ylim(0.5, d // 2 + 0.5)
    bx.set_xticks([4, 8, 12, 16, 20])
    bx.set_xticklabels([rf"$2^{{{k}}}$" for k in (4, 8, 12, 16, 20)])
    bx.set_yticks([1, 8, 16, 24, 32])
    bx.set_xlabel(r"context length $n$")
    bx.set_ylabel(r"rotary plane $f$\quad($\omega_f=" + TH + r"^{-2f/" + KD + r"}$)")
    for sp in ("top", "right"):
        bx.spines[sp].set_visible(True)
    panel_tag(bx, "b", r"$|D_n(2\omega_f)|$,\ \ $" + KD + r"=64$, $" + TH + r"=10^6$")
    bx.text(7.2, 26.5, r"coherent", color="white", fontsize=FS_NOTE, ha="center", va="center")
    bx.text(14.6, 12.4, r"dephased", color=INK, fontsize=FS_NOTE, ha="left", va="center")
    xa = 12.4
    bx.annotate(r"$n\,\omega_f=\pi$", xy=(xa, front(xa)), xytext=(-16, 11),
                textcoords="offset points", fontsize=FS_NOTE, ha="right", va="bottom",
                color="white")
    bx.text(19.6, 6.6, r"front advances", fontsize=FS_SMALL, ha="right", va="center")
    bx.text(19.6, 4.3, r"$\frac{" + KD + r"\ln 2}{2\ln" + TH + r"}\approx0.025\," + KD
            + r"$\ \,planes", fontsize=FS_SMALL, ha="right", va="center")
    bx.text(19.6, 2.0, r"per doubling of $n$", fontsize=FS_SMALL, ha="right", va="center")
    fig.colorbar(im, cax=cb, ticks=[0, 0.5, 1])
    cb.tick_params(length=2, width=0.4, pad=2)
    cb.set_yticklabels([r"$0$", r"", r"$1$"])
    for sp in cb.spines.values():
        sp.set_linewidth(0.4)
    print(f"    rope: {slope:.3f} planes per doubling at D = {d} ({slope / d:.4f} D); planes past "
          f"their first zero at n = 2^10, 2^13: {front(10):.1f}, {front(13):.1f}")
    save(fig, "fig4_rope_dephasing")


# ----------------------------------------------------------------------------
# F5  Frobenius energy against nuclear mass
# ----------------------------------------------------------------------------
def fig_trap():
    """lambda_m = m^{-0.85}, d = 128.  A rank-r certificate pays sum_{m>r} lambda_m where
    the true residual is (sum_{m>r} lambda_m^2)^{1/2}; their ratio is sqrt(r_nuc(>r)) <= sqrt(d-r).
    """
    d, gamma = 128, 0.85
    lam = np.arange(1, d + 1, dtype=float) ** (-gamma)
    r = np.arange(0, d + 1)
    energy = np.concatenate([[0.0], np.cumsum(lam**2)]) / np.sum(lam**2)
    nuclear = np.concatenate([[0.0], np.cumsum(lam)]) / np.sum(lam)
    r90e = int(np.argmax(energy >= 0.9))
    r90n = int(np.argmax(nuclear >= 0.9))
    tail1 = np.array([lam[k:].sum() for k in range(d)])
    tail2 = np.sqrt(np.array([(lam[k:]**2).sum() for k in range(d)]))
    infl = tail1 / tail2                               # r = 0 .. d-1
    assert np.all(infl <= np.sqrt(d - r[:-1]) + 1e-12) and np.all(infl >= 1 - 1e-12)
    assert np.all(energy >= nuclear - 1e-12)

    fig = new_figure(2.62)
    ax = axes_in(fig, 0.42, 0.42, 3.34, 1.92)
    bx = axes_in(fig, 4.26, 0.42, 1.92, 1.92)

    ax.fill_between(r, nuclear, energy, color=tint(PLUM, 0.14), lw=0, zorder=1)
    ax.axhline(0.9, color=RULE, lw=0.5, zorder=0)
    for x0, col in ((r90e, COBALT), (r90n, CRIMSON)):
        ax.plot([x0, x0], [0, 0.9], color=col, lw=0.5, ls=DOT, zorder=2)
    ax.plot(r, nuclear, color=CRIMSON, lw=1.25, zorder=4)
    ax.plot(r, energy, color=COBALT, lw=1.25, zorder=4)
    ax.plot([r90e, r90n], [0.9, 0.9], ls="none", marker="o", ms=3.4, mfc="white", mec=INK,
            mew=0.7, zorder=6)
    ax.set_xlim(0, d)
    ax.set_ylim(0, 1.2)
    ax.spines["left"].set_bounds(0, 1.0)
    ax.set_xticks([0, 32, 64, 96, 128])
    ax.set_yticks([0, 0.5, 0.9, 1.0])
    ax.set_yticklabels([r"$0$", r"$0.5$", r"$0.9$", r"$1$"])
    ax.set_xlabel(r"rank $r$ kept")
    ax.set_ylabel(r"share captured")
    panel_tag(ax, "a", r"$\lambda_i\propto i^{-0.85}$, $" + SYM["keydim"] + r"=128$")
    ax.text(20, 1.045, r"energy $\ \sum_{i\le r}\lambda_i^2\big/\sum_i\lambda_i^2$", color=COBALT,
            fontsize=FS_NOTE, ha="left", va="bottom")
    ax.text(84, 0.50, r"nuclear $\ \sum_{i\le r}\lambda_i\big/\sum_i\lambda_i$", color=CRIMSON,
            fontsize=FS_NOTE, ha="right", va="top")
    ax.plot([r90e, r90n], [0.9, 0.9], color=PLUM, lw=1.1, zorder=5, solid_capstyle="butt")
    ax.text(0.5 * (r90e + r90n), 0.868, rf"${r90n - r90e}$ coordinates", color=PLUM,
            fontsize=FS_SMALL, ha="center", va="top")
    ax.annotate(rf"$r_{{90}}^E={r90e}$", xy=(r90e, 0), xytext=(3, 4), textcoords="offset points",
                color=COBALT, fontsize=FS_NOTE, ha="left", va="bottom")
    ax.annotate(rf"$r_{{90}}^N={r90n}$", xy=(r90n, 0), xytext=(3, 4), textcoords="offset points",
                color=CRIMSON, fontsize=FS_NOTE, ha="left", va="bottom")

    bx.plot(r[:-1], np.sqrt(d - r[:-1]), color=GRAY, lw=0.8, ls=DASH, zorder=2)
    bx.plot(r[:-1], infl, color=PLUM, lw=1.25, zorder=4)
    bx.plot([d // 2], [infl[d // 2]], marker="o", ms=3.4, mfc="white", mec=INK, mew=0.7, zorder=6)
    bx.set_xlim(0, d)
    bx.set_ylim(0, 12)
    bx.set_xticks([0, 64, 128])
    bx.set_yticks([0, 4, 8, 12])
    bx.set_xlabel(r"rank $r$ kept")
    panel_tag(bx, "b", r"certificate $/$ true residual")
    bx.text(50, 10.1, r"$\sqrt{" + SYM["keydim"] + r"-r}$", color=GRAY, fontsize=FS_NOTE,
            ha="left", va="bottom")
    bx.text(40, 5.9, r"$\sqrt{r_{\mathrm{nuc}}}$", color=PLUM, fontsize=FS_NOTE, ha="center",
            va="top")
    bx.annotate(rf"${infl[d // 2]:.1f}$ at $r={SYM['keydim']}/2$", xy=(d // 2, infl[d // 2]),
                xytext=(5, 4),
                textcoords="offset points", fontsize=FS_SMALL, ha="left", va="bottom")
    print(f"    trap: r90E = {r90e}, r90N = {r90n}, inflation at r = d/2: {infl[d // 2]:.2f} "
          f"(bound {math.sqrt(d / 2):.2f}), max {infl.max():.2f} at r = {int(infl.argmax())}")
    save(fig, "fig5_nuclear_trap")


# ----------------------------------------------------------------------------
# F6  Tilt collapse: two gaps of one convex function
# ----------------------------------------------------------------------------
def fig_tilt():
    """K(t) = log sum_j p_a(j) e^{t ds_j} is the cumulant generating function of the score shift
    under the anchor attention.  log ESS = 2 K(1) - K(2) is minus twice the gap between the
    chord over [0, 2] and the curve at 1; KL(p || p_a) = K'(1) - K(1) is the drop of the
    tangent at 1 below K(0) = 0.  For a Gaussian shift K = V(0) t^2 / 2, both gaps are V(0)/2.
    """
    m, sigma = 64, 1.15
    z = np.array([NormalDist().inv_cdf((j + 0.5) / m) for j in range(m)])
    z = (z - z.mean()) / z.std()

    def g(t, sig=sigma):
        t = np.atleast_1d(np.asarray(t, dtype=float))
        a = np.outer(t, sig * z)
        top = a.max(axis=1, keepdims=True)
        return (top[:, 0] + np.log(np.mean(np.exp(a - top), axis=1)))

    def dg(t, sig=sigma):
        a = t * sig * z
        wt = np.exp(a - a.max())
        return float((wt * sig * z).sum() / wt.sum())

    g1, g2 = float(g(1.0)[0]), float(g(2.0)[0])
    log_ess = 2 * g1 - g2
    kl = dg(1.0) - g1
    # cross-checks against the definitions
    pa = np.full(m, 1.0 / m)
    p = pa * np.exp(sigma * z - g1)
    assert math.isclose(p.sum(), 1.0)
    assert math.isclose(1.0 / np.sum(p**2 / pa), math.exp(log_ess))
    assert math.isclose(float(np.sum(p * np.log(p / pa))), kl)

    fig = new_figure(2.56)
    ax = axes_in(fig, 0.42, 0.42, 3.10, 1.86)
    bx = axes_in(fig, 4.22, 0.42, 1.96, 1.86)

    t = np.linspace(-0.66, 2.22, 400)
    ax.axhline(0, color=RULE, lw=0.5, zorder=0)
    ax.plot([0, 2], [0, g2], color=GRAY, lw=0.7, ls=DASH, zorder=2)
    tt = np.array([-0.05, 1.55])
    ax.plot(tt, g1 + dg(1.0) * (tt - 1.0), color=TEAL, lw=0.7, zorder=2)
    ax.plot(t, g(t), color=INK, lw=1.3, zorder=4)
    ax.plot([1, 1], [g1, 0.5 * g2], color=PLUM, lw=2.0, zorder=5, solid_capstyle="butt")
    ax.plot([0, 0], [-kl, 0], color=TEAL, lw=2.0, zorder=5, solid_capstyle="butt")
    ax.plot([0, 1, 2], [0, g1, g2], ls="none", marker="o", ms=3.4, mfc="white", mec=INK, mew=0.7,
            zorder=7)
    ax.set_xlim(-0.66, 2.22)
    ax.set_ylim(-0.95, 3.25)
    ax.set_xticks([0, 1, 2])
    ax.set_xticklabels([r"$0$", r"$1$", r"$2$"])
    ax.set_yticks([0, 1, 2, 3])
    ax.set_xlabel(r"tilt $t$")
    panel_tag(ax, "a", r"$K(t)=\log\sum_j p_a(j)\,e^{t\,\delta s_j}$")
    ax.text(0.30, 1.86, r"$\tfrac12\log(1/\mathrm{ESS})$", color=PLUM, fontsize=FS_NOTE,
            ha="center", va="bottom")
    leader(ax, (0.42, 1.80), (0.985, 0.5 * g2 + 0.04), color=PLUM)
    ax.text(-0.06, -0.5 * kl, r"$\mathrm{KL}(p\,\|\,p_a)$", color=TEAL, fontsize=FS_NOTE,
            ha="right", va="center")
    ax.text(1.60, 0.80 * g2 + 0.07, r"chord", color=GRAY, fontsize=FS_SMALL, ha="center",
            va="bottom", rotation=page_angle(ax, (0, 0), (2, g2)), rotation_mode="anchor")
    ax.text(1.59, g1 + dg(1.0) * 0.55 - 0.02, r"tangent at $t=1$", color=TEAL,
            fontsize=FS_SMALL, ha="left", va="center")
    ax.text(2.02, g2 + 0.12, r"$K$", fontsize=FS_NOTE, ha="right", va="bottom")

    # --- (b) the second-order law ---------------------------------------------------
    sg = np.linspace(0.0, 2.3, 300)
    bx.semilogy(sg, np.exp(-sg**2), color=INK, lw=1.2, zorder=4)
    exact = np.array([math.exp(2 * g(1.0, s_)[0] - g(2.0, s_)[0]) for s_ in sg])
    bx.semilogy(sg, exact, color=COBALT, lw=0.9, ls=DASH, zorder=3)
    two = np.cosh(sg)**2 / np.cosh(2 * sg)
    bx.semilogy(sg, two, color=GRAY, lw=0.8, ls=DASH, zorder=2)
    assert np.all(exact >= 1.0 / m - 1e-12) and np.all(two >= 0.5 - 1e-12)
    bx.set_xlim(0, 2.3)
    bx.set_ylim(4e-3, 1.25)
    bx.set_xticks([0, 1, 2])
    bx.set_yticks([1e-2, 1e-1, 1])
    bx.minorticks_off()
    bx.set_xlabel(r"$V(0)^{1/2}$\ \ (nats)")
    panel_tag(bx, "b", r"$\mathrm{ESS}=e^{\,2K(1)-K(2)}$")
    bx.text(1.55, 0.026, r"Gaussian shift: $e^{-V(0)}$", fontsize=FS_SMALL, ha="right",
            va="center")
    assert np.all(exact >= np.exp(-sg**2) - 1e-12)          # finite supports decay more slowly
    bx.text(2.27, 0.60, r"two rows", color=GRAY, fontsize=FS_SMALL, ha="right", va="bottom")
    bx.text(2.27, 0.185, r"64 rows", color=COBALT, fontsize=FS_SMALL, ha="right", va="bottom")
    print(f"    tilt: sigma = {sigma}: log ESS = {log_ess:.4f} (-sigma^2 = {-sigma**2:.4f}), "
          f"KL = {kl:.4f} (sigma^2/2 = {sigma**2 / 2:.4f})")
    save(fig, "fig6_tilt_collapse")


# ----------------------------------------------------------------------------
# F7  Frozen l2: where the mass lives
# ----------------------------------------------------------------------------
def _rem_tails(n: int, b: float, draws: int, seed: int = 20261211):
    """Phase-II REM weights.  Returns the grid k and, per draw, the remaining l1 share and the
    remaining l2 norm ratio after reading the k heaviest rows, and the rows needed to bring
    each below 1/2 and 1/4."""
    key = hashlib.sha1(f"rem-v2-{n}-{b}-{draws}-{seed}".encode()).hexdigest()[:16]
    cache = Path(tempfile.gettempdir()) / "geomcert_fig_cache" / f"rem_{key}.npz"
    if cache.exists():
        z = np.load(cache)
        return z["ks"], z["l1"], z["l2"], z["need1"], z["need2"]
    ktop = min(n, 1 << 16)
    ks = np.unique(np.round(np.geomspace(1, ktop, 160)).astype(int))
    l1 = np.empty((draws, len(ks)))
    l2 = np.empty((draws, len(ks)))
    need1 = np.full((draws, 2), np.nan)
    need2 = np.full((draws, 2), np.nan)
    for i in range(draws):
        rng = np.random.default_rng([seed, n, i])
        sc = b * math.sqrt(2.0 * math.log(n)) * rng.standard_normal(n)
        wt = np.exp(sc - sc.max())
        z1, z2 = wt.sum(), (wt * wt).sum()
        top = np.sort(np.partition(wt, n - ktop)[n - ktop:])[::-1] if ktop < n else np.sort(wt)[::-1]
        r1 = 1.0 - np.cumsum(top) / z1
        r2 = np.sqrt(np.maximum(1.0 - np.cumsum(top * top) / z2, 0.0))
        l1[i], l2[i] = r1[ks - 1], r2[ks - 1]
        for j, eps in enumerate((0.5, 0.25)):
            a1, a2 = int(np.argmax(r1 <= eps)), int(np.argmax(r2 <= eps))
            if r1[a1] <= eps:
                need1[i, j] = a1 + 1
            if r2[a2] <= eps:
                need2[i, j] = a2 + 1
    cache.parent.mkdir(parents=True, exist_ok=True)
    np.savez(cache, ks=ks, l1=l1, l2=l2, need1=need1, need2=need2)
    return ks, l1, l2, need1, need2


def fig_frozen():
    """Rows at level x (score x * s_max) number n^{1-x^2}, 0 <= x <= 1, and each weighs n^{2bx}.
    Mass at level x:  n^{1 - x^2 + 2bx}, largest at x = b: carried by n^{1-b^2} rows.
    Squared mass:     n^{1 - x^2 + 4bx}, largest at x = min(2b, 1): for b > 1/2 at the edge.
    """
    b = 0.72                                   # the parameter gamma of the text
    G = SYM["gamma"]
    assert 0.5 < b < 1.0
    fig = new_figure(2.62)
    ax = axes_in(fig, 0.40, 0.42, 1.82, 1.90)
    bx = axes_in(fig, 2.72, 0.42, 1.62, 1.90)
    cx = axes_in(fig, 4.84, 0.42, 1.34, 1.90)

    # --- (a) exponents by level -------------------------------------------------------
    x = np.linspace(0, 1, 200)
    xo = np.linspace(1, 1.62, 100)
    cnt = lambda v: 1 - v**2
    m1 = lambda v: 1 - v**2 + 2 * b * v
    m2 = lambda v: 1 - v**2 + 4 * b * v
    assert math.isclose(m1(b), 1 + b * b) and math.isclose(m2(1.0), 4 * b)
    assert np.all(np.diff(m2(x)) > 0) and abs(x[np.argmax(m1(x))] - b) < 0.01
    ax.axvspan(1.0, 1.62, color=PALE, lw=0, zorder=0)
    ax.axvline(1.0, color=INK, lw=0.5, zorder=1)
    ax.plot(xo, m1(xo), color=CRIMSON, lw=0.6, ls=DASH, zorder=2)
    ax.plot(xo, m2(xo), color=COBALT, lw=0.6, ls=DASH, zorder=2)
    ax.plot(x, cnt(x), color=GRAY, lw=0.9, zorder=3)
    ax.plot(x, m1(x), color=CRIMSON, lw=1.25, zorder=4)
    ax.plot(x, m2(x), color=COBALT, lw=1.25, zorder=4)
    ax.plot([b, b], [0, m1(b)], color=CRIMSON, lw=0.5, ls=DOT, zorder=2)
    ax.plot([b, 1.0], [cnt(b), 0.0], ls="none", marker="o", ms=2.6, color=GRAY, zorder=5,
            clip_on=False)
    ax.plot([b, 1.0], [m1(b), m2(1.0)], ls="none", marker="o", ms=3.4, mfc="white", mec=INK,
            mew=0.7, zorder=7)
    ax.plot([2 * b], [m2(2 * b)], marker="o", ms=2.4, mfc="white", mec=COBALT, mew=0.5, zorder=6)
    ax.set_xlim(0, 1.62)
    ax.set_ylim(0, 3.3)
    ax.set_xticks([0, b, 1.0, 2 * b])
    ax.set_xticklabels([r"$0$", r"$" + G + r"$", r"$1$", r"$2" + G + r"$"])
    ax.set_yticks([0, 1, 2, 3])
    ax.set_xlabel(r"level $x=G_j/\sqrt{2\log n}$")
    ax.set_ylabel(r"exponent of $n$")
    panel_tag(ax, "a", r"where the mass lives")
    ax.text(0.05, 0.62, r"rows", color=GRAY, fontsize=FS_NOTE, ha="left", va="center")
    ax.text(0.47, 1.20, r"mass", color=CRIMSON, fontsize=FS_NOTE, ha="center", va="center")
    ax.text(0.05, 2.98, r"squared mass", color=COBALT, fontsize=FS_NOTE, ha="left", va="center")
    ax.text(b - 0.05, cnt(b) - 0.05, r"$n^{1-" + G + r"^2}$", color=GRAY, fontsize=FS_SMALL, ha="right",
            va="top")
    ax.text(1.05, 0.13, r"$n^{0}$", color=GRAY, fontsize=FS_SMALL, ha="left", va="center")
    ax.text(1.31, 2.05, r"\textit{no rows}", color=GRAY, fontsize=FS_SMALL, ha="center",
            va="center")

    # --- (b) tails at one length ------------------------------------------------------
    n0 = 1 << 16
    ks, l1, l2, _, _ = _rem_tails(n0, b, 400)
    q = lambda a: np.quantile(a, [0.25, 0.5, 0.75], axis=0)
    q1, q2 = q(l1), q(l2)
    bx.fill_between(ks, q1[0], q1[2], color=tint(CRIMSON, 0.22), lw=0, zorder=1)
    bx.fill_between(ks, np.maximum(q2[0], 1e-6), q2[2], color=tint(COBALT, 0.22), lw=0, zorder=1)
    bx.loglog(ks, q1[1], color=CRIMSON, lw=1.25, zorder=3)
    bx.loglog(ks, q2[1], color=COBALT, lw=1.25, zorder=3)
    bx.set_xlim(1, n0)
    bx.set_ylim(1e-3, 1.4)
    bx.set_xticks([1, 1e2, 1e4])
    bx.set_yticks([1e-3, 1e-2, 1e-1, 1])
    bx.minorticks_off()
    bx.set_xlabel(r"rows read $K$")
    panel_tag(bx, "b", r"what is left,\ $n=2^{16}$")
    bx.text(2.6e3, 0.19, r"$\|p_{C_K}\|_1$", color=CRIMSON, fontsize=FS_NOTE, ha="left",
            va="bottom")
    bx.text(1.6, 0.016, r"$\dfrac{\|p_{C_K}\|_2}{\|p\|_2}$", color=COBALT, fontsize=FS_NOTE,
            ha="left", va="center")
    i32 = int(np.argmin(np.abs(ks - 32)))
    print(f"    frozen: n = 2^16, b = {b}: after k = {ks[i32]} rows the median l1 share left is "
          f"{q1[1][i32]:.3f}, the l2 ratio {q2[1][i32]:.3f}")

    # --- (c) rows needed against length ---------------------------------------------
    lgs = [10, 12, 14, 16, 18, 20]
    med1, med2 = [], []
    for lg in lgs:
        _, _, _, need1, need2 = _rem_tails(1 << lg, b, 400 if lg == 16 else (200 if lg < 20 else 96))
        med1.append(np.nanquantile(need1, [0.25, 0.5, 0.75], axis=0))
        med2.append(np.nanquantile(need2, [0.25, 0.5, 0.75], axis=0))
    med1, med2 = np.array(med1), np.array(med2)               # [length, quantile, eps]
    ns = 2.0 ** np.array(lgs)
    for med, col in ((med1, CRIMSON), (med2, COBALT)):
        cx.fill_between(ns, med[:, 0, 0], med[:, 2, 0], color=tint(col, 0.22), lw=0, zorder=1)
        cx.loglog(ns, med[:, 1, 0], color=col, lw=1.25, zorder=3, marker="o", ms=2.2, mfc=col,
                  mec=col)
    ref = 4.2 * med1[0, 1, 0] * (ns / ns[0]) ** (1 - b * b)
    cx.loglog(ns, ref, color=GRAY, lw=0.6, ls=DOT, zorder=2)
    cx.set_xlim(ns[0] / 1.5, ns[-1] * 1.5)
    cx.set_ylim(0.22, 2e3)
    cx.spines["left"].set_bounds(1, 2e3)
    cx.set_xticks([2.0**10, 2.0**15, 2.0**20])
    cx.set_xticklabels([r"$2^{10}$", r"$2^{15}$", r"$2^{20}$"])
    cx.set_yticks([1, 10, 100, 1000])
    cx.minorticks_off()
    cx.set_xlabel(r"length $n$")
    panel_tag(cx, "c", r"least $K$ for $\varrho=\tfrac12$")
    cx.text(ns[2], ref[2] * 1.25, r"$n^{1-" + G + r"^2}$", color=GRAY, fontsize=FS_SMALL, ha="center",
            va="bottom", rotation=page_angle(cx, (ns[0], ref[0]), (ns[-1], ref[-1])),
            rotation_mode="anchor")
    cx.text(ns[-1] * 1.25, med1[3, 0, 0] * 0.50, r"$\|p_{C_K}\|_1\le\tfrac12$", color=CRIMSON,
            fontsize=FS_NOTE, ha="right", va="center")
    cx.text(ns[-1] * 1.25, 0.47, r"$\|p_{C_K}\|_2\le\tfrac12\|p\|_2$", color=COBALT,
            fontsize=FS_NOTE, ha="right", va="center")
    print("    frozen: median rows to halve  l1: " + " ".join(f"{v:.0f}" for v in med1[:, 1, 0])
          + " | l2: " + " ".join(f"{v:.0f}" for v in med2[:, 1, 0]))
    print("    frozen: median rows to quarter l1: " + " ".join(f"{v:.0f}" for v in med1[:, 1, 1])
          + " | l2: " + " ".join(f"{v:.0f}" for v in med2[:, 1, 1]))
    print("    frozen: quartiles of the l2 count: " + " ".join(
        f"{lo:.0f}-{hi:.0f}" for lo, hi in zip(med2[:, 0, 0], med2[:, 2, 0])))
    fit = np.polyfit(np.log(ns), np.log(med1[:, 1, 0]), 1)[0]
    print(f"    frozen: fitted growth of the l1 count n^{fit:.2f}; 1 - b^2 = {1 - b * b:.2f}")
    save(fig, "fig7_frozen_l2")


# ----------------------------------------------------------------------------
# F8  RMSNorm: similar triangles
# ----------------------------------------------------------------------------
def fig_rmsnorm():
    """Central projection from 0 (RMSNorm with eps = 0 and unit gain: y -> sqrt(D_r) y/|y|).
    y + (radial part of delta) lies on the ray through y and has the same image.  The ray through
    y + P_perp delta meets the tangent plane of the sphere of radius sqrt(D_r) at
    sqrt(D_r) y/|y| + (sqrt(D_r)/|y|) P_perp delta: two similar right triangles with apex 0.
    """
    R, hn, perp, par = 1.15, 2.15, 0.80, 0.52
    img = R / hn * perp
    assert math.isclose(img / R, perp / hn)                    # the two triangles are similar

    width = 4.40
    fig = new_figure(2.34, width=width)
    ax = axes_in(fig, 0.02, 0.02, width - 0.04, 2.30)
    ax.set_aspect("equal")
    ax.axis("off")
    ax.set_xlim(-0.22, 3.06)
    ax.set_ylim(-0.62, 1.12)

    ax.add_patch(Polygon([(0, 0), (hn, 0), (hn, perp)], closed=True, fc=tint(COBALT, 0.07),
                         ec="none", zorder=1))
    ax.add_patch(Polygon([(0, 0), (R, 0), (R, img)], closed=True, fc=tint(COBALT, 0.20),
                         ec="none", zorder=1))
    th = np.radians(np.linspace(-29, 56, 200))
    ax.plot(R * np.cos(th), R * np.sin(th), color=TEAL, lw=1.0, zorder=3)
    ax.plot([R, R], [-0.50, 0.93], color=TEAL, lw=0.5, zorder=2)
    ax.plot([0, 2.98], [0, 0], color=GRAY, lw=0.5, zorder=2)
    k = perp / hn
    ax.plot([0, 2.98], [0, 2.98 * k], color=GRAY, lw=0.5, zorder=2)
    for x0 in (R, hn):                                         # right angles
        e = 0.06
        ax.plot([x0 - e, x0 - e, x0], [0, e, e], color=INK, lw=0.4, zorder=4)
    ax.plot([hn, hn + par, hn + par], [perp, perp, 0], color=RULE, lw=0.5, ls=DOT, zorder=2)
    vec(ax, (hn, 0), (hn + par, perp), color=PLUM, lw=0.7, head=3.8, zorder=5)
    vec(ax, (0, 0), (hn, 0), color=INK, lw=1.1, head=4.6, zorder=6)
    vec(ax, (hn, 0), (hn + par, 0), color=CRIMSON, lw=1.1, head=4.2, zorder=6)
    vec(ax, (hn, 0), (hn, perp), color=COBALT, lw=1.1, head=4.2, zorder=6)
    vec(ax, (R, 0), (R, img), color=COBALT, lw=1.6, head=4.4, zorder=7)
    ax.plot([0, R, hn], [0, 0, 0], ls="none", marker="o", ms=2.4, color=INK, zorder=8)

    ax.text(-0.05, -0.07, r"$0$", fontsize=FS_NOTE, ha="right", va="top")
    RD = SYM["resdim"]
    ax.text(hn, -0.07, r"$y$", fontsize=FS_TAG, ha="center", va="top")
    ax.text(R + 0.05, -0.07, r"$\sqrt{" + RD + r"}\,\hat y$", fontsize=FS_NOTE, ha="left", va="top")
    ax.text(hn + 0.56 * par, -0.07, r"$\hat y\hat y^{\top}\delta\ \mapsto0$", color=CRIMSON,
            fontsize=FS_NOTE, ha="center", va="top")
    ax.text(hn - 0.06, 0.52 * perp, r"$P_\perp\delta$", color=COBALT, fontsize=FS_NOTE, ha="right",
            va="center")
    ax.text(hn + 0.56 * par + 0.05, 0.50 * perp, r"$\delta$", color=PLUM, fontsize=FS_TAG,
            ha="left", va="center")
    ax.text(R + 0.07, 0.46 * img, r"$\dfrac{\sqrt{" + RD + r"}}{\|y\|_2}\,P_\perp\delta$",
            color=COBALT, fontsize=FS_NOTE, ha="left", va="center")
    ax.text(R * math.cos(math.radians(56)) - 0.04, R * math.sin(math.radians(56)) + 0.03,
            r"$\sqrt{" + RD + r"}\,S^{" + RD + r"-1}$", color=TEAL, fontsize=FS_NOTE, ha="center", va="bottom")
    ax.text(R + 0.05, -0.46, r"tangent plane", color=TEAL, fontsize=FS_SMALL, ha="left",
            va="center")
    save(fig, "fig8_rmsnorm_projection")


# ----------------------------------------------------------------------------
# F9  Theorem 12: the shell that best-first pruning reads, and the crossover
# ----------------------------------------------------------------------------
def _cell_box(level: int, code: int, d: int = 2, R: float = 1.0):
    """Box of node (level, code) under cyclic midpoint bisection of [-R, R]^d (Lemma 5.2)."""
    lo, hi = [-R] * d, [R] * d
    for i in range(level):
        ax = i % d
        mid = 0.5 * (lo[ax] + hi[ax])
        if (code >> (level - 1 - i)) & 1:
            lo[ax] = mid
        else:
            hi[ax] = mid
    return lo, hi


def _disc_run(n: int, L: int, beta: float, eps: float, MV: float = 1.0):
    """Algorithm 2 in prune mode with the best-first rule on n keys uniform in the unit disc
    (d = 2, nu = d + 1 = 3), arbitrary values of norm MV, query beta * e_2.  Uses the reference
    implementation of verify_thm12.py and checks Theorem 12(b.i)-(b.ii) on the run."""
    import verify_thm12 as vt

    rng = np.random.default_rng([20261211, 9, n])
    X = rng.standard_normal((n, 2))
    K = X * (rng.uniform(0, 1, (n, 1)) ** 0.5 / np.linalg.norm(X, axis=1, keepdims=True))
    V = rng.standard_normal((n, 3))
    V *= MV / np.linalg.norm(V, axis=1, keepdims=True)
    tree = vt.Tree(K, V, 1.0, L)
    q = np.array([0.0, beta])
    O, s, _ = vt.dense(tree, q)
    smax, tau = float(s.max()), math.log(2 * n * MV / eps)
    run = vt.run_alg2(tree, q, eps, 0, "best", "prune", MV)
    assert float(np.linalg.norm(run["O"] - O)) <= run["cert"] + 1e-9 <= eps + 1e-9
    c0 = 4 * math.sqrt(2)                                    # Lemma 5.2: (4 sqrt d, d)-regular
    diam_L = c0 * 2.0 ** (-L / 2)                            # Delta_L = c0 R 2^{-L/d}, R = 1, d = 2
    assert all(tree.cell_diam(l) <= c0 * 2.0 ** (-l / 2) + 1e-12 for l in range(L + 1))
    theta_L = beta * diam_L
    count = lambda t: int((s > smax - t).sum())              # N(t)
    for it in run["opened"]:                                 # (b.i)
        rows = s[it["nd"]["a"]:it["nd"]["b"]]
        assert it["U"] > smax - tau and rows.min() > smax - tau - 2 * it["th"] - 1e-9
        assert it["th"] <= theta_L + 1e-9
    assert run["rows"] <= count(tau + 2 * theta_L)
    # cap regularity with the empirical constant Lambda and F = F_3 (ball in the plane)
    nu = 3
    heights = np.sort(1 - s / beta)
    F = np.array([vt.cap(nu, h) for h in heights])
    # The first cap condition starts at n F = 1, including all earlier arrivals.
    lam = max(1.0, n * F[0], float((np.arange(1, n + 1) / np.maximum(1.0, n * F)).max()))
    lo_, hi_ = 0.0, 2.0
    for _ in range(80):
        mid = 0.5 * (lo_ + hi_)
        lo_, hi_ = (mid, hi_) if n * vt.cap(nu, mid) < lam else (lo_, mid)
    h1 = hi_
    assert smax >= beta * (1 - h1) - 1e-9                    # (b.ii): the polar height
    h = h1 + tau / beta + 2 * diam_L
    shell = int((s >= beta * (1 - h)).sum())                 # rows above the cut of (b.ii)
    assert run["rows"] <= count(tau + 2 * theta_L) <= shell <= lam * n * vt.cap(nu, min(h, 2.0)) + 1e-9
    cells = []
    for it in run["items"]:
        nd = it["nd"]
        lo, hi = _cell_box(nd["l"], nd["c"])
        pts = tree.K[nd["a"]:nd["b"]]
        assert np.all(pts >= np.array(lo) - 1e-12) and np.all(pts <= np.array(hi) + 1e-12)
        cells.append((lo, hi, nd["l"], bool(it["exact"])))
    return dict(cells=cells, n=n, L=L, rows=run["rows"], evals=run["evals"], shell=shell, h1=h1,
                thermal=tau / beta, geometric=2 * diam_L, lam=lam,
                leaf=int((tree.hi[L] - tree.lo[L]).max()))


def _draw_disc(ax, run):
    ax.set_aspect("equal")
    ax.axis("off")
    disc = Circle((0, 0), 1.0, fc="none", ec="none", transform=ax.transData)
    ax.add_patch(disc)
    y_polar = 1 - run["h1"]
    y_therm = y_polar - run["thermal"]
    y_cut = y_therm - run["geometric"]
    # the shell of (b.ii): everything above the cut
    shell = Rectangle((-1.0, max(y_cut, -1.0)), 2.0, 1.0 - max(y_cut, -1.0), fc=tint(COBALT, 0.13),
                      ec="none", zorder=1)
    ax.add_patch(shell)
    shell.set_clip_path(disc)
    for lo, hi, _, exact in run["cells"]:
        r = Rectangle((lo[0], lo[1]), hi[0] - lo[0], hi[1] - lo[1],
                      fc=COBALT if exact else "none", ec="white" if exact else RULE,
                      lw=0.4 if exact else 0.3, zorder=3 if exact else 2, joinstyle="miter")
        ax.add_patch(r)
        r.set_clip_path(disc)
    ax.add_patch(Circle((0, 0), 1.0, fc="none", ec=INK, lw=0.5, zorder=5))
    for y0, ls in ((y_therm, "-"), (y_cut, DASH)):
        if abs(y0) < 1:
            hw = math.sqrt(1 - y0 * y0)
            ax.plot([-hw, hw], [y0, y0], color=INK, lw=0.6, ls=ls, zorder=6)
    # the three heights of (b.ii), measured from the pole
    xr = 1.13
    for lo_, hi_, col in ((y_polar, 1.0, INK), (y_therm, y_polar, CRIMSON), (y_cut, y_therm, PLUM)):
        ax.plot([xr, xr], [max(lo_, -1.0), hi_], color=col, lw=1.6, zorder=6, solid_capstyle="butt")
    for y0 in (1.0, y_polar, y_therm, max(y_cut, -1.0)):
        ax.plot([xr - 0.035, xr + 0.035], [y0, y0], color=INK, lw=0.4, zorder=7,
                solid_capstyle="butt")
    ax.plot([0, 0], [1.0, 1.0], marker="o", ms=1.6, color=INK, zorder=7)
    vec(ax, (0, 1.0), (0, 1.25), color=INK, lw=0.9, head=4.2, zorder=7)
    ax.text(0.07, 1.19, r"$q$", fontsize=FS_TAG, ha="left", va="center")
    ax.text(xr + 0.09, 1.0 + 0.01, r"$h_1$", fontsize=FS_NOTE, ha="left", va="bottom")
    ax.text(xr + 0.09, 0.5 * (y_polar + y_therm) - 0.03, r"$\tau/\beta$", color=CRIMSON,
            fontsize=FS_NOTE, ha="left", va="center")
    ax.text(xr + 0.09, 0.5 * (y_therm + max(y_cut, -1.0)) - 0.02, r"$2\Delta_L/R$", color=PLUM,
            fontsize=FS_NOTE, ha="left", va="center")
    # ledger under the disc
    yl = -1.22
    ax.add_patch(Rectangle((-0.99, yl - 0.05), 0.10, 0.10, fc=COBALT, ec="none", zorder=3))
    ax.text(-0.84, yl, rf"read ${100 * run['rows'] / run['n']:.1f}\%$ of rows", fontsize=FS_SMALL,
            ha="left", va="center")
    ax.add_patch(Rectangle((0.36, yl - 0.05), 0.10, 0.10, fc=tint(COBALT, 0.13), ec=RULE, lw=0.3,
                           zorder=3))
    ax.text(0.51, yl, rf"shell ${100 * run['shell'] / run['n']:.0f}\%$", fontsize=FS_SMALL,
            ha="left", va="center")
    ax.set_xlim(-1.08, 1.62)
    ax.set_ylim(-1.42, 1.58)


def fig_manifold():
    """(a), (b): what best-first pruning reads (Theorem 12(b.i)-(b.ii)).  Every row read lies
    above the cut at height fraction h_1 + tau/beta + 2 Delta_L/R below the pole: polar, thermal
    and geometric heights, with Delta_L = c0 R 2^{-L/d} of the regular hierarchy.  Same leaf
    occupancy in both panels, so the contrast is n alone: n above and below b (2 c0)^d.
    (c): the lattice instances of (b.iv) against (n/n_-)^{1/d}, read from the stress test.
    (d): measured exponent of opened rows against the dimension (tab:num of the paper, left).
    """
    fig = new_figure(2.80)
    ax = axes_in(fig, 0.00, 0.04, 2.16, 2.40)
    bx = axes_in(fig, 2.14, 0.04, 2.16, 2.40)
    cx = axes_in(fig, 4.88, 1.74, 1.34, 0.68)
    dx = axes_in(fig, 4.88, 0.42, 1.34, 0.68)
    beta, eps = 60.0, 0.05

    for a, n, L, tag in ((ax, 1 << 14, 10, "a"), (bx, 1 << 10, 6, "b")):
        run = _disc_run(n, L, beta, eps)
        _draw_disc(a, run)
        assert n >> L == 16                                  # 16 rows per leaf on average
        opened = [c for c in run["cells"] if c[3]]
        pruned = sorted({c[2] for c in run["cells"] if not c[3]})
        panel_tag(a, tag, rf"$n=2^{{{int(math.log2(n))}}}$,\ \ $2\Delta_L/R={run['geometric']:.2f}$",
                  dx=4, dy=7.0 - 72 * (2.44 - 2.42))
        print(f"    manifold ({tag}): n = {n}, leaves of at most {run['leaf']} rows, beta = {beta:g}, "
              f"eps = {eps}: heights h1 = {run['h1']:.4f}, tau/beta = {run['thermal']:.3f}, "
              f"2 Delta_L/R = {run['geometric']:.3f}; frontier {len(run['cells'])} nodes, "
              f"{len(opened)} leaves opened, pruned at levels {pruned}; rows read {run['rows']} "
              f"({100 * run['rows'] / n:.1f}%), shell {run['shell']} ({100 * run['shell'] / n:.1f}%), "
              f"Lambda = {run['lam']:.2f}, {run['evals']} node evaluations")

    # --- (c) lattice instances of (b.iv), from the stress test ------------------------
    lat = json.loads((RES / "verify_thm12_results.json").read_text())["lattice"]
    gap = 8 * math.sqrt(6)
    cx.axvspan(0.02, 1.0, color=tint(CRIMSON, 0.10), lw=0, zorder=0)
    cx.axvspan(gap, 300, color=tint(COBALT, 0.10), lw=0, zorder=0)
    n_below = n_above = 0
    for it in lat:
        n, d = it["n"], it["d"]
        x = (n / it["n_minus"]) ** (1 / d)
        assert math.isclose((it["n_plus"] / it["n_minus"]) ** (1 / d), gap, rel_tol=1e-9)
        level = it["res"]["level/close"][0] / n
        best = min(v[0] for v in it["res"].values()) / n
        if x <= 1:                                   # every rule reads at least N_{1-delta}(p) rows
            n_below += 1
            assert it["delta"] <= 0.5 and best * n >= it["need"] > 0
            cx.plot([x, x], [it["need"] / n, level], color=RULE, lw=0.5, zorder=2)
            cx.plot([x], [it["need"] / n], marker="_", ms=4.0, mew=0.9, color=TEAL, zorder=4)
            cx.plot([x], [best], marker="o", ms=2.6, mfc="white", mec=INK, mew=0.6, zorder=5)
        if x >= gap:                                 # level-order closes without reading a row
            n_above += 1
            assert level == 0
        cx.plot([x], [level], marker="o", ms=2.4, color=INK, zorder=6, clip_on=False)
    cx.set_xscale("log")
    cx.set_yscale("symlog", linthresh=1e-3, linscale=0.35)
    cx.set_xlim(0.02, 300)
    cx.set_ylim(0, 1.6)
    cx.set_xticks([0.1, 1, 10, 100])
    cx.set_xticklabels([r"$10^{-1}$", r"$1$", r"$10$", r"$10^{2}$"])
    cx.set_yticks([0, 1e-3, 1e-2, 1e-1, 1])
    cx.set_yticklabels([r"$0$", r"", r"$10^{-2}$", r"", r"$1$"])
    cx.minorticks_off()
    cx.set_xlabel(r"$(n/n_-)^{1/d}$", labelpad=1.5)
    cx.set_ylabel(r"rows read $/\,n$")
    cx.text(0.027, 0.011, r"$n\le n_-$", color=CRIMSON, fontsize=FS_SMALL, ha="left", va="center")
    cx.text(260, 0.09, r"$n\ge n_+$", color=COBALT, fontsize=FS_SMALL, ha="right", va="center")
    panel_tag(cx, "c", r"lattices")
    print(f"    manifold (c): {len(lat)} lattice instances: {n_below} with n <= n_-, {n_above} with "
          f"n >= n_+, {len(lat) - n_below - n_above} between")

    # --- (d) measured exponent against the dimension -----------------------------------
    e2e = json.loads((RES / "e2e_cpu_suite.json").read_text())["exp2a_phase_diagram"]
    rows = e2e["rows"]
    dint = np.array([r["d_int"] for r in rows], dtype=float)
    alpha = np.array([r["alpha"] for r in rows])
    slack = np.array([r["slack_8k_nats"] for r in rows])
    assert all(r["violations"] == 0 for r in rows)
    n_max, b_leaf = max(e2e["Ns"]), e2e["b_leaf"]
    rate = (b_leaf / n_max) ** (1.0 / dint)
    big = dint >= 6
    scaled = slack / rate                                    # the column "scaled" of tab:num
    c_fit = float(np.mean(scaled[big]))
    d_crit = math.log(n_max / b_leaf) / math.log(c_fit)
    dx.axhline(1.0, color=RULE, lw=0.5, zorder=0)
    dx.axvline(d_crit, color=PLUM, lw=0.6, ls=DASH, zorder=1)
    dx.plot(dint, alpha, color=INK, lw=0.9, marker="o", ms=2.8, mfc="white", mec=INK, mew=0.7,
            zorder=4, clip_on=False)
    dx.set_xscale("log")
    dx.set_xlim(1.7, 28)
    dx.set_ylim(0, 1.12)
    dx.set_xticks(dint)
    dx.set_xticklabels([rf"${int(v)}$" if v not in (3, 6, 12, 16) else "" for v in dint])
    dx.minorticks_off()
    dx.set_yticks([0, 0.5, 1])
    dx.set_yticklabels([r"$0$", r"$0.5$", r"$1$"])
    dx.set_xlabel(r"dimension $d$", labelpad=1.5)
    dx.set_ylabel(r"exponent $\alpha$")
    dx.text(d_crit * 1.10, 0.10, r"$d_{\mathrm{crit}}$", color=PLUM, fontsize=FS_SMALL, ha="left",
            va="center")
    panel_tag(dx, "d", r"Gaussian key sets")
    print(f"    manifold (d): scaled slack {scaled.min():.1f}-{scaled.max():.1f}, mean {c_fit:.2f} "
          f"for d >= 6; d_crit = log(n/b)/log c = {d_crit:.2f} at n/b = {n_max // b_leaf}")
    save(fig, "fig9_manifold_crossover")


# ----------------------------------------------------------------------------
FIGURES = {
    "dichotomy": fig_dichotomy,
    "gibbs": fig_gibbs,
    "schatten": fig_schatten,
    "bennett": fig_bennett,
    "rope": fig_rope,
    "trap": fig_trap,
    "tilt": fig_tilt,
    "frozen": fig_frozen,
    "rmsnorm": fig_rmsnorm,
    "manifold": fig_manifold,
}


def main(argv):
    names = list(FIGURES)
    want = argv or names
    chosen = []
    for w in want:
        if w in FIGURES:
            chosen.append(w)
        elif w.startswith("f") and w[1:].isdigit() and int(w[1:]) < len(names):
            chosen.append(names[int(w[1:])])                 # f0 is the map, f1..f9 as in file names
        else:
            raise SystemExit(f"unknown figure {w!r}; choose from {names}")
    print("writing to", OUT)
    for n in chosen:
        FIGURES[n]()
    if sum(PROBLEMS):
        raise SystemExit(f"{sum(PROBLEMS)} label problem(s); see the lines marked !! above")
    print(f"label check: {len(PROBLEMS)} figure(s), no label off the canvas, no overlap")


if __name__ == "__main__":
    main(sys.argv[1:])
