"""IEEE-compatible Matplotlib typography and figure dimensions."""

from __future__ import annotations

import matplotlib as mpl

IEEE_COLUMN_WIDTH_IN = 3.5
IEEE_TEXT_WIDTH_IN = 7.16
SINGLE_COLUMN_FIGSIZE = (IEEE_COLUMN_WIDTH_IN, 2.25)
WIDE_GRID_FIGSIZE = (0.92 * IEEE_TEXT_WIDTH_IN, 4.35)
LINE_STYLES = ("-", "--", "-.", ":")
LINE_MARKERS = ("o", "s", "^", "D", "v", "P", "X", "h")


def distinct_line_style(
    line_index: int,
    point_count: int,
    *,
    linestyle: object | None = None,
) -> dict[str, object]:
    """Return a sparse, repeatable line-and-marker style."""

    if point_count <= 0:
        raise ValueError("point_count must be positive")
    return {
        "linestyle": (
            LINE_STYLES[line_index % len(LINE_STYLES)]
            if linestyle is None
            else linestyle
        ),
        "marker": LINE_MARKERS[line_index % len(LINE_MARKERS)],
        "markevery": max(point_count // 8, 1),
        "markersize": 3.0,
        "markerfacecolor": "white",
        "markeredgewidth": 0.6,
    }


def configure_ieee_plots() -> None:
    """Match IEEEtran/newtx typography and publication figure conventions."""

    mpl.rcParams.update(
        {
            "text.usetex": True,
            "text.latex.preamble": "\n".join(
                [
                    r"\usepackage[T1]{fontenc}",
                    r"\usepackage{newtxtext}",
                    r"\usepackage{amsmath}",
                    r"\usepackage{newtxmath}",
                ]
            ),
            "font.family": "serif",
            "font.size": 8.0,
            "axes.labelsize": 8.0,
            "axes.titlesize": 8.0,
            "axes.linewidth": 0.6,
            "axes.formatter.use_mathtext": True,
            "axes.axisbelow": True,
            "legend.fontsize": 6.5,
            "legend.frameon": False,
            "legend.handlelength": 2.2,
            "legend.handletextpad": 0.5,
            "legend.borderaxespad": 0.25,
            "legend.labelspacing": 0.25,
            "legend.columnspacing": 0.8,
            "xtick.labelsize": 7.0,
            "ytick.labelsize": 7.0,
            "xtick.direction": "in",
            "ytick.direction": "in",
            "xtick.major.width": 0.6,
            "ytick.major.width": 0.6,
            "xtick.minor.width": 0.45,
            "ytick.minor.width": 0.45,
            "lines.linewidth": 1.0,
            "lines.markersize": 3.5,
            "grid.linewidth": 0.35,
            "grid.alpha": 0.25,
            "figure.dpi": 150,
            "savefig.dpi": 300,
            "savefig.bbox": "tight",
            "savefig.pad_inches": 0.02,
            "pdf.fonttype": 42,
            "ps.fonttype": 42,
            "axes.unicode_minus": False,
        }
    )


def latex_text(value: object) -> str:
    """Escape data-derived plain text for Matplotlib's LaTeX renderer."""

    text = str(value)
    replacements = {
        "\\": r"\textbackslash{}",
        "&": r"\&",
        "%": r"\%",
        "$": r"\$",
        "#": r"\#",
        "_": r"\_",
        "{": r"\{",
        "}": r"\}",
    }
    return "".join(replacements.get(character, character) for character in text)


def latex_routing_name(value: object) -> str:
    """Format routing names that contain the fixed complete-bipartite symbol."""

    text = str(value)
    bipartite_prefix = "$K_{4,4}$"
    if text.startswith(bipartite_prefix):
        return bipartite_prefix + latex_text(text[len(bipartite_prefix) :])
    return latex_text(text)
