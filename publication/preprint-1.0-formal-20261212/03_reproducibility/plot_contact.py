"""Rebuild the vector illustration of the eight-vertex contact (Figure 1)."""
from pathlib import Path
import math

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import MultipleLocator

THETA = 3.256263243110708
CONTACT = 1.581109654157751


def normalized_gap(mass, activity):
    t = activity
    quartic = 1 + t * (mass / 7 + t * ((3 * mass - 6) / 35
              + t * ((3 * mass - 8) / 105 + t * (mass - 3) / 105)))
    return 10**4 * (math.exp(-mass * t / 7) * quartic - 1)


def main():
    plt.rcParams.update({"font.family": "DejaVu Serif", "font.size": 9.5,
                         "mathtext.fontset": "dejavuserif", "pdf.fonttype": 42})
    fig, ax = plt.subplots(figsize=(5.85, 2.35))
    fig.subplots_adjust(left=0.14, right=0.984, bottom=0.23, top=0.96)
    times = [1.91 * j / 500 for j in range(501)]
    ax.axhline(0, color="0.70", lw=0.8)
    for mass, label, color, style in [
        (3.255, r"$m=3.255$", "#385c79", "--"),
        (THETA, r"$m=\theta$", "#151515", "-"),
        (3.257, r"$m=3.257$", "#965329", "-."),
    ]:
        ax.plot(times, [normalized_gap(mass, t) for t in times], style,
                label=label, color=color, linewidth=1.55)
    ax.plot([CONTACT], [0], "o", markersize=3.8, color="#151515")
    ax.annotate(r"$t_*$", xy=(CONTACT, 0), xytext=(1.67, -0.37), fontsize=10,
                arrowprops={"arrowstyle": "-", "linewidth": 0.65, "color": "0.25"})
    ax.legend(loc="lower left", frameon=False, fontsize=8.4)
    ax.set(xlim=(0, 1.91), ylim=(-2.5, 0.9), xlabel="Test activity $t$",
           ylabel=r"$10^4\,(e^{-mt/7}H_m(t)-1)$")
    ax.xaxis.set_major_locator(MultipleLocator(0.25))
    ax.yaxis.set_major_locator(MultipleLocator(1))
    ax.spines[["right", "top"]].set_visible(False)
    fig.savefig(Path(__file__).with_name("contact.pdf"),
                metadata={"Title": "Contact at the optimal common-mean mass",
                          "CreationDate": None, "ModDate": None})
    plt.close(fig)


if __name__ == "__main__":
    main()
