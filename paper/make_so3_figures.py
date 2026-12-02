#!/usr/bin/env python3
"""Figures 1-2 and the numerical constants of 'Universal Spectral Obstructions and
Quadrupole Variance Barriers for Rotation Averaging Operators on SO(3)'.
Writes the two PDFs next to this script."""
import math
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from scipy.special import eval_legendre

OUT_DIR = Path(__file__).resolve().parent

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 9.5,
    "legend.fontsize": 8.0,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
})

# Constants checked against the text.
# Trace floor: c0 is the real root of 12 c^3 + 6 c^2 + c + 2 = 0, delta0 = (-1 - 2 c0)/3.
roots_c = np.roots([12, 6, 1, 2])
c_star = float(np.real(roots_c[np.isclose(np.imag(roots_c), 0)][0]))
delta_univ = (-1.0 - 2.0 * c_star) / 3.0
assert abs(c_star - (-0.711844384951)) < 1e-6
assert 0.141226 < delta_univ < 0.141234
assert math.sqrt(2 * 99 - 1) / 99 > delta_univ > math.sqrt(2 * 100 - 1) / 100
assert (1.0 / 9.0) * math.sqrt(2.0 / (1.0 - c_star)) < 0.1201 < delta_univ

# Single-cone floor (2 + 3 sqrt 6)/25 at x0 = (sqrt 6 - 1)/5; cutoff k >= 14.
x_star = (math.sqrt(6) - 1.0) / 5.0
delta_cone = (2.0 + 3.0 * math.sqrt(6)) / 25.0
assert abs(delta_cone - 0.373938769134) < 1e-9
assert 5.0 / 13.0 > delta_cone > math.sqrt(2 * 14 - 1) / 14.0
p4_at_xstar = (-41.0 + 26.0 * math.sqrt(6)) / 250.0
assert abs(eval_legendre(4, x_star) - p4_at_xstar) < 1e-12
assert abs(p4_at_xstar) < delta_cone


def rho(k):
    return math.sqrt(2 * k - 1) / k


# Cone and belt cutoffs: 5/9 exceeds rho_k from k = 6 on, 9/35 from k = 30 on.
assert rho(5) >= 5 / 9 > rho(6)
assert rho(29) > 9 / 35 > rho(30)
print(f"c0 = {c_star:.9f}, delta0 = {delta_univ:.9f}, delta_cone = {delta_cone:.9f}")

# Figure 1: equal-angle trace floor and single-cone Legendre floor.
fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 3.8), dpi=300)

cs = np.linspace(-1.0, 1.0, 2001)
f1 = np.abs((1 + 2 * cs) / 3.0)
f2 = np.abs((4 * cs**2 + 2 * cs - 1) / 5.0)
f3 = np.abs((8 * cs**3 + 4 * cs**2 - 4 * cs - 1) / 7.0)
fmax = np.maximum.reduce([f1, f2, f3])

ax1.plot(cs, f1, lw=1.2, ls="--", color="#1f77b4", label=r"$|\chi_1(c)|/3$")
ax1.plot(cs, f2, lw=1.2, ls="-.", color="#ff7f0e", label=r"$|\chi_2(c)|/5$")
ax1.plot(cs, f3, lw=1.2, ls=":", color="#2ca02c", label=r"$|\chi_3(c)|/7$")
ax1.plot(cs, fmax, lw=2.2, color="#111111", label=r"$\max_{\ell \leq 3} |\chi_\ell(c)|/(2\ell+1)$")
ax1.axhline(delta_univ, color="#d62728", ls="--", lw=1.1, label=r"Floor $\delta_0 \approx 0.14123$ ($k \geq 100$)")
ax1.scatter([c_star], [delta_univ], color="#d62728", s=38, zorder=5)
ax1.annotate(r"$c_0 \approx -0.7118$", xy=(c_star, delta_univ), xytext=(-0.62, 0.25),
             arrowprops=dict(arrowstyle="->", color="#d62728", lw=0.9), fontsize=8.5, color="#d62728")
ax1.set_xlim(-1.0, 1.0)
ax1.set_ylim(0.0, 1.02)
ax1.set_xlabel(r"Rotation cosine $c = \cos\theta$")
ax1.set_ylabel(r"Normalized character lower bound")
ax1.set_title(r"(a) Equal-angle trace floor ($\ell \leq 3$)")
ax1.grid(alpha=0.25, lw=0.6)
ax1.legend(loc="upper left", frameon=True, framealpha=0.92)

xs = np.linspace(-1.0, 1.0, 2001)
p1 = np.abs(eval_legendre(1, xs))
p2 = np.abs(eval_legendre(2, xs))
p3 = np.abs(eval_legendre(3, xs))
pmax = np.maximum.reduce([p1, p2, p3])

ax2.plot(xs, p1, lw=1.2, ls="--", color="#1f77b4", label=r"$|P_1(x)|$")
ax2.plot(xs, p2, lw=1.2, ls="-.", color="#ff7f0e", label=r"$|P_2(x)|$")
ax2.plot(xs, p3, lw=1.2, ls=":", color="#2ca02c", label=r"$|P_3(x)|$")
ax2.plot(xs, pmax, lw=2.2, color="#111111", label=r"$\max_{\ell \leq 3} |P_\ell(x)| = \sup_{\ell \geq 1} |P_\ell(x)|$")
ax2.axhline(delta_cone, color="#d62728", ls="--", lw=1.1, label=r"$(2+3\sqrt{6})/25 \approx 0.37394$ ($k \geq 14$)")
ax2.scatter([x_star, -x_star], [delta_cone, delta_cone], color="#d62728", s=36, zorder=5)
ax2.scatter([x_star], [abs(p4_at_xstar)], color="#9467bd", marker="s", s=32, zorder=5, label=r"$|P_4(x_0)| \approx 0.0907$")
ax2.set_xlim(-1.0, 1.0)
ax2.set_ylim(0.0, 1.02)
ax2.set_xlabel(r"Displacement cosine $x = \langle e, R e \rangle$")
ax2.set_ylabel(r"Zonal Legendre lower bound")
ax2.set_title(r"(b) Single-cone equal-angle floor")
ax2.grid(alpha=0.25, lw=0.6)
ax2.legend(loc="upper center", frameon=True, framealpha=0.92)

fig.tight_layout()
fig.savefig(OUT_DIR / "fig1_continuous_trace_and_legendre_floors.pdf", bbox_inches="tight")
plt.close(fig)

# Figure 2: spin-one axis-isotropy bound and coplanar variance barrier.
fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 3.8), dpi=300)

s = np.linspace(0.0, 1.0, 1001)
ax1.plot(s, np.abs(3 * s - 1) / (3 - s), lw=2.2, color="#1f77b4", label=r"Spin-one bound $|3s-1|/(3-s)$")
for sv, fv in [(0.0, 1 / 3), (1 / 12, 9 / 35), (1 / 3, 0.0), (0.5, 1 / 5), (0.75, 5 / 9)]:
    ax1.scatter([sv], [fv], color="#d62728", s=34, zorder=5)
ax1.annotate(r"Coplanar ($1/3$, $k\geq 18$)", xy=(0.0, 1 / 3), xytext=(0.03, 0.53),
             arrowprops=dict(arrowstyle="->", lw=0.8), fontsize=8.0)
ax1.annotate(r"Belt ($9/35$, $k\geq 30$)", xy=(1 / 12, 9 / 35), xytext=(0.15, 0.40),
             arrowprops=dict(arrowstyle="->", lw=0.8), fontsize=8.0)
ax1.annotate(r"Magic cone $s=1/3$", xy=(1 / 3, 0.0), xytext=(0.40, 0.06),
             arrowprops=dict(arrowstyle="->", lw=0.8, color="#2ca02c"), fontsize=7.8, color="#2ca02c")
ax1.annotate(r"$45^\circ$ cone ($1/5$, $k\geq 50$)", xy=(0.5, 1 / 5), xytext=(0.55, 0.13),
             arrowprops=dict(arrowstyle="->", lw=0.8), fontsize=8.0)
ax1.annotate(r"$30^\circ$ cone ($5/9$, $k\geq 6$)", xy=(0.75, 5 / 9), xytext=(0.45, 0.68),
             arrowprops=dict(arrowstyle="->", lw=0.8), fontsize=8.0)
ax1.scatter([1 / 3], [1 / 3], color="#2ca02c", marker="^", s=46, zorder=6,
            label=r"Spin-two bound on the magic cone, equal angles ($1/3$)")
ax1.set_xlim(-0.02, 1.02)
ax1.set_ylim(-0.03, 1.04)
ax1.set_xlabel(r"Weighted axis concentration $s(e) = e^\top M e / (1 - \bar{c})$")
ax1.set_ylabel(r"Operator norm lower bound")
ax1.set_title(r"(a) Variable-angle spin-one axis-isotropy bound")
ax1.grid(alpha=0.25, lw=0.6)
ax1.legend(loc="upper left", frameon=True, framealpha=0.92)

v_grid = np.linspace(0.0, 2.0 / 9.0, 600)
v_ext = np.linspace(2.0 / 9.0, 0.45, 200)
ax2.plot(v_grid, (np.sqrt(9.0 - 16.0 * v_grid) - 1.0) / 4.0, lw=2.3, color="#d62728",
         label=r"Spin-one and spin-two barrier $(\sqrt{9-16v}-1)/4$")
ax2.plot(v_ext, np.full_like(v_ext, 1 / 3), lw=2.3, color="#d62728")
ax2.plot(v_grid, 0.5 - v_grid, lw=1.2, ls="--", color="#7f7f7f", label=r"Linear envelope $1/2 - v$")
ax2.axhline(1 / 3, color="#1f77b4", ls=":", lw=1.1, label=r"Coplanar spin-one floor $1/3$ ($k\geq 18$)")
for kk, col in [(8, "#9467bd"), (12, "#2ca02c"), (17, "#ff7f0e")]:
    rk = rho(kk)
    vk = (1 - 2 * rk) * (1 + rk) / 2
    ax2.axhline(rk, color=col, ls="-.", lw=0.9, alpha=0.8)
    ax2.scatter([vk], [rk], color=col, s=30, zorder=5)
    ax2.text(0.32, rk + 0.005, rf"$\rho_{{{kk}}}={rk:.3f}$", fontsize=7.6, color=col)
ax2.scatter([0.0, 2 / 9], [0.5, 1 / 3], color="#111111", s=44, zorder=6)
ax2.annotate(r"Equal angles ($v=0$, bound $1/2$, $k\geq 8$)", xy=(0.0, 0.5), xytext=(0.06, 0.535),
             arrowprops=dict(arrowstyle="->", lw=0.8), fontsize=7.8)
ax2.annotate(r"$v=2/9$, bound $1/3$", xy=(2 / 9, 1 / 3), xytext=(0.24, 0.375),
             arrowprops=dict(arrowstyle="->", lw=0.8), fontsize=7.8)
ax2.set_xlim(-0.01, 0.44)
ax2.set_ylim(0.28, 0.58)
ax2.set_xlabel(r"Cosine variance $v = \mathrm{Var}(\cos\theta)$")
ax2.set_ylabel(r"$\max(\|H_1\|, \|H_2\|)$ lower bound")
ax2.set_title(r"(b) Coplanar angle-variance barrier")
ax2.grid(alpha=0.25, lw=0.6)
ax2.legend(loc="upper center", bbox_to_anchor=(0.5, -0.16), frameon=True, framealpha=0.92, fontsize=7.5)

fig.tight_layout()
fig.savefig(OUT_DIR / "fig2_axis_isotropy_and_coplanar_variance_barrier.pdf", bbox_inches="tight")
plt.close(fig)
print("wrote", OUT_DIR / "fig1_continuous_trace_and_legendre_floors.pdf")
print("wrote", OUT_DIR / "fig2_axis_isotropy_and_coplanar_variance_barrier.pdf")
