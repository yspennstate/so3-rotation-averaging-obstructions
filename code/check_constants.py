"""Checks of the constants and integer cutoffs stated in the paper.

Each cutoff "no Ramanujan k-tuple for k >= K" compares a floor F with the tree
radius rho_k = sqrt(2k - 1)/k. Since rho_k decreases in k for k >= 1, the cutoff
is the least K with K^2 F^2 > 2K - 1; this is decided exactly with sympy.
The remaining checks are numerical and print the values quoted in the text.
"""
import math
import numpy as np
import sympy as sp

c = sp.symbols("c", real=True)


def chi(l, x):
    # Weyl character of spin l at angle theta with cos(theta) = x: sum_{m=-l}^{l} e^{i m theta}
    th = sp.acos(x)
    return sp.simplify(sum(sp.cos(m * th) for m in range(-l, l + 1)))


def cutoff(F):
    F = sp.nsimplify(F)
    k = 2
    while not (k * k * F * F > 2 * k - 1):
        k += 1
    assert all(j * j * F * F > 2 * j - 1 for j in range(k, k + 5000))
    return k


print("== Theorem 3.1 (equal-angle trace obstruction)")
print("chi_1, chi_2, chi_3 as polynomials in c:",
      [sp.expand(sp.chebyshevu(2 * l, sp.sqrt((1 + c) / 2))) for l in (1, 2, 3)])
cubic = 12 * c**3 + 6 * c**2 + c + 2
print("derivative of the cubic:", sp.factor(sp.diff(cubic, c)))
c0 = sp.nsolve(cubic, c, -0.7)
d0 = (-1 - 2 * c0) / 3
print(f"c0 = {float(c0):.8f}, delta0 = {float(d0):.8f}, in (0.141226, 0.141234): {0.141226 < d0 < 0.141234}")
print("delta0 > 141229/1000000:", d0 > sp.Rational(141229, 1000000))
print("chi_2(c0) =", float(4 * c0**2 + 2 * c0 - 1), "; |chi_2(c0)|/5 =", float(abs(4 * c0**2 + 2 * c0 - 1) / 5))
print("ell >= 4 envelope at c0: sqrt(2/(1-c0))/9 =", float(sp.sqrt(2 / (1 - c0)) / 9))
print("1/9 floor cutoff:", cutoff(sp.Rational(1, 9)), "(paper: 162)")
print("delta_rat cutoff:", cutoff(sp.Rational(141229, 1000000)), "(paper: 100)")
print("rho_99, rho_100:", math.sqrt(197) / 99, math.sqrt(199) / 100)
print("-chi_2(-0.618)/5 =", -(4 * 0.618**2 - 2 * 0.618 - 1) / 5)

print("== Corollary 3.3 (equal-angle cutoffs at classical angles)")
for name, th, paper in (("pi/3", sp.pi / 3, 4), ("2pi/5", 2 * sp.pi / 5, 7), ("pi/2", sp.pi / 2, 18),
                        ("pi", sp.pi, 18), ("3pi/5", 3 * sp.pi / 5, 33), ("2pi/3", 2 * sp.pi / 3, 50)):
    x = sp.cos(th)
    F = max((sp.Abs(sp.nsimplify(sp.simplify(chi(l, x)))) / (2 * l + 1) for l in (1, 2, 3)),
            key=lambda v: float(v))
    print(f"theta={name}: floor {sp.nsimplify(F)} = {float(F):.6f}, cutoff {cutoff(F)} (paper: {paper})")

print("== Corollary 4.3 (variable-angle cone and belt cutoffs)")
for name, F, paper in (("coplanar", sp.Rational(1, 3), 18), ("pi/6 cone", sp.Rational(5, 9), 6),
                       ("pi/4 cone", sp.Rational(1, 5), 50), ("belt s<=1/12", sp.Rational(9, 35), 30)):
    print(f"{name}: floor {F}, cutoff {cutoff(F)} (paper: {paper})")
print("isotropy floor attained at cbar = -(1+s)/(3-s):")
for s in (0, sp.Rational(1, 10), sp.Rational(1, 3), sp.Rational(3, 5), 1):
    cb = -(1 + s) / (3 - s)
    qe = cb + (1 - cb) * s
    qp = (1 + cb) / 2 - (1 - cb) * s / 2
    print(f"  s={s}: max(|q_e|,|q_perp|) = {sp.nsimplify(max(abs(qe), abs(qp)))}, floor |3s-1|/(3-s) = {abs(3 * s - 1) / (3 - s)}")

print("== Theorem 5.3 (single-cone Legendre obstruction)")
x0 = (sp.sqrt(6) - 1) / 5
dc = (2 + 3 * sp.sqrt(6)) / 25
P = [sp.legendre(l, x0) for l in (1, 2, 3, 4)]
print("-P2(x0) - delta_cone =", sp.simplify(-P[1] - dc), "; -P3(x0) - delta_cone =", sp.simplify(-P[2] - dc))
print("P4(x0) =", sp.nsimplify(sp.simplify(P[3])), "=", float(P[3]))
xs = np.linspace(-1, 1, 2000001)
leg = [np.polynomial.legendre.Legendre.basis(l)(xs) for l in (1, 2, 3)]
m = np.max(np.abs(leg), axis=0)
print(f"min over [-1,1] of max |P1..P3|: {m.min():.7f} at x = {xs[m.argmin()]:+.6f}; delta_cone = {float(dc):.7f}")
print("Bernstein bound at ell = 5:", math.sqrt(2 / (5 * math.pi * math.sqrt(1 - float(x0) ** 2))))
print("single-cone cutoff:", cutoff(dc), "(paper: 14)")

print("== Theorem 5.4 (coplanar variance barrier)")
for v in (0, 0.05, 0.1, 0.15, 2 / 9):
    xg = np.linspace(-1, 1, 400001)
    val = np.max([np.abs(xg), np.abs((1 + xg) / 2), np.abs(xg**2 + xg / 2 + v - 0.5)], axis=0)
    print(f"  v={v:.4f}: min over x of the three spectral values {val.min():.6f}, formula {(math.sqrt(9 - 16 * v) - 1) / 4:.6f}")
print("equal-angle coplanar cutoff (floor 1/2):", cutoff(sp.Rational(1, 2)), "(paper: 8)")
