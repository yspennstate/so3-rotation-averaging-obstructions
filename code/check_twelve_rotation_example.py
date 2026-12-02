"""Exact spectra of the twelve-rotation example after Theorem 5.4.

Axes (cos(j pi/12), sin(j pi/12), 0) for j = 0..11, turning angle pi when 3 | j and
pi/2 otherwise. H_l = (1/2k) sum_j (pi_l(R_j) + pi_l(R_j)^T), with pi_1(R) = R and
pi_2(R): X -> R X R^T on traceless symmetric 3x3 matrices (Frobenius-orthonormal basis).
Expected: Var(cos theta) = 2/9, spec H_1 = {1/3, -1/3}, spec H_2 = {1/6, 0, -1/3}.
"""
import sympy as sp


def rot(axis, th):
    x, y, z = axis
    K = sp.Matrix([[0, -z, y], [z, 0, -x], [-y, x, 0]])
    return sp.simplify(sp.eye(3) + sp.sin(th) * K + (1 - sp.cos(th)) * K * K)


r2, r6 = sp.sqrt(2), sp.sqrt(6)
B = [sp.Matrix([[1, 0, 0], [0, -1, 0], [0, 0, 0]]) / r2,
     sp.Matrix([[1, 0, 0], [0, 1, 0], [0, 0, -2]]) / r6,
     sp.Matrix([[0, 1, 0], [1, 0, 0], [0, 0, 0]]) / r2,
     sp.Matrix([[0, 0, 1], [0, 0, 0], [1, 0, 0]]) / r2,
     sp.Matrix([[0, 0, 0], [0, 0, 1], [0, 1, 0]]) / r2]


def spin2(R):
    return sp.Matrix(5, 5, lambda a, b: sp.simplify((B[a] * (R * B[b] * R.T)).trace()))


k = 12
H1, H2, cs = sp.zeros(3), sp.zeros(5), []
for j in range(k):
    ph = sp.pi * j / k
    th = sp.pi if j % 3 == 0 else sp.pi / 2
    R = rot((sp.cos(ph), sp.sin(ph), 0), th)
    cs.append(sp.cos(th))
    H1 += R + R.T
    P = spin2(R)
    H2 += P + P.T
H1, H2 = sp.simplify(H1 / (2 * k)), sp.simplify(H2 / (2 * k))
mean = sum(cs) / k
print("Var(cos theta) =", sp.simplify(sum((x - mean) ** 2 for x in cs) / k))
print("spec H_1 =", {sp.nsimplify(sp.simplify(v)): m for v, m in H1.eigenvals().items()})
print("spec H_2 =", {sp.nsimplify(sp.simplify(v)): m for v, m in H2.eigenvals().items()})
