"""Numerical checks for the note on strongly Kreiss bounded matrices.

Every entry of the report compares a computed number with the bound proved in the note; the script
exits with status 1 if one comparison fails.  Suprema are sampled, so that the upper bounds are
tested, not proved, here.
"""
import json
import random
import sys
from pathlib import Path

import mpmath as mp
import numpy as np

mp.mp.dps = 400
random.seed(20261222)
rng = np.random.default_rng(20261222)
report = []


def check(name, value, bound, kind, tol=1e-9):
    """kind: 'le' (value <= bound), 'ge' (value >= bound), 'eq'."""
    value, bound = float(value), float(bound)
    ok = {"le": value <= bound + tol, "ge": value >= bound - tol, "eq": abs(value - bound) <= tol}[kind]
    report.append({"check": name, "value": round(value, 10), "bound": round(bound, 10), "kind": kind, "ok": bool(ok)})


def tower(d, q):
    return [mp.expjpi(mp.mpf(2 - j % 2) / mp.mpf(q) ** (2 ** (j + 1) - 1)) for j in range(d)]


def in_basis(xi):
    """Matrix on l^1_d which is diagonal in the basis e_i - e_{i+1}, e_{d-1}."""
    d = len(xi)
    b = mp.matrix(d, d)
    for i in range(d):
        b[i, i] = 1
        if i + 1 < d:
            b[i + 1, i] = -1
    return b * mp.diag(xi) * b ** -1


def norm1(a):
    return max(sum(abs(a[i, j]) for i in range(a.rows)) for j in range(a.cols))


def power(a, n):
    r = mp.eye(a.rows)
    while n:
        if n & 1:
            r = r * a
        a = a * a
        n >>= 1
    return r


def samples(zeta, count):
    """Points z = r e^{i phi} with the peak of exp(z zeta - |z|) near the tower."""
    ang = [mp.arg(z) for z in zeta]
    for _ in range(count):
        th = random.choice(ang)
        r = mp.mpf(10) ** random.uniform(-3, 3) / abs(th) ** random.choice([1, 1, 2])
        phi = -th * random.choice([0, 1, random.uniform(-2, 2)])
        phi += mp.mpf(random.gauss(0, 1)) / mp.sqrt(r) * random.choice([0, 0.1, 1])
        yield r, mp.expj(phi)


# 1. l^1_d: strong Kreiss constant and the large power
Q = 10001
for d in (1, 2, 3, 4, 5):
    zeta = tower(d, Q)
    t = in_basis(zeta)
    n = Q ** (2 ** d - 1)
    check(f"l1 power norm, d={d}", norm1(power(t, n)), 2 * d - 1, "eq")
    check(f"l1 period, d={d}", norm1(power(t, 2 * n) - mp.eye(d)), 0, "eq")
    sup = max(norm1(in_basis([mp.exp(r * (u * z - 1)) for z in zeta])) for r, u in samples(zeta, 1500))
    check(f"l1 strong Kreiss constant (sampled), d={d}, delta=0.05", sup, 3.05, "le")
    check(f"l1 Kreiss matrix theorem e K d, d={d}", 2 * d - 1, mp.e * sup * d, "le")
zeta = tower(3, 101)
w = mp.mpc(3, -7)
check("l1 matrix exponential against the diagonal formula",
      norm1(mp.expm(w * in_basis(zeta)) - in_basis([mp.exp(w * z) for z in zeta])), 0, "eq")

# 2. the orbit norm: e^{-|z|} |exp(zT) x| for x = e_0 and x = T^N e_0
for d in (3, 5):
    zeta = tower(d, Q)
    pts = list(samples(zeta, 1500)) + [(mp.mpf(0), mp.mpf(1))]
    n = Q ** (2 ** d - 1)

    def orbit_norm(xi):
        best = mp.mpf(0)
        for r, u in pts:
            m = in_basis([x * mp.exp(r * (u * z - 1)) for x, z in zip(xi, zeta)])
            best = max(best, sum(abs(m[i, 0]) for i in range(d)))
        return best

    ratio = orbit_norm([z ** n for z in zeta]) / orbit_norm([mp.mpf(1)] * d)
    check(f"orbit norm ratio, d={d}, delta=0.05", ratio, (2 * d - 1) / 3.05, "ge")


# 3. Hilbert spaces, constant one
def num_radius(a):
    return max(np.linalg.eigvalsh((np.exp(1j * s) * a + np.exp(-1j * s) * a.conj().T) / 2)[-1]
               for s in np.linspace(0, 2 * np.pi, 721))


worst, worst_exp = 0.0, 0.0
for _ in range(40):
    k = int(rng.integers(2, 7))
    a = rng.normal(size=(k, k)) + 1j * rng.normal(size=(k, k))
    if rng.random() < 0.5:
        a = np.triu(a, 1)
    a = a / (num_radius(a) * 1.0001)
    worst = max(worst, max(np.linalg.norm(np.linalg.matrix_power(a, m), 2) for m in range(1, 30)))
    for _ in range(10):
        z = complex(rng.normal(), rng.normal()) * 2
        e = np.array(mp.expm(mp.matrix((z * a).tolist())).tolist(), dtype=complex)
        worst_exp = max(worst_exp, np.linalg.norm(e, 2) * np.exp(-abs(z)))
check("power norms at numerical radius one", worst, 2, "le")
check("exponentials at numerical radius one", worst_exp, 1, "le")


# 4. Hilbert spaces, constants above one
def toep(n, th):
    c = [1.0]
    for r in range(1, n):
        c.append(c[-1] * (th + r - 1) / r)
    return np.array([[c[i - j] if i >= j else 0.0 for j in range(n)] for i in range(n)])


def block(n, al, xi):
    t, s = toep(n, al / 2), toep(n, -al / 2)
    b = np.block([[t, t], [s, -s]])
    binv = 0.5 * np.block([[s, t], [s, -t]])
    order = [2 * j for j in range(n)] + [2 * j + 1 for j in range(n)]
    return b @ np.diag([complex(xi[k]) for k in order]) @ binv


for n in (1, 2):
    zeta = tower(2 * n, Q)
    pts = list(samples(zeta, 600))
    for al in (0.2, 0.5, 0.8):
        sup = max(np.linalg.norm(block(n, al, [mp.exp(r * (u * z - 1)) for z in zeta]), 2) for r, u in pts)
        check(f"Hilbert strong Kreiss constant (sampled), n={n}, alpha={al}, delta=0.1",
              sup, 1 + 6.1 * al / (1 - al), "le")
for n in (1, 2, 5, 40, 200):
    for al in (0.2, 0.5, 0.8):
        v = np.linalg.norm(block(n, al, [(-1) ** k for k in range(2 * n)]), 2)
        check(f"alternating multiplier, n={n}, alpha={al}", v, ((n + 1) / 2) ** al, "ge")

# 5. Cayley transforms of the inverse blocks
ys = [2]
while len(ys) < 8:
    ys.append(ys[-1] ** 2 + 1)
mu = [mp.mpc(-1, v) for v in ys]
var = mp.mpf(0)
for _ in range(4000):
    kappa = mp.mpf(10) ** random.uniform(-3, 40)
    z = (1 + mp.mpf(10) ** random.uniform(-20, 2)) * mp.expj(random.choice([1, mp.mpf(10) ** random.uniform(-20, 0)])
                                                            * random.uniform(-mp.pi, mp.pi))
    s = [(abs(z) - 1) / (z - (m + kappa) / (m - kappa)) for m in mu]
    var = max(var, sum(abs(a - b) for a, b in zip(s, s[1:])))
check("variation of the resolvent symbols (sampled)", var, mp.pi, "le")
N = 10 ** 12
lim = max(abs((-2 / (-3 - (m + N / mp.pi) / (m - N / mp.pi))) ** N - mp.exp(mp.pi * m)) for m in mu[:3])
check("resolvent powers at z = -3 against exp(pi mu)", lim, 1e-6, "le")

ok = all(r["ok"] for r in report)
out = Path(__file__).with_name("strong_kreiss_matrices_verification.json")
out.write_text(json.dumps({"all_ok": ok, "checks": report}, indent=1) + "\n")
print("checks:", len(report), "failed:", [r for r in report if not r["ok"]])
sys.exit(0 if ok else 1)
