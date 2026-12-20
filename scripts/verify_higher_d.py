#!/usr/bin/env python3
"""
Verify Kramers permutation-invariant quantum deletion codes for odd distances
d = 3, 5, 7, 9, 11, 13 (t = d - 1 deletions), comparing against the Bond et al.
(arXiv:2603.10981) Conjecture 3.1 lower bound n >= (3d^2 + 1) / 4.

Independently checks the raw Dicke-basis Knill-Laflamme matrices A_s^T A_s - B_s^T B_s
and A_s^T B_s across ALL deletion numbers s = 0, 1, ..., t.
"""

import json
import math
import os
import numpy as np

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DATA_DIR = os.path.join(ROOT, "data")
os.makedirs(DATA_DIR, exist_ok=True)

def build_kramers_system(n: int, t: int):
    assert n % 2 == 1 and t % 2 == 0 and t <= n
    D_pairs = [(j, k) for j in range(t + 1) for k in range(j, t + 1) if j + k < t]
    C_pairs = [(j, k) for j in range(t + 1) for k in range(t + 1) if j + k < t]
    eqs = [('D', j, k) for (j, k) in D_pairs] + [('C', j, k) for (j, k) in C_pairs]
    e = [int(math.floor(0.5 * math.log2(math.comb(n, r)))) for r in range(n + 1)]
    Q_list = []
    for kind, j, k in eqs:
        M = np.zeros((n + 1, n + 1), dtype=np.float64)
        for w in range(n - t + 1):
            # Use log-space to avoid float overflow for large n (e.g. n = 123)
            logc = math.lgamma(n - t + 1) - math.lgamma(w + 1) - math.lgamma(n - t - w + 1)
            coeff = math.exp(logc - (e[w + j] + e[w + k]) * math.log(2.0))
            if kind == 'D':
                p1, q1 = w + j, w + k
                M[p1, q1] += 0.5 * coeff
                M[q1, p1] += 0.5 * coeff
                sgn = -1.0 if (j + k) % 2 == 0 else 1.0
                p2, q2 = n - (w + j), n - (w + k)
                M[p2, q2] += 0.5 * sgn * coeff
                M[q2, p2] += 0.5 * sgn * coeff
            else:
                sgn = 1.0 if (w + k) % 2 == 0 else -1.0
                p1, q1 = w + j, n - (w + k)
                M[p1, q1] += 0.5 * sgn * coeff
                M[q1, p1] += 0.5 * sgn * coeff
        fn = np.linalg.norm(M)
        Q_list.append(M / fn)
    return eqs, e, Q_list

def direct_dicke_kl_err(n: int, t: int, e: list, u: np.ndarray) -> float:
    # Convert u_r to normalized Dicke amplitudes c_r = a_r * sqrt(C(n, r)) / ||a||
    log_a_sq = []
    c_raw = np.zeros(n + 1)
    for r in range(n + 1):
        # sqrt(C(n, r)) * 2^{-e[r]}
        log_fac = 0.5 * (math.lgamma(n + 1) - math.lgamma(r + 1) - math.lgamma(n - r + 1)) - e[r] * math.log(2.0)
        c_raw[r] = u[r] * math.exp(log_fac)
    c = c_raw / np.linalg.norm(c_raw)
    max_err = 0.0
    for s in range(t + 1):
        A = np.zeros((n - s + 1, s + 1))
        B = np.zeros((n - s + 1, s + 1))
        for w in range(n - s + 1):
            for j in range(s + 1):
                log_f = 0.5 * (
                    (math.lgamma(n - s + 1) - math.lgamma(w + 1) - math.lgamma(n - s - w + 1))
                    + (math.lgamma(s + 1) - math.lgamma(j + 1) - math.lgamma(s - j + 1))
                    - (math.lgamma(n + 1) - math.lgamma(w + j + 1) - math.lgamma(n - w - j + 1))
                )
                fac = math.exp(log_f)
                A[w, j] = c[w + j] * fac
                B[w, j] = ((-1) ** (w + j)) * c[n - (w + j)] * fac
        max_err = max(max_err, float(np.max(np.abs(A.T @ A - B.T @ B))), float(np.max(np.abs(A.T @ B))))
    return max_err

def solve_kramers(n: int, t: int, seeds=range(40)):
    eqs, e, Q_list = build_kramers_system(n, t)
    neq = len(eqs)
    best = None
    for seed in seeds:
        rng = np.random.default_rng(seed)
        u = rng.normal(size=n + 1)
        u /= np.linalg.norm(u)
        lam = 1e-1
        F = np.array([u @ Q @ u for Q in Q_list])
        res = float(np.linalg.norm(F))
        for it in range(400):
            if res < 1e-14:
                break
            J = np.array([2.0 * (Q @ u) for Q in Q_list])
            A = J.T @ J
            g = J.T @ F
            accepted = False
            for _ in range(12):
                du = np.linalg.solve(A + lam * np.eye(n + 1), -g)
                u_new = u + du
                u_new /= np.linalg.norm(u_new)
                F_new = np.array([u_new @ Q @ u_new for Q in Q_list])
                res_new = float(np.linalg.norm(F_new))
                if res_new < res:
                    u, F, res = u_new, F_new, res_new
                    lam = max(1e-14, lam * 0.3)
                    accepted = True
                    break
                lam *= 5.0
            if not accepted:
                break
        if res < 1e-13:
            J = np.array([2.0 * (Q @ u) for Q in Q_list])
            svals = np.linalg.svd(J, compute_uv=False)
            cond = float(svals[0] / svals[-1])
            kl_err = direct_dicke_kl_err(n, t, e, u)
            if best is None or cond < best["cond_J"]:
                best = {
                    "n": n, "d": t + 1, "t": t,
                    "n_conj": (3 * (t + 1) ** 2 + 1) // 4,
                    "neq": neq,
                    "seed": seed,
                    "res_F": res,
                    "cond_J": cond,
                    "direct_dicke_kl_err": kl_err,
                }
            if cond < 500:
                break
    return best

if __name__ == "__main__":
    targets = [
        (7, 2),
        (19, 4),
        (37, 6),
        (59, 8),
        (87, 10),
        (123, 12),
    ]

    results = []
    for n, t in targets:
        res = solve_kramers(n, t, seeds=range(25))
        if res is not None:
            saving = res["n_conj"] - n
            print(f"((n={n:3d}, 2, d={t+1:2d})) | conj={res['n_conj']:3d} (saving={saving:+d}) | eqs={res['neq']:3d} | seed={res['seed']:2d} | cond(J)={res['cond_J']:7.2f} | Dicke KL err={res['direct_dicke_kl_err']:.2e}")
            results.append(res)
        else:
            print(f"((n={n:3d}, 2, d={t+1:2d})) | NOT FOUND in 25 seeds")

    with open(os.path.join(DATA_DIR, "kramers_family_summary.json"), "w") as f:
        json.dump(results, f, indent=2)
    print("Saved data/kramers_family_summary.json")
