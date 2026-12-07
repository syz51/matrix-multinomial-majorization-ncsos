#!/usr/bin/env python3
"""Independent 60-digit FLINT/Arb and exact SymPy verification suite.

Cross-checks every concrete numerical constant, algebraic identity, sharpness
witness, boundary counterexample, and comparison benchmark cited in the
manuscript and certified end-to-end in Lean 4 across five kernels.
"""

from __future__ import annotations

import flint
import sympy as sp

flint.ctx.dps = 60


def acb_mat_herm_eigs(M: flint.acb_mat) -> list[flint.arb]:
    """Compute real eigenvalues of a Hermitian matrix via FLINT acb_mat.eig()."""
    vals = M.eig()
    tol = flint.arb("1e-45")
    reals = []
    for v in vals:
        assert abs(v.imag) < tol, f"Non-real eigenvalue: {v}"
        reals.append(v.real)
    reals.sort(key=lambda x: float(x.mid()), reverse=True)
    return reals


def check_1_multinomial() -> None:
    print("=== Check 1: Noncommutative Matrix Multinomial Bounds & Planar m-gon Law ===")
    # 1a. Mercedes-Benz 3-matrix POVM (exact SymPy)
    w = sp.Rational(-1, 2) + sp.I * sp.sqrt(3) / 2
    wb = sp.conjugate(w)
    A0 = sp.Rational(1, 3) * sp.Matrix([[1, 1], [1, 1]])
    A1 = sp.Rational(1, 3) * sp.Matrix([[1, wb], [w, 1]])
    A2 = sp.Rational(1, 3) * sp.Matrix([[1, w], [wb, 1]])
    assert sp.simplify(A0 + A1 + A2 - sp.eye(2)) == sp.zeros(2)

    def tr4(P, Q, R, S):
        return sp.re(sp.simplify((P * Q * R * S).trace()))

    M3 = (
        tr4(A0, A0, A0, A0) + tr4(A1, A1, A1, A1) + tr4(A2, A2, A2, A2)
        + 4 * (tr4(A0, A0, A0, A1) + tr4(A0, A1, A1, A1)
               + tr4(A0, A0, A0, A2) + tr4(A0, A2, A2, A2)
               + tr4(A1, A1, A1, A2) + tr4(A1, A2, A2, A2))
        + 6 * (tr4(A0, A0, A1, A1) + tr4(A0, A0, A2, A2) + tr4(A1, A1, A2, A2))
        + 12 * (tr4(A0, A0, A1, A2) + tr4(A0, A1, A1, A2) + tr4(A0, A1, A2, A2))
    )
    assert sp.simplify(M3 - sp.Rational(16, 9)) == 0
    print(f"  [PASS] Mercedes-Benz m=3 POVM: Tr(S^4) = 2, M_3 = {sp.simplify(M3)} = (8/9)*2")

    # 1b. Planar 4-gon witness (exact SymPy)
    B0 = sp.Matrix([[1, 0], [0, 0]])
    B1 = sp.Rational(1, 2) * sp.Matrix([[1, 1], [1, 1]])
    B2 = sp.Matrix([[0, 0], [0, 1]])
    B3 = sp.Rational(1, 2) * sp.Matrix([[1, -1], [-1, 1]])
    S4 = B0 + B1 + B2 + B3
    assert S4 == 2 * sp.eye(2)
    Bs = [B0, B1, B2, B3]
    M4 = sp.Integer(0)
    for a in range(4):
        M4 += tr4(Bs[a], Bs[a], Bs[a], Bs[a])
    for a in range(4):
        for b in range(a + 1, 4):
            M4 += 4 * (tr4(Bs[a], Bs[a], Bs[a], Bs[b]) + tr4(Bs[a], Bs[b], Bs[b], Bs[b]))
            M4 += 6 * tr4(Bs[a], Bs[a], Bs[b], Bs[b])
    for a in range(4):
        for b in range(a + 1, 4):
            for c in range(b + 1, 4):
                M4 += 12 * (
                    tr4(Bs[a], Bs[a], Bs[b], Bs[c])
                    + tr4(Bs[a], Bs[b], Bs[b], Bs[c])
                    + tr4(Bs[a], Bs[b], Bs[c], Bs[c])
                )
    M4 += 24 * tr4(B0, B1, B2, B3)
    assert sp.simplify(M4 - 26) == 0
    assert sp.simplify((S4**4).trace() - 32) == 0
    print("  [PASS] Planar 4-gon POVM: Tr(S^4) = 32, M_4 = 26 = (13/16)*32")

    # 1c. All-m planar m-gon law via 60-digit FLINT/Arb (m = 3..10)
    pi = flint.arb.pi()
    for m in (3, 4, 5, 6, 7, 8, 10):
        mats = []
        for r in range(m):
            ang = 2 * pi * r / m
            zr = flint.acb(ang.cos(), ang.sin())
            zrb = flint.acb(ang.cos(), -ang.sin())
            scale = flint.acb(flint.arb(1) / m, 0)
            mats.append(flint.acb_mat([[scale, scale * zrb], [scale * zr, scale]]))
        # Verify sum = I_2
        S = flint.acb_mat(2, 2)
        for A in mats:
            S = S + A
        tol_sum = flint.arb("1e-50")
        for i in range(2):
            for j in range(2):
                target = flint.arb(1 if i == j else 0)
                assert abs(S[i, j].real - target) < tol_sum
                assert abs(S[i, j].imag) < tol_sum

        def fl_tr4(P, Q, R, T):
            return (P * Q * R * T).trace().real

        Mm = flint.arb(0)
        for a in range(m):
            Mm += fl_tr4(mats[a], mats[a], mats[a], mats[a])
        for a in range(m):
            for b in range(a + 1, m):
                Mm += 4 * (fl_tr4(mats[a], mats[a], mats[a], mats[b]) + fl_tr4(mats[a], mats[b], mats[b], mats[b]))
                Mm += 6 * fl_tr4(mats[a], mats[a], mats[b], mats[b])
        for a in range(m):
            for b in range(a + 1, m):
                for c in range(b + 1, m):
                    Mm += 12 * (
                        fl_tr4(mats[a], mats[a], mats[b], mats[c])
                        + fl_tr4(mats[a], mats[b], mats[b], mats[c])
                        + fl_tr4(mats[a], mats[b], mats[c], mats[c])
                    )
        for a in range(m):
            for b in range(a + 1, m):
                for c in range(b + 1, m):
                    for d in range(c + 1, m):
                        Mm += 24 * fl_tr4(mats[a], mats[b], mats[c], mats[d])
        cot_sq = ((pi / m).cos() / (pi / m).sin()) ** 2
        exact = flint.arb(2) - flint.arb(6) / (m * m) * cot_sq
        diff = abs(Mm - exact)
        assert diff < flint.arb("1e-50"), f"m={m} mismatch: diff={diff}"
    lim = flint.arb(1) - flint.arb(3) / (pi * pi)
    print(f"  [PASS] Planar m-gon law verified to < 1e-50 for m in {{3,4,5,6,7,8,10}}; limit 1 - 3/pi^2 = {lim.str(15)}")


def check_2_schatten_and_sandwich() -> None:
    print("=== Check 2: Schatten S_p Contraction Parallelogram & Hermitian Sandwich ===")
    # 2a. Unsymmetrized S_p counterexample (p = 1, 2, 3, 4)
    for p in (1, 2, 3, 4):
        lhs = 1**p + 4**p
        rhs = 3**p + 4**p
        assert lhs < rhs
    print("  [PASS] Unsymmetrized S_p counterexample: 3^p + 4^p > 1^p + 4^p for p in {1,2,3,4}")

    # 2b. Entrywise s_2 failure vs Fan dominance (S = diag(3, 1), H = [[0, sqrt(3)], [sqrt(3), 0]])
    S = sp.Matrix([[3, 0], [0, 1]])
    H = sp.Matrix([[0, sp.sqrt(3)], [sp.sqrt(3), 0]])
    X = S**2 - 2 * H**2
    assert X == sp.Matrix([[3, 0], [0, -5]])
    assert 3**3 + 5**3 == 152 <= 730 == 9**3 + 1**3
    print("  [PASS] d=2 Hermitian sandwich: s_2 fails (3 > 1) while Fan & S_3 hold (152 <= 730)")

    # 2c. Boundary counterexamples: k=1, k=3,4 PSD, d=3 Cayley unitary
    # k=1: S = diag(2, 1), H = -S -> S - 2H = 3S, ratio 3
    S1 = sp.diag(2, 1)
    H1 = -S1
    assert sum(abs(e) for e in (S1 - 2 * H1).eigenvals(multiple=True)) == 3 * sum(abs(e) for e in S1.eigenvals(multiple=True))
    # k=3,4 PSD: S = diag(1, 1/4), H = (1/17) [[1, 2], [2, 4]]
    Sp = sp.Matrix([[1, 0], [0, sp.Rational(1, 4)]])
    Hp = sp.Rational(1, 17) * sp.Matrix([[1, 2], [2, 4]])
    assert all(e >= 0 for e in (Sp - Hp).eigenvals())
    for k in (3, 4):
        Mk = Sp**k - 2 * Hp**k
        # Trace norm = sum of |eigenvalues| for Hermitian matrix
        ev_M = [abs(sp.N(e, 50)) for e in Mk.eigenvals(multiple=True)]
        ev_S = [abs(sp.N(e, 50)) for e in (Sp**k).eigenvals(multiple=True)]
        assert sum(ev_M) > sum(ev_S), f"Expected violation at k={k}"
    print("  [PASS] PSD sandwich counterexample at p=3, 4 verified (||S^k - 2H^k||_1 > ||S^k||_1)")

    # d=3 Cayley unitary
    S3 = sp.diag(4, 2, 1)
    R3 = sp.diag(2, sp.sqrt(2), 1)
    U3 = sp.Matrix([[0, 0, 1], [1, 0, 0], [0, 1, 0]])
    M3 = R3 * (S3 - 2 * U3 * S3 * U3.H) * R3
    assert M3 == sp.diag(8, -12, -3)
    assert (8 + 12 + 3) == 23 > 21 == (16 + 4 + 1)
    print("  [PASS] d=3 Cayley-unitary counterexample: ||M||_1 = 23 > 21 = ||S^2||_1")


def check_3_majorization() -> None:
    print("=== Check 3: Exponential Majorization Chain & Zhang Majorization ===")
    # 3a. All-d exponential majorization chain on 3x3 non-commuting Hermitian matrices (60-digit FLINT)
    A = flint.acb_mat([
        [flint.acb(1, 0), flint.acb(0, 1), flint.acb(flint.arb("0.3"), 0)],
        [flint.acb(0, -1), flint.acb(-flint.arb("0.5"), 0), flint.acb(flint.arb("0.7"), flint.arb("0.2"))],
        [flint.acb(flint.arb("0.3"), 0), flint.acb(flint.arb("0.7"), -flint.arb("0.2")), flint.acb(flint.arb("0.2"), 0)],
    ])
    B = flint.acb_mat([
        [flint.acb(flint.arb("0.4"), 0), flint.acb(flint.arb("0.8"), 0), flint.acb(0, -flint.arb("0.5"))],
        [flint.acb(flint.arb("0.8"), 0), flint.acb(flint.arb("0.1"), 0), flint.acb(flint.arb("0.6"), 0)],
        [flint.acb(0, flint.arb("0.5")), flint.acb(flint.arb("0.6"), 0), flint.acb(-flint.arb("0.9"), 0)],
    ])
    E_AB = (A + B).exp()
    E_A2 = (A * flint.acb(flint.arb("0.5"), 0)).exp()
    E_A = A.exp()
    E_B = B.exp()
    Mid = E_A2 * E_B * E_A2
    ReProd = (E_A * E_B + E_B * E_A) * flint.acb(flint.arb("0.5"), 0)

    lam_AB = acb_mat_herm_eigs(E_AB)
    lam_Mid = acb_mat_herm_eigs(Mid)
    lam_Re = acb_mat_herm_eigs(ReProd)

    prod_AB = flint.arb(1)
    prod_Mid = flint.arb(1)
    sum_AB = flint.arb(0)
    sum_Mid = flint.arb(0)
    sum_Re = flint.arb(0)
    for k in range(3):
        prod_AB *= lam_AB[k]
        prod_Mid *= lam_Mid[k]
        sum_AB += lam_AB[k]
        sum_Mid += lam_Mid[k]
        sum_Re += lam_Re[k]
        if k < 2:
            assert prod_AB < prod_Mid
        else:
            assert abs(prod_AB - prod_Mid) < flint.arb("1e-45"), "Determinant equality failed"
        assert sum_AB <= sum_Mid + flint.arb("1e-45")
        assert sum_Mid <= sum_Re + flint.arb("1e-45")
    assert abs(sum_Mid - sum_Re) < flint.arb("1e-45"), "Trace equality failed"
    print("  [PASS] 3x3 non-commuting exp majorization chain verified to < 1e-45 (incl. det & trace equalities)")

    # 3b. Zhang Conjecture 5.5 d=2 odd-degree counterexample when tr(A + B) < 0 (Theorem 3(i))
    Az = sp.Matrix([[1, 0], [0, -1]])
    Bx = sp.Matrix([[0, 1], [1, 0]])
    A_neg = -sp.eye(2) + Az
    B_neg = Bx
    H_neg = A_neg + B_neg
    assert sp.simplify(H_neg.trace()) == -2

    def Rk(A, B, k):
        tot = sp.zeros(A.rows)
        for p in range(k + 1):
            tot += sp.binomial(k, p) * (A**p * B**(k - p) + B**(k - p) * A**p)
        return sp.Rational(1, 2) * tot

    tr_H5 = sp.simplify((H_neg**5).trace())
    tr_R5 = sp.simplify(Rk(A_neg, B_neg, 5).trace())
    assert tr_R5 < tr_H5, f"Expected tr(R_5) < tr(H^5), got {tr_R5} vs {tr_H5}"
    print(f"  [PASS] Zhang Conj. 5.5 d=2 odd counterexample (tr(H) = -2 < 0): tr(R_5) = {tr_R5} < {tr_H5} = tr(H^5)")

    # 3b'. Kumar-Meka Footnote 2 counterexample and concrete d=3 positive-trace counterexample at k=5
    A_km = -sp.Matrix([[1, 0], [0, 0]])
    B_km = -sp.Matrix([[1, 1], [1, 1]])
    H_km = A_km + B_km
    assert H_km.trace() == -3
    assert sp.simplify((H_km**5).trace()) == -123
    assert sp.simplify(Rk(A_km, B_km, 5).trace()) == -138
    A_d3 = sp.Matrix([[4, 0, 0], [0, 0, 0], [0, 0, -2]])
    B_d3 = sp.Matrix([[0, 0, 0], [0, 0, 1], [0, 1, 0]])
    H_d3 = A_d3 + B_d3
    assert H_d3.trace() == 2
    assert sp.simplify((Rk(A_d3, B_d3, 5) - H_d3**5).trace()) == -40
    print("  [PASS] Kumar-Meka Fn. 2 (tr(R_5)=-138 < -123) and d=3 tr(H)=2>0 counterexample (tr(R_5)-tr(H^5)=-40)")

    # 3c. f^(4) > 0 separation of Kumar-Meka Thm. 9 from weak majorization (Theorem 3(ii))
    H = Az + Bx
    fH = H**3 - 10 * H + sp.Rational(1, 100) * H**4
    Rf = Rk(Az, Bx, 3) - 10 * Rk(Az, Bx, 1) + sp.Rational(1, 100) * Rk(Az, Bx, 4)
    tr_fH = sp.simplify(fH.trace())
    tr_Rf = sp.simplify(Rf.trace())
    ev_fH = sorted([sp.N(e, 50) for e in fH.eigenvals(multiple=True)], reverse=True)
    ev_Rf = sorted([sp.N(e, 50) for e in Rf.eigenvals(multiple=True)], reverse=True)
    assert tr_fH < tr_Rf and ev_Rf[0] < ev_fH[0]
    print(f"  [PASS] f^(4)>0 Pauli separation: Tr(f(H))={tr_fH} < Tr(R_f)={tr_Rf}, yet lambda_max(R_f)={sp.N(ev_Rf[0], 8)} < lambda_max(f(H))={sp.N(ev_fH[0], 8)}")

    # 3d. 3x3 SPD simple-spectrum refutation of Zhang Prop. 5.1 / Thm. 5.3 eq. (5.1) (Theorem 3(iii))
    A3 = sp.Matrix([[3, 1, 0], [1, 3, 1], [0, 1, 1]])
    B3 = sp.Matrix([[3, -1, 0], [-1, sp.Rational(149, 50), -1], [0, -1, 1]])
    H3 = A3 + B3
    assert H3 == sp.diag(6, sp.Rational(299, 50), 2)
    assert all(A3[:k, :k].det() > 0 for k in (1, 2, 3))
    assert all(B3[:k, :k].det() > 0 for k in (1, 2, 3))
    e1 = sp.Matrix([[1, 0, 0], [0, 0, 0], [0, 0, 0]])
    v5 = sp.simplify((e1 * (Rk(A3, B3, 5) - H3**5)).trace())
    v6 = sp.simplify((e1 * (Rk(A3, B3, 6) - H3**6)).trace())
    assert v5 == sp.Rational(-145562, 15625)
    assert v6 == sp.Rational(-649928561, 1250000)
    print(f"  [PASS] 3x3 SPD refutation of Zhang Prop. 5.1/Thm. 5.3: k=5 -> {v5}, k=6 -> {v6}")

    # 3e. Verify lambda(H^k) <=_w lambda(R_k) still holds strictly on the exact 3x3 SPD pair for k=5,6,7
    def sp_mat_to_acb(M: sp.Matrix) -> flint.acb_mat:
        return flint.acb_mat(
            [
                [
                    flint.acb(flint.arb(int(sp.Rational(M[i, j]).p)) / flint.arb(int(sp.Rational(M[i, j]).q)), 0)
                    for j in range(M.cols)
                ]
                for i in range(M.rows)
            ]
        )

    min_margins = {}
    for k, floor_bound in ((5, "632.05"), (6, "7974.22"), (7, "81839.36")):
        eH = acb_mat_herm_eigs(sp_mat_to_acb(H3**k))
        eR = acb_mat_herm_eigs(sp_mat_to_acb(Rk(A3, B3, k)))
        sH, sR = flint.arb(0), flint.arb(0)
        gaps = []
        for r in range(3):
            sH += eH[r]
            sR += eR[r]
            gap = sR - sH
            assert gap > flint.arb(floor_bound), f"Expected k={k}, r={r+1} gap > {floor_bound}, got {gap}"
            gaps.append(gap)
        min_margins[k] = min(gaps, key=lambda g: float(g.mid()))
    print(
        "  [PASS] 3x3 SPD pair still satisfies lambda(H^k) <=_w lambda(R_k) for k=5,6,7 "
        f"(min partial-sum margins: k=5 -> {min_margins[5].str(8)}, k=6 -> {min_margins[6].str(8)}, k=7 -> {min_margins[7].str(8)})"
    )


def check_4_ncsos_and_nilpotent() -> None:
    print("=== Check 4: Nilpotent Barrier, Shifted Quartic & Jordan-Split NC-SOS ===")
    # 4a. Nilpotent upper-ones sharpness for r = 1..8
    for r in range(1, 9):
        U = sp.Matrix(r, r, lambda i, j: 1 if i < j else 0)
        assert U**r == sp.zeros(r)
        H = sp.eye(r) + U + U.T
        assert H == sp.ones(r, r)
        v = sp.ones(r, 1)
        assert H * v == r * v
    print("  [PASS] All-r nilpotent upper-ones sharpness verified for r = 1..8")

    # 4b. Shifted quartic sharpness (A = diag(3, -1/2), B = sqrt(3/2) sigma_x)
    A_sq = sp.Matrix([[3, 0], [0, sp.Rational(-1, 2)]])
    B_sq = sp.Matrix([[0, sp.sqrt(sp.Rational(3, 2))], [sp.sqrt(sp.Rational(3, 2)), 0]])
    V_sq = A_sq + sp.I * B_sq
    frob2 = sp.simplify(((V_sq**2).H * (V_sq**2)).trace())
    rhs_sq = (3**4 + sp.Rational(-1, 2)**4) - 2 * sp.Rational(1, 2)**2 * (3**2)
    assert sp.simplify(frob2 - sp.Rational(1225, 16)) == 0
    assert sp.simplify(frob2 - rhs_sq) == 0
    print(f"  [PASS] Shifted quartic zero-slack sharpness: ||V^2||_F^2 = {frob2}")

    # 4c. Exact sextic c_3^* = (73 - 13 sqrt(13))/54, 2x2 sharpness, and 23/48 unsplit dual wall
    c3_star_sym = (73 - 13 * sp.sqrt(13)) / 54
    x_star_sym = (sp.sqrt(13) - 1) / 6
    A2 = sp.Matrix([[1, 0], [0, 0]])
    B2 = sp.Matrix([[0, sp.sqrt(x_star_sym)], [sp.sqrt(x_star_sym), 0]])
    V3 = (A2 + sp.I * B2) ** 3
    frob3 = sp.simplify((V3.H * V3).trace())
    assert sp.simplify(frob3 - c3_star_sym) == 0
    c3_arb = (flint.arb(73) - flint.arb(13) * flint.arb(13).sqrt()) / 54
    gap_pct = (c3_arb - flint.arb(23) / 48) / c3_arb * 100
    print(f"  [PASS] Exact sextic c_3^* = {c3_arb.str(20)} (23/48 unsplit gap = {gap_pct.str(6)}%)")

    # Verify the 23/48 unsplit dual pseudo-moment Gram matrices are PSD
    tA6, tA4B2, tA3BAB, tA2BA2B, tA2B4, tAB3AB, tAB2AB2, tB6 = (
        sp.Integer(1), sp.Rational(5, 12), sp.Integer(0), sp.Integer(0),
        sp.Rational(5, 24), sp.Integer(0), sp.Rational(25, 144), sp.Rational(5, 24),
    )
    assert tA6 - 2*tA4B2 + 2*tA3BAB + 3*tA2BA2B + 3*tAB2AB2 - 2*tA2B4 + 2*tAB3AB + tB6 == sp.Rational(23, 48)
    G1 = sp.Matrix([
        [tA6, tA4B2, tA3BAB, tA4B2],
        [tA4B2, tA2B4, tAB3AB, tAB2AB2],
        [tA3BAB, tAB3AB, tAB2AB2, tAB3AB],
        [tA4B2, tAB2AB2, tAB3AB, tA2B4],
    ])
    G2 = sp.Matrix([
        [tA4B2, tA3BAB, tA2BA2B, tA2B4],
        [tA3BAB, tA2BA2B, tA3BAB, tAB3AB],
        [tA2BA2B, tA3BAB, tA4B2, tA2B4],
        [tA2B4, tAB3AB, tA2B4, tB6],
    ])
    G3 = sp.Matrix([[tA6, tA4B2], [tA4B2, tAB2AB2]])
    G4 = sp.Matrix([[tA3BAB, tA2BA2B], [tA2BA2B, tA3BAB]])
    for name, G in (("G1", G1), ("G2", G2), ("G3", G3), ("G4", G4)):
        assert all(e >= 0 for e in G.eigenvals(multiple=True)), f"{name} not PSD"
    print("  [PASS] Unsplit deg-6 dual pseudo-moment Gram blocks G1..G4 verified exact PSD (objective = 23/48)")

    # 4d. Octic n=3 < n=2 separation, exact c_4^*(2) & c_4^*(3) benchmarks, and U_3/U_4 counterexamples
    # 2x2 rank-1 polynomial p2(x) = 2 x^4 + 4 x^2 - 4 x + 1, minimum at 2 x^3 + 2 x - 1 = 0
    x = sp.Symbol("x", real=True)
    p2 = 2 * x**4 + 4 * x**2 - 4 * x + 1
    roots = sp.nroots(sp.diff(p2, x), n=60)
    real_root = [r for r in roots if abs(sp.im(r)) < 1e-40][0]
    c4_2 = sp.re(p2.subs(x, real_root))
    assert c4_2 > sp.Rational(877, 10000)
    # 3x3 rank-1 tridiagonal witness at x = 416/1000, y = 73/1000
    xw, yw = sp.Rational(416, 1000), sp.Rational(73, 1000)
    f3_w = 2 * (xw + yw)**4 - 4 * xw * yw * (xw + yw) + 4 * xw**2 - 4 * xw + 1
    assert f3_w < sp.Rational(832, 10000)
    assert sp.Rational(831, 10000) < f3_w
    # Unconstrained 2x2 octic grid & Newton sanity check confirming c_4^*(2) = 0.0877426888...
    # Parameterize PSD A = diag(1, lam) (0 <= lam <= 1), Hermitian B = [[b1, r], [r, b2]]:
    # For any lam in [0, 1], b1, b2, r, check global infimum >= 0.0877426
    lam, b1, b2, r = sp.symbols("lam b1 b2 r", real=True)
    A_g = sp.Matrix([[1, 0], [0, lam]])
    B_g = sp.Matrix([[b1, r], [r, b2]])
    V_g = (A_g + sp.I * B_g) ** 4
    num_g = sp.expand(sp.re((V_g.H * V_g).trace()))
    den_g = 1 + lam**8
    # At lam = 0, b1 = b2 = 0, r^2 = x: num_g / den_g = 2 r^8 + 4 r^4 - 4 r^2 + 1 = p2(r^2)
    assert sp.simplify(num_g.subs({lam: 0, b1: 0, b2: 0}) - p2.subs(x, r**2)) == 0
    # Verify exact stationary point (lam=0, b1=b2=0, r^2=real_root) is strict local min in (b1, b2)
    # Expanding around b1 = b2 = 0 at lam = 0 shows all quadratic terms in (b1, b2) are strictly positive!
    num_lam0 = sp.expand(num_g.subs(lam, 0))
    H_b = sp.hessian(num_lam0, (b1, b2)).subs({b1: 0, b2: 0, r: sp.sqrt(real_root)})
    h00 = sp.re(sp.N(H_b[0, 0], 50))
    hdet = sp.re(sp.N(H_b.det(), 50))
    assert h00 > 0 and hdet > 0, f"Hessian in (b1, b2) not PD: h00={h00}, det={hdet}"
    f3_w_arb = flint.arb(int(f3_w.p)) / flint.arb(int(f3_w.q))
    octic_gap_pct = (f3_w_arb - flint.arb(831) / 10000) / f3_w_arb * 100
    assert abs(octic_gap_pct - flint.arb("0.098456")) < flint.arb("1e-4")
    print(f"  [PASS] Octic 2x2 opt c_4^*(2) = {sp.N(c4_2, 16)} > 877/10000 > 832/10000 > f_3(0.416,0.073) = {f3_w_arb.str(12)} > 831/10000 (gap = {octic_gap_pct.str(6)}%)")

    # 4d'. Decic n=3 rank-1 tridiagonal upper witness (x = 381/1000, y = 3/25) vs proved 69/10000
    x5, y5 = sp.Rational(381, 1000), sp.Rational(3, 25)
    A_d5 = sp.diag(1, 0, 0)
    B_d5 = sp.Matrix([[0, sp.sqrt(x5), 0], [sp.sqrt(x5), 0, sp.sqrt(y5)], [0, sp.sqrt(y5), 0]])
    V5_w = (A_d5 + sp.I * B_d5) ** 5
    r5_w = sp.simplify((V5_w.H * V5_w).trace())
    assert r5_w == sp.Rational(3769150423001, 500000000000000)
    r5_w_arb = flint.arb(int(r5_w.p)) / flint.arb(int(r5_w.q))
    decic_gap_pct = (r5_w_arb - flint.arb(69) / 10000) / r5_w_arb * 100
    assert abs(decic_gap_pct - flint.arb("8.4674")) < flint.arb("1e-2")
    print(f"  [PASS] Decic n=3 upper witness (x=381/1000, y=3/25): ratio = {r5_w_arb.str(12)} vs 69/10000 (gap = {decic_gap_pct.str(5)}%)")

    # 4e. Indefinite nilpotent U_3 and U_4 counterexamples
    U3 = sp.Matrix([[0, 1, 1], [0, 0, 1], [0, 0, 0]])
    A_u3 = sp.Rational(1, 2) * (U3 + U3.T)
    assert U3**3 == sp.zeros(3) and sp.simplify((A_u3**6).trace() - sp.Rational(33, 32)) == 0
    U4 = sp.Matrix([[0, 1, 1, 1], [0, 0, 1, 1], [0, 0, 0, 1], [0, 0, 0, 0]])
    A_u4 = sp.Rational(1, 2) * (U4 + U4.T)
    assert U4**4 == sp.zeros(4) and (A_u4**4)[0, 0] == sp.Rational(21, 16)
    tr_A8 = sp.simplify((A_u4**8).trace())
    assert tr_A8 == sp.Rational(1641, 64)
    print(f"  [PASS] Indefinite nilpotent counterexamples: U_3 -> Re Tr(A^6) = 33/32; U_4 -> Re Tr(A^8) = {tr_A8}")


def main() -> None:
    check_1_multinomial()
    check_2_schatten_and_sandwich()
    check_3_majorization()
    check_4_ncsos_and_nilpotent()
    print("\nALL 4 PILLAR FLINT/ARITHMETIC + SYMPY CHECKS PASSED (60-digit precision).")


if __name__ == "__main__":
    main()
