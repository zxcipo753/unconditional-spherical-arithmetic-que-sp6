#!/usr/bin/env python3
"""Source checks and exact finite calculations for the spherical Sp6 argument.
Reads the adjacent main.tex. Exit zero certifies only these tests, even with -O.
The interpolation identities concern the trivial Sp4 factor. The uniform
spectral choice in Lemma 12.1 also uses analytic estimates and compactness.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb, isqrt
from functools import lru_cache
from pathlib import Path
import re


def check(ok, *where):
    if not ok:
        raise AssertionError(where)


def check_manuscript(source):
    """Match the printed conventions separately from the finite models below.

    Tokens allow line wrapping but distinguish control words and signs. These
    are local checks of the text, not a TeX interpreter or an analytic proof.
    """
    def tokens(s):
        return ' '.join(re.findall(r'\\[a-zA-Z]+|\\.|[a-zA-Z]+|\d+|\S', s))

    text = tokens(re.sub(r'(?<!\\)%[^\n]*', '', source))
    groups = {
        'mass and packets': (
            r'\[\lambda=\mu(X),\qquad c=\sup\{s\ge0:\mu\ge s m_X\}.\]',
            r'$\tr(\xi v)$ and use the dual Lebesgue measures $\dd v,\dd\xi$'
            r' in trace-orthonormal coordinates',
            r'\[J_h(g_0 k,\Ad(k^{-1})\xi)=J_h(g_0,\xi)\qquad(k\in K).\]',
            r'$a_h=a+O(\sqrt h)$', r'$p_h=p_0+O(h)$',
            r'$O(h^{(2g+1)/2})$',
            r'\[p_h\# a_h-a_h\# p_h =\underbrace{p_h a_h-a_h p_h}_{0}'
            r'+\frac{h}{\mathrm i}\{p_0,a\}+O(h^{3/2}).\]',
            r'Multiplication by $\mathrm i/h$ leaves Hamiltonian differentiation'
            r' with error $O(\sqrt h)$',
        ),
        'marked transport': (
            r'$\mathcal D_J$ a fundamental set for $\Lambda_J\backslash G$',
            r'$J_r=\mathrm d\varpi(r\,\cdot)/\mathrm d\varpi$',
            r"$J'=rJr^{-1}$", r'$[\Lambda:\Lambda_J]=1/\vol(J)$',
            r'\begin{aligned}\norm{F}_J^2&=\vol(J)\int_{\mathcal D_J}\norm{F(g,m)}^2\dd\varpi(g),\\'
            r"(U_r F)(g,m)&=\left(\frac{\vol(J')}{\vol(J)}J_r(g)\right)^{1/2}"
            r'\iota_r(g)F(rg,r\cdot m)\end{aligned}',
            r"from level $J'$ to $J$", r'$K_0=K_p$', r'$r\mathcal D_J$',
            r"squared norm ratio is $\vol(J)/\vol(J')$",
            r'$p^{-d/2}$ for the dilation',
            r'\[\int_x\sum_{e:x\to y}\norm{U_e F(y)}^2'
            r'=\int_y\sum_{e^\vee:y\to x}\norm{F(y)}^2'
            r'=d_{\delta^\vee}\norm F^2=d_\delta\norm F^2 ,\]',
            r'\[\Big\|\sum_s\Pi_s U_s v_s\Big\|^2'
            r'\le \Big\|\sum_s\Pi_s\Big\|\sum_s\norm{U_s v_s}^2 .\]',
            r'$\sqrt{rs}$ by Cauchy--Schwarz',
            r'$K_b\cap aK_ba^{-1}$ and $K_b\cap a^{-1}K_ba$',
            r'Conjugation by $a^{-1}$ identifies them', r'$(o,ao)$ to $(x,y)$',
            r'We choose bases at a root with probability Haar law',
            r"$\beta'=\beta a$ for the reversed edge $(o,a^{-1}o)$",
            r"The same $\beta'=\beta a$ serves for both $i$ and $j$",
        ),
        'two reversals': (
            r"$b_R(S)=\Pi_{p^{-1}R}v_S$",
            r'\begin{aligned}\int_M\sum_{R\sim M}\Big\|\sum_{S\supset M+R} b_R(S)\Big\|^2'
            r'&=p\int_R\norm{I_R b_R}_2^2,\\'
            r'\int_R\sum_S\norm{b_R(S)}^2'
            r"&=\int_S\sum_{E'\in\mathcal L(S)}\norm{\Pi_{E'}v(S)}^2 .\end{aligned}",
            r'$p^{-1}S/S$', r'$S\in\mathcal L(R)$', r'incidence in $p^{-1}R/R$',
            r'projection sum of cost $O(p)$', r'at weight $p^{-3/2}$',
            r'$S$ has index $p^2$ over both $M$ and $R$', r'$p\langle S,S\rangle\subseteq\Z_p$',
            r"$pS\subset R\subset S$ makes $E'/S$ Lagrangian",
            r'$(M+R)/R$ has $p$ lifts', r"$(R,S)\leftrightarrow(S,E')$ the inverse is $R=pE'$",
            r'reverse degree $O(p^{\dim W})$', r"With $R=pE'$", r'$S\supset M+R$',
            r'$p^{-3}\int_R p\,\norm{I_R b_R}_2^2$',
            r'\frac{p(p+1)^2}{d_{\rm Lag}}\Big\|\sum_S b_R(S)\Big\|^2',
            r"$(R,S)$ to $(S,E'=p^{-1}R)$",
            r'\[\int_R\sum_S\norm{b_R(S)}^2'
            r"=\int_S\sum_{E'\in\mathcal L(S)}\norm{\Pi_{E'}v(S)}^2\ll p\norm v^2 .\]",
            r'For an output cutoff the complete sums on enlarged root sets give upper bounds',
        ),
        'rational sheets': (
            r'A(g)=gE \qquad\text{or}\qquad A(g)=gPg^{-1}',
            r'$A(rg)=B A(g)$', r'$A(rg)=B A(g) B^{-1}$', r'$\Ad(B)A(g)$',
            r'$r=\diag(pI_3,I_3)/\sqrt p$', r'$\R e_1$ defined over $\Q$',
            r'$re_1=\sqrt p\,e_1$ is irrational',
            r'No such rationality assertion is made for tensors of nonzero scalar weight',
            r'\one_{\{b\cdot M=A(brg)\}}=\one_{\{M=A(rg)\}}',
            r'\sum_b c_b v_{br,b\cdot M}(g)'
            r'=\one_{\{M=A(rg)\}}\sum_b c_b v_{br}(g)=a v_{r,M}(g)',
        ),
        'leaf classes': (
            r'equalities of projective classes',
            r'\Phi(xw)=(L_{w^{-1}})_*\Phi(x),\qquad \Phi(T_0x)=(\delta_1)_*\Phi(x)',
            r'each pushforward on the right is divided by its mass on that ball',
        ),
    }
    for name, formulas in groups.items():
        for formula in formulas:
            check(text.count(tokens(formula)) == 1, 'main.tex', name, formula)
    check(text.count(tokens(r"$E'=p^{-1}R$")) == 2, 'both definitions of the enlargement')
    check(text.count(tokens(r'p^{-3}p(2p)O(p)=O(1)')) == 2, 'both incidence budgets')
    check(text.count(tokens(r'\norm{I_R|_{\one^\perp}}^2\le2p')) == 2, 'both incidence bounds')
    print('PASS main.tex conventions and formulas in', len(groups), 'groups (text only)')


def basis(vectors, p):
    """Canonical basis of the row span over the prime field."""
    a = [list(v) for v in vectors]
    i = 0
    for c in range(len(a[0])):
        r = next((r for r in range(i, len(a)) if a[r][c] % p), None)
        if r is None:
            continue
        a[r], a[i] = a[i], a[r]
        u = pow(a[i][c], -1, p)
        a[i] = [x*u % p for x in a[i]]
        for t in range(len(a)):
            if t != i:
                f = a[t][c]
                a[t] = [(x-f*y) % p for x, y in zip(a[t], a[i])]
        i += 1
    return tuple(tuple(row) for row in a[:i])


def lines(plane, p):
    u, v = plane
    ans = {basis([v], p)[0]}
    for j in range(p):
        ans.add(basis([tuple(x + j*y for x, y in zip(u, v))], p)[0])
    check(len(ans) == p+1, "line count")
    return ans


def grassmannian(g, p):
    """All g-planes in dimension 2g, by independent free coordinates."""
    for pivots in combinations(range(2*g), g):
        free = [(i, j) for i, c in enumerate(pivots)
                for j in range(c+1, 2*g) if j not in pivots]
        a = [[int(j == pivot) for j in range(2*g)] for pivot in pivots]
        for choices in product(range(p), repeat=len(free)):
            for (i, j), v in zip(free, choices):
                a[i][j] = v
            yield tuple(map(tuple, a))


def lagrangians_by_rref(g, p):
    for a in grassmannian(g, p):
        if all(sum(u[i]*v[g+i]-v[i]*u[g+i] for i in range(g)) % p == 0
               for u, v in combinations(a, 2)):
            yield a


def prod(xs):
    r = 1
    for x in xs:
        r *= x
    return r


def check_sp6():
    for p in (2, 3, 5):
        # In split planes a stable Lagrangian under the projection decomposes.
        # For the skew diagonal at odd p, use the projection onto the moving pair
        # and require its moving part to be one of the two axes.
        count = stable = skew = 0
        for plane in lagrangians_by_rref(3, p):
            count += 1
            u = tuple(row[0] for row in plane)
            v = tuple(row[3] for row in plane)
            if all((u[i]*v[j]-u[j]*v[i]) % p == 0 for i, j in combinations(range(3), 2)):
                stable += 1
                skew += (not any(u) or not any(v))
        d2 = (1+p)*(1+p*p)
        check(count == d2*(p**3+1), "Sp6 total", p)
        check(stable == (1+p)*d2 and skew == 2*d2, "Sp6 obstruction", p)
        if p % 2:
            check(Q(skew, p**3) > 1 and Q(stable, p**3) > p, p)
        print("PASS Sp6 total, split-block and axis-pair counts", p, count, stable, skew)


def partitions(n, top=None):
    if n == 0:
        yield ()
        return
    for a in range(min(n, top or n), 0, -1):
        for rest in partitions(n-a, a):
            yield (a,) + rest


def centralizer_weights(z, parts):
    w = list(range(2*z, 0, -2))
    for m in parts:
        w.extend(abs(m-1-2*i) for i in range(m))
    return tuple(sorted(w, reverse=True))


def signed_permutations(values):
    if not values:
        yield ()
        return
    for v in sorted(set(values)):
        rest = list(values)
        rest.remove(v)
        for t in signed_permutations(rest):
            for u in ({v, -v} if v else (0,)):
                yield (u,) + t


def positive_weight_sum(values, z, parts):
    """Compute the root action directly, without the sorted linear bound."""
    w = values[:z]
    score = sum(abs(2*x) for x in w)
    score += sum(abs(x-y)+abs(x+y) for x, y in combinations(w, 2))
    start = z
    for m in parts:
        score += sum(abs(x-y) for x, y in combinations(values[start:start+m], 2))
        start += m
    return score


def check_centralizers():
    tests = direct = 0
    for g in range(2, 21):
        rho = tuple(range(g, 0, -1))
        for z in range(g):
            for parts in partitions(g-z):
                bound = centralizer_weights(z, parts)
                if 2*z <= g:
                    check(all(x <= y for x, y in zip(bound, rho)), (g, z, parts), bound)
                    check(sum(bound[:2]) < sum(rho[:2]), (g, z, parts), bound)
                else:
                    check(bound[0] > rho[0], "one-row loss", g, z, parts)
                tests += 1
                if g <= 5:
                    for m in range(1, 6):
                        for kind in partitions(m):
                            if len(kind) > g:
                                continue
                            typ = kind + (0,)*(g-len(kind))
                            scores = (positive_weight_sum(ws, z, parts)
                                      for ws in signed_permutations(typ))
                            check(max(scores) == sum(x*y for x, y in zip(typ, bound)),
                                  "root test", g, z, parts, kind)
                            direct += 1
        for a in range(1, 2*g+1):
            for b in range(a+1):
                score = ((g-1)*a + b + (g-2)*b) if a != b else (2*g-2)*a
                check(score < g*a+(g-1)*b, "no-transvection saving", g, a, b)
    print("PASS sorted weights to rank 20 and substituted saving inequality", tests)
    print("PASS direct Weyl maxima, ranks 2-5 and total weights 1-5", direct)


def poly(a, b):
    out = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    return out


def orbit(zs, k):
    return [prod(zs[i] if s else 1/zs[i] for i, s in zip(idx, signs))
            for idx in combinations(range(len(zs)), k)
            for signs in product((True, False), repeat=k)]


def reciprocal(roots):
    out = [1]
    for r in roots:
        out = poly(out, [1, -r])
    return out


def check_local_polynomials():
    number = 0
    for g in range(2, 6):
        for zs in ((Q(1),)*g, tuple(Q(i+2, i+1)*(-1)**i for i in range(g))):
            for k in range(1, g+1):
                values = orbit(zs, k)
                m = comb(g, k)*2**k
                check(len(values) == m and Counter(values) == Counter(1/x for x in values),
                      "orbit", g, k)
                c = reciprocal(values)
                check(c[0] == 1 and c == c[::-1], "reciprocity", g, k)
                for x in set(values):
                    r = 0
                    for a in reversed(c):
                        r = r*x + a
                    check(r == 0, "root", g, k)
                check(Counter(orbit((1/zs[-1],) + zs[:-1], k)) == Counter(values),
                      "Weyl invariance", g, k)
                if zs[0] == 1:
                    check(c == [(-1)**i*comb(m, i) for i in range(m+1)], "degeneracy")
                number += 1
        # The trivial character has z_i=p^(g+1-i). It must include the
        # evaluation eigenvalue of the coisometry on a constant.
        for k in range(1, g+1):
            d = 2*k*(g-k) + k*(k+1)
            check(d == 2*sum(range(g+1-k, g+1)), "modulus", g, k)
            check(3**(d//2) in orbit(tuple(Q(3)**i for i in range(1, g+1)), k),
                  "trivial character")
    # Independent identification of the two Sp4 polynomials with even data.
    for x, y in product((Q(1), Q(-1), Q(2, 3), Q(5, 4)), repeat=2):
        roots = [x, 1/x, y, 1/y]
        t = sum(roots)
        s = sum(u*v for u, v in combinations(roots, 2))
        z = (x*y, x/y)
        check(reciprocal(orbit(z, 1)) == [1, 2-s, 2-2*s+t*t, 2-s, 1], "line")
        q = poly([1, -t, s, -t, 1], [1, t, s, t, 1])
        check(not any(q[1::2]) and q[::2] == reciprocal(orbit(z, 2)), "plane")
    # Non-tempered synthetic local data with all individual exponents below 1/2.
    # Use p=5**5 as a formal variable value so p^(2/5) is exact.
    formal_p = 5**5
    c = reciprocal(orbit((Q(25), Q(25), Q(25)), 1))
    check(c[2]**2 > formal_p, "large middle coefficient")
    print("PASS signed orbits, degenerate and even equations, weight obstruction", number)


def check_weighted_levels():
    trials = 0
    for m, n in ((4, 5), (6, 4), (8, 3), (12, 3), (16, 3)):
        start = trials
        peak = 0
        middle = [2, 3]*8 if m == 16 else [(3*i+1) % n + 1 for i in range(m)]
        for w in ([1]+[n]*m, [1]+middle, [1]*(m+1)):
            loads = Counter()
            for e in product(range(m+1), repeat=n):
                b = [sum(x >= i for x in e) for i in range(m+1)]
                j = max(range(m+1), key=lambda i: w[i]*b[i])
                for place, level in enumerate(e):
                    if level < j:
                        continue
                    for i in range(m+1):
                        if i == j:
                            continue
                        y = e[:place]+(level+i-j,)+e[place+1:]
                        inverse = sum(x >= i for x in y)
                        check(w[i]*inverse <= 2*w[j]*b[j], m, w, e, i, j)
                        loads[i, j, y] += Q(w[i], w[j]*b[j])
                        check(y[place]-i == level-j, "output level")
                        trials += 1
            peak = max(peak, max(loads.values()))
            check(peak <= 2, "summed preimage budget", m)
        if m == 16:
            check((trials-start, peak) == (682896, 2), "degree 16", trials-start, peak)
            print("PASS degree-16 box, 3 places,", trials-start, "changes, peak load", peak)
    check(trials == 584548+682896, "five grouped boxes", trials)
    print("PASS grouped preimage loads in five boxes, total changes", trials)


def rho_pair(rank, typ):
    return sum((rank-i)*v for i, v in enumerate(typ))


def sign_and_residual():
    # Substitution and comparison with index zero, not an orthogonality test.
    for step in (Q(11, 10), Q(3, 2), Q(2)):
        for i, j in product(range(17), repeat=2):
            ci, cj = Q(3 + i, 2), Q(1 + j, 3)
            # step is the gap dilation raised to the slope.
            wi, wj = ci**2*step**i, cj**2*step**j
            check((ci/cj)**2 == (wi/wj)*step**(j-i), 'positive exponent', i, j)
    for p, n in product((3, 5, 11), range(1, 8)):
        w = (1, p, n, 2)
        for e in product(range(4), repeat=n):
            b = [sum(x >= i for x in e) for i in range(4)]
            j = max(range(4), key=lambda i: w[i]*b[i])
            check(2*n <= 2*w[j]*b[j], 'residual budget')
    print('PASS slope identity by substitution and comparison with index zero')


def gaussian(n, r, p):
    return prod(p**(n-i)-1 for i in range(r)) // prod(p**(r-i)-1 for i in range(r))


def sp_column(g, j, p):
    # Isotropic j-spaces and the symmetric lift parameter.
    top = prod(p**(2*g-2*i)-1 for i in range(j))
    bottom = prod(p**(j-i)-1 for i in range(j))
    return (top // bottom)*p**(j*(j+1)//2)


def neutral(k, n, p):
    counts = Counter({0: 1})
    if k:
        counts[1] = p**k-1
    if k >= 2:
        counts[2] = gaussian(k, 2, p)*(p**3-p**2)
    if k == 3:
        counts[3] = p**6-1-counts[1]-counts[2]
    if k and n:
        if k == 1:
            counts[2] += p*(p**(2*n)-1)
        else:
            check((k,n) == (2,1), 'neutral dimensions')
            rank1 = (p*p-1)*(p+1)
            counts[2] += rank1*p**2
            counts[3] += rank1*p**2*(p-1)
    return +counts


def radical_check(k, n, p):
    # Independent test by constructing residue matrices of the overhang.
    total = Counter()
    for entries in product(range(p), repeat=2*n*k):
        v = [entries[i*2*n:(i+1)*2*n] for i in range(k)]
        star = list(zip(*(tuple(r[n:])+tuple(-x for x in r[:n]) for r in v)))
        if any(sum(x*y for x,y in zip(row,col)) % p
               for row in v for col in zip(*star)):
            continue
        for vals in product(range(p), repeat=k*(k+1)//2):
            c = [[0]*k for i in range(k)]
            for (i,j), t in zip(((i,j) for i in range(k) for j in range(i,k)), vals):
                c[i][j] = c[j][i] = t
            matrix = [list(row)+r for row,r in zip(v,c)]
            matrix.extend([0]*(2*n)+list(row) for row in star)
            total[len(basis(matrix,p))] += 1
    check(total == neutral(k,n,p), 'neutral list', k,n,p,total,neutral(k,n,p))


def parabolic_checks():
    for p in (3,5):
        for k in (1,2,3):
            radical_check(k,3-k,p)
    for p in (3,5,7,101):
        for k in (1,2,3):
            n = 3-k
            degree = Counter()
            for r in range(k+1):
                for s in range(k+1-r):
                    a = [-1]*r+[1]*s+[0]*(k-r-s)
                    gl_deg = gaussian(k,r,p)*gaussian(k-r,s,p)*p**(r*s)
                    for t in range(n+1):
                        b = [-1,1]*t+[0]*(2*n-2*t)
                        weights = [x-y for x in a for y in b]
                        weights += [a[i]+a[j] for i in range(k) for j in range(i,k)]
                        j = r+s+t
                        gl_twice = sum(abs(x-y) for x,y in combinations(a,2))
                        rhs = 2*rho_pair(3,(1,)*j)-gl_twice-2*rho_pair(n,(1,)*t)
                        check(sum(map(abs,weights)) == rhs, 'radical normalization')
                        bare = gl_deg*sp_column(n,t,p)*p**sum(max(x,0) for x in weights)
                        for extra, mult in neutral(k-r-s,n-t,p).items():
                            degree[j+extra] += bare*mult
            check(degree == {j: sp_column(3,j,p) for j in range(4)},
                  'three degrees',k,p,degree)
            td = prod(p**i+1 for i in range(1,4))
            check(td**2 == sum(degree[j]*prod(p**i+1 for i in range(1,4-j))
                               for j in range(4)), 'multiplier square')
    print('PASS radical numerators, parabolic weights and full column degrees')


def projective(n,p):
    return [(0,)*i+(1,)+v for i in range(n)
            for v in product(range(p), repeat=n-i-1)]


def dot(x,y,p):
    return sum(a*b for a,b in zip(x,y)) % p


def lift_conventions():
    """Finite examples only. No passage to packet or conditional limits."""
    mu = (Q(1, 8), Q(1, 4), Q(3, 8))
    c = min(3*x for x in mu)
    check((sum(mu), c) == (Q(3, 4), Q(3, 8)), 'mass before normalization')
    # In rank one a symmetric Hamiltonian matrix is [[a,b],[b,-a]].
    # The trace pairing has Gram matrix 2I. Test the dual basis and
    # the simultaneous inverse adjoint action for a 3-4-5 rotation.
    def pairing(x, y):
        return 2*(x[0]*y[0]+x[1]*y[1])

    def inverse_action(x):
        a, b = x
        return (Q(-7*a+24*b, 25), Q(-24*a-7*b, 25))

    for i, j in product(range(2), repeat=2):
        u, v = (1-i, i), (Q(1-j, 2), Q(j, 2))
        check(pairing(u, v) == pairing(inverse_action(u), inverse_action(v)) == (i == j),
              'dual coordinates and trace pairing')
    check(pairing((1, 0), inverse_action((0, 1))) == Q(48, 25), 'inverse frame change')

    # Left products for p_h=xi^2, a_h=(1+t)x^2 and formal h/i=t^2.
    # On x^n the first-order term uses xD, D=t^2 d/dx.
    for t in (Q(1, 5), Q(1, 9)):
        for n in range(5):
            pa = (1+t)*(n+2)*(n+1)*t**4
            ap = n*(n-1)*t**4*(1+t)
            bracket = 4*n*t**2
            check(pa-ap == (1+t)*(t**2*bracket+2*t**4), 'left commutator')

    # The normalized representative of an atomic leaf changes under
    # both recentering and dilation, even when the class is transported.
    leaf = {Q(0): 2, Q(3, 4): 3, Q(5, 4): 7}
    for center, scale, expected in ((Q(3, 4), 1, 12), (0, 2, 2)):
        moved = {scale*(x-center): mass for x, mass in leaf.items()}
        unit_mass = sum(v for x, v in moved.items() if abs(x) < 1)
        check(unit_mass == expected and Q(moved[0], unit_mass) in (Q(1, 4), 1),
              'projective recentering')
    print('PASS finite mass, trace duality, commutator and recentering examples')


def rational_marks():
    """Scalar cancellation for subspaces, projectors and the adjoint action."""
    axes = range(6)
    u, v = (1, 0, 0, 0, 1, 0), (0, 0, 0, 1, 0, 0)

    def dual(x):
        return tuple(-t for t in x[3:])+x[:3]

    def projector(x, y):
        xy = sum(a*b for a, b in zip(dual(x), y))
        return [[Q(y[i]*dual(x)[j]-x[i]*dual(y)[j], xy) for j in axes] for i in axes]

    def conjugate(matrix, diagonal):
        return [[diagonal[i]*matrix[i][j]/diagonal[j] for j in axes] for i in axes]

    for p in (3, 7):
        # r=B/sqrt(p). Record the coefficient of sqrt(p) exactly.
        b = (Q(p),)*3+(Q(1),)*3
        root_coeff = tuple(x/p for x in b)
        check(isqrt(p)**2 != p and root_coeff[0] == 1, 'irrational image of e1')
        bu, bv = [tuple(b[i]*x[i] for i in axes) for x in (u, v)]
        # Normalizing the first nonzero coordinate removes the irrational
        # factor. This mixed line really moves.
        ray = tuple(root_coeff[i]*u[i]/root_coeff[0] for i in axes)
        check(ray == tuple(x/bu[0] for x in bu) != u, 'rational image line')
        P = projector(u, v)
        moved = conjugate(P, b)
        check(moved == projector(bu, bv) != P, 'projector from the transported plane')
        # Conjugacy alone would also hold for a signed, non-idempotent map.
        for matrix, pair in ((P, (u, v)), (moved, (bu, bv))):
            for x in pair:
                check(tuple(sum(a*t for a, t in zip(row, x)) for row in matrix) == x,
                      'projector fixes both basis vectors')
            check([[sum(row[k]*matrix[k][j] for k in axes) for j in axes] for row in matrix]
                  == matrix, 'idempotent projector')
        check(conjugate(moved, tuple(1/x for x in b)) == P, 'inverse rational projector')
        X = [[Q(x*y) for y in dual(u)] for x in u]
        check(conjugate(X, b) == [[x*y/p for y in dual(bu)] for x in bu],
              'adjoint on a transvection line')

    # The two branches move the sheet differently. Include cancellation
    # at a zero index and a nonzero eigen-equation on the marked graph.
    for f, g in ((1, -1), (3, 5)):
        for m in (0, 1):
            moved = f*(m == 0)+g*((1-m) == 1)
            check(moved == (f+g)*(m == 0), 'marked sheet equation', f, g, m)
    print('PASS scalar-invariant rational marks and a zero-index sheet equation')


def marked_transport():
    """Finite charts with counting lifts, unequal sheet indices and atomic masses."""
    # At index n the chart consists of n copies of each base atom. The
    # value divided by the square root of the reference mass is equivariant.
    idx = range(12)
    def norm2(index, weights, f):
        return sum((w*x)**2 for w, x in zip(weights, f))/Q(index)

    def pull(index, target, w, z, perm, f):
        # w,z are square roots of the source and target atom masses.
        factor = Q(isqrt(index), isqrt(target))
        return [factor*Q(z[y], w[x])*f[y] for x, y in enumerate(perm)]

    w, z = [i+1 for i in idx], [1+(5*i+2) % 13 for i in idx]
    perm = [(5*i+3) % 12 for i in idx]
    inv = [perm.index(i) for i in idx]
    f = [Q((i % 3)-1, z[i]) for i in idx]
    check(norm2(4, z, f) == 2, 'four-sheet refinement')
    g = pull(1, 4, w, z, perm, f)
    check(norm2(1, w, g) == 2, 'volume and density normalization')
    check(pull(4, 1, z, w, inv, g) == f, 'inverse marked transport')

    # A transitive edge orbit with two conditional bases per oriented
    # edge. A three-cycle distinguishes a from its inverse. All columns
    # use the same basis after reversal, even for off-diagonal entries.
    roots = range(4)
    a = (1, 2, 0, 3)
    wt, val = (1, 2, 5, 7), (2, -1, 0, 3)
    def at(x, y):
        return Q(wt[y], wt[x])*val[y]

    def gram(beta, i, j):
        x = beta[0]
        return wt[x]**2*at(x, beta[i])*at(x, beta[j])

    forward, reverse = defaultdict(set), defaultdict(set)
    for beta in permutations(roots):
        x, y = beta[0], beta[a[0]]
        forward[x, y].add(tuple(beta[k] for k in a))
        reverse[beta[a.index(0)], x].add(beta)
    check(forward == reverse and all(len(bases) == 2 for bases in forward.values()),
          'conditional bases under edge reversal')
    degrees = Counter(x for x, y in forward)
    check(degrees == Counter(y for x, y in reverse) == {x: 3 for x in roots},
          'two degrees')
    # Compare every integrated Gram entry before and after the root move.
    for i, j in product(roots, repeat=2):
        check(sum(gram(beta, a[i], a[j]) for beta in permutations(roots))
              == sum(gram(beta, i, j) for beta in permutations(roots)), 'Gram reversal')
    left = sum(wt[x]**2*at(x, y)**2 for x, y in forward)
    right = sum((wt[y]*val[y])**2 for x, y in reverse)
    check(left == right == 3*sum((w*v)**2 for w, v in zip(wt, val)), 'integrated degrees')
    # Four rank-one projections in two orthonormal bases sum to 2I.
    for x in roots:
        vectors = [(at(x, y), at(x, (y+1) % 4)) for y in roots]
        total = [Q(0), Q(0)]
        for (u, v), (i, j) in zip(vectors, ((1, 0), (0, 1), (1, 1), (1, -1))):
            coef = (u*i+v*j)/(i*i+j*j)
            check((u-coef*i)*i+(v-coef*j)*j == 0, 'orthogonal projection residual')
            total[0] += coef*i
            total[1] += coef*j
        check(sum(t*t for t in total) <= 2*sum(u*u+v*v for u, v in vectors),
              'projection row bound')
    print('PASS finite marked transport, two marginal degrees and common reversed bases')


def lattice_reversals():
    """Count the two reversals separately at R and S in symplectic dimension four."""
    def pairing(u, v):
        return u[0]*v[2]+u[1]*v[3]-u[2]*v[0]-u[3]*v[1]

    for p in (3, 7):
        points = projective(4, p)
        lags = list(lagrangians_by_rref(2, p))
        d = (p+1)*(p*p+1)
        rows = defaultdict(set)
        for j, lag in enumerate(lags):
            for line in lines(lag, p):
                rows[line].add(j)
        values = [j % 11-4 for j in range(d)]
        lifted = full = cutoff = flags = neighbors = 0
        for w in points:
            # A neighbor M retains w-perp and adjoins w/p+t. Two t's
            # give the same lattice precisely modulo the retained sublattice.
            cosets = Counter(pairing(w, t) % p for t in product(range(p), repeat=4))
            check(cosets == {j: p**3 for j in range(p)}, 'neighbor lift quotient', p)
            # M lies in S iff w/p lies there. Test this using the annihilator
            # of S/R, independently of the projective charts in rows.
            incident = {j for j, (u, v) in enumerate(lags)
                        if pairing(w, u) % p == pairing(w, v) % p == 0}
            check(incident == rows[w] and len(incident) == p+1, 'containment of M+R')
            full += sum(values[j] for j in rows[w])**2
            for lift in cosets:
                neighbors += 1
                flags += len(incident)
                term = sum(values[j] for j in incident)**2
                lifted += term
                if (lift+sum(w)) % 2 == 0:
                    cutoff += term
        check((neighbors, flags) == (p*d, p*d*(p+1)), 'neighbors and triples', p)
        check(0 < cutoff < lifted == p*full, 'lift multiplicity and output cutoff', p)

        # At S with pairing scaled by 1/p, test all pS < R < S.
        # Self-duality at index p^2 amounts to integrality. Multiplication
        # by p identifies E'/S with R/pS. Compare the entire two lists.
        reversed_labels = set()
        candidates = 0
        for u, v in grassmannian(2, p):
            candidates += 1
            if pairing(u, v) % p == 0:
                enlarged = tuple(tuple(Q(t, p) for t in row) for row in (u, v))
                reverse = tuple(tuple(p*t for t in row) for row in enlarged)
                check(reverse == (u, v), "inverse R=pE'")
                reversed_labels.add(frozenset(lines([tuple(map(int, row)) for row in reverse], p)))
        check(candidates == gaussian(4, 2, p), 'all intermediate planes', p)
        check(len(reversed_labels) == d and
              reversed_labels == {frozenset(lines(lag, p)) for lag in lags},
              'second reversal has no lift factor', p)
        multiplicity = Counter(w for label in reversed_labels for w in label)
        check(multiplicity == {w: p+1 for w in points}, 'primitive frequencies', p)
        # Depth one uses the involution with eigenvalues +/-1. Greater
        # depths use the observed nonzero frequency counts.
        depth_one = [Q(d+(p+1)*(p*p*sign-1), p*p) for sign in (-1, 1)]
        cost = max(depth_one + list(multiplicity.values()))
        check(min(depth_one) == 0 and cost == 2*(p+1), 'projection sum', p)
        check(Q(1, p**3)*p*(2*p)*cost <= Q(16, 3), 'weighted reverse cost', p)
        print('PASS two lattice reversals at', p, 'neighbors', neighbors, 'triples', flags,
              'reverse labels', len(reversed_labels))


def incidence_and_forms():
    for p in (3,5,7):
        # Symplectic incidence, with powers computed by intersections.
        pts = projective(4,p)
        pairs = Counter()
        line_sums = Counter()
        labels = []
        for index, lag in enumerate(lagrangians_by_rref(2,p)):
            ls = lines(lag,p)
            pairs.update(product(ls,ls))
            labels.append(1 + index % 11)
            for line in ls:
                line_sums[line] += labels[-1]
        # Separate the constant and centered vectors in the incidence norm.
        degree = (p+1)*(p*p+1)
        check(len(pts) == len(labels) == degree, 'Lagrangian degree')
        avg = Q(sum(labels), degree)
        centered = sum((s-(p+1)*avg)**2 for s in line_sums.values())
        constant = Q(p*(p+1)**2, degree)*sum(labels)**2
        check(p*sum(s*s for s in line_sums.values()) == constant + p*centered,
              'line lifts and constant projection', p)
        check(centered <= 2*p*sum((x-avg)**2 for x in labels), 'incidence on constants perp', p)
        perp = [{j for j,y in enumerate(pts) if not dot(x, y[2:]+tuple(-t for t in y[:2]),p)}
                for x in pts]
        for i,x in enumerate(pts):
            for j,y in enumerate(pts):
                check(pairs[x,y] == p*(i==j)+(j in perp[i]),'symplectic gram',p)
                check(len(perp[i]&perp[j]) == p*p*(i==j)+p+1,'perpendicular square')
        # Ternary masks at a primitive output.
        pts = projective(3,p)
        planes = [{i for i,x in enumerate(pts) if not dot(x,y,p)} for y in pts]
        for i,j in product(range(len(pts)),repeat=2):
            check(len(planes[i]&planes[j]) == 1+p*(i==j),'projective gram')
        if p <= 5:
            for a,b,c,d,e,f in product(range(p),repeat=6):
                mat = [(a,b,c),(b,d,e),(c,e,f)]
                if not any((a,b,c,d,e,f)):
                    continue
                zero,rad=set(),set()
                for i,x in enumerate(pts):
                    y = [dot(x,r,p) for r in mat]
                    if not any(y):
                        rad.add(i)
                    if not dot(x,y,p):
                        zero.add(i)
                check(len(zero) <= 2*p+1 and len(rad) <= p+1,'form degrees')
                check(sum(m<=zero for m in planes) <= 2 and sum(m<=rad for m in planes) <= 1,
                      'reverse form degrees')
    print('PASS incidence at 3,5,7 and nonzero ternary forms at 3,5')


def heisenberg_checks():
    # Weyl algebra of pairs (u,v) with multiplication twisted by the
    # alternating pairing. Keep coefficients as phase histograms.
    for q in (3,5,7,9):
        vs = list(product(range(q),repeat=2))
        for x,y in vs:
            hist=Counter((u*y-v*x)%q for u,v in vs)
            if (x,y) == (0,0):
                check(hist == {0:q*q},'reflection diagonal')
            else:
                prime = 3 if q==9 else q
                check(all(hist[i] == hist[(i+q//prime)%q] for i in range(q)),
                      'reflection square',q,x,y)
        if q==9:
            continue
        # Sum of all projections except one at the depth-two boundary.
        counts=Counter((v,j*v%q) for j in range(q) for v in range(q))
        for u,v in vs:
            check(counts[u,v] == q*int((u,v)==(0,0))+1-int(u==0),
                  'I plus parity minus missing line')
            if v:
                check(sum((u+j*v)%q==0 for j in range(q)) == 1,'unique commuting lift')
        planes=list(lagrangians_by_rref(2,q))
        counts=Counter(tuple((s*x+t*y)%q for x,y in zip(row,col))
                       for row,col in planes for s,t in vs)
        check(counts[(0,)*4] == (q+1)*(q*q+1) and len(counts)==q**4,'lagrangian sum')
        check(all(v==q+1 for k,v in counts.items() if any(k)), 'loss p+1')
    print('PASS phase histograms mod 3,5,7,9 and field-only projections at 3,5,7')


def unilateral():
    # Test the noncommuting unilateral identities on actual one-sided lists.
    def u(v):
        return (0,)+v
    def b(v):
        return v[1:]+(0,)
    def add(*vs):
        return tuple(sum(w) for w in zip(*vs))
    def scale(c,v):
        return tuple(c*x for x in v)
    def eq(v,w):
        check(v[:20]==w[:20],'boundary identity',v[:6],w[:6])
    for x in (-3,2,7):
        v=tuple((i**3+x*i+1)%17-8 for i in range(40))
        a=lambda f:add(scale(x,f), scale(x,u(f)))
        ast=lambda f:add(scale(x,f), scale(x,b(f)))
        t=lambda f:add(a(f),ast(f))
        eq(b(a(v)),ast(v))
        vv=ast(a(v))
        eq(b(t(t(v))),add(vv,scale(2,b(vv)),b(b(vv))))
        eq(b(vv),ast(ast(v)))
        eq(b(add(a(v),ast(v))),add(ast(v),b(ast(v))))
        # Siegel second column is the reflected first column.
        a=lambda f:add(scale(x,f),scale(5,u(f)),scale(3,u(u(f))))
        ast=lambda f:add(scale(x,f),scale(5,b(f)),scale(3,b(b(f))))
        d=lambda f:add(scale(3,f),scale(5,u(f)),scale(x,u(u(f))))
        tv=add(u(v),b(v),b(a(v)),b(d(v)))
        eq(b(tv),add(v,b(b(v)),b(b(a(v))),ast(v)))
        eq(add(b(b(u(v))),scale(-1,u(b(b(v))))),(v[1],)+(0,)*39)
    print('PASS scalar shifts, first 20 of 40 output levels including zero')


def block_shifts():
    """Noncommuting integer blocks. Retain all input columns and level zero."""
    def block(m):
        return tuple(tuple((m**(1+i)+3*j+2*i*j) % 11-5 for j in range(3)) for i in range(3))

    def tr(M):
        return tuple(zip(*M))

    def act(M, v):
        return tuple(tuple(i*x+j*y+k*z for i, j, k in M) for x, y, z in v)

    def add(*vs):
        return tuple(tuple(map(sum, zip(*rows))) for rows in zip(*vs))

    def neg(v):
        return tuple(tuple(-x for x in row) for row in v)

    zero = (0, 0, 0)
    def U(v):
        return (zero,)+v[:-1]

    def B(v):
        return v[1:]+(zero,)

    def B2(v):
        return B(B(v))

    def eq(a, b, name):
        # B^2 A^* A can carry the artificial top boundary down two levels.
        check(a[:-3] == b[:-3], 'block identity', name, len(a))

    H, J, D = map(block, (2, 3, 5))
    for M, N in combinations((H, J, D), 2):
        check(act(M, tr(N)) != act(N, tr(M)), 'noncommuting test blocks')

    def A(v):
        return add(act(H, v), U(act(tr(H), v)))

    def adj(v):
        return add(act(tr(H), v), B(act(H, v)))

    def T(v):
        return add(A(v), adj(v))

    def first(v):
        return add(act(H, v), U(act(J, v)), U(U(act(tr(D), v))))

    def second(v):
        return add(act(D, v), U(act(tr(J), v)), U(U(act(tr(H), v))))

    def siegel(v):
        return add(U(v), B(v), B(first(v)), B(second(v)))

    columns = 0
    for n in (5, 9, 17, 40):
        for k in range(3*n):
            v = tuple(tuple(int(3*j+i == k) for i in range(3)) for j in range(n))
            aa = adj(A(v))
            eq(B(A(v)), adj(v), 'BA')
            eq(B(aa), adj(adj(v)), 'BA*A')
            eq(B(T(v)), add(adj(v), B(adj(v))), 'BT')
            eq(adj(T(v)), add(aa, B(aa)), 'A*T')
            eq(B(T(T(v))), add(aa, B(aa), B(aa), B2(aa)), 'BT^2')
            ast = add(act(tr(H), v), B(act(tr(J), v)), B2(act(D, v)))
            dst = add(act(tr(D), v), B(act(J, v)), B2(act(H, v)))
            eq(B2(first(v)), dst, 'first reflection')
            eq(B2(second(v)), ast, 'second reflection')
            eq(B(siegel(v)), add(v, B2(v), B2(first(v)), ast), 'Siegel BT')
            boundary = (v[1],)+(zero,)*(n-1)
            eq(add(B2(U(v)), neg(U(B2(v)))), boundary, '[B^2,U]')
            eq(add(B2(siegel(v)), neg(siegel(B2(v)))),
               add(act(tr(H), boundary), boundary, act(tr(D), boundary)), '[T,1-B^2]')
            columns += 1
    check(columns == 213, 'block input count')
    print('PASS noncommuting 3x3 blocks, all', columns, 'inputs, top three output levels omitted')


def shift(x,y,k=1):
    return tuple(a+k*b for a,b in zip(x,y))


def dominant(x):
    # Fold doubled coordinates after adding 2 rho for the dual group.
    a=tuple(map(abs,x))
    if min(a)==0 or len(set(a))<len(x):
        return (),0
    s=sum(i<0 for i in x)+sum(i<j for i,j in combinations(a,2))
    return tuple(sorted(a,reverse=True)),(-1)**s


def rho2(n):
    return tuple(range(2*n-1,0,-2))


@lru_cache(None)
def roots_product(n,q):
    # Product of 1-q e^-alpha over positive B_n roots.
    a={(0,)*n:1}
    for i in range(n):
        for j,sgn in [(i,0)]+[(j,s) for j in range(i+1,n) for s in (-1,1)]:
            root = tuple(int(k==i)+sgn*int(k==j) for k in range(n))
            b=defaultdict(int,a)
            for wt,coeff in a.items():
                b[shift(wt,root,-1)]-=q*coeff
            a=b
    return a


@lru_cache(None)
def hl(lam,q):
    # Hall-Littlewood polynomial in the irreducible character basis.
    n=len(lam)
    top=shift(rho2(n),lam,2)
    c=defaultdict(int)
    for wt,coef in roots_product(n,q).items():
        v,sgn=dominant(shift(top,wt,2))
        if sgn:
            a=tuple((x-y)//2 for x,y in zip(v,rho2(n)))
            c[a]+=sgn*coef
    norm=c[lam]
    return {k:Q(x,norm) for k,x in c.items() if x}


@lru_cache(None)
def column_weights(n,j,q):
    # Exterior powers of the odd orthogonal vector have column highest weight.
    out=defaultdict(int)
    basis_weights=[(0,)*n]
    basis_weights.extend(tuple(s*int(i==k) for i in range(n))
                         for k in range(n) for s in (1,-1))
    for wt,coef in hl((1,)*j+(0,)*(n-j),q).items():
        check(max(wt)<=1,'column support')
        for terms in combinations(basis_weights,sum(wt)):
            v = tuple(map(sum,zip(*terms))) if terms else (0,)*n
            out[v]+=coef
    return out


def times_column(chars,j,q):
    result=defaultdict(int)
    for a,coef in chars.items():
        n=len(a)
        top=shift(rho2(n),a,2)
        for wt,b in column_weights(n,j,q).items():
            v,sgn=dominant(shift(top,wt,2))
            if sgn:
                x=tuple((s-t)//2 for s,t in zip(v,rho2(n)))
                result[x]+=sgn*b*coef
    return {a:b for a,b in result.items() if b}


def to_hl(chars,q):
    ans={}
    rem=defaultdict(int,chars)
    while rem:
        a=max(rem)
        c=rem[a]
        ans[a]=c
        for b,d in hl(a,q).items():
            rem[b]-=c*d
            if not rem[b]:
                del rem[b]
    return ans


def squares(n,j,q):
    first={(0,)*n:1}
    result=[]
    for i in range(1,5):
        first=times_column(first,j,q)
        if i in (1,2,4):
            result.append(to_hl(first,q))
    return result


def trivial_pair(a,b,p):
    r=Q(1,p)
    factor=1 if not a else ((1+r)*(1+r*r) if a==b or b==0 else (1+r)**2*(1+r*r))
    return p**(2*a+b)*factor


def eval_sp2(t,p):
    # Count length-two turns of the tree. At positive radius only
    # the final return to the root has modified backtracking coefficient.
    rows=[1,t,t*t-(1-Q(1,p))*t-1-Q(1,p)]
    for j in range(3,5):
        rows.append((t-1+Q(1,p))*rows[-1]-rows[-2])
    return rows


def compressed(lam,p,rows):
    a,b,c=lam
    result=0
    for j in set(lam):
        rest=list(lam)
        rest.remove(j)
        x,y=rest
        deficit=3*a+2*b+c-2*x-y-j
        result+=Q(trivial_pair(x,y,p)*rows[j],p**deficit)
    return result


def check_moments():
    zero=Q(0)
    for j,types in [(1,[(2,0),(1,1),(0,0)]),
                    (2,[(2,2),(2,1),(2,0),(1,1),(1,0),(0,0)])]:
        expected={v:1 for v in types}
        check(squares(2,j,zero)[1]==expected,'B2 tensor square')
        face={k[1:]:m for k,m in squares(3,j+1,zero)[1].items() if k[0]==2}
        check(face==expected,'top face',j,face)
    tests = growth = lower = 0
    distinct = set()
    for p in (3,5,11,101,1009,10007):
        exps={j:squares(3,j,Q(1,p)) for j in (1,2,3)}
        for j in exps:
            for r,table in zip((1,2,4),exps[j]):
                check(all(max(k)<=r and sum(k)<=r*j and val>=0 for k,val in table.items()),
                      'support and positivity',p,j,r)
            check(exps[j][1][(0,0,0)]==Q(sp_column(3,j,p),p**(2*rho_pair(3,(1,)*j))),
                  'actual degree vs square',p,j)
        samples=(-1-Q(1,p),-1,0,1,2,5 if p>=5 else 2,p//2,p+1)
        for t in samples:
            rows=eval_sp2(t,p)
            var={}
            for j,expansion in exps.items():
                distinct.add((p, j, t))
                m1,m2,m4=(sum(c*compressed(a,p,rows) for a,c in table.items())
                          for table in expansion)
                scale2=1 if j==1 else p*p*(1+abs(t) if j==2 else 1)
                var[j]=(m2-m1*m1)/scale2
                check(m2>=m1*m1 and m4>=m2*m2,'compressed moment',p,j,t)
                if j==2 or (j==3 and abs(t)<=5):
                    check(m4<=10**6*scale2**2,'fourth growth sample',p,j,t)
                    growth += 1
                tests+=1
            if p>=101:
                check(max(var[2],var[3] if abs(t)<=5 else 0)>Q(1,10),
                      'scaled variance sample',p,t,var)
                lower += 1
            if p==10007 and t==-1:
                check(abs(var[2])<Q(1,100) and abs(var[3]-1)<Q(1,100),
                      'endpoint variance',var)
    check((tests, len(distinct), growth, lower) == (144, 132, 88, 24), 'compressed sample counts')
    print('PASS raw moment inequalities,', tests, 'iterations,', len(distinct), 'distinct triples')
    print('PASS restricted growth samples, raw fourth', growth, 'scaled variance', lower)


def moment_identity_certificate():
    """Polynomial identity test. After multiplying by q^4, the degrees
    are at most 40 in q=1/p and 4 in s. See Appendix A.
    """
    cases=Counter()
    for p in range(2,43):
        q=Q(1,p)
        for j in (1,2):
            powers=[]
            chars={(0,0,0):1}
            for i in range(4):
                chars=times_column(chars,j,q)
                powers.append(to_hl(chars,q))
            for s in range(5 if j==1 else 1):
                rows=eval_sp2(s-1-q,p)
                m,b,c,d=(sum(coef*compressed(a,p,rows) for a,coef in table.items())
                          for table in powers)
                var=b-m*m
                centered=d-4*m*c+6*m*m*b-3*m**4
                if j==1:
                    check(var==(1-q**4)*s, 'line variance',q,s)
                    check(centered==(1-q**4)*s**2*(2+q**4*(s-1)),'line fourth',q,s)
                else:
                    check(var==1-q**4,'endpoint variance',q)
                    check(centered==(1-q**4)*(3+q**4+q**8),'endpoint fourth',q)
                cases[j]+=1
    check(cases == {1: 205, 2: 41}, 'specialized interpolation nodes')
    print('PASS trivial Sp4 centered moments: Z at 205 nodes, Y2 at s=0 at 41 nodes')


def multiply_z(n, typ, q):
    """Pieri rule for the first column. Store only positive parts."""
    zeros = n-len(typ)
    counts = Counter(typ)
    counts[0] = zeros
    out = {typ: q**zeros-q**n}
    for j, multiplicity in counts.items():
        if not multiplicity:
            continue
        for new in (j-1, j+1):
            if new < 0:
                continue
            parts = list(typ)
            if j:
                parts.remove(j)
            if new:
                parts.append(new)
            r = counts[new]+1 if new else 2*zeros+2
            out[tuple(sorted(parts, reverse=True))] = (1-q**r)/(1-q)
    return {k: v for k, v in out.items() if v}


def variance_checks():
    """Check endpoint compression of the ambient square on rational data."""
    tests = 0
    for p in (3, 5, 7, 11):
        q = Q(1, p)
        # Eliminate the length-two rows using the folded products, without
        # assuming that the rank-two character is the normalized degree.
        sq = {n: squares(n, 1, q)[1] for n in (1, 2, 3)}
        vals = (-p, -1-q, 0, Q(2, 3), p+1)
        for x, y, t in product(vals, repeat=3):
            plane = {(0,): 1, (1,): t}
            four = {(0, 0): 1, (1, 0): x, (1, 1): y}
            for n, z, data in ((1, t, plane), (2, x, four)):
                row = (2,)+(0,)*(n-1)
                check(sq[n][row] == 1, 'monic row', n)
                data[row] = z*z-sum(c*data[a] for a, c in sq[n].items() if a != row)
            second = 0
            for lam, coeff in sq[3].items():
                for j in set(lam):
                    rest = list(lam)
                    rest.remove(j)
                    cost = rho_pair(3, lam)-rho_pair(2, rest)-j
                    second += coeff*q**cost*four[tuple(rest)]*plane[j,]
            var = second-(q*x+q*q*t)**2
            check(var == (1-q**4)*(1+q)+(1-q)*q*q*x*t, 'general variance', p, x, y, t)
            tests += 1
    # Formal p = u^2 gives exact rational torus evaluations on the wall.
    for u in map(Q, (2, 3, 5, 11)):
        q = u**-2
        for v in (u, 1/u):
            x, y = (sum(c*u**i*v**j for (i, j), c in column_weights(2, h, q).items())
                    for h in (1, 2))
            check(x == 2*(u+1/u)+1-q*q, 'induced X', u, v)
            check(y == u*u+2*u+4-q-2/u**3, 'induced Y', u, v)
    check(tests == 500, 'variance cases')
    print('PASS first variance on', tests, 'rational tuples and 8 repeated-coordinate evaluations')


def normalized_degree(n, parts, q):
    """Cartan index times the spherical weight, with zeros omitted."""
    value = q**(-rho_pair(n, parts))
    for i in range(len(parts)):
        value *= (1-q**(2*n-2*i))/(1-q)
    for multiplicity in Counter(parts).values():
        for i in range(1, multiplicity+1):
            value /= (1-q**i)/(1-q)
    return value


def invariant_plane(q):
    """Coefficients of R(Z^i) on the five plane rows, i = 1,...,4."""
    power = {(): 1}
    rows = []
    for _ in range(4):
        nxt = defaultdict(int)
        for typ, weight in power.items():
            for new, coeff in multiply_z(3, typ, q).items():
                nxt[new] += weight*coeff
        power = nxt
        row = [Q(0)]*5
        for typ, weight in power.items():
            # One assignment per distinct plane part, including zero if present.
            for j in set(typ + (0,)*(3-len(typ))):
                rest = list(typ)
                if j:
                    rest.remove(j)
                cost = rho_pair(3, typ)-rho_pair(2, rest)-j
                row[j] += weight*q**cost*normalized_degree(2, rest, q)
        rows.append(row)
    return rows


def first_column_certificate():
    nodes = 0
    for d in range(2, 163):
        q = Q(1, d)
        coeffs = invariant_plane(q)
        for s in range(5):
            vals = eval_sp2(s-1-q, d)
            x, y, z, w = (sum(a*b for a, b in zip(row, vals)) for row in coeffs)
            check(y-x*x == (1-q**4)*s, 'Pieri variance', q, s)
            check(w-4*x*z+6*x*x*y-3*x**4 == (1-q**4)*s*s*(2+q**4*(s-1)),
                  'Pieri fourth moment', q, s)
            nodes += 1
    check(nodes == 805, 'first-column node count')
    print('PASS first-column interpolation for Sp4 x Sp2', nodes, 'nodes')


def weyl_cross_check():
    rules = raw = 0
    for p in (3, 7):
        q = Q(1, p)
        for n in (1, 2, 3):
            for size in range(4):
                for parts in partitions(size):
                    if len(parts) > n:
                        continue
                    typ = parts+(0,)*(n-len(parts))
                    direct = to_hl(times_column(hl(typ, q), 1, q), q)
                    direct = {tuple(x for x in t if x): c for t, c in direct.items() if c}
                    check(direct == multiply_z(n, parts, q), 'Pieri versus Weyl', n, parts, q)
                    rules += 1
        rows = eval_sp2(p+1, p)
        coeffs = invariant_plane(q)
        for j in (1, 2, 3):
            previous = Q(0)
            for r, table in zip((1, 2, 4), squares(3, j, q)):
                check(all(c >= 0 and max(t) <= r and sum(t) <= r*j for t, c in table.items()),
                      'column support', p, j, r)
                if r == 2:
                    check(table[0, 0, 0] == q**(2*rho_pair(3, (1,)*j))*sp_column(3, j, p),
                          'constant coefficient', p, j)
                moment = sum(c*compressed(t, p, rows) for t, c in table.items())
                if j == 1:
                    check(moment == sum(a*b for a, b in zip(coeffs[r-1], rows)),
                          'split first-column restriction', p, r)
                if r > 1:
                    check(moment >= previous**2, 'compressed raw moment', p, j, r)
                previous = moment
                raw += 1
    check((rules, raw) == (34, 18), 'rule and power counts')
    print('PASS first-column rule versus Weyl', rules, 'cases and split raw powers', raw)


def determinant_terms(n, h, l):
    """Two exterior columns, with the fold E_(n+1) = E_n."""
    for i, j, sign in ((h, l, 1), (h+1, l-1, -1), (h-1, l-1, -1), (h, l-2, 1)):
        if j >= 0:
            yield min(i, n), j, sign


def determinant(matrix):
    if not matrix:
        return 1
    return sum((-1)**i*x*determinant([row[:i]+row[i+1:] for row in matrix[1:]])
               for i, x in enumerate(matrix[0]))


def two_column_weyl():
    tests = 0
    for n in (1, 2, 3):
        half = [Q(i+2) for i in range(n)]
        exterior = [Q(1), Q(1)]
        for u in half:
            exterior = poly(exterior, [1, u**2+u**(-2), 1])

        def numerator(h, l):
            offsets = [2*(n-i)+1+2*int(i <= h)+2*int(i <= l) for i in range(1, n+1)]
            return determinant([[u**r-u**(-r) for u in half] for r in offsets])

        den = numerator(0, 0)
        check(den, 'regular evaluation point')
        for h in range(n+1):
            for l in range(h+1):
                value = sum(c*exterior[i]*exterior[j] for i, j, c in determinant_terms(n, h, l))
                check(value*den == numerator(h, l), 'two-column Weyl character', n, h, l)
                tests += 1
    print('PASS folded two-column formula versus odd orthogonal alternants', tests)


def two_column_laurent():
    """Compare all doubled Laurent coefficients after clearing the Weyl denominator."""
    def alternant(top):
        result = {}
        for perm in permutations(top):
            parity = sum(a < b for a, b in combinations(perm, 2))
            for signs in product((-1, 1), repeat=len(top)):
                exp = tuple(a*b for a, b in zip(perm, signs))
                result[exp] = (-1)**parity*prod(signs)
        return result

    tests = 0
    for n in (1, 2, 3):
        weights = [(0,)*n] + [tuple(s*int(i == k) for i in range(n))
                              for k in range(n) for s in (-2, 2)]
        ext = {0: {(0,)*n: 1}}
        for r in range(1, n+2):
            ext[r] = Counter(tuple(map(sum, zip(*subset))) for subset in combinations(weights, r))
        check(ext[n+1] == ext[n], 'exterior fold', n)
        den = alternant(rho2(n))
        for h in range(n+1):
            for l in range(h+1):
                char = Counter()
                for i, j, c in determinant_terms(n, h, l):
                    for a, b in product(ext[i], ext[j]):
                        char[shift(a, b)] += c*ext[i][a]*ext[j][b]
                top = tuple(d+2*(k < h)+2*(k < l) for k, d in enumerate(rho2(n)))
                diff = Counter(alternant(top))
                for a, b in product(den, char):
                    diff[shift(a, b)] -= den[a]*char[b]
                check(not any(diff.values()), 'Laurent alternant', n, h, l)
                tests += 1
    check(tests == 19, 'two-column shapes')
    print('PASS full Laurent identities for', tests, 'two-column shapes')


@lru_cache(None)
def split_terms(h, l):
    """Equal-cost terms from all distinct row assignments to the plane."""
    def cost(i, j):
        return i+2*j-i*j

    out = Counter()
    for s, t in ((0, 0), (1, 0), (1, 1)):
        u, v = h-s, l-t
        if not 0 <= v <= u <= 2:
            continue
        old = cost(u, s)+cost(v, t)
        for (i, k, x), (j, r, y) in product(determinant_terms(2, u, v),
                                            determinant_terms(1, s, t)):
            new = cost(i, j)+cost(k, r)
            check(new <= old, 'split cost', h, l, u, v, i, j, k, r)
            if new == old:
                out[(i, j), (k, r)] += x*y
    return [(a, b, c) for (a, b), c in out.items() if c]


def two_column_values(h, l, xi, theta):
    m = [sum(xi[i, j] for i, j in xi if i+j == r) for r in range(4)]
    ambient = sum(c*theta**(h+l-i-j)*m[i]*m[j] for i, j, c in determinant_terms(3, h, l))
    split = sum(c*theta**(h+l-sum(a)-sum(b))*xi[a]*xi[b] for a, b, c in split_terms(h, l))
    return ambient, split


def boundary_checks():
    # Quadratic forms on a chain are determined by singleton and comparable
    # two-point supports. Seven values suffice for all powers of theta.
    pairs = list(product(range(3), range(2)))
    tests = combined = 0
    for (i, j), (u, v) in product(pairs, repeat=2):
        if i > u or j > v:
            continue
        xi = Counter({(i, j): 1, (u, v): 1})
        m = [sum(xi[x, y] for x, y in xi if x+y == r) for r in range(4)]
        m0, m1, m2, m3 = m
        x01, x11, x20 = xi[0, 1], xi[1, 1], xi[2, 0]
        for t in range(7):
            # Ambient and split entries after subtracting the common leading term.
            table = {
                (1, 1): (-m2*m0-t**2*m0**2, -x20*m0),
                (2, 1): (-m3*m0-t**2*m1*m0, 0),
                (3, 1): (-t*m3*m0-t**2*m2*m0, 0),
                (2, 2): (-m3*m1-t**2*m1**2+t**2*m2*m0, -m3*x01-t**2*x01**2),
                (3, 2): (-t*m3*m1-t**2*m2*m1+t**2*m3*m0, -t*m3*x01-t**2*x11*x01),
                (3, 3): (-t*m3*m2-t**2*m2**2+t**2*m3*m1, -t*m3*m2-t**2*m2**2+t**2*m3*x01),
            }
            for (h, l), residuals in table.items():
                values = two_column_values(h, l, xi, t)
                check(tuple(x-m[h]*m[l] for x in values) == residuals,
                      'two-column table', h, l, xi, t)
                tests += 1
            if not x01:
                delta = {k: a-b for k, (a, b) in table.items()}
                check(delta[1, 1] == -m0*(x11+t*t*m0), 'first square', xi, t)
                check(t*t*delta[2, 2]+delta[3, 3] == t**4*(m2*m0-m1*m1),
                      'combined squares', xi, t)
                if t == 0:
                    check((delta[2, 1], delta[2, 2]) == (-m3*m0, -m3*m1),
                          'vanishing scale', xi)
                combined += 1
    check((tests, combined) == (756, 98), 'support counts')
    print('PASS split two-column table on comparable supports', tests)
    print('PASS combined square identities with xi_01 zero', combined)

    chains = 0
    for k in (0, 1):
        start = (k, 0)
        # At the tie only the full pair and an unsaturated pair are needed.
        tie = Counter({start: 1, (2, 1): 1})
        check(two_column_values(2, k+1, tie, 0) == (-1, 0), 'tie', k)
        for lower in ((k+1, 0), (k, 1)):
            seq = [start, lower, (k+1, 1)]
            if k == 0:
                seq.append((2, 1))
            m = (1, -1, -1, 1) if k == 0 else (0, 1, 1, -1)
            xi = Counter({pair: m[sum(pair)] for pair in seq})
            for h in range(k+1, 4):
                ambient, split = two_column_values(h, k+1, xi, 1)
                check(ambient == split, 'chain recurrence', seq, h)
            r = k+2
            check(two_column_values(r, r, xi, 1) == (0, 1), 'last square', seq)
            chains += 1
    print('PASS two scale ties and saturated or unsaturated last squares', chains, 'chains')


def scale_checks():
    """Use sixth powers to compare the scale candidates without rounding."""
    pairs = list(product(range(3), range(2)))
    lower, full = pairs[:-1], (2, 1)
    tests = 0
    for rest in product((0, 1, 3, 9), repeat=5):
        a = dict(zip(pairs, (1,)+rest))
        if a[full] <= max(a[k] for k in lower):
            scale6 = Q(1)
        else:
            scale6 = max(Q(a[k], a[full])**(6//(3-sum(k))) for k in lower)
        z6 = {k: a[k]**6*scale6**sum(k) for k in pairs}
        top = max(z6.values())
        check(0 < scale6 <= 1 and max(z6[k] for k in lower) == top, 'earlier pair', a)
        if scale6 < 1 or a[full] == max(a[k] for k in lower):
            check(z6[full] == top, 'full pair tie', a)
        tests += 1
    check(tests == 1024, 'scale cases')
    print('PASS one-scale choice including zero entries and ties', tests)


def main():
    check_manuscript(Path(__file__).with_name('main.tex').read_text(encoding='utf-8'))
    lift_conventions()
    rational_marks()
    marked_transport()
    lattice_reversals()
    sign_and_residual()
    parabolic_checks()
    incidence_and_forms()
    heisenberg_checks()
    unilateral()
    block_shifts()
    moment_identity_certificate()
    check_moments()
    variance_checks()
    first_column_certificate()
    weyl_cross_check()
    two_column_weyl()
    two_column_laurent()
    boundary_checks()
    scale_checks()
    check_local_polynomials()
    check_weighted_levels()
    check_centralizers()
    check_sp6()
    print('All finite checks passed. The proof still requires mathematical review.')


if __name__ == '__main__':
    main()
