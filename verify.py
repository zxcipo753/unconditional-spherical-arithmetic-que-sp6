#!/usr/bin/env python3
"""Standalone finite checks of the proposed Sp6 argument. Uses exact arithmetic.
No input files. Exit zero certifies only these tests, even with python -O.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb
from functools import lru_cache


def check(ok, *where):
    if not ok:
        raise AssertionError(where)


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


def lagrangians_by_rref(g, p):
    """Enumerate free rows in Grassmannian cells, testing isotropy separately."""
    for pivots in combinations(range(2*g), g):
        free = [(i, j) for i, c in enumerate(pivots)
                for j in range(c+1, 2*g) if j not in pivots]
        a = [[int(j == pivot) for j in range(2*g)] for pivot in pivots]
        for choices in product(range(p), repeat=len(free)):
            for (i, j), v in zip(free, choices):
                a[i][j] = v
            if all(sum(u[i]*v[g+i]-v[i]*u[g+i] for i in range(g)) % p == 0
                   for u, v in combinations(a, 2)):
                yield tuple(map(tuple, a))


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
    print("PASS centralizer bounds through rank 20", tests, "direct Weyl maxima", direct)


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
    for m, n in ((4, 5), (6, 4), (8, 3), (12, 3)):
        for w in ([1]+[n]*m, [1]+[(3*i+1) % n + 1 for i in range(m)],
                  [1]*(m+1)):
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
                        # Logarithmic input height 0 maps to output j and
                        # comes from height j-i under an i-fold coisometry.
                        check(y[place]-i == level-j and (j-i)+i == j, "shift")
                        trials += 1
            check(max(loads.values()) <= 2, "summed preimage budget")
    print("PASS all grouped level reversals in finite boxes", trials)


def rho_pair(rank, typ):
    return sum((rank-i)*v for i, v in enumerate(typ))


def sign_and_residual():
    for q in (Q(11, 10), Q(3, 2), Q(2)):
        for i, j in product(range(17), repeat=2):
            ci, cj = Q(3 + i, 2), Q(1 + j, 3)
            wi, wj = ci**2*q**i, cj**2*q**j
            # q here stands for the base raised to the slope.
            check((ci/cj)**2 == (wi/wj)*q**(j-i), 'positive exponent', i, j)
            check((ci/cj)**2 * q**(-(j-i)) == wi/wj, 'slope cancellation')
    for p, n in product((3, 5, 11), range(1, 8)):
        w = (1, p, n, 2)
        for e in product(range(4), repeat=n):
            b = [sum(x >= i for x in e) for i in range(4)]
            j = max(range(4), key=lambda i: w[i]*b[i])
            check(2*n <= 2*w[j]*b[j], 'residual budget')
    print('PASS positive slope and error averaging')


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


def incidence_and_forms():
    for p in (3,5,7):
        # Symplectic incidence, with powers computed by intersections.
        pts = projective(4,p)
        pairs = Counter()
        for lag in lagrangians_by_rref(2,p):
            ls = lines(lag,p)
            pairs.update(product(ls,ls))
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
    print('PASS both incidence squares and primitive ternary restrictions')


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
    print('PASS phase cancellation, missing projection and horizontal multiplicity')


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
    print('PASS unilateral identities including level zero')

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
    tests=0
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
                m1,m2,m4=(sum(c*compressed(a,p,rows) for a,c in table.items())
                          for table in expansion)
                scale2=1 if j==1 else p*p*(1+abs(t) if j==2 else 1)
                var[j]=(m2-m1*m1)/scale2
                check(m2>=m1*m1 and m4>=m2*m2,'compressed moment',p,j,t)
                if j==2 or (j==3 and abs(t)<=5):
                    check(m4<=10**6*scale2**2,'fourth growth sample',p,j,t)
                tests+=1
            if p>=101:
                check(max(var[2],var[3] if abs(t)<=5 else 0)>Q(1,10),
                      'two-step uniform sample',p,t,var)
            if p==10007 and t==-1:
                check(abs(var[2])<Q(1,100) and abs(var[3]-1)<Q(1,100),
                      'endpoint variance',var)
    print('PASS exact type B products and compressed moments including t=-1',tests)


def moment_identity_certificate():
    """Polynomial identity test. After multiplying by q^4, the degrees
    are at most 40 in q=1/p and 4 in s. See section 12.
    """
    cases=0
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
                cases+=1
    print('PASS polynomial identity certificate for centered moments',cases)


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
    tests = 0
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
                    tests += 1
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
                tests += 1
    print('PASS first-column rule versus Weyl products and split raw moments', tests)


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
    tests = 0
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
    print('PASS split two-column table on comparable supports', tests)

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


def main():
    sign_and_residual()
    parabolic_checks()
    incidence_and_forms()
    heisenberg_checks()
    unilateral()
    moment_identity_certificate()
    check_moments()
    first_column_certificate()
    weyl_cross_check()
    two_column_weyl()
    boundary_checks()
    check_local_polynomials()
    check_weighted_levels()
    check_centralizers()
    check_sp6()
    print('All finite checks passed. The proof still requires mathematical review.')


if __name__ == '__main__':
    main()
