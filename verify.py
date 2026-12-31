#!/usr/bin/env python3
"""Exact finite checks for bounded-depth quantum non-malleable codes.

The arithmetic tests run with the Python standard library alone. When
main.tex is adjacent, a separate test checks manuscript consistency.

Unbounded-algebra and asymptotic arguments remain analytic. Python integers
encode both finite words and exponents. No enormous Hilbert space is built.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb
from pathlib import Path
import re

if not __debug__:
    raise SystemExit("Run with Python assertions enabled")


def clog(n):
    assert n > 0
    return (n - 1).bit_length()


def powers():
    # Entries here are exponents in Lambda. Each strict inequality absorbs
    # fixed constants, dyadic rounding and the stated logarithmic factors.
    C, lam, B, size = 1, 100, 3900, 13000
    T, L, r, s, M = 313, 2110, 418, 735, 1055
    h = T + s
    assert T + r < s
    assert M + h == 2103 < L
    assert T + r + h - M == 724 < s
    assert F(2 * (1 + 1), 2 * 64) <= F(1, 32)
    u, l, t1, m, t2, t3 = 1, 102, 2, 207, 107, 3480
    b, a = l + u, m + l + u
    G = B - a
    assert (b, a, G) == (103, 310, 3590)
    assert min(l - t1, m - t2, G - t3) >= lam
    assert C <= t1 and C + a < T
    assert C + a + b == 414 < min(r, 417)
    assert b < 105 and 417 + 105 < h
    assert u + t1 == 3 and t2 - C - b == 3
    rc, v = 314, 2429
    H0 = rc + max(L, v)
    assert H0 == 2743 < B - lam
    assert C + a < rc                    # local lemma for the transversal
    assert max(C + rc + L, C + T + L) < v
    assert C + T + v < t3
    assert H0 + C + a + b == 3157 < t3 - 310
    assert C + v < t3 - 310
    assert C + B < 3910
    deg, stop = 8100, 8430
    assert max(2 * (C + B + b), B + 2 * C + v) < deg
    assert min(310, stop - deg) > 301 > 300
    assert 305 - 300 == 5
    assert r + max(M+h,T+s,h) == 2521 < 2600 < 2700 < H0
    assert 2700 < B - lam
    assert C + max(a + b, T + v) - stop < 2700
    assert h < B - lam
    assert 300 - 150 > lam             # outer erasure margin
    assert 1300 + 1 < L
    assert size - B - stop > 0
    assert B + 301 - 1 < B + stop - 3 == 12327 < 12400
    assert F(1000, 2**28) < F(1, 51200)
    assert F(100, 51200) == F(1, 512)
    assert F(12400, 51200) == F(124, 512) < 1
    assert F(100, 3200) == F(1, 32)
    assert F(12400, 3200) == F(31, 8) < 4
    assert F(12400 - 100, 3200) == F(123, 32)
    # Exact inequalities for the very large lambda example, in log space.
    # Lambda=2^z, lengths that are exact powers of two are encoded by logs.
    z = 2**100
    nw = 1 << clog(v*z+1)               # degree u_c itself
    assert clog(nw) < z
    assert v*z + clog(nw) + rc*z + 2 < (H0 + 1)*z
    assert C*z + a*z + 2 + 5 < rc*z
    assert 2 * (1 + (C+B+b)*z) + 10 < deg*z
    assert 7 + (T+s)*z + M*z + 1 < L*z
    assert max(7+(T+s+r-M)*z, (T+r)*z) + 40 < s*z
    # log2(5/4)>1/4. The two squared local errors after taking roots
    # absorb G, telescope factors, stopped-path multiplicity and 2^(m/2).
    assert 5**4 > 2 * 4**4
    assert 3*z - 10 > clog((G + stop)*z + 100)
    assert 3*32 < 2**8                 # binary inner generator ball bound


def graph_constants():
    e = F(1, 2**36)
    assert 128 * F(1, 2**80) < e*e
    assert 768*e*e + 36*e < 1000*e
    assert 100**2 * 1000 * e < 1
    assert 2**83 == 8 * 2**80
    for z in (2**100, 2**120, 2**190):
        b = 305*z
        targets = []
        while b > 4:
            targets.append(b)
            b = (b + 2) // 2
        ell = 6 * 2**83
        gain = 4
        for b in reversed(targets):
            assert 2*gain >= b+1
            f = b+1+clog(ell+1)
            assert f - clog(ell+1) == b+1
            assert (ell+f-1)//f <= 1 << (f-b-1)
            ell += 2*f
            gain = b
        assert gain >= 305*z
        assert ell < 1300*z
        # s/Q >= Lambda^(-301)/8192, lambda^(-305) error per action
        assert 4*z > 20 and (13000-3900)*z > 610*z+2
        assert z > clog(4212*z)+4
    # The two complementary cones on the dual plane are handled by
    # bounded shear steps without modular wraparound.
    for p in (37, 101, 251, 503):
        bound = p // 32
        for horizontal in (True, False):
            images = set()
            for x, y in product(range(-bound,bound+1), repeat=2):
                if (x,y)==(0,0) or (abs(x)>=abs(y)) != horizontal:
                    continue
                for j in (3,6,9):
                    a,b = (x,y+j*x) if horizontal else (x+j*y,y)
                    assert 2*max(abs(a),abs(b)) < p
                    assert (abs(a)>=abs(b)) != horizontal
                    assert (a%p,b%p) not in images
                    images.add((a%p,b%p))


def binary_rank(rows):
    pivots = {}
    for row in rows:
        while row:
            i = row.bit_length()-1
            if i not in pivots:
                pivots[i] = row
                break
            row ^= pivots[i]
    return len(pivots)


def copied_labels():
    # Exact two-transitive toy action on four vertices. Enumerate every
    # nonempty partial injection with no fixed point, including 2-cycles.
    V = range(4)
    group = list(permutations(V))
    edges = [(j, pi, [pi.index(i) for i in V]) for j,pi in enumerate(group)]
    count = 0
    for s in range(1,5):
        for domain in combinations(V,s):
            for dest in permutations(V,s):
                f = dict(zip(domain,dest))
                if any(f[v]==v for v in domain):
                    continue
                count += 1
                internal = preserved = 0
                rows = []
                degree = Counter()
                for j,pi,inv in edges:
                    for v in domain:
                        if pi[v] not in f:
                            continue
                        internal += 1
                        x = 4*j+f[v]
                        y = 4*j+inv[f[pi[v]]]
                        assert (x == y) == (pi[f[v]] == f[pi[v]])
                        if x == y:
                            preserved += 1
                        else:
                            rows.append((1<<x) ^ (1<<y))
                            degree.update((x,y))
                assert internal * 4 == len(group)*s*s
                assert preserved * 12 == len(group)*s*s
                assert len(rows) == internal-preserved
                assert max(degree.values()) <= 2
                assert 2*binary_rank(rows) >= len(rows)
    assert count > 50
    # Coset sampling of a binary simplex code, distance four.
    rows = [sum(((j>>i)&1)<<(j-1) for j in range(1,8)) for i in range(3)]
    for bits in combinations(range(7),3):
        c = Counter()
        for x in range(128):
            label = tuple(bin(x&r).count("1")%2 for r in rows)
            c[label, tuple((x>>b)&1 for b in bits)] += 1
        assert len(c)==64 and set(c.values()) == {2}


def mul(x,y,poly):
    r = 0
    q = 1 << (poly.bit_length()-1)
    while y:
        if y&1:
            r ^= x
        y >>= 1
        x <<= 1
        if x >= q:
            x ^= poly
    return r


def field(poly):
    q = 1 << (poly.bit_length()-1)
    table = [[mul(i,j,poly) for j in range(q)] for i in range(q)]
    assert all(len(set(row))==q for row in table[1:])
    return table


def field_checks():
    m = field(0b1011)
    V = range(8)
    # Vandermonde row privacy, and interpolation of two coefficients.
    for x,y in combinations(V,2):
        assert len({(a^m[b][x],a^m[b][y]) for a,b in product(V,repeat=2)})==64
    # Centered field-product hash matrix AA*, including seed zero.
    for r in (2,4,8):
        rows = [[r*int((m[t][x] % r)==z)-1 for t in V for z in range(r)] for x in V]
        for x,y in product(V,repeat=2):
            assert sum(i*j for i,j in zip(rows[x],rows[y])) == (x==y)*8*r*(r-1)
    # Two-shear scaling over halves in F4, including dual labels.
    a = field(0b111)
    choices = tuple(product(range(4),repeat=2))
    def shear(pair, seed, inverse=False, transpose=False):
        x,y = pair
        c,d = seed
        if inverse:
            x ^= a[d][y]
            y ^= a[c][x]
        elif transpose:
            y ^= a[d][x]
            x ^= a[c][y]
        else:
            y ^= a[c][x]
            x ^= a[d][y]
        return (x,y)
    for point in choices:
        for mode in ('inverse','transpose'):
            images = Counter(shear(point,seed,**{mode:True}) for seed in choices)
            if any(point):
                assert max(images.values())*4 <= len(choices)
                assert (0,0) not in images
        for seed in choices:
            assert shear(shear(point,seed),seed,inverse=True) == point
            for other in choices:
                x,y = shear(point,seed)
                u,v = shear(other,seed,transpose=True)
                assert (a[x][other[0]]^a[y][other[1]]) == (a[point[0]][u]^a[point[1]][v])
    # Two check rows on five positions, including all 2-column minors.
    vs = []
    for i in range(5):
        prod = 1
        for j in range(5):
            if i!=j:
                prod = m[prod][i^j]
        vs.append(next(v for v in V if m[m[v][v]][prod]==1))
    H = [vs,[m[v][j] for j,v in enumerate(vs)]]
    for a,b in product(H,repeat=2):
        z = 0
        for x,y in zip(a,b):
            z ^= m[x][y]
        assert z == 0
    for i,j in combinations(range(5),2):
        assert m[H[0][i]][H[1][j]] != m[H[0][j]][H[1][i]]


def six_queries():
    # Small checks of the cited rank test and of the short linear header.
    m = field(0b10011)
    V = range(16)
    def trace(x):
        t = 0
        for _ in range(4):
            t ^= x
            x = m[x][x]
        assert t in (0,1)
        return t
    one = [x for x in V if trace(x)]
    theta = one[0]
    a0 = next(a for a in one if trace(m[a][theta]))
    a1 = m[a0][theta]
    indices = [x for x in one if x not in (a0,a1)]
    assert len(indices)==6
    for x,y in permutations(V,2):
        assert any(m[m[x^y][x^b]][y^b] in (1,theta,1^theta) for b in V)
    def inv_map(a,x):
        return m[a][m[x].index(1)] if x else 0
    def maps(a,x):
        return (x^1,inv_map(a0,x),inv_map(a1,x),inv_map(a,x))
    for a in indices:
        for x in V:
            y = [v for v in maps(a,x) if v!=x]
            assert len(y) == len(set(y))
    for a,b in permutations(indices,2):
        todo, seen = [(0,0)], {(0,0)}
        while todo:
            x,y = todo.pop()
            for p in zip(maps(a,x),maps(b,y)):
                if p not in seen:
                    seen.add(p)
                    todo.append(p)
        assert len(seen)==256
    assert 128-63 >= 1 and 18 + 40 < 128
    assert 4096//2-20 > 900
    # E_i=100 q^2 sqrt(E_(i-1)), bounding the constant separately.
    exponent = F(900)
    for _ in range(4):
        exponent = exponent/2-2
    assert exponent > 50 and 50-5-1 > 40
    D = 4096
    mom = 2**20 * (D+1)
    p = 1024
    s = 4096*p
    M = 256*s
    deficit = 32*p + 4*D*M + 4*s
    assert deficit*2 < s*mom
    assert 4*p <= M-3
    assert s//4 - clog(4*mom) >= 200*p
    assert (-M+32*p+3*s) <= -2*s
    assert (200-32)*p >= 166*p+1
    assert 8*p+4-32*p == 4-24*p
    assert 5-24*p <= -p and 70*p>p


def small_operator_checks():
    # I,X,Z,XZ are a real Pauli error basis up to scalar phases.
    I = ((1,0),(0,1))
    X = ((0,1),(1,0))
    Z = ((1,0),(0,-1))
    def tr(a):
        return tuple(zip(*a))
    def mm(a,b):
        return tuple(tuple(sum(u*v for u,v in zip(row,col)) for col in tr(b)) for row in a)
    def add(a,b):
        return tuple(tuple(i+j for i,j in zip(r,s)) for r,s in zip(a,b))
    def scale(a,c):
        return tuple(tuple(i*c for i in r) for r in a)
    zero = scale(I,0)
    group = (I,X,Z,mm(X,Z))
    def twirl(a):
        result = zero
        for p in group:
            result = add(result,mm(tr(p),mm(a,p)))
        return scale(result,F(1,4))
    def gram(a):
        return mm(tr(a),a)
    for entries in product((-1,0,1),repeat=4):
        a = (entries[:2],entries[2:])
        assert twirl(a)==scale(I,F(entries[0]+entries[3],2))
    # A masked twirl is not freely contractive in the joint map norm.
    a,b = ((1,0),(0,0)), ((0,0),(0,1))
    assert add(gram(a),gram(b))==I
    assert add(gram(a),gram(twirl(b)))==((F(5,4),0),(0,F(1,4)))
    # The Bell comparison has slack for the moment multiplier.
    assert F(3,8)*(1+4)==F(15,8) and F(15,8)*F(1,4)<1
    # Parity of the singlet signs is swap, on the entire two-bit basis.
    singlet = (0,1,-1,0)
    for i,j in product(range(4),repeat=2):
        assert int(i==j) - singlet[i]*singlet[j] == int(j == (2*(i%2)+i//2))


def geometry_and_limits():
    # Sample rate, row and traffic margins in classical-bit equivalents.
    # This beta tests the rate rounding only, not the header key budget.
    for D in (1,2,3,5):
        radix = 24
        K = radix**D
        assert 2*(2*K)-1 < 8*(K//2)
        assert 16 < radix             # recursively uncompute child work
        h = 5
        t = h**D
        d = t-2
        beta = F(1,2**16*t*t)
        assert 6*d*beta*t < 1
        assert (t-4)*(F(1,t)-2*beta) > F(t-5,t)
        mu = 2**(32+clog(d))
        R = mu//(8*d)
        assert 2*d+d*R <= 2*d+mu//8
        assert 2*d+mu//8 < mu//4
        g,tracks = 2,3
        A = 4*g*tracks*D*(h+1)*2**(D-1)
        eta = min(F(1,2**90),beta/(16*d))
        c = eta/(4*A)
        assert A*c < eta/2
        for side in (10,13,19):
            edge_count = D*(h-1)*side**(D-1)+2*D*side**(D-1)
            assert 4*g*tracks*edge_count <= A*(side-1)**(D-1)
        for bits,qubits in product(range(6),repeat=2):
            assert 2**bits*4**qubits == 2**(bits+2*qubits)
    # Exact reversed-series division in the mesh multiplication argument.
    def pmul(u,v):
        out = 0
        while v:
            if v&1:
                out ^= u
            v >>= 1
            u <<= 1
        return out
    def rev(u,bits):
        return int(format(u,'0%db' % bits)[::-1],2)
    for b in range(1,6):
        mask = (1<<b)-1
        for divisor in range(1<<b,2<<b):
            rd = rev(divisor,b+1)
            recip = next(x for x in range(1<<b) if pmul(rd,x)&mask == 1)
            for u in range(1<<(2*b)):
                quo = rev(pmul(rev(u,2*b),recip)&mask,b)
                assert (u^pmul(divisor,quo)) < 1<<b
    # Rank-sensitive lower bound, rank-free relaxation and swap combination.
    for n in range(1,33):
        for k in range(1,n+1):
            d,s = 2**k,n-k
            for rank in {1,2**s,max(1,2**s//3)}:
                exact = 2*max(0,F(rank,2**s)*(1-F(1,d*d))-F(rank**2,d))
                bracket = max(0,1-F(1,d*d)-F(2**(3*s),2**n))
                assert exact >= F(2*rank,2**s)*bracket
                assert max(exact,F(1,2*rank))**2 >= F(1,2**s)*bracket
    for t in range(2,15):
        m = 20*(t-1)
        assert comb(t,2)*(m//(t-1)) == t*m//2


def manuscript():
    """Check cross-references and selected parameters, not the proofs."""
    tex = Path(__file__).with_name('main.tex').read_text(encoding='utf-8')
    labels = re.findall(r'\\label\{([^}]+)\}', tex)
    assert len(labels) == len(set(labels))
    for key in re.findall(r'\\(?:eq)?ref\{([^}]+)\}', tex):
        assert key in labels, key
    cited = re.findall(r'\\cite(?:\[[^\]]*\])?\{([^}]+)\}', tex)
    entries = re.findall(r'\\bibitem(?:\[[^\]]*\])?\{([^}]+)\}', tex)
    assert set(entries) == {key for group in cited for key in group.split(',')}
    assert len(entries) == len(set(entries))
    for key in ('security', 'list', 'shear', 'copies', 'product', 'path',
                'rank', 'pivot', 'rowtrace', 'boundary', 'read', 'swap'):
        assert 'eq:' + key in labels, key
    compact = ''.join(tex.split())
    for term in (r'2^{28}\log(100g)', '97/128', '124/512', '124/32',
                 '123/32', '8430', '12327', '8100', '51200',
                 r'\ell=3d\mu', r'|\mathbbE\,\chi(Z)|\le\theta_w',
                 r'\epsilon\gep_{\max}/2\ge1/(2r_*)'):
        assert term in compact, term


if __name__ == '__main__':
    checks = (powers, graph_constants, copied_labels, field_checks,
              six_queries, small_operator_checks, geometry_and_limits)
    if Path(__file__).with_name('main.tex').is_file():
        checks += (manuscript,)
    for check in checks:
        check()
        print('PASS', check.__name__)
    print('All exact finite checks passed. Asymptotic security is an analytic claim.')
