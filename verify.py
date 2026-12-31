#!/usr/bin/env python3
"""Exact finite checks for bounded-depth quantum non-malleable codes.

The arithmetic tests run with the Python standard library alone. The
manuscript consistency checks use the adjacent main.tex.

Unbounded-algebra and asymptotic arguments remain analytic. Python integers
encode both finite words and exponents. No enormous Hilbert space is built.
"""
# MIT License
#
# Copyright (c) 2026 Qian Peng and Peiwei Wu
#
# Permission is hereby granted, free of charge, to any person obtaining a copy
# of this software and associated documentation files (the "Software"), to deal
# in the Software without restriction, including without limitation the rights
# to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
# copies of the Software, and to permit persons to whom the Software is
# furnished to do so, subject to the following conditions:
#
# The above copyright notice and this permission notice shall be included in all
# copies or substantial portions of the Software.
#
# THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
# IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
# FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
# AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
# LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
# OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
# SOFTWARE.

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import ceil, comb, factorial, gcd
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
    # Small checks of the six-query rank test and of the short linear header.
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
    for key in ('thm:subcone', 'cor:universal', 'lem:thinning', 'lem:pair-replace',
                'lem:header-graph', 'eq:subcone', 'eq:subcone-budget', 'eq:guess-filter',
                'lem:twoarms', 'lem:constant', 'lem:purity', 'lem:fourrows',
                'eq:universal-scattered', 'lem:gridlinear', 'lem:parallel', 'thm:qq', 'eq:qreport', 'eq:low', 'eq:gauge',
                'eq:qqdelta', 'sec:qqend', 'sec:frame', 'prop:tracial',
                'thm:a', 'thm:b', 'thm:c', 'thm:channel', 'thm:box',
                'thm:single', 'thm:several', 'thm:fixed', 'thm:computational',
                'app:header', 'app:direction', 'eq:H', 'eq:D1', 'eq:D2',
                'eq:K', 'eq:one-layer', 'eq:one-slot', 'eq:many-slots',
                'eq:corners', 'eq:design', 'eq:cut', 'eq:seed-length'):
        assert key in labels, key
    compact = ''.join(tex.split())
    for term in (r'2^{28}\log(100g)', '97/128', '124/512', '124/32',
                 '123/32', '8430', '12327', '8100', '51200',
                 r'\ell=3d\mu', r'|\mathbbE\,\chi(Z)|\le\theta_w',
                 r'\epsilon\gep_{\max}/2\ge1/(2r_*)', r'\zeta=\alpha\eta/16',
                 r'q_0=(16rB)^{-1}', r'\alpha=\epsilon_0/100',
                 r'k_*=\lceilW^{1-\eta}\rceil', r'4m+1\leL/4',
                 r'k=n-o(n)', r'\alpha=1/(100j^{10})'):
        assert term in compact, term
    # Structural checks on the single-file source. These do not run TeX.
    # Tokenize control symbols first so that escaped braces are literals.
    groups = []
    for token in re.findall(r'\\[A-Za-z]+|\\.|[{}$]', tex):
        if token in ('{', r'\['):
            groups.append(token)
        elif token in ('}', r'\]'):
            expected = '{' if token == '}' else r'\['
            check(groups and groups.pop() == expected, "unmatched " + token)
        elif token == '$':
            if groups and groups[-1] == '$':
                groups.pop()
            else:
                groups.append(token)
    check(not groups, "open braces or math delimiters")
    envs = []
    for mode, name in re.findall(r'\\(begin|end)\{([^}]+)\}', tex):
        if mode == "begin":
            envs.append(name)
        else:
            check(envs and envs.pop() == name, "unbalanced environment " + name)
    check(not envs, "open environments")
    check(not re.search(r'\\(?:input|include|bibliography|includegraphics)\b', tex),
          "external manuscript dependency")
    check(tex.count(r'\date{December 31, 2026}') == 1, "release date")
    check('10.5281/zenodo.25834184' in tex, "companion edition")
    return "manuscript labels, references, citations, environments and parameters"


def check(condition, message="check failed"):
    if not condition:
        raise AssertionError(message)


def parity(x):
    return bin(x).count("1") & 1


def subsets(values):
    v = tuple(values)
    for r in range(len(v) + 1):
        yield from combinations(v, r)


def ceiling_log(n, b):
    k, p = 0, 1
    while p < n:
        p *= b
        k += 1
    return k


def common_bound(b, d):
    return 1 + (b ** (2 * d) - 1) // (b + 1)


def cones():
    # Each layer is a matching. Carry entire ancestor sets as bit masks.
    matchings = {()}
    for a, b in combinations(range(4), 2):
        matchings.add(((a, b),))
    for a, b, c, d in permutations(range(4)):
        if a < b and c < d and a < c:
            matchings.add(((a, b), (c, d)))
    for layers in product(matchings, repeat=3):
        anc = [1 << i for i in range(4)]
        first_contacts = Counter()
        for depth, layer in enumerate(layers, 1):
            for u, v in layer:
                l, r = anc[u], anc[v]
                for i in range(4):
                    for j in range(4):
                        if ((l | r) >> i & 1 and (l | r) >> j & 1
                                and not ((l >> i & 1) and (l >> j & 1))
                                and not ((r >> i & 1) and (r >> j & 1))):
                            first_contacts[i, j] += 1
                anc[u] = anc[v] = l | r
            for i in range(4):
                reached = [a for a in anc if a >> i & 1]
                together = 0
                for x in reached:
                    together |= x
                check(len(reached) <= 2 ** depth)
                check(bin(together).count("1") <= common_bound(2, depth))
                check(sum(first_contacts[i, j] for j in range(4)) <=
                      sum(2 ** (2 * j) for j in range(depth)))
    for b in range(2, 7):
        for d in range(1, 6):
            # Each new bundle is a fresh b-ary tree feeding one contact.
            active, inputs = 1, 1
            for t in range(1, d + 1):
                inputs += active * (b - 1) * b ** (t - 1)
                active *= b
            check(inputs == common_bound(b, d))
            check(inputs <= active * active)
            check(sum(b ** t for t in range(d)) * (b - 1) == b ** d - 1)
        for n in range(2, 90):
            d = ceiling_log(n, b)
            check(b ** (d - 1) < n <= b ** d)
            for k in range(1, n + 1):
                r = (n + k - 1) // k
                check((r - 1) * k < n <= r * k)
                layers = ceiling_log(r, b)
                check(k * b ** layers >= n)
    return "1,000 causal diagrams, exact tree and broadcast counts"


def dist(p, q):
    return sum(abs(x - y) for x, y in zip(p, q))


def lattice():
    for D, side in [(1, 8), (2, 3), (3, 2)]:
        box = list(product(range(side), repeat=D))
        ds = {x: {y: dist(x, y) for y in box} for x in box}
        ecc = [max(row.values()) for row in ds.values()]
        check((min(ecc), max(ecc)) == (D * (side // 2), D * (side - 1)))
        center = (side // 2,) * D
        def axis(x):
            return x[:1] + center[1:]
        for x in box:
            check(ds[x][axis(x)] <= (D - 1) * (side // 2))
            check(ds[axis(x)][center] <= side // 2)
            for y in box:
                if ds[x][y] <= 1:
                    check(ds[axis(x)][axis(y)] <= 1)
        for S in subsets(box):
            if not S:
                continue
            distances = [min(ds[y][x] for x in S) for y in box]
            counts = [sum(z <= r for z in distances) for r in range(max(ecc) + 1)]
            for d, cd in enumerate(counts):
                for q in range(d + 1):
                    if 2 * q > D:
                        check(counts[q] * (2 * d + D) ** D >= cd * (2 * q - D) ** D)
        for a in range(1, 2 * side + 1):
            for t in range(a + 1):
                cap = [x for x in box if sum(abs(2 * j + 1 - side) for j in x) <= a
                       and sum(2 * j + 1 - side for j in x) > t]
                other = [tuple(side - 1 - j for j in x) for x in cap]
                check(all(ds[x][y] > t for x in cap for y in other))
    for side in range(2, 45):
        m = side // 2

        def location(j, x):
            return min(max(x, min(j, m)), max(side - 1 - j, m))

        for j in range(1, side):
            for x in range(side - 1):
                sites = [location(t, y) for t in (j - 1, j) for y in (x, x + 1)]
                check(max(sites) - min(sites) <= 1)
        check(all(location(m, x) == m for x in range(side)))
    for D in range(1, 9):
        for xi in (F(1, 2), F(1, 10), F(1, 100)):
            A = 2 ** (D + 1) + 2 * 5 ** D
            m = 5
            while xi * m ** D < 4 * A:
                m += 1
            rows = m ** D - 2 ** (D + 1)
            check(rows > 2 * 5 ** D and F(A, m ** D) <= xi / 4)
            check(F(1, 2 ** D * factorial(D)) * 4 ** D == F(2 ** D, factorial(D)))
    for s in range(2, 40):
        near = {j // s for j in range(-3 * s, 4 * s)
                if min(abs(j - x) for x in range(s)) <= 2 * (s - 1)}
        check(near <= set(range(-2, 3)))
        check(2 * s - (s - 1) > s - 1)
    return "all nonempty center sets in three boxes, axis projection, clamp and cell geometry"


class BinaryField:
    def __init__(self, polynomial):
        self.poly = polynomial
        self.degree = polynomial.bit_length() - 1
        self.q = 1 << self.degree
        self.elements = range(self.q)
        for x in range(1, self.q):
            check(self.power(x, self.q - 1) == 1, "reducible modulus")

    def mul(self, a, b):
        r = 0
        while b:
            if b & 1:
                r ^= a
            b >>= 1
            a <<= 1
            if a >= self.q:
                a ^= self.poly
        return r

    def power(self, a, k):
        r = 1
        while k:
            if k & 1:
                r = self.mul(r, a)
            a = self.mul(a, a)
            k >>= 1
        return r

    def trace(self, a):
        r = 0
        for _ in range(self.degree):
            r ^= a
            a = self.mul(a, a)
        check(r in (0, 1))
        return r


def xor(values):
    r = 0
    for x in values:
        r ^= x
    return r


def css_and_packets():
    for poly, size, t in ((11, 6, 2), (19, 9, 3)):
        field = BinaryField(poly)
        M = field.mul
        H = []
        for i in range(size):
            x = 1
            for j in range(size):
                if i != j:
                    x = M(x, i ^ j)
            v = field.power(field.power(x, field.q - 2), field.q // 2)
            check(M(M(v, v), x) == 1)
            H.append([M(v, field.power(i, j)) for j in range(t)])
        for i, j in product(range(t), repeat=2):
            check(xor(M(c[i], c[j]) for c in H) == 0)
        for inds in combinations(range(size), t):
            terms = []
            for order in permutations(inds):
                d = 1
                for i, j in enumerate(order):
                    d = M(d, H[j][i])
                terms.append(d)
            check(xor(terms) != 0, "dependent CSS columns")
    # [6,3] over F8, also check erasures of scattered bits.
    f = BinaryField(11)
    min_word, min_bit = 6, 18
    for a, b, c in product(f.elements, repeat=3):
        if not (a | b | c):
            continue
        values = [a ^ f.mul(x, b ^ f.mul(c, x)) for x in range(6)]
        min_word = min(min_word, sum(v != 0 for v in values))
        min_bit = min(min_bit, sum(bin(v).count("1") for v in values))
    check(min_word == 4 and min_bit >= min_word)
    for u in range(1, 64):
        score = sum((-1) ** parity(u & (f.mul(a, x) | (f.mul(a, f.mul(x, x)) << 3)))
                    for a, x in product(f.elements, repeat=2))
        check(abs(score) * f.q <= 2 * f.q ** 2)
    return "dual orthogonality, all check minors, packet distance and pad bias"


def walsh(row):
    n, h = len(row), 1
    while h < n:
        for start in range(0, n, 2 * h):
            for j in range(start, start + h):
                x, y = row[j], row[j + h]
                row[j], row[j + h] = x + y, x - y
        h *= 2


def shifts():
    records = []
    for poly in (0x11B, 0x409):
        f = BinaryField(poly)
        q = f.q
        # Scaling the nonzero increment to 1 relabels both additive tests.
        v = [f.power(x, 7) for x in f.elements]
        check(gcd(q - 1, 7) == 1 and len(set(v)) == q)
        masks = {sum(f.trace(f.mul(a, 1 << j)) << j for j in range(f.degree))
                 for a in f.elements}
        check(len(masks) == q)
        partner = [0] * q
        for x in f.elements:
            partner[v[x]] = v[x ^ 1]
        signs = [1 - 2 * parity(i) for i in f.elements]
        peak = 0
        for a in f.elements:
            row = [signs[a & i] for i in partner]
            walsh(row)
            if a == 0:
                check(row[0] == q)
                row[0] = 0
            peak = max(peak, max(map(abs, row)))
        check(peak ** 4 <= 4 ** 4 * q ** 3 and peak < q)
        records.append((q, peak))
    return "all bivariate characters in the shift bound, (field, peak) " + str(records)


def paired_walk():
    # Finite paired involutions from the imported header. T=(4I+sum P_i)/8.
    f = BinaryField(11)
    theta = 2
    values = [i for i in f.elements if f.trace(i)]
    a0 = next(i for i in values if f.mul(theta, i) in values)
    a1 = f.mul(theta, a0)
    a, b = sorted(set(values) - {a0, a1})
    inv = [f.power(i, f.q - 2) for i in f.elements]
    n = f.q ** 2
    graph = []
    for x, y in product(f.elements, repeat=2):
        row = [(x ^ 1) * f.q + (y ^ 1)]
        for u, v in ((a0, a0), (a1, a1), (a, b)):
            row.append(f.mul(u, inv[x]) * f.q + f.mul(v, inv[y]))
        graph.append(row)
    for x in range(n):
        check(all(graph[y][j] == x for j, y in enumerate(graph[x])))
    power = [[int(i == j) for j in range(n)] for i in range(n)]
    for t in range(1, n):
        power = [[4 * power[i][j] + sum(power[x][j] for x in graph[i])
                  for j in range(n)] for i in range(n)]
        check(all(sum(row) == 8 ** t for row in power))
        low = min(map(min, power))
        if low > 0:
            break
    check(low > 0 and all(power[i][j] == power[j][i] for i in range(n) for j in range(n)))
    # Subtract the common uniform component from the stochastic matrix T^t.
    gap = F(n * low, t * 8 ** t)
    check(0 < gap <= 1)
    return "paired walk on 64 vertices, T^%d positive, gap at least %s" % (t, gap)


def binary_basis(rows):
    pivots = {}
    for r in rows:
        while r:
            j = r.bit_length() - 1
            if j not in pivots:
                pivots[j] = r
                break
            r ^= pivots[j]
    return list(pivots.values())


def alternating():
    count = 0
    for n in range(1, 6):
        pairs = list(combinations(range(n), 2))
        for edges in subsets(pairs):
            rows = [0] * n
            for i, j in edges:
                rows[i] |= 1 << j
                rows[j] |= 1 << i
            images = [xor(rows[i] for i in range(n) if v >> i & 1)
                      for v in range(1 << n)]

            def pair(x, y):
                return parity(images[x] & y)

            radical = [x for x, y in enumerate(images) if y == 0]
            P = binary_basis(x for i in range(1, n + 1) for x in range(1 << i)
                             if not images[x] & ((1 << i) - 1))
            rank = len(binary_basis(rows))
            check(len(P) == n - rank // 2 and rank % 2 == 0)
            check(not any(pair(x, y) for x in P for y in P))
            check(len(binary_basis(radical + P)) == len(P))
            base = binary_basis(radical)
            p = []
            for x in P:
                if len(binary_basis(base + p + [x])) > len(base) + len(p):
                    p.append(x)
            q = [next(y for y in range(1 << n)
                      if all(pair(x, y) == (i == j) for i, x in enumerate(p)))
                 for j in range(len(p))]
            fixed = [y ^ xor(p[i] for i in range(j) if pair(q[i], y))
                     for j, y in enumerate(q)]
            check(not any(pair(x, y) for x in fixed for y in fixed))
            check(all(pair(x, y) == (i == j) for i, x in enumerate(p)
                      for j, y in enumerate(fixed)))
            count += 1
    return "%d binary alternating forms including singular forms" % count


def selector():
    # Universe with two vertices on each side. Heavy sets come from
    # every map to distinct singleton targets or no target, incl. reversals.
    universe = tuple(product((0, 1), (2, 3)))
    incidence = set()
    for mapping in permutations(range(4)):
        for active in subsets(range(4)):
            rows = []
            for i, j in universe:
                ab = tuple(sorted((mapping[i], mapping[j])))
                rows.append({ab} if i in active and j in active and ab in universe else set())
            incidence.add(tuple(map(frozenset, rows)))
    # Include examples with overlapping heavy sets and unused output slots.
    for sets in (({0, 1}, {0}, {2}, {3}), ({0, 2}, {1, 3}, {2}, {0})):
        incidence.add(tuple(frozenset((a, b) for a, b in universe if
                            (a in sets[i] and b in sets[j]) or (b in sets[i] and a in sets[j]))
                            for i, j in universe))
    n_cases = 0
    for rows in incidence:
        for G in product(range(4), repeat=3):
            good = [i for i, x in enumerate(G) if all(
                j == i or (G[j] != x and not rows[x].intersection(rows[G[j]]))
                for j in range(3))]
            if 2 * len(good) <= 3:
                continue
            for changed in product(universe, repeat=3):
                virtual = [sum(edge in rows[G[i]] for edge in changed) for i in good]
                check(sum(virtual) <= len(changed) and min(virtual) <= 1)
                n_cases += 1
    check(n_cases > 1000)
    # All conflict graphs on five slots, including stars.
    V = tuple(range(5))
    for edges in subsets(combinations(V, 2)):
        adj = [{x for x, y in edges if i == y} | {y for x, y in edges if i == x}
               for i in V]
        touched = sum(bool(row) for row in adj)
        best = max(sum(i not in blue and bool(adj[i].intersection(blue)) for i in V)
                   for blue in subsets(V))
        check(4 * best >= touched)
    # Every 3-by-3 binary heavy relation has <= 1+2K^4 conflicts per slot.
    for links in subsets(product(range(3), repeat=2)):
        H = [{b for a, b in links if a == i} for i in range(3)]
        K = max(max(map(len, H)), max(sum(j in row for row in H) for j in range(3)))
        S = [set(product(u, v)) | set(product(v, u)) for u, v in product(H, repeat=2)]
        for i, row in enumerate(S):
            check(sum(j == i or bool(row & col) for j, col in enumerate(S)) <= 1 + 2 * K ** 4)
    return "%d original/returned list comparisons and 1,024 conflict graphs" % n_cases


def matrix_transpose(a):
    return [list(row) for row in zip(*a)]


def mm(a, b):
    bt = matrix_transpose(b)
    check(len(a[0]) == len(b))
    return [[sum(x * y for x, y in zip(row, col)) for col in bt] for row in a]


def scale(c, a):
    return [[c * x for x in row] for row in a]


def add(*terms):
    return [[sum(col) for col in zip(*rows)] for rows in zip(*terms)]


def eye(n):
    return [[int(i == j) for i in range(n)] for j in range(n)]


def gram(a):
    return mm(matrix_transpose(a), a)


def partial(a, d):
    n = len(a) // d
    return [[sum(a[x * n + i][x * n + j] for x in range(d))
             for j in range(n)] for i in range(n)]


def operators():
    # Instrument: one program value transmits X, the other replaces X and
    # retains a copy. Store sqrt(2)*W so only rational numbers are needed.
    I = eye(4)
    U0 = [[int(o == x and b == a == 0) for x, a in product(range(2), repeat=2)]
          for o, b in product(range(2), repeat=2)]
    U1 = [[int(o == 0 and b == x and a == 1) for x, a in product(range(2), repeat=2)]
          for o, b in product(range(2), repeat=2)]
    check(add(gram(U0), gram(U1)) == I)
    prepared_low, prepared_high, unfolded = [], [], []
    for U in (U0, U1):
        pieces = [[[U[2 * y + b][2 * x + a] for a in range(2)]
                   for x, b in product(range(2), repeat=2)] for y in range(2)]
        M = scale(F(1, 2), add(*(mm(p, matrix_transpose(p)) for p in pieces)))
        high = scale(2, mm(M, M))
        high = add(high, scale(-1, M))  # polynomial 2x^2-x on 0,1/2,1
        check(mm(high, high) == high and high == matrix_transpose(high))
        low = add(I, scale(-1, high))
        check(mm(M, high) == high and mm(M, low) == mm(low, M))
        # Bound the Bell row norm by the maximum row sum of Q M Q / 2.
        bell = scale(F(1, 2), mm(mm(low, M), low))
        check(max(sum(map(abs, row)) for row in bell) <= F(1, 4))
        K2 = scale(2, partial(high, 2))
        check(max(sum(map(abs, row)) for row in K2) <= 4)
        for proj, output in ((high, prepared_high), (low, prepared_low)):
            parts = [mm(proj, v) for v in pieces]
            output.append(scale(F(1, 2), add(*(gram(p) for p in parts))))
            rows = [[parts[y][2 * x + b][a] for x, a in product(range(2), repeat=2)]
                    for y, b in product(range(2), repeat=2)]
            if proj == low:
                unfolded.append(rows)
                check(add(rows, earlier) == U)
            else:
                earlier = rows
    check(add(*prepared_low, *prepared_high) == eye(2))
    check(add(*prepared_low) ==
          scale(F(1, 2), partial(add(*(gram(a) for a in unfolded)), 2)))
    # Noncommuting real Pauli example for the two pad comparisons.
    # The signed coefficients in character order 1, 2, 3 have modulus 1/3.
    signed = [sum(F((-1) ** parity(chi & idx), 3) for idx in range(3))
              for chi in range(1, 4)]
    check(signed == [F(1, 3), F(1, 3), -F(1, 3)])
    paulis = [[[1, 0], [0, 1]], [[0, 1], [1, 0]], [[1, 0], [0, -1]], [[0, -1], [1, 0]]]
    A = [[1, -2, 0, 1], [0, 0, 1, 1], [-2, 1, 3, 2], [3, 0, 1, -1]]
    B = matrix_transpose(A)
    check(mm(A, B) != mm(B, A))
    for chi in range(4):
        sums, bounds = [], []
        for matrix in (A, B):
            terms = []
            for idx, pp in enumerate(paulis):
                P = [[pp[x][y] * int(a == b) for y, b in product(range(2), repeat=2)]
                     for x, a in product(range(2), repeat=2)]
                weight = F(1, 3) * (idx < 3) - F(1, 4)
                terms.append(scale(weight * (-1) ** parity(chi & idx),
                                   mm(mm(matrix_transpose(P), matrix), P)))
            sums.append(partial(gram(add(*terms)), 2))
            bounds.append(scale(F(1, 9), partial(gram(matrix), 2)))
        R = add(*bounds, scale(-1, add(*sums)))
        check(R[0][0] >= 0 and R[1][1] >= 0 and
              R[0][0] * R[1][1] >= R[1][0] * R[0][1])
    return "prepared and unfolded columns, Bell contraction and summed Pauli variance"


def syndrome():
    # Purity syndromes with k=2 and a one-bit check of each type.
    for shift, phase in product(range(16), repeat=2):
        if shift == phase == 0:
            continue
        u, v, w = shift & 3, (shift >> 2) & 1, shift >> 3
        f, g, h = phase & 3, (phase >> 2) & 1, phase >> 3
        hits = 0
        for A, B, C in product(range(4), range(4), range(2)):
            dx = v ^ parity(A & (u ^ (B * w))) ^ (C * w)
            dz = h ^ parity(B & f) ^ (C * g)
            hits += (dx == dz == 0)
            for x in range(16):
                def basis(a):
                    return ((a & 3) ^ (B * (a >> 3))) | ((a & 8) +
                            4 * (((a >> 2) & 1) ^ parity(A & a) ^ (C * (a >> 3))))
                y = basis(x)
                x0 = (y & 3) ^ B * (y >> 3)
                check(x0 == (x & 3))
                check(((y >> 2) & 1) ^ parity(A & x0) ^ (C * (y >> 3)) == (x >> 2 & 1))
                check(parity(phase & (basis(x) ^ basis(x ^ 8))) == dz)
                y ^= shift
                z0 = ((y >> 2) & 1) ^ parity(A & ((y & 3) ^ B * (y >> 3))) ^ (C * (y >> 3))
                check((z0 ^ (x >> 2 & 1)) == dx)
        check(hits <= 16, "purity probability")
    return "all 255 nonidentity Pauli labels, 32 keys and 16 inputs"


def channel_checks():
    # Exact rational matrix computation of the failed Bell test on each
    # matrix unit. Include the extra failure coordinate.
    for m in (2, 3, 4):
        out = m + 1
        N = out * m
        phi = [int(i == j) for i in range(out) for j in range(m)]
        for a, b in product(range(out), repeat=2):
            # J = E_ab x I/m. Trace out the reference of (I-P)J(I-P).
            for x, y in product(range(out), repeat=2):
                mass = 0
                for j, r in product(range(m), repeat=2):
                    left = m * int(x == a and j == r) - phi[x * m + j] * phi[a * m + r]
                    right = m * int(y == b and j == r) - phi[y * m + j] * phi[b * m + r]
                    mass += left * right
                target = (m ** 3 - m * ((a < m) + (b < m))) * (x == a and y == b)
                target += int(a == b and a < m and x == y and x < m)
                check(mass == target and len(phi) == N)
    for k in range(1, 31):
        m = 1 << k
        for n in range(k, min(k + 6, 31)):
            N = 1 << n
            for r in range(1, N // m + 1):
                lhs = F(m * r, N) * (1 - F(1, m * m)) - F(r ** 2, m)
                check(lhs == F(m * r, N) * (1 - F(1, m ** 2) - F(r * N, m ** 2)))
                check(F(r * N, m ** 2) <= F(N ** 2, m ** 3))
    # Directed cuts in the third moment count pairs with their actual normalizations.
    for h in range(1, 7):
        g = 1 << h
        counts = Counter()
        for a in range(1, g):
            for b in range(2):
                I = [x for x in range(g) if parity(a & x) == b]
                J = sorted(set(range(g)) - set(I))
                check(len(I) == len(J))
                counts.update(product(I, J))
        check(all(counts[i, j] == (i != j) * g // 2 for i, j in product(range(g), repeat=2)))
    return "Bell simulator, redundancy formula, directed-cut multiplicities"


def exponent_checks():
    # Rationals. Test both vertices of each affine inequality and interior
    # points, including the historical coefficient. No floating logarithms.
    for denom, base in ((5, 1), (7, 3)):
        for c in [F(j, 1000) for j in range(1000 // denom + 1)] + [
                F(1, 512), F(1, denom) - F(1, 10**6), F(1, denom)]:
            a = (1 + (4 - base) * c) / 4
            l = 1 - a - (base - 1) * c / 2
            e = (1 - denom * c) / 2
            check(e == 2 * a - 4 * c == 2 * l - 1 - c)
            check(a - 2 * c == e / 2 and l + c < 1)
            check((e > 0) == (denom * c < 1))
            for da in (F(-1, 7), F(0), F(1, 11)):
                check(min(2 * (a + da) - 4 * c, 2 * (l - da) - 1 - c) == e - 2 * abs(da))
    for c in (F(0), F(1, 5), F(7, 20), F(499, 1000), F(1, 2)):
        a = (1 + 2 * c) / 2
        d = 1 - a
        check(a - 2 * c == d and d + c == F(1, 2))
        check(d / 2 + 4 * c - 2 * a == -3 * d / 2)
    check(5 - 16 + 4 == -7 and 4 - 16 == -12)
    check(F(5, 64) - 1 + F(1, 6) < -F(1, 3))
    check(2 * F(1, 128) - F(1, 8) < -F(1, 256))
    check(F(1, 128) - F(1, 16) < -F(1, 32))
    check(F(1, 8) + F(1, 128) + F(1, 8) - F(1, 2) < -F(1, 8))
    check(-F(1, 16) + 2 * F(1, 64) == -F(1, 32))
    check(F(8, 2048) - F(1, 128) == -F(1, 256))
    return "depth slopes, optimal intersection of the three proof budgets and design losses"


def finite_lengths():
    # Work with powers of two small enough to represent directly.
    # n=2^r has log2(8n)=r+3 exactly. Dyadic design exponents avoid pow(float).
    total = 0
    for r in (16000, 64000, 128000):
        n = 1 << r
        z = 1 << ceiling_log(r + 3, 2)
        for c in (F(1, 16), F(1, 8), F(3, 20), F(9, 50), F(19, 100)):
            a, e = (1 + 3 * c) / 4, (1 - 5 * c) / 2
            if e * r < 16 * ceiling_log(z, 2) + 100:
                continue
            s = 1 << ceil(c * r)
            m = 1 << ceil(a * r)
            lam = n // (m * z ** 4)
            w = lam // (16 * z * s)
            mu = 1 << (int(e * r) - 16 * ceiling_log(z, 2))
            check(2 * mu * ceiling_log(m, 2) <= m * lam)
            header = 2 * z * (m * ((2 * lam + z - 1) // z + (lam + z - 1) // z)
                              + (m * lam + z - 1) // z)
            l0 = (n - header) // z
            N = z * l0
            t = l0 // 80  # xi=1/10
            p = (N + w - 1) // w
            v = mu // 64
            ell = 5 * v + 2 * p * mu
            check(16 * w * z * s <= lam)
            check(16 * lam * s * z < m * lam)
            check(header <= 16 * m * lam and header * z ** 4 <= 16 * n)
            check(max(8 * lam * s, w * (1 + s * s), header) <= t)
            check(ell * z ** 7 <= 100 * lam)
            check(10 * ((l0 - 2 * t) * z - 2 * v) >= 9 * n)
            K = 32 * z * s
            # Bad-pair bound: q_ij row sum <=16 lambda s^2 for b>=2.
            check((K ** 2 + z * (16 * s ** 2 + 16 * K * s)) * 2 ** 64 < m)
            check(mu * (1 + 2 * K ** 4) * 2 ** 96 < m * m)
            check(4 ** 16 < 2 ** 96 and 2 ** 4 < 2 ** 64)
            check((n + 1).bit_length() + 3 <= mu // 1024)
            check(5 * v + r + 2 + (mu // 3) // 2 - mu <= -(mu // 3))
            total += 1
    check(total >= 10)
    # Key comparison with purely illustrative header constants. Verify the scale
    # separation as logarithmic integer inequalities at much larger lengths.
    for g in (4, 32, 1000):
        # gamma = 2^-g, z >= 2^(g+40). Then m0/lambda > gamma/200.
        z = 1 << (g + 40)
        m0_lb = F(1, 200 << g)
        cost = F(200, z ** 7) + F(2, z)
        check(cost < m0_lb / 2048)
        check(2 * F(1, z) + F(2, 100 << g) < F(1, 1 << g))
        check(m0_lb / 256 > cost)
    return "%d exact large integer packings and symbolic small header slack" % total


def constant_distance():
    # Constant-distance packets. The volume proof is integer-valued after clearing 8^(8z).
    for z in range(1, 129):
        count = sum(comb(8 * z, i) for i in range(z))
        check(count * 8 ** (8 * z) <= 8 ** z * 9 ** (8 * z))
        check(8 ** z * 9 ** (8 * z) < (1 << (5 * z)) * 8 ** (8 * z))
        check(count * (1 << z) < (1 << (8 * z)))
        for l in range(z, 5 * z + 1):
            j = (l + z - 1) // z
            check(16 * z * j <= 32 * l and (j + 1) * z > l)
    for z in (1, 2, 3, 4):
        selected = []
        for word in range(1 << (8 * z)):
            if all(bin(word ^ y).count("1") >= z for y in selected):
                selected.append(word)
            if len(selected) == 1 << z:
                break
        check(len(selected) == 1 << z)
        check(all(bin(x ^ y).count("1") >= z for x, y in combinations(selected, 2)))
    for i in range(1, 201):
        c = F(i, 1000)
        for j in range(11):
            delta = F(j, 10) * (1 - 5 * c) / 2
            e = (1 - 5 * c) / 2 - delta
            a = (1 + 3 * c - 2 * delta) / 4
            l = 1 - delta - a
            check(a - 2 * c == e / 2)
            check(2 * a - 4 * c == e == 2 * l - 1 - c)
            check(2 * a + c + e == 1 - 2 * delta)
            check((e > 0) == (i < 200 and j < 10))
            if e > 0:
                check(l > e > 0 and l + c < 1 - delta)
    # Finite examples at xi=1/10 with illustrative gamma=2^-16.
    # alpha=2^-16, kappa=2^-200, omega=2^-50. All powers below are integral.
    cases = ((F(1, 16), F(0)), (F(1, 16), F(1, 16)), (F(1, 8), F(1, 16)),
             (F(3, 20), F(1, 16)), (F(19, 100), F(1, 100)))
    r = 64000
    n = 1 << r
    z = 1 << ceiling_log(r + 3, 2)
    for c, delta in cases:
        a, e = (1 + 3 * c - 2 * delta) / 4, (1 - 5 * c) / 2 - delta
        check(all((r * f).denominator == 1 for f in (c, a, e, delta)))
        m, s, budget = (1 << int(r * f) for f in (a, c, 1 - delta))
        lam = budget // (m << 16)
        mu, w = 1 << (int(r * e) - 200), lam // (4 * s)
        header = 16 * z * (m * ((2 * lam + z - 1) // z + (lam + z - 1) // z)
                           + (m * lam + z - 1) // z)
        check(header <= 128 * m * lam and 128 * s < m)
        check(2 * mu * (m.bit_length() - 1) <= m * lam)
        l0, u0 = (n - header) // z, budget // (80 * z)
        p, v = (l0 * z + w - 1) // w, mu // 64
        ell, cross = 5 * v + 2 * p * mu, lam >> 50
        m0 = 1 << ((lam // (100 << 16)).bit_length() - 1)
        check(0 < 2 * u0 < l0 <= 1 << z)
        check(10 * (n - (l0 - 2 * u0) * z + 2 * v) <= budget)
        check(max(64 * lam * s, w * (1 + s * s)) <= u0)
        check(4 * w * s <= lam and 8192 * max(ell, cross) <= m0)
        check(2 * m0 + cross + 10 < lam >> 16)
        check(2048 * (2 * ell + 2 * cross) <= m0)
        overhead = mu.bit_length() + 2 * ell + 2 * cross + 4
        check(overhead + m0 // 512 < (m0 // 128) // 2)
        check(overhead + m0 // 512 + 2 * (m0 // 128) < m0 // 8)
        K = 256 * s
        check((K ** 2 + ((128 * s ** 2 + 128 * K * s) << 50)) * 2 ** 64 < m)
        check(mu * (1 + 2 * K ** 4) * 2 ** 96 <= m * m)
        check(4 ** 16 * 2 ** 64 == 2 ** 96 and 2 ** 4 * 2 ** 60 == 2 ** 64)
    return "constant-distance packets, 2200 rational powers and %d shrinking/fixed slack packings" % len(cases)


def many_entries():
    field = BinaryField(0b111)
    points = tuple(field.elements)
    # Every two projections of the same 2u bits are exactly independent.
    for i, j in product(points, repeat=2):
        counts = Counter((a ^ field.mul(i, b), a ^ field.mul(j, b))
                         for a, b in product(points, repeat=2))
        if i == j:
            check(counts == Counter({(a, a): 4 for a in points}))
        else:
            check(counts == Counter(product(points, repeat=2)))

    # r0=2. Encode T as one integer. Allow arbitrary fixed affine constants
    # from unselected entries. Test the exact joint law before weighting
    # by a possible substate that depends on the first coordinate.
    def fold(entries, positions):
        return xor(entries[i] | (field.mul(i, entries[i]) << 2) for i in positions)

    for I in subsets(points):
        J = tuple(i for i in points if i not in I)
        for start, finish in ((0, 0), (1, 7), (5, 14)):
            law = Counter()
            for entries in product(points, repeat=4):
                t = start ^ fold(entries, points)
                returned = finish ^ fold(entries, I)
                law[t, returned] += 1
            direct = Counter()
            use = I if len(J) >= 2 else J
            for t in range(16):
                for chosen in product(points, repeat=len(use)):
                    partial = fold(dict(zip(use, chosen)), use)
                    image = finish ^ partial
                    if len(J) < 2:
                        image ^= t ^ start
                    direct[t, image] += 4 ** (2 - len(use))
            check(law == direct and sum(law.values()) == 256)
    # Exact worst-case point probability for the capped sampling rule.
    for M in (16, 32, 64, 128, 256):
        for E in (8, 16, 32, 64, 128, 256, 512):
            D = 16 * max(1, E // M)
            for full in range((E - 1) // D + 1):
                fail = F(full, M) ** E
                check(full * 16 <= M and (1 - fail) / (M - full) + fail <= F(2, M))
            for usable in range(3 * E // 4 + 1, E + 1):
                check(usable - E // 2 >= E // 4)
    check(2 + 1 - 192 // 8 == -21 and 2 + 2 - 384 // 32 == -8)
    return "all 16 copy subsets with 3 affine shifts, slot projections and capped list law"


def many_entry_lengths():
    for i in range(1, 167):
        c = F(i, 1000)
        for j in range(10):
            delta = F(j, 10) * (1 - 6 * c) / 2
            A = (1 + 2 * c - 2 * delta) / 3
            B = 2 * A - 4 * c
            e = min(B, 1 - 6 * c - 2 * delta)
            l = 1 - delta - A
            u = l - c - max(0, B - A)
            check(l - B == 2 * c + delta and A - 2 * c == B / 2)
            check(e == 1 - 2 * delta - 2 * A - 2 * c + min(A, B))
            check(e == B + u - (1 - l + c))
            check(e > 0 and l > B > 0 and u > 0 and l + c < 1 - delta)
            if j == 0:
                check((e > (1 - 5 * c) / 2) == (c < F(1, 7)))
                check((e == B) == (c <= F(1, 10)))
    for c in (F(1, 10), F(1, 7), F(1, 6)):
        e = min((2 - 8 * c) / 3, 1 - 6 * c)
        check(e == {F(1, 10): F(2, 5), F(1, 7): F(1, 7), F(1, 6): F(0)}[c])
    # Round explicitly at xi=1/10. Illustrative constants gamma=2^-16,
    # alpha=2^-16, kappa=2^-512, zeta=2^-80, kappa'=2^-1024.
    r = 153600
    n = 1 << r
    z = 1 << ceiling_log(r + 3, 2)
    cases = ((F(1, 512), F(0)), (F(1, 16), F(1, 16)), (F(1, 10), F(0)),
             (F(1, 8), F(0)), (F(3, 20), F(1, 100)))
    degrees = set()
    for c, delta in cases:
        A = (1 + 2 * c - 2 * delta) / 3
        B = 2 * A - 4 * c
        e = min(B, 1 - 6 * c - 2 * delta)
        check(all((r * f).denominator == 1 for f in (A, B, e, delta, c)))
        M, s, budget = (1 << int(r * f) for f in (A, c, 1 - delta))
        E, mu = 1 << (int(B * r) - 512), 1 << (int(e * r) - 1024)
        lam = budget // (M << 16)
        w, u0 = lam // (4 * s), budget // (80 * z)
        D, K = 16 * max(1, E // M), 256 * s
        degrees.add(D > 16)
        u = lam // ((K * D) << 80)
        d = (E // 8) * u
        ell_upper = 5 * (mu // 64) + 2 * ((n + w - 1) // w) * mu
        check(32 * ell_upper <= d and min(u, d) > 0 and u & (u - 1) == d & (d - 1) == 0)
        check(E.bit_length() <= u and mu <= E)
        check(10 * (128 * M * lam + z + 2 * u0 * z + 2 * (mu // 64)) <= budget)
        check(max(64 * lam * s, w * (1 + s * s)) < u0)
        check(E * (1 + 2 * K ** 4) * 2 ** 384 < M * M)
        check((K ** 2 + ((128 * s ** 2 + 128 * K * s) << 50)) * 2 ** 192 < M)
        m0 = 1 << ((lam // (100 << 16)).bit_length() - 1)
        L = 4 + 2 * D + 2 * K * D
        guesses = (lam >> 49) + 8 * L * (u + 1)
        check(2 * u <= m0 and 2048 * guesses <= m0)
        overhead = guesses + E.bit_length() + 2 * E * (M.bit_length() - 1) + 8
        check(overhead + m0 // 512 < (m0 // 128) // 2)
        check(overhead + m0 // 512 + 2 * (m0 // 128) < lam >> 16)
        check(2 * ell_upper + 4 - d // 4 <= -(d // 8))
    check(degrees == {False, True})
    return "multi-entry exponent breakpoints, 1660 rational powers and 5 exact integer packings"


def public_lists_and_outer_code():
    # Check the split-fiber equation and its multiplicity, at q = 2,4,8.
    for poly in (0b111, 0b10011, 0b1000011):
        f = BinaryField(poly)
        q = 1 << (f.degree // 2)
        sub = {x for x in f.elements if f.power(x, q) == x}
        check(len(sub) == q)
        traces = Counter(f.power(x, q) ^ x for x in f.elements)
        check(set(traces) == sub and set(traces.values()) == {q})
        for x in set(f.elements) - sub:
            denom = f.power(x, q - 1) ^ 1
            val = f.mul(f.power(x, q), f.power(denom, f.q - 2))
            check(val != 0 and val in sub)
            check(f.mul(val, f.power(x, q) ^ x) == f.power(x, q + 1))
            roots = [y for y in f.elements if f.power(y, q) ^ y == val]
            check(len(roots) == q and not sub.intersection(roots))
        for j in range(1, 7):
            check((q * q - q) * q ** (j - 1) == (q - 1) * q ** j)
    for rho in (F(1, 2), F(1, 40), F(1, 400)):
        q = 2
        while (q - 1) * rho < 256:
            q *= 2
        z = 2 * (q.bit_length() - 1)
        for j in range(1, 6):
            g = q ** j
            length = (q - 1) * g
            v0 = int(rho * length / 32)
            check(v0 - 2 * g + 1 >= rho * length / 64 > 0)
            check(length - 2 * v0 > 1)
            for budget in (ceil(8 * z * length / rho), ceil(8 * q * z * length / rho) - 1):
                check(rho * budget / (8 * q) < z * length <= rho * budget / 8)
                cols = budget // (z * length)
                usable = cols * z * (length - length // (q ** 2) - 2 * (v0 + 1))
                check(usable >= (1 - rho) * budget)
                check(rho ** 2 * budget / (512 * q * z) <= v0 - 2 * g + 1)
            m = q ** (j - 1)
            H = j * q * m * (1 + q * m)
            bound = H + 2 * H * (m + 1) ** 2
            p0 = 1
            while p0 <= H + bound + 1:
                p0 *= q ** 2
            check(p0 > bound and p0 * (v0 + 1) > p0 * v0 + H + bound)
    # Rectangular degree budgets for a universal public list. Illustrative
    # choices of constants are deliberately loose, with all logs integral.
    check(1 - 8 * F(1, 512) == F(63, 64))
    for h in (8, 16, 80, 320, 1024):
        s = 1 << h
        M = (1 << 640) * s ** 6
        E = (1 << 100) * M * s ** 2
        K = 256 * s
        D = 16 * E // M
        check(E * (1 + 2 * K ** 4) * 2 ** 384 < M ** 2)
        check(2 * M * K * (2 * M + 1).bit_length() < E)
        bad = M * (K ** 2 + ((128 * s ** 2 + 128 * K * s) << 50))
        check(8 * bad <= E)
        n = (1 << 4096) * s ** 10
        lam = n // (M << 16)
        w = lam // (4 * s)
        u = lam // ((K * D) << 80)
        mu = n // ((1 << 2048) * s ** 8)
        d = E // 8 * u
        check(32 * (5 * (mu // 64) + 2 * ((n + w - 1) // w) * mu) <= d)
        check(E.bit_length() < u and 4 * w * s <= lam)
        check(128 * M * lam + 2 * (mu // 64) <= n // 40)
        check(max(64 * lam * s, w * (1 + s * s)) <= n >> 128)
        check((lam >> 49) + 8 * (4 + 2 * D + 2 * K * D) * (u + 1) < lam >> 36)
    return "tower fibers, outer-code rate and pole margins, fixed-list counting and key length"


# Signed interpolation, scattered headers and the channel comparison.
def bits(n):
    return bin(n).count("1")


def sgn(x):
    return (-1) ** (bits(x) % 2)


def mask_subsets(items):
    return (tuple(x for j, x in enumerate(items) if (mask >> j) & 1)
            for mask in range(1 << len(items)))


def lagrange_zero(m):
    # Integer nodes m through 2m. Scaling all nodes does not change the weights.
    w = []
    for j in range(m + 1):
        a = F(1)
        for i in range(m + 1):
            if i != j:
                a *= F(m + i, i - j)
        w.append(a)
    for k in range(m + 1):
        check(sum(a * (m + j) ** k for j, a in enumerate(w)) == int(k == 0),
              "interpolation of monomials")
    check(sum(map(abs, w)) <= 12 ** m, "absolute weights")
    return w


def exposed(edges, deleted, limit):
    """Follow the truncated decision tree on one deletion mask."""
    seen = 0
    successes = 0
    for e in edges:
        if seen & deleted & e:
            continue
        if successes == limit:
            return 0, bits(seen)
        seen |= e
        if not (deleted & e):
            return 0, bits(seen)
        successes += 1
    return 1, bits(seen)


def check_thinning():
    for m in range(1, 19):
        lagrange_zero(m)
    n = 4
    r, limit = 2, 1
    m = r * limit
    q0 = F(1, 16 * r * 12 ** r)
    nodes = [q0 * F(m + i, m) for i in range(m + 1)]
    weights = lagrange_zero(m)
    laws = [[q ** k * (1-q) ** (n-k) for k in range(n+1)] for q in nodes]
    # All failure hypergraphs of rank <=2, including zero-size failed tests.
    all_edges = [a for a in range(1 << n) if bits(a) <= r]
    count = 0
    for failed in mask_subsets(all_edges):
        exact, trunc = [0] * (n+1), [0] * (n+1)
        for mask in range(1 << n):
            ok = int(all(e & mask for e in failed))
            approx, queries = exposed(failed, mask, limit)
            check(queries <= m and approx <= ok, "decision tree")
            exact[bits(mask)] += ok
            trunc[bits(mask)] += approx
        values = [[sum(i*j for i, j in zip(h, law)) for law in laws]
                  for h in (exact, trunc)]
        for x, y in zip(*values):
            check(0 <= x-y <= (2*r*q0) ** limit, "truncation loss")
        extrapolated = [sum(x*y for x, y in zip(row, weights)) for row in values]
        check(extrapolated[1] == int(not failed), "truncated polynomial at zero")
        check(abs(extrapolated[0] - int(not failed)) <= F(1, 8) ** limit,
              "interpolation estimate")
        count += 1
    # In a larger example, discard the small masks by an exact binomial sum.
    r, n = 1, 4096
    q0 = F(1, 16 * r * 12 ** r)
    threshold = (n*q0/2).__ceil__()
    for q in [q0, 2*q0]:
        p = q.numerator
        d = q.denominator
        bad = sum(comb(n, k) * p**k * (d-p)**(n-k) for k in range(threshold))
        # Since the cutoff is <= q*n/2, the binomial lower-tail bound is
        # at most 1/(1 + q0*n/8) by exp(x) >= 1+x.
        check(F(bad, d**n) <= 1/(1+q0*n/8), "discarded-mask tail")
    return "Conjunctions: %d failure families, degrees 1..18, binomial tail" % count


def gf_mul(a, b, poly):
    top = 1 << (poly.bit_length() - 1)
    out = 0
    while b:
        if b & 1:
            out ^= a
        b >>= 1
        a <<= 1
        if a & top:
            a ^= poly
    return out


def check_fields():
    # Shift comparison for every shift and projection length in GF(16).
    q, poly = 16, 0b10011
    table = [[gf_mul(a, b, poly) for b in range(q)] for a in range(q)]
    for v in table[1:]:
        check(sorted(v) == list(range(q)), "GF(16) field multiplication")
    for u, v in product(range(q), repeat=2):
        if not (u or v):
            continue
        for e in range(1, 5):
            z = 1 << e
            h = Counter((table[a][b] % z, table[a ^ u][b ^ v] % z)
                        for a, b in product(range(q), repeat=2))
            err = sum(abs(h[a, b] - q*q//(z*z))
                      for a, b in product(range(z), repeat=2))
            check(err <= q*z, "shift estimate in full norm")
    # Row permutations, including the duplicated multiplier 1.
    for i, j in combinations(range(q), 2):
        joint = Counter((table[a or 1][i] ^ b, table[a or 1][j] ^ b)
                        for a, b in product(range(q), repeat=2))
        for y in range(q):
            row = [joint[x, y] for x in range(q)]
            check(max(row) <= 2 and row[y] == 0 and sum(row) == q,
                  "conditional affine row")
    # Explicit 3-wise Pauli label law on eight sites, projected from GF(8).
    def mul(a, b):
        return gf_mul(a, b, 0b1011)
    samples = [tuple((a ^ mul(x, b ^ mul(x, c))) & 3 for x in range(8))
               for a, b, c in product(range(8), repeat=3)]
    for positions in combinations(range(8), 3):
        hist = Counter(tuple(row[i] for i in positions) for row in samples)
        check(len(hist) == 64 and set(hist.values()) == {8}, "three-wise Pauli law")
    # Nontrivial Fourier biases of the two-field-element physical offset.
    labels = [mul(a, b) | (mul(a, mul(b, b)) << 3)
              for a, b in product(range(8), repeat=2)]
    for t in range(1, 64):
        check(abs(sum(sgn(t & z) for z in labels)) <= len(labels)*2//8, "offset")
    return "Fields: 255 nonzero shifts, conditional layouts, polynomial labels, offset"


def check_graph():
    # Exhaust condition 1 on small bipartite graphs, with both orientations.
    n = 4
    edges = [(i, j) for i in range(2) for j in range(2, n)]
    lists = [x for x in range(1 << n) if bits(x) <= 2]
    total = clean = 0
    for L in product(lists, repeat=n):
        for graph in mask_subsets(edges):
            for i, j in graph:
                total += 1
                a, b = 1 << i, 1 << j
                if any(row & a and row & b for row in L):
                    continue
                if L[i] & b or L[j] & a:
                    continue
                if any((L[u] & a and L[v] & b) or (L[u] & b and L[v] & a)
                       for u, v in graph if (u, v) != (i, j)):
                    continue
                cross = [(u, v) for u, v in graph
                         if (L[u] | L[v]) & (a | b) == a | b]
                check(cross in ([], [(i, j)]), "joint edge")
                if cross:
                    check(L[i] & a and L[j] & b, "orientation")
                clean += 1
    # All choices of one witness other than itself for each of five targets.
    # Also tests the expectation behind the directed row cut.
    size = 5
    for witnesses in product(*[tuple(j for j in range(size) if j != i)
                               for i in range(size)]):
        hits = [sum(((red >> j) & 1) and not ((red >> i) & 1)
                    for i, j in enumerate(witnesses)) for red in range(1 << size)]
        check(sum(hits) == size * 2**(size-2), "witness coloring average")
        check(8 * sum(8*x >= size for x in hits) >= len(hits), "coloring tail")
    # Whole-set removal must leave supports below rank, even with overlaps.
    choices = [m for m in range(1 << 6) if bits(m) == 3]
    for fam in combinations(choices, 4):
        deleted = 0
        for e in fam:
            if not (e & deleted):
                deleted |= e
        check(all(bits(e & ~deleted) < 3 for e in fam), "expurgation")
    return ("Graphs: %d edge/list tests, %d retained, row cuts and expurgation"
            % (total, clean))


def check_filters():
    # Independent enumeration of both lines of the seed filter with a u-dependent raw law.
    # The accepted effect depends on the actual output transcript and both guesses.
    for x in range(4):
        masses = [F(0), F(0)]
        tests = [F(0), F(0)]
        direct = [F(0), F(0)]
        for u, y in product(range(4), repeat=2):
            prob = F(1 + ((x + y + 2*u) % 4), 10)
            true_u = (3*x + 1) % 4
            shifted = (u if y == x else (3*y + 1) % 4)
            for side, weight in enumerate([int(true_u == u), F(1, 4)]):
                direct[side] += prob * weight * (x + u + 2*shifted + y)
                for out in range(4):
                    filt = weight * (int(out == u) if y == x else
                                     int(out == (3*y + 1) % 4))
                    masses[side] += prob * filt
                    tests[side] += prob * filt * (x + u + 2*out + y)
        check(masses == [1, 1] and tests == direct, "guess filters")
    # Choose an unaffected address copy, verify every copy, and compare the
    # accepted decision with reading a fixed copy first.
    for m in range(7):
        for touched in range((1 << 7)-1):
            free = next(j for j in range(7) if not (touched >> j) & 1)
            for z in range(1 << 7):
                a, b = (z >> free) & 1, (z >> m) & 1
                def valid(bit):
                    return bit if z == bit * 127 else None
                check(valid(a) == valid(b), "address completeness")
    return "Filters: guess reconstruction, branch mass and address consistency"


def pauli(vec, x, z):
    """Real X^x Z^z, phases cancel in each branch of a channel."""
    return [sgn(z & (j ^ x))*vec[j ^ x] for j in range(len(vec))]


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def check_bell_and_erasure():
    # [[4,2,2]] coset code, columns divided by sqrt(2). No floating point.
    cols = [[int(z == x or z == (x ^ 15)) for z in range(16)] for x in (0, 3, 5, 6)]
    for site in range(4):
        def idx(rest, y):
            lo = (1 << site) - 1
            return (rest & lo) | (y << site) | ((rest & ~lo) << 1)
        J = [[v[idx(z, y)] for z in range(8)] for y in range(2) for v in cols]
        for i, j in product(range(8), repeat=2):
            check(dot(J[i], J[j]) == int(i == j), "exterior isometry")
        # Entangled arbitrary vectors with a 2-dimensional reference.
        for seed in range(9):
            psi = [[((z+5*d+1)**2 + (5+seed)*z + seed*d) % 19 - 9
                    for z in range(16)] for d in range(2)]
            left = [dot(psi[d], v) for d in range(2) for v in cols]
            right = [sum(psi[d][idx(z, y)] * J[4*y+i][z]
                         for z, y in product(range(8), range(2)))
                     for d, i in product(range(2), range(4))]
            check(left == right, "Bell contraction with reference")
        # Exact depolarization on any one site. Pi has denominator 2.
        total = [[0]*16 for _ in range(16)]
        for x, z in product([0, 1 << site], repeat=2):
            for v in cols:
                a = pauli(v, x, z)
                for i, j in product(range(16), repeat=2):
                    total[i][j] += a[i]*a[j]
        for i, j in product(range(16), repeat=2):
            check(total[i][j] == 2*int(i == j), "Dep(Pi)=I/4")
        # Replacing all but the site by normalized identity leaves a full
        # identity with the correct reference on each logical matrix unit.
        for i, j, a, b in product(range(4), range(4), range(2), range(2)):
            num = sum(cols[i][idx(z, a)]*cols[j][idx(z, b)] for z in range(8))
            check(num == int(i == j and a == b), "unmasked positions with reference")

    # Check exact erasure for a field CSS check matrix in GF(8), 2 rows, 8 sites.
    mul = lambda x, y: gf_mul(x, y, 0b1011)
    rows = [[1]*8, list(range(8))]
    for row, other in product(rows, repeat=2):
        acc = 0
        for a, b in zip(row, other):
            acc ^= mul(a, b)
        check(acc == 0, "self-orthogonal checks")
    for i, j in combinations(range(8), 2):
        images = {(a ^ b, mul(a, i) ^ mul(b, j)) for a, b in product(range(8), repeat=2)}
        check(len(images) == 64, "full-rank column pair")
    return "Data: CSS projections, Bell factorization, reference decoupling and erasure"


def check_tags():
    # One qubit per register. Convention x, zero, plus from low to high.
    passes = Counter()
    for A, B, C in product(range(2), repeat=3):
        def forward(num):
            x, y, t = num & 1, (num >> 1) & 1, num >> 2
            return (x ^ (B*t)) | ((y ^ A*x ^ C*t) << 1) | (t << 2)
        perm = [forward(i) for i in range(8)]
        check(sorted(perm) == list(range(8)), "tag permutation")
        code = [[int(j == perm[i] or j == perm[i+4]) for j in range(8)] for i in (0, 1)]
        for x, z in product(range(8), repeat=2):
            a, b, c = x & 1, (x >> 1) & 1, x >> 2
            d, e, f = z & 1, (z >> 1) & 1, z >> 2
            good = not (b ^ A*(a ^ B*c) ^ C*c or f ^ B*d ^ C*e)
            for logical in code:
                acted = pauli(logical, x, z)
                num = sum(dot(acted, v)**2 for v in code)
                check(num == 4*good, "two measured syndromes")
            passes[x, z] += good
    check(passes[0, 0] == 8, "honest tags")
    check(max(count for pair, count in passes.items() if pair != (0, 0)) <= 4,
          "nonidentity checks")
    return "Tags: 512 key/Pauli combinations, both basis messages"


def check_adaptive_query():
    # Use five different GF(8) points. Two check rows leave one logical
    # field symbol. A first answer picks one of four sites for a second read.
    def mul(a, b):
        return gf_mul(a, b, 0b1011)

    points = range(5)
    scale = []
    for x in points:
        denom = 1
        for y in points:
            if x != y:
                denom = mul(denom, x ^ y)
        roots = [a for a in range(8) if mul(mul(a, a), denom) == 1]
        check(len(roots) == 1, "Lagrange square root")
        scale.append(roots[0])
    rows = [scale, [mul(scale[x], x) for x in points],
            [mul(scale[x], mul(x, x)) for x in points]]
    for i, j in product(range(2), range(3)):
        acc = 0
        for x in points:
            acc ^= mul(rows[i][x], rows[j][x])
        check(acc == 0, "cosets lie in the check kernel")
    code = []
    for logical, a, b in product(range(8), repeat=3):
        word = tuple(mul(scale[x], a ^ mul(x, b ^ mul(x, logical))) for x in points)
        code.append((logical, word))
    # Each pair is uniform. Distinct basis summands, even across logical
    # words, have distinct complements so every off-diagonal term vanishes.
    for pair in combinations(points, 2):
        rest = {tuple(word[x] for x in points if x not in pair) for _, word in code}
        seen = {(logical, word[pair[0]], word[pair[1]]) for logical, word in code}
        check(len(rest) == len(seen) == len(code), "two-site erasure with reference")
    for key in range(8):
        dist = Counter()
        for logical, word in code:
            first = word[0] ^ key
            site = 1 + (first % 4)
            second = word[site] ^ mul(key, site)
            dist[logical, first, second] += 1
        check(len(dist) == 512 and set(dist.values()) == {1}, "adaptive query")
    return "Adaptive reads: GF(8) CSS, every two-site marginal, 4096 transcripts"


def check_record_twirl():
    # Arbitrary non-diagonal two-qubit branch matrices and a reference qubit.
    # We use unnormalized integer matrices. Scaling to contractions cancels.
    def kraus(y, i, j):
        return (1+5*y+3*i+2*j+i*j+y*j) % 7 - 3

    def projected(y, vec):
        return [sum(kraus(y, i, j)*vec[j+4*d] for j in range(4))
                for d, i in product(range(2), range(4))]

    def rank_one(v):
        return [x*y for x in v for y in v]

    def add(a, b):
        return [x+y for x, y in zip(a, b)]

    v = [3, -1, 2, 1, 1, 4, -3, 2]
    paulis = list(product(range(4), repeat=2))
    # Every fixed record has its own changed set, with a fixed correction on it.
    for y in range(4):
        untouched = 3 ^ y
        reference = None
        for qx, qz in paulis:
            subtotal = [0]*64
            true_output = [0]*64
            for x, z in paulis:
                inp = pauli(v, x ^ qx, z ^ qz)
                after = projected(y, inp)
                a = pauli(after, ((x ^ qx) & untouched) ^ y,
                          ((z ^ qz) & untouched) ^ (y & 2))
                subtotal = add(subtotal, rank_one(a))
                true_output = add(true_output, rank_one(pauli(a, qx & y, qz & y)))
            if reference is None:
                reference = subtotal
            check(reference == subtotal, "independent before residual correction")
            if y == 0:
                # Pauli coefficient of a two-qubit matrix has denominator 4.
                target = [0]*64
                for x, z in paulis:
                    num = sum(sgn(j & z)*kraus(y, j ^ x, j) for j in range(4))
                    target = add(target, [num*num*t for t in rank_one(pauli(v, x, z))])
                check(target == true_output, "subinstrument Pauli average")
    # Restrict a column with a two-dimensional environment, and compare its
    # averaged conjugate with the identity times the environment-valued trace.
    for mask in range(4):
        col = [[[((d+1)*7+3*i+j+i*j) % 11 - 5 if mask & (1 << d) else 0
                 for j in range(2)] for i in range(2)] for d in range(2)]
        for a in col:
            for i, j in product(range(2), repeat=2):
                num = sum(sgn((i ^ j) & z)*a[i ^ x][j ^ x]
                          for x, z in product(range(2), repeat=2))
                check(num == 2*int(i == j)*(a[0][0] + a[1][1]), "restricted intertwiner")
    return "Channels: 4 record patterns, 16 offsets, Pauli twirl, restricted columns"


def check_exponents():
    cases = [F(a, b) for b in range(2, 27) for a in range(b)]
    cases += [1-F(1, x) for x in (50, 100, 256, 1024)]
    for c in cases:
        eps = 1-c
        alpha = eps/100
        h = (10/eps).__ceil__() + 4
        r = 32*h
        check(2 - (r//32)*eps/2 <= -2, "union over all wire/controller pairs")
        check(c+16*alpha-1 <= -eps/2, "support probability")
        check(c+20*alpha < 1-alpha, "available columns")
        check(c+7*alpha < c+12*alpha, "address repetitions")
        check(c+8*alpha < c+15*alpha < 1, "tracial allowance")
        check(3*alpha+4*alpha+1-9*alpha < 1, "bank space")
        check(2*alpha < 3*alpha and 3*alpha/2 < 4*alpha, "first comparison")
        # C=16r+8 > 4(log2(12^r)+1). Work symbolically on the small exponent.
        # eta = q0/(64*C). The bound -ln(1-q0/2) >= q0/2 and ln C <= C
        # bounds the stage growth by 1/32. For very large r, avoid floats.
        C = 16*r+8
        check(C > 4*(4*r+1) and F(2, 64) < F(1, 8), "order growth")
        check(F(1, 4)+F(1, 8) < 1-F(1, 8), "stage order vs retained variables")
        if r < 5000:
            eta = F(1, 16*r*(12**r)*64*C)
            check(0 < eta < F(1, 8), "eta range")
            check(1-eta < 1-eta/2 < 1-eta/4 < 1, "seed and word space")
            check(F(1, 3) < 1-eta and eta/8 < 1-eta/2, "mask cost")
        tau = F(1, 1000*r)
        p = tau/(2000*r)
        check(2*p*r < tau/8, "binomial packing gap")
        check(F(1, 4)-F(2, 1000)-tau*r > F(1, 5), "positive edge margin")
    # In the simultaneous family the graph search uses h^2 <= log_2 n.
    # The conflict exponent h^2/r^6 must dominate log_2 W = alpha log_2 n.
    for j in (2, 4, 8, 16, 32, 64, 128, 256):
        r = 32 * (10*j + 4)
        alpha = F(1, 100 * j**10)
        check(21 * alpha < F(1, j), "uniform cone budget")
        check(2 - F(r // 32, 2*j) <= -2, "uniform support tail")
        check(alpha * r**6 <= F(384**6, 100*j**4), "graph packing scale")
        check(F(1, 4) + F(1, 32) < F(3, 8), "iterated deletion order")
    return "%d rational depths including c=1023/1024, simultaneous budgets" % len(cases)


def verify():
    tests = (powers, graph_constants, copied_labels, field_checks, six_queries,
             small_operator_checks, geometry_and_limits, cones, lattice,
             css_and_packets, shifts, paired_walk, alternating, selector,
             operators, syndrome, channel_checks, exponent_checks, finite_lengths,
             constant_distance, many_entries, many_entry_lengths,
             public_lists_and_outer_code, manuscript,
             check_thinning, check_fields, check_graph, check_filters,
             check_bell_and_erasure, check_adaptive_query, check_tags,
             check_record_twirl, check_exponents)
    descriptions = {
        powers: "packet lengths, entropy margins and error exponents",
        graph_constants: "affine graph and expansion constants",
        copied_labels: "copied labels, binary rank and simplex sampling",
        field_checks: "finite-field orthogonality, two shears and CSS checks",
        six_queries: "six-query colors and short header margins",
        small_operator_checks: "Pauli averages, the Bell comparison and the swap sign",
        geometry_and_limits: "mesh traffic, geometric rates and converse bounds",
    }
    for i, test in enumerate(tests, 1):
        description = test()
        print("PASS %02d  %s" % (i, description or descriptions.get(test, test.__name__)))
    print("PASS %d/%d groups. The general proofs remain analytic."
          % (len(tests), len(tests)))


if __name__ == "__main__":
    verify()
