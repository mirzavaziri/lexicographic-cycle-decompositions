#!/usr/bin/env python3
"""Cycle decompositions of lexicographic products G[H], checked edge by edge.

Hajos' conjecture says that an Eulerian graph on n vertices splits into at most floor((n-1)/2) cycles.
For a Hamilton-decomposable G and an Eulerian H this script builds explicit cycle decompositions of the
lexicographic product G[H] (translation layers, the absorption of the copies of each cycle of H into
one cycle, and layered absorptions from complete mappings of abelian groups) and checks every one of
them directly: the pieces must be cycles and must use every edge of G[H] exactly once. It also checks
the parity obstruction for layered absorptions by exhaustive search in small cases.

Python 3.8 or later, standard library only. Each line is PASS or FAIL; the exit status is 0 iff all pass.

    python3 lexicographic_cycle_decompositions.py          # all checks
    python3 lexicographic_cycle_decompositions.py --quick  # smaller ranges
"""
import random
import sys
import time
from itertools import combinations, permutations, product
from math import gcd

RESULTS = []
T0 = time.time()


def check(name, ok, detail=''):
    RESULTS.append(bool(ok))
    print(('PASS' if ok else 'FAIL') + '  ' + name + (('   [' + detail + ']') if detail else ''), flush=True)


def section(title):
    print('\n== ' + title + '  (%.1f s)' % (time.time() - T0), flush=True)


# ---------------------------------------------------------------- graphs as sets of edges

def E(u, v):
    return frozenset((u, v))


def cycle_edges(c):
    return [E(c[i], c[(i + 1) % len(c)]) for i in range(len(c))]


def complete(n):
    return {E(u, v) for u, v in combinations(range(n), 2)}


def degrees(edges):
    d = {}
    for e in edges:
        for x in e:
            d[x] = d.get(x, 0) + 1
    return d


def components_of_2regular(edges):
    """The cycles (vertex sets) of a 2-regular edge set, or None if some degree is not 2."""
    edges = set(edges)
    if any(x != 2 for x in degrees(edges).values()):
        return None
    adj = {}
    for e in edges:
        u, v = tuple(e)
        adj.setdefault(u, []).append(v)
        adj.setdefault(v, []).append(u)
    seen, comps = set(), []
    for s in adj:
        if s in seen:
            continue
        comp, stack = set(), [s]
        while stack:
            x = stack.pop()
            if x in comp:
                continue
            comp.add(x)
            stack.extend(adj[x])
        seen |= comp
        comps.append(comp)
    return comps


def is_cycle(edges):
    c = components_of_2regular(edges)
    return c is not None and len(c) == 1 and len(edges) >= 3


def is_decomposition(graph_edges, pieces):
    """Every piece is an edge set; together they use each edge of the graph exactly once."""
    used = set()
    total = 0
    for p in pieces:
        total += len(p)
        used |= set(p)
    return total == len(used) and used == set(graph_edges)


def lex(G_vertices, G_edges, H_vertices, H_edges):
    out = set()
    for g in G_vertices:
        for e in H_edges:
            a, b = tuple(e)
            out.add(E((g, a), (g, b)))
    for e in G_edges:
        g, gg = tuple(e)
        for a in H_vertices:
            for b in H_vertices:
                out.add(E((g, a), (gg, b)))
    return out


def walecki(k):
    """K_{2k+1} on Z_{2k} and the point 2k (for infinity): cycles W_0, ..., W_{k-1}."""
    m, inf = 2 * k, 2 * k
    out = []
    for i in range(k):
        c = [inf, i]
        for j in range(1, k):
            c += [(i + j) % m, (i - j) % m]
        c.append((i + k) % m)
        out.append(c)
    return out


def is_linear_forest(edges):
    d = degrees(edges)
    if any(x > 2 for x in d.values()):
        return False
    parent = {}

    def find(x):
        while parent.get(x, x) != x:
            x = parent[x]
        return x

    for e in edges:
        u, v = tuple(e)
        ru, rv = find(u), find(v)
        if ru == rv:
            return False
        parent[ru] = rv
    return True


# ---------------------------------------------------------------- translation layers

def layer(C, d, m):
    """L_C(d): edges (g_t, h)(g_{t+1}, h + d_t)."""
    n = len(C)
    return {E((C[t], h), (C[(t + 1) % n], (h + d[t]) % m)) for t in range(n) for h in range(m)}


def d_seq(y, n, m):
    if n % 2:
        d = [1 - 2 * y, y, y] + [y, -y] * ((n - 3) // 2)
    else:
        d = [1 - y, 1 - y, y, y] + [y, -y] * ((n - 4) // 2)
    return [x % m for x in d]


# ---------------------------------------------------------------- the absorption construction

def absorption(Gcycles, m, D, R):
    """Cycle decomposition of G[H] from a Hamilton decomposition of G (odd m), a cycle decomposition D of
    H (vertex lists over 0..m-1) and a rainbow linear forest R (R[j] an edge of D[j]).
    Returns (pieces, F, Ms, labelling, Hedges) where every piece is a cycle except F."""
    s = len(D)
    n = len(Gcycles[0])
    # labelling: the paths of R first, along the path, then the other vertices
    radj = {}
    for a, b in R:
        radj.setdefault(a, []).append(b)
        radj.setdefault(b, []).append(a)
    lab, nxt = {}, 0
    for v in sorted(radj):
        if v in lab or len(radj[v]) != 1:
            continue
        prev, cur = None, v
        while cur is not None:
            lab[cur] = nxt
            nxt += 1
            step = [w for w in radj[cur] if w != prev and w not in lab]
            prev, cur = cur, (step[0] if step else None)
    for v in range(m):
        if v not in lab:
            lab[v] = nxt
            nxt += 1
    D = [[lab[v] for v in c] for c in D]
    R = [tuple(sorted((lab[a], lab[b]))) for a, b in R]
    assert all(b == a + 1 for a, b in R)
    U = {a: j for j, (a, b) in enumerate(R)}
    Hedges = {e for c in D for e in cycle_edges(c)}
    if n % 2:
        o = ['+', '+'] + ['-' if t % 2 == 0 else '+' for t in range(2, n)]
    else:
        o = ['+', '+', '+'] + ['-' if t % 2 else '+' for t in range(3, n)]

    def xy(u, t):
        return (u + 1, u) if o[t] == '+' else (u, u + 1)

    pieces = []
    for i, C in enumerate(Gcycles):
        for y in range(m):
            if i == 0 and y == 0:
                continue
            pieces.append(layer(C, d_seq(y, n, m), m))
    C = Gcycles[0]
    L = layer(C, d_seq(0, n, m), m)
    Jj = {j: set() for j in range(s)}
    for u, j in U.items():
        for t in range(n):
            e = E((C[t], xy(u, t)[1]), (C[(t + 1) % n], xy(u, (t + 1) % n)[0]))
            assert e in L
            Jj[j].add(e)
    J = set().union(*Jj.values()) if s else set()
    K = {E((C[t], u), (C[t], u + 1)) for u in U for t in range(n)}
    F = (L - J) | K
    Ms = []
    for u, j in U.items():
        Mj = set(Jj[j])
        for t in range(n):
            for e in cycle_edges(D[j]):
                if e != E(u, u + 1):
                    a, b = tuple(e)
                    Mj.add(E((C[t], a), (C[t], b)))
        Ms.append((j, Mj))
    return pieces, F, Ms, lab, Hedges


def run_absorption(Gverts, Gcycles, m, D, R):
    """Build and check; return (ok, number of cycles, expected mr + s + eps)."""
    n, r, s = len(Gcycles[0]), len(Gcycles), len(D)
    pieces, F, Ms, lab, Hedges = absorption(Gcycles, m, D, R)
    Gedges = {e for c in Gcycles for e in cycle_edges(c)}
    prod_edges = lex(Gverts, Gedges, range(m), Hedges)
    ok = all(is_cycle(p) and len(p) == n * m for p in pieces)
    ok &= all(is_cycle(Mj) and len(Mj) == n * len(D[j]) for j, Mj in Ms)
    comps = components_of_2regular(F)
    v = 1 if n % 2 else 2
    ok &= comps is not None and len(comps) == gcd(v, m - s)
    ok &= comps is not None and all({x[0] for x in c} == set(Gverts) for c in comps)
    ok &= is_decomposition(prod_edges, pieces + [F] + [Mj for _, Mj in Ms])
    count = len(pieces) + len(Ms) + (len(comps) if comps else 0)
    eps = 1 if (n % 2 == 0 and s % 2 == 1) else 0
    maxdeg = max(degrees(prod_edges).values())
    return ok, count, m * r + s + eps, maxdeg, len(prod_edges), n * m


def random_eulerian_decomposition(m, rng, ncycles):
    """Edge-disjoint random cycles on 0..m-1 (their union is Eulerian)."""
    used, D = set(), []
    tries = 0
    while len(D) < ncycles and tries < 2000:
        tries += 1
        L = rng.randint(3, m)
        c = rng.sample(range(m), L)
        es = cycle_edges(c)
        if any(e in used for e in es):
            continue
        used |= set(es)
        D.append(c)
    return D


def rainbow_forest(D):
    """A rainbow linear forest by backtracking, or None."""
    choice = []

    def rec(j):
        if j == len(D):
            return True
        for e in cycle_edges(D[j]):
            choice.append(e)
            if is_linear_forest(choice) and rec(j + 1):
                return True
            choice.pop()
        return False

    return [tuple(sorted(e)) for e in choice] if rec(0) else None


# ---------------------------------------------------------------- permutations and Latin squares

def compose(p, q):
    """p after q (p o q), permutations as tuples."""
    return tuple(p[q[x]] for x in range(len(q)))


def cycle_type(p, skip=None):
    seen, out = set(), []
    for x in range(len(p)):
        if x in seen or x == skip:
            continue
        L, y = 0, x
        while y not in seen:
            seen.add(y)
            y = p[y]
            L += 1
        out.append(L)
    return sorted(out)


def sign(p):
    return (-1) ** sum(L - 1 for L in cycle_type(p))


def latin_squares(m):
    """All Latin squares of order m as tuples of rows (each row a permutation)."""
    perms = list(permutations(range(m)))
    out = []

    def rec(rows):
        if len(rows) == m:
            out.append(tuple(rows))
            return
        for p in perms:
            if all(all(p[c] != r[c] for c in range(m)) for r in rows):
                rec(rows + [p])

    rec([])
    return out


def transposition(m, a, b):
    t = list(range(m))
    t[a], t[b] = b, a
    return tuple(t)


def layered_ok(pis, m, absorbing):
    """pis[j][t]: permutation of layer j at step t. absorbing: {j: (a, b, x0)} with the naming x_{j,0} = x0.
    Checks (L1)-(L4) through the return maps (sigma an m-cycle; Phi fixing x_{j,0} and an (m-1)-cycle)."""
    ell = len(pis[0])
    for t in range(ell):
        for h in range(m):
            if len({pis[j][t][h] for j in range(m)}) != m:
                return False
    for j in range(m):
        if j in absorbing:
            a, b, x = absorbing[j]
            tau = transposition(m, a, b)
            phi = tuple(range(m))
            for t in range(ell):
                y = b if x == a else a
                if pis[j][t][y] not in (a, b):
                    return False
                x = pis[j][t][y]            # (L2): pi(y_t) = x_{t+1}
                phi = compose(compose(pis[j][t], tau), phi)
            if x != absorbing[j][2]:
                return False
            x0 = absorbing[j][2]
            if phi[x0] != x0 or cycle_type(phi, skip=x0) != [m - 1]:
                return False
        else:
            sig = tuple(range(m))
            for t in range(ell):
                sig = compose(pis[j][t], sig)
            if cycle_type(sig) != [m]:
                return False
    return True


def layered_graph_check(pis, m, absorbing, Dcycles):
    """Build the cycles of a layered absorption along C_ell directly and check them as a decomposition of
    C_ell[K_m-bar] plus ell copies of each absorbed cycle; returns the number of cycles or None."""
    ell = len(pis[0])
    C = list(range(ell))
    pieces = []
    copies = set()
    for j in range(m):
        Lj = {E((t, h), ((t + 1) % ell, pis[j][t][h])) for t in range(ell) for h in range(m)}
        if j not in absorbing:
            if not is_cycle(Lj):
                return None
            pieces.append(Lj)
            continue
        a, b, x = absorbing[j]
        names = []
        for t in range(ell):
            y = b if x == a else a
            names.append((x, y))
            x = pis[j][t][y]
        Jj = {E((t, names[t][1]), ((t + 1) % ell, names[(t + 1) % ell][0])) for t in range(ell)}
        if not Jj <= Lj:
            return None
        Kj = {E((t, a), (t, b)) for t in range(ell)}
        Fj = (Lj - Jj) | Kj
        Mj = set(Jj)
        D = Dcycles[j]
        for t in range(ell):
            for e in cycle_edges(D):
                u, v = tuple(e)
                copies.add(E((t, u), (t, v)))
                if e != E(a, b):
                    Mj.add(E((t, u), (t, v)))
        if not (is_cycle(Fj) and len(Fj) == ell * m and is_cycle(Mj)):
            return None
        pieces += [Fj, Mj]
    blown = {E((t, h), ((t + 1) % ell, k)) for t in C for h in range(m) for k in range(m)}
    if not is_decomposition(blown | copies, pieces):
        return None
    return len(pieces)


# ---------------------------------------------------------------- abelian groups for the single absorption

def gf_mul_x(u, a):
    """Multiplication by x in GF(2^a) (a = 2: x^2+x+1, a = 3: x^3+x+1), elements as bit masks."""
    poly = {2: 0b111, 3: 0b1011}[a]
    u <<= 1
    if u >> a:
        u ^= poly
    return u


class Group:
    """A finite abelian group given by a list of factors: ('Z', q) or ('F', a) (additive group of GF(2^a))."""

    def __init__(self, factors):
        self.f = factors
        ranges = [range(q) if k == 'Z' else range(1 << q) for k, q in factors]
        self.el = list(product(*ranges))
        self.idx = {x: i for i, x in enumerate(self.el)}
        self.m = len(self.el)

    def add(self, x, y):
        return tuple(((a + b) % q) if k == 'Z' else (a ^ b) for (k, q), a, b in zip(self.f, x, y))

    def neg(self, x):
        return tuple(((-a) % q) if k == 'Z' else a for (k, q), a in zip(self.f, x))

    def zero(self):
        return tuple(0 for _ in self.f)


def group_data(m):
    """(Gamma, theta, g) for m >= 5, m != 2 (mod 4), case by case."""
    a, q = 0, m
    while q % 2 == 0:
        q //= 2
        a += 1
    if a == 0:
        G = Group([('Z', m)])
        return G, (lambda x: x), (1,)
    if m == 8:
        G = Group([('Z', 2), ('Z', 4)])
        tab = {(0, 0): (0, 0), (0, 1): (0, 1), (0, 2): (1, 3), (0, 3): (1, 0),
               (1, 0): (0, 2), (1, 1): (0, 3), (1, 2): (1, 1), (1, 3): (1, 2)}
        return G, (lambda x: tab[x]), (0, 1)
    if m == 16:
        G = Group([('Z', 4), ('Z', 4)])
        return G, (lambda v: ((v[1] + 1) % 4, (v[0] + v[1] + 3) % 4)), (1, 0)
    if q == 1:  # a >= 5: (Z2 x Z4) x GF(2^(a-3)); here only a - 3 in {2, 3}
        G = Group([('Z', 2), ('Z', 4), ('F', a - 3)])
        tab = group_data(8)[1]
        return G, (lambda v: tab((v[0], v[1])) + (gf_mul_x(v[2], a - 3),)), (0, 1, 0)
    if q == 3:
        G = Group([('F', a), ('Z', 3)])
        lam1 = 1 ^ 2  # 1 + lambda with lambda = x
        return G, (lambda v: (gf_mul_x(v[0], a) ^ lam1, v[1])), (1, 1)
    G = Group([('F', a), ('Z', q)])
    return G, (lambda v: (gf_mul_x(v[0], a), v[1])), (0, 1)


def single_absorption_perms(m):
    """Permutations pi_{c,t} (t = 0, 1, 2) on 0..m-1 for the absorption of one cycle with cut edge {g, 0}
    along a triangle, the index of the absorbing layer, the labels of g and 0, and the group."""
    G, theta, g = group_data(m)
    el, idx, add, neg = G.el, G.idx, G.add, G.neg
    z = G.zero()
    g2 = add(g, g)
    rest = [x for x in el if x not in (neg(g2), g, neg(g), z)]
    order = [neg(g2), g, neg(g), z] + rest
    delta = {order[i]: order[(i + 1) % m] for i in range(m)}
    pis = []
    for c in el:
        p0 = tuple(idx[add(x, c)] for x in el)
        p1 = tuple(idx[add(x, theta(c))] for x in el)
        p2 = tuple(idx[delta[add(x, neg(add(c, theta(c))))]] for x in el)
        pis.append([p0, p1, p2])
    return pis, idx[g], idx[g], idx[z], G


def insert_steps(pis, ell, zeta):
    """Lemma on inserting two steps: lengthen a layered absorption along C_3 to C_ell (ell odd)."""
    out = [list(p) for p in pis]
    for _ in range((ell - 3) // 2):
        for j in range(len(out)):
            z = zeta[j]
            zi = tuple(sorted(range(len(z)), key=lambda x: z[x]))
            out[j] += [z, zi]
    return out


def m4_table():
    w = lambda s: tuple(int(ch) for ch in s)
    return [[w('3012'), w('1023'), w('1023')], [w('1320'), w('0132'), w('0231')],
            [w('0231'), w('3201'), w('3102')], [w('2103'), w('2310'), w('2310')]]


def complete_mapping_exists(add, el):
    n = len(el)
    used, sums = set(), set()

    def rec(i):
        if i == n:
            return True
        x = el[i]
        for y in el:
            s = add(x, y)
            if y in used or s in sums:
                continue
            used.add(y)
            sums.add(s)
            if rec(i + 1):
                return True
            used.discard(y)
            sums.discard(s)
        return False

    return rec(0)


# ---------------------------------------------------------------- data from the game

GAME_LEVELS = {  # name: (n, edges, stored decomposition, target)
    'bowtie': (5, [(0, 1), (1, 2), (2, 0), (0, 3), (3, 4), (4, 0)], [[0, 1, 2], [0, 3, 4]], 2),
    'K5': (5, list(combinations(range(5), 2)), [[0, 1, 2, 3, 4], [0, 2, 4, 1, 3]], 2),
    'K4,4': (8, [(u, 4 + v) for u in range(4) for v in range(4)],
             [[0, 4, 1, 5, 2, 6, 3, 7], [0, 5, 3, 4, 2, 7, 1, 6]], 2),
    'octahedron C3[K2-bar]': (6, [(g * 2 + a, ((g + 1) % 3) * 2 + b) for g in range(3) for a in range(2) for b in range(2)],
                              [[0, 2, 1, 4, 3, 5], [0, 3, 1, 5, 2, 4]], 2),
    'K7': (7, list(combinations(range(7), 2)), [[0, 1, 2, 3, 4, 5, 6], [0, 2, 4, 1, 6, 3, 5], [0, 3, 1, 5, 2, 6, 4]], 3),
    'C4[K3]': (12, [(g * 3 + a, g * 3 + b) for g in range(4) for a, b in [(0, 1), (1, 2), (0, 2)]]
               + [(g * 3 + a, ((g + 1) % 4) * 3 + b) for g in range(4) for a in range(3) for b in range(3)],
               [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 2, 4, 1, 3, 5, 7, 9, 11, 6, 8, 10],
                [0, 3, 6, 4, 7, 10, 1, 5, 8, 11, 2, 9], [0, 4, 8, 3, 7, 11, 1, 9, 6, 10, 2, 5]], 4),
}

EXAMPLE_C4 = """1_1 3_1 3_2 4_3 4_2 4_1 4_4 2_1 3_4 1_3 2_4 2_3 1_4 3_3 2_2 1_2
1_1 4_2 2_3 1_2 3_3 1_3 3_2 2_1 2_2 3_1 3_4 4_1 2_4 1_4 4_3 4_4
1_1 3_2 2_3 4_4 1_3 1_2 3_1 4_2 3_3 2_4 2_1 1_4 4_1 2_2 4_3 3_4
1_1 2_1 4_2 1_3 2_3 2_2 3_2 1_2 4_3 2_4 3_4 3_3 4_4 3_1 1_4
1_1 2_2 1_3 1_4 3_4 2_3 3_3 3_2 4_1 1_2 2_1 3_1 2_4"""


# ---------------------------------------------------------------- conjecture search

def conj_search(m, edges, rng, attempts):
    """Three Latin squares as in the conjecture for the cut edges e_j = (a_j, b_j) (fixed roles), found by
    random first two squares and a backtracking third one. Returns the permutations or None."""
    k = len(edges)
    perms = list(permutations(range(m)))

    def random_square(t):
        rows = [None] * m

        def rec(j):
            if j == m:
                return True
            cand = [p for p in perms if all(rows[i][c] != p[c] for i in range(j) for c in range(m))
                    and (j >= k or p[edges[j][1]] == edges[j][0])]
            rng.shuffle(cand)
            for p in cand[:6]:
                rows[j] = p
                if rec(j + 1):
                    return True
            return False

        return rows if rec(0) else None

    for _ in range(attempts):
        A, B = random_square(0), random_square(1)
        if A is None or B is None:
            continue
        rows = [None] * m

        def good(j, p):
            if j < k:
                a, b = edges[j]
                if p[b] != a:
                    return False
                tau = transposition(m, a, b)
                phi = compose(compose(p, tau), compose(compose(B[j], tau), compose(A[j], tau)))
                return phi[a] == a and cycle_type(phi, skip=a) == [m - 1]
            return cycle_type(compose(p, compose(B[j], A[j]))) == [m]

        def rec(j):
            if j == m:
                return True
            for p in perms:
                if all(rows[i][c] != p[c] for i in range(j) for c in range(m)) and good(j, p):
                    rows[j] = p
                    if rec(j + 1):
                        return True
            return False

        if rec(0):
            pis = [[A[j], B[j], rows[j]] for j in range(m)]
            absorbing = {j: (edges[j][0], edges[j][1], edges[j][0]) for j in range(k)}
            if layered_ok(pis, m, absorbing):
                return pis
    return None


# ---------------------------------------------------------------- main

def main(quick=False):
    del RESULTS[:]

    section('Walecki and rainbow paths')
    K = 8 if quick else 15
    ok = True
    for k in range(1, K + 1):
        W = walecki(k)
        ok &= is_decomposition(complete(2 * k + 1), [set(cycle_edges(c)) for c in W])
        ok &= all(is_cycle(set(cycle_edges(c))) and len(c) == 2 * k + 1 for c in W)
        ok &= all(E(i, (i + 1) % (2 * k)) in set(cycle_edges(W[i])) for i in range(k))
        ok &= k == 1 or is_linear_forest([E(i, i + 1) for i in range(k)])
    check('K_{2k+1} = W_0 + ... + W_{k-1} (Hamilton cycles), {i, i+1} on W_i, the edges {i,i+1} form a path, k <= %d' % K, ok)

    section('Translation layers')
    ok = True
    cnt = 0
    for n in range(3, 6 if quick else 7):
        for m in range(2, 6):
            if m ** n > 20000:
                continue
            for d in product(range(m), repeat=n):
                comps = components_of_2regular(layer(list(range(n)), d, m))
                cnt += 1
                ok &= comps is not None and len(comps) == gcd(sum(d), m) and all({x[0] for x in c} == set(range(n)) for c in comps)
    check('L_C(d) has exactly gcd(sum d, m) cycles, each meeting every copy (all d, small n and m)', ok, '%d layers' % cnt)
    ok = all(sum(d_seq(y, n, m)) % m == (1 if n % 2 else 2) % m for m in range(3, 16, 2) for n in range(3, 12) for y in range(m))
    ok &= all(len({d_seq(y, n, m)[t] for y in range(m)}) == m for m in range(3, 16, 2) for n in range(3, 12) for t in range(n))
    check('the sequences d^(y): sum 1 (n odd) or 2 (n even), and y -> d^(y)_t is a bijection (odd m <= 15, n <= 11)', ok)

    section('The absorption construction: mr + s + eps cycles, checked edge by edge')
    Gs = []
    for n in range(3, 8 if quick else 10):
        Gs.append(('C%d' % n, list(range(n)), [list(range(n))]))
    for k in (2, 3) if quick else (2, 3, 4):
        Gs.append(('K%d' % (2 * k + 1), list(range(2 * k + 1)), walecki(k)))
    Gs.append(('K4,4', list(range(8)), GAME_LEVELS['K4,4'][2]))
    Gs.append(('octahedron', list(range(6)), GAME_LEVELS['octahedron C3[K2-bar]'][2]))
    for name, V, cyc in Gs:
        Ged = {e for c in cyc for e in cycle_edges(c)}
        assert all(len(c) == len(V) for c in cyc) and len(Ged) == sum(len(c) for c in cyc)
    Hs = [('3K1', 3, [], []), ('K3', 3, [[0, 1, 2]], [(0, 1)]), ('C5', 5, [[0, 1, 2, 3, 4]], [(0, 1)]),
          ('K3+2K1', 5, [[1, 3, 4]], [(3, 4)]), ('bowtie', 5, [[0, 1, 2], [0, 3, 4]], [(0, 1), (0, 3)]),
          ('K5', 5, walecki(2), [(0, 1), (1, 2)]), ('K7', 7, walecki(3), [(0, 1), (1, 2), (2, 3)]),
          ('three triangles, R = 12, 23, 56', 9, [[1, 2, 0], [2, 3, 4], [5, 6, 7]], [(1, 2), (2, 3), (5, 6)])]
    if not quick:
        Hs.append(('K9', 9, walecki(4), [(0, 1), (1, 2), (2, 3), (3, 4)]))
    rng = random.Random(20261229)
    for i in range(4 if quick else 12):
        m = rng.choice([5, 7, 9])
        D = random_eulerian_decomposition(m, rng, rng.randint(1, 4))
        R = rainbow_forest(D)
        if R:
            Hs.append(('random #%d (m=%d, s=%d)' % (i, m, len(D)), m, D, R))
    total, bad, sharp, hajos, cases = 0, [], 0, True, 0
    for gname, V, cyc in Gs:
        for hname, m, D, R in Hs:
            if len(V) * m > (60 if quick else 120):
                continue
            ok, count, want, maxdeg, nedges, N = run_absorption(V, cyc, m, D, R)
            cases += 1
            if not ok or count != want:
                bad.append('%s[%s]' % (gname, hname))
            s = len(D)
            eps = want - m * len(cyc) - s
            Hdeg = degrees({e for c in D for e in cycle_edges(c)})
            if eps == 0 and any(x == 2 * s for x in Hdeg.values()) and count == maxdeg // 2:
                sharp += 1
            if s <= (m - 1) // 2:
                hajos &= count <= (N - 1) // 2
    check('G[H] splits into the cycles of the construction, mr + s + eps of them', not bad,
          '%d products, failures %s' % (cases, bad))
    check('when eps = 0 and H has a vertex of degree 2s the count equals half the maximum degree', sharp > 0,
          '%d of the products attain it' % sharp)
    check("Hajos' bound floor((nm-1)/2) holds for every product above with s <= (m-1)/2", hajos)
    ok = True
    for n in (3, 5, 7) if quick else (3, 5, 7, 9):
        k = (n - 1) // 2
        V, cyc = (list(range(n)), walecki(k))
        okc, count, want, maxdeg, _, _ = run_absorption(V, cyc, 5, [[0, 1, 2], [0, 3, 4]], [(0, 1), (0, 3)])
        degs = set(degrees(lex(V, {e for c in cyc for e in cycle_edges(c)}, range(5),
                               set(cycle_edges([0, 1, 2]) + cycle_edges([0, 3, 4])))).values())
        ok &= okc and count == 5 * (n - 1) // 2 + 2 == maxdeg // 2 and degs == {5 * (n - 1) + 2, 5 * (n - 1) + 4}
    check('K_n[bowtie], n odd: degrees 5(n-1)+2 and 5(n-1)+4, and 5(n-1)/2 + 2 cycles, the degree bound', ok)
    ok = True
    for n, k in [(3, 1), (5, 2), (7, 3)] + ([] if quick else [(9, 4)]):
        for mm in (3, 5, 7, 9):
            if n * mm > (40 if quick else 70):
                continue
            okc, count, want, maxdeg, _, _ = run_absorption(list(range(n)), walecki(k), mm, walecki((mm - 1) // 2),
                                                            [(i, i + 1) for i in range((mm - 1) // 2)])
            ok &= okc and count == mm * k + (mm - 1) // 2 == maxdeg // 2
        okc, count, _, maxdeg, _, _ = run_absorption(list(range(4)), [list(range(4))], 5, walecki(2), [(0, 1), (1, 2)])
        ok &= okc and count == 5 + 2 == maxdeg // 2   # n even, m = 1 (mod 4)
    check('cd(K_n[K_m]) = mr + (m-1)/2, n odd (and C4[K5] with m = 1 mod 4)', ok)

    section('The levels of the game')
    for name, (n, Ed, sol, want) in GAME_LEVELS.items():
        Es = {E(u, v) for u, v in Ed}
        d = degrees(Es)
        ok = all(x % 2 == 0 for x in d.values()) and len(sol) == want
        ok &= all(is_cycle(set(cycle_edges(c))) for c in sol) and is_decomposition(Es, [set(cycle_edges(c)) for c in sol])
        ok &= want == max(d.values()) // 2 and want <= (n - 1) // 2
        check('%s: Eulerian, %d cycles, equal to half the maximum degree, within the bound' % (name, want), ok)
    okc, count, want, _, _, _ = run_absorption(list(range(4)), [list(range(4))], 3, [[0, 1, 2]], [(0, 1)])
    check('the construction gives 5 = mr + s + 1 cycles for C4[K3], one more than the 4 of the stored decomposition',
          okc and count == 5 == want)
    okc, count, want, maxdeg, _, _ = run_absorption(list(range(3)), [list(range(3))], 3, [[0, 1, 2]], [(0, 1)])
    check('C3[K3] = K9: the construction gives 4 cycles, the degree bound', okc and count == 4 == maxdeg // 2)

    section('Latin squares and the parity obstruction for layered absorptions')
    LS = {m: latin_squares(m) for m in (2, 3, 4)}
    check('there are 2, 12 and 576 Latin squares of orders 2, 3 and 4', [len(LS[m]) for m in (2, 3, 4)] == [2, 12, 576])
    check('order 3: all rows of a Latin square have the same sign', all(len({sign(r) for r in L}) == 1 for L in LS[3]))
    prodsign = lambda L: eval('*'.join(str(sign(r)) for r in L))
    check('order 4: the product of the row signs is +1; order 2: it is -1',
          all(prodsign(L) == 1 for L in LS[4]) and all(prodsign(L) == -1 for L in LS[2]))

    def exists_layered(m, ell, k):
        edges = list(combinations(range(m), 2))
        for es in permutations(edges, k):
            for tup in product(LS[m], repeat=ell):
                pis = [[tup[t][j] for t in range(ell)] for j in range(m)]
                for names in product((0, 1), repeat=k):
                    absorbing = {j: (es[j][0], es[j][1], es[j][names[j]]) for j in range(k)}
                    if layered_ok(pis, m, absorbing):
                        return True
        return False

    t = time.time()
    r2 = [exists_layered(2, ell, 0) for ell in (3, 4, 5, 6, 7)]
    check('C_l[K2-bar] has a layered Hamilton decomposition for l = 4, 6 and none for l = 3, 5, 7',
          r2 == [False, True, False, True, False])
    r3 = [exists_layered(3, 4, k) for k in ((1,) if quick else (1, 2))]
    check('m = 3, l = 4: no layered absorption with k = %s (exhaustive)' % ('1' if quick else '1, 2'), not any(r3),
          '%.1f s' % (time.time() - t))
    check('m = 3, l = 3: layered absorptions with k = 0 and k = 1 exist (no obstruction for odd l)',
          exists_layered(3, 3, 0) and exists_layered(3, 3, 1))
    # Example: C4[K3 + K1]
    cyc = [[tuple(int(x) for x in reversed(w.split('_'))) for w in line.split()] for line in EXAMPLE_C4.splitlines()]
    Hed = {E(1, 2), E(2, 3), E(1, 3)}
    Ged = {E(1, 2), E(2, 3), E(3, 4), E(4, 1)}
    prodE = lex(range(1, 5), Ged, range(1, 5), Hed)  # vertices (t, h) for h_t
    pieces = [set(cycle_edges(c)) for c in cyc]
    d = degrees(prodE)
    check('the five cycles of the example decompose C4[K3 + K1], whose vertices 1_t, 2_t, 3_t have degree 10',
          all(is_cycle(p) for p in pieces) and is_decomposition(prodE, pieces)
          and all(d[(g, h)] == 10 for h in (1, 2, 3) for g in range(1, 5)) and len(pieces) == 5)

    section('Layered absorptions from complete mappings')
    ok = [m for m in range(1, 11) if complete_mapping_exists(lambda x, y, m=m: (x + y) % m, list(range(m)))]
    check('Z_m has a complete mapping exactly for odd m (m <= 10)', ok == [1, 3, 5, 7, 9], str(ok))
    G4 = Group([('Z', 2), ('Z', 2)])
    check('Z_2^2 has a complete mapping, but no element of order 4', complete_mapping_exists(G4.add, G4.el))
    ms = [m for m in range(5, 33) if m % 4 != 2]
    if quick:
        ms = [m for m in ms if m <= 16]
    bad = []
    for m in ms:
        G, theta, g = group_data(m)
        if G.m != m:
            bad.append(m)
            continue
        img = {theta(x) for x in G.el}
        sums = {G.add(x, theta(x)) for x in G.el}
        g2, g3 = G.add(g, g), G.add(G.add(g, g), g)
        if len(img) != m or len(sums) != m or theta(g) != g or G.zero() in (g, g2, g3):
            bad.append(m)
            continue
        pis, jabs, a, b, _ = single_absorption_perms(m)
        if not layered_ok(pis, m, {jabs: (a, b, a)}) or not layered_ok(pis, m, {}):
            bad.append(m)
    check('for every m <= %d, m != 2 (mod 4), m >= 5: Gamma, theta, g exist and give a layered absorption along C3' % ms[-1],
          not bad, 'm = %s, failures %s' % (ms, bad))
    pis4 = m4_table()
    check('m = 4: the table of three Latin squares absorbs a cycle with cut edge {0,1}', layered_ok(pis4, 4, {0: (0, 1, 0)}))
    # direct graph checks along C3, C5, C7 with the insertion of two steps
    ok = True
    lengths = (3, 5) if quick else (3, 5, 7)
    for m in [4] + [x for x in ms if x <= (9 if quick else 16)]:
        if m == 4:
            pis, jabs, a, b = pis4, 0, 0, 1
            el = list(range(4))
            cval = [1, 0, 2, 3]
            zeta = [tuple(cval[j] ^ x for x in el) for j in range(4)]
        else:
            pis, jabs, a, b, G = single_absorption_perms(m)
            zeta = [tuple(G.idx[G.add(c, G.neg(x))] for x in G.el) for c in G.el]
        D = [a, b] + [x for x in range(m) if x not in (a, b)][:1]
        for ell in lengths:
            P = insert_steps(pis, ell, zeta)
            n_cyc = layered_graph_check(P, m, {jabs: (a, b, a)}, {jabs: D})
            ok &= n_cyc == m + 1 and layered_ok(P, m, {jabs: (a, b, a)})
    check('lifted to C_l (l = %s) by inserting two steps: C_l[K_m-bar] plus the l copies of a cycle split into m + 1 cycles'
          % ', '.join(map(str, lengths)), ok)

    section('One cycle at a time: G of odd order, m != 2 (mod 4), s <= r')
    cases = [(5, 4, [[0, 1, 2]]), (5, 5, [[0, 1, 2], [0, 3, 4]]), (7, 8, [[0, 1, 2, 3], [4, 5, 6, 7], [0, 4, 1, 5]]),
             (5, 8, [[0, 1, 2, 3, 4, 5, 6, 7], [0, 2, 4, 6]]), (7, 4, [[0, 1, 2]])]
    if not quick:
        cases += [(7, 12, [[0, 1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11], [0, 6, 1, 7]]), (9, 9, walecki(4))]
    ok_all, details = True, []
    for n, m, Dh in cases:
        k = (n - 1) // 2
        Gc = walecki(k)
        s = len(Dh)
        Hed = {e for c in Dh for e in cycle_edges(c)}
        pieces = []
        if m == 4:
            base, jabs, a, b = m4_table(), 0, 0, 1
            cval = [1, 0, 2, 3]
            zeta = [tuple(cval[j] ^ x for x in range(4)) for j in range(4)]
            F4 = Group([('F', 2)])
            order = [0, 1, 3, 2]
            dl = {order[i]: order[(i + 1) % 4] for i in range(4)}
            plain = [[tuple(x ^ c for x in range(4)), tuple(x ^ gf_mul_x(c, 2) for x in range(4)),
                      tuple(dl[x ^ c ^ gf_mul_x(c, 2)] for x in range(4))] for c in range(4)]
            zeta_plain = [tuple(c ^ x for x in range(4)) for c in range(4)]
        else:
            base, jabs, a, b, G = single_absorption_perms(m)
            zeta = [tuple(G.idx[G.add(c, G.neg(x))] for x in G.el) for c in G.el]
            plain, zeta_plain = base, zeta
        for i, C in enumerate(Gc):
            if i < s:
                Dc = Dh[i]
                u, v = Dc[0], Dc[1]
                others = [x for x in range(m) if x not in (u, v)]
                labels = [x for x in range(m) if x not in (a, b)]
                lab = {u: a, v: b}
                lab.update(dict(zip(others, labels)))
                inv = {y: x for x, y in lab.items()}
                P = insert_steps(base, n, zeta)
                for j in range(m):
                    Lj = {E((C[t], inv[h]), (C[(t + 1) % n], inv[P[j][t][h]])) for t in range(n) for h in range(m)}
                    if j != jabs:
                        pieces.append(Lj)
                        continue
                    Jj = {E((C[t], inv[b]), (C[(t + 1) % n], inv[a])) for t in range(n)}
                    Kj = {E((C[t], u), (C[t], v)) for t in range(n)}
                    Mj = set(Jj)
                    for t in range(n):
                        for e in cycle_edges(Dc):
                            if e != E(u, v):
                                x, y = tuple(e)
                                Mj.add(E((C[t], x), (C[t], y)))
                    ok_all &= Jj <= Lj
                    pieces += [(Lj - Jj) | Kj, Mj]
            else:
                P = insert_steps(plain, n, zeta_plain)
                for j in range(m):
                    pieces.append({E((C[t], h), (C[(t + 1) % n], P[j][t][h])) for t in range(n) for h in range(m)})
        prodE = lex(range(n), {e for c in Gc for e in cycle_edges(c)}, range(m), Hed)
        good = all(is_cycle(p) for p in pieces) and is_decomposition(prodE, pieces) and len(pieces) == m * k + s
        ok_all &= good and s <= k
        details.append('K%d[m=%d,s=%d]: %d' % (n, m, s, len(pieces)))
    check('G[H] splits into mr + s cycles, one absorbed cycle of H per Hamilton cycle of G', ok_all, ', '.join(details))

    section('The layered-absorption conjecture: bounded searches')
    rng = random.Random(7)
    conj_cases = [(4, [(0, 1)]), (5, [(0, 1), (2, 3)]), (5, [(0, 1), (1, 2)]), (6, [(0, 1), (2, 3)]), (6, [(0, 1), (1, 2)])]
    if not quick:
        conj_cases += [(6, []), (7, [(0, 1), (2, 3), (4, 5)]), (7, [(0, 1), (1, 2), (2, 3)])]
    found = []
    for m, es in conj_cases:
        t = time.time()
        r = conj_search(m, es, rng, 30)
        found.append(r is not None)
        print('INFO  m = %d, cut edges %s: %s (%.1f s)' % (m, es, 'found' if r else 'not found', time.time() - t), flush=True)
    check('three Latin squares as in the conjecture exist for every case searched (m = 4..%d)' % max(m for m, _ in conj_cases),
          all(found))

    el = time.time() - T0
    print('\n%d checks, %d passed, %d failed, %.0f s' % (len(RESULTS), sum(RESULTS), len(RESULTS) - sum(RESULTS), el))
    return all(RESULTS)


if __name__ == '__main__':
    sys.exit(0 if main('--quick' in sys.argv) else 1)
