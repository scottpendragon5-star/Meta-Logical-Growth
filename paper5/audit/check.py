"""Exhaustive small-instance checks independent of the ordinal reflection proof."""
from itertools import combinations, combinations_with_replacement, permutations


def size(t):
    return 1 + sum(map(size, t))


def depth(t):
    return max((1 + depth(x) for x in t), default=0)


def trees(limit):
    # Descending expanded CNFs. Python tuple order is their lexicographic order.
    pool = [()]
    for n in range(2, limit + 1):
        candidates = [tuple(reversed(xs)) for r in range(1, n)
                      for xs in combinations_with_replacement(pool, r)
                      if sum(map(size, xs)) == n - 1]
        pool = sorted(pool + candidates)
    return pool


def nodes(t, p=()):
    yield p
    for i, x in enumerate(t):
        yield from nodes(x, p + (i,))


def meet(p, q):
    while q[:len(p)] != p:
        p = p[:-1]
    return p


def embeds_tree(a, b):
    # Brute-force injective maps on genuine vertices, root not pinned.
    x, y = list(nodes(a)), list(nodes(b))
    tests = [(p, q, meet(p, q)) for p, q in combinations(x, 2)]
    for image in permutations(y, len(x)):
        f = dict(zip(x, image))
        if all(meet(f[p], f[q]) == f[m] for p, q, m in tests):
            return True
    return False


def core(t, d, uniform=False):
    g = []

    def vertex():
        g.append(set())
        return len(g) - 1

    def edge(i, j):
        assert i != j and j not in g[i]
        g[i].add(j)
        g[j].add(i)

    def build(x, h, port):
        ring = [vertex() for _ in range(4 if uniform or x is not None else 3)]
        for i, u in enumerate(ring):
            edge(u, ring[i-1])
        edge(port, ring[0])
        assert h >= 0 and (h or not x)
        count, prev = 1, ring[1]
        if h:
            for y in x or [None]:
                v = vertex()
                edge(prev, v)
                count += build(y, h-1, v)
                prev = v
        return count

    for i, j in combinations([vertex() for _ in range(4)], 2):
        if (i, j) != (0, 1):
            edge(i, j)
    s = build(t, d, 0)
    assert len(g) <= 5*s + 4 and all(2 <= len(adj) <= 3 for adj in g)
    return g


def chains(g):
    # Split the source at cubic vertices. Retain parallel chains and loops.
    junctions = [v for v, adj in enumerate(g) if len(adj) == 3]
    result = []
    for a in junctions:
        for first in g[a]:
            prev, b, length = a, first, 1
            while len(g[b]) == 2:
                nxt, = g[b] - {prev}
                prev, b, length = b, nxt, length + 1
            if a < b or (a == b and first < prev):
                result.append((a, b, length))
    assert junctions and sum(w for _, _, w in result)*2 == sum(map(len, g))
    return junctions, result


def cut(edges, link):
    """Bridge test by edge deletion, retaining parallel edges."""
    a, b, _ = link
    rest = edges.copy()
    rest.remove(link)
    seen, stack = {a}, [a]
    while stack:
        v = stack.pop()
        for i, j, _ in rest:
            if v in (i, j):
                w = i if v == j else j
                if w not in seen:
                    seen.add(w)
                    stack.append(w)
    return b not in seen


def topo(g, h):
    """Exact subdivision search for connected simple cores of degrees 2 and 3."""
    js, todo = chains(g)
    targets = {v for v, adj in enumerate(h) if len(adj) == 3}
    if len(js) > len(targets) or len(g) > len(h):
        return False

    # A chain on a simple cycle cannot traverse any target bridge.
    cyclic = {link for link in todo if not cut(todo, link)}
    edges = [(i, j, 1) for i, adj in enumerate(h) for j in adj if i < j]
    bridges = {(i, j) for i, j, w in edges if cut(edges, (i, j, w))}

    def extend(f, used, todo):
        if not todo:
            return True
        # First close any paths whose endpoints are known, then grow outwards.
        link = max(todo, key=lambda e: (int(e[0] in f) + int(e[1] in f), e[2]))
        a, b, length = link
        if a not in f:
            a, b = b, a
        start = f[a]
        rest = todo.copy()
        rest.remove(link)

        def walk(v, visited, edges, n):
            for w in h[v]:
                edge = (min(v, w), max(v, w))
                if edge in edges or (link in cyclic and edge in bridges):
                    continue
                taken = edges | {edge}
                if n+1 >= length:
                    if b in f and w == f[b]:
                        if extend(f, (visited, taken), rest):
                            return True
                    elif b not in f and w in targets and w not in visited:
                        if extend(f | {b: w}, (visited | {w}, taken), rest):
                            return True
                if w not in visited and walk(w, visited | {w}, taken, n+1):
                    return True
            return False

        return walk(start, *used, 0)

    return any(extend({js[0]: v}, ({v}, set()), todo) for v in targets)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable assertions")
    pool = trees(5)
    assert len(pool) == 17
    for a in pool:
        for b in pool:
            ok = embeds_tree(a, b)
            assert (not ok or a <= b) and (a != b or ok)
    print("TREE ordered pairs:", len(pool)**2)
    for d in (2, 3, 4):
        graphs = {a: core(a, d) for a in pool if depth(a) <= d}
        k4 = [set(range(4)) - {v} for v in range(4)]
        for a, g in graphs.items():
            assert not topo(k4, g)
            for b, h in graphs.items():
                ok = topo(g, h)
                assert (not ok or a <= b) and (a != b or ok), (d, a, b)
        print("SSCG depth", d, "ordered pairs:", len(graphs)**2, "K4 tests:", len(graphs))
    zero, one = (), ((),)
    assert not topo(core(one, 1), core(zero, 1))
    assert topo(core(one, 1, True), core(zero, 1, True))
    print("Uniform-cycle negative control reproduced the forbidden embedding 1 -> 0.")
