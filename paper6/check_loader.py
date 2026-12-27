"""Independent unbounded-integer model of Loader's control stream, without big outputs.

Run with Python >= 3.10. Terms are tuples. The global accumulator never
feeds the parser, so we can summarize its update history without evaluating it.
"""
from functools import cache
from dataclasses import dataclass

STAR, BOX = ("*",), ("box",)


def var(i):
    return ("v", i)


def lift(t, cut=0):
    if t[0] == "v":
        return var(t[1] + (t[1] >= cut))
    if len(t) == 1:
        return t
    op, a, b = t
    return op, lift(a, cut), lift(b, cut + (op != 2))


def subst(t, arg, cut=0):
    if t[0] == "v":
        return arg if t[1] == cut else var(t[1] - (t[1] > cut))
    if len(t) == 1:
        return t
    op, a, b = t
    left = subst(a, arg, cut)
    if op == 2:
        return apply(left, subst(b, arg, cut))
    return op, left, subst(b, lift(arg), cut + 1)


def apply(f, x):
    return subst(f[2], x) if f[0] == 1 else (2, f, x)


@dataclass(frozen=True)
class Result:
    term: tuple
    typ: tuple
    ctx: tuple
    rest: int
    nodes: int
    events: int
    calls: tuple


@cache
def derive(x, search=True):
    # One structural proof per output. Search-only calls affect events alone.
    def take():
        nonlocal x
        x >>= 1
        return x & 1

    term, typ, ctx = STAR, BOX, ()
    calls = []
    nodes = events = 1
    while True:
        if search and x:
            calls.append(x-1)
            events += derive(x - 1).events
        if not take():
            return Result(term, typ, ctx, x, nodes, events, tuple(calls))
        calls.append(x)
        arg = derive(x, search)
        events += arg.events
        x = arg.rest
        if ctx == arg.ctx:
            used = False
            if typ[0] == 0 and typ[1] == arg.typ and take():
                used = True
                typ, term = subst(typ[2], arg.term), apply(term, arg.term)
                nodes += 1 + arg.nodes
            # A bit is consumed even when the sort test fails.
            if take() and arg.typ in (STAR, BOX):
                ctx = (arg.term,) + ctx
                term, typ = lift(term), lift(typ)
                if not used:
                    nodes += 1 + arg.nodes
        if ctx and take():
            a, ctx = ctx[0], ctx[1:]
            if take() or typ not in (STAR, BOX):
                term, typ = (1, a, term), (0, a, typ)
            else:
                term = (0, a, term)
            nodes += 1
        if take() and typ in (STAR, BOX):
            ctx = (term,) + ctx
            term, typ = var(0), lift(term)
            nodes += 1


def encode(bits):
    # Bit 0 is a sentinel. Feed the control stream least significant bit first.
    return sum(b << (i+1) for i, b in enumerate(bits))


def atom(x):
    assert 0 <= x <= 65536
    return x, next(k for k, u in enumerate((1, 2, 4, 16, 65536)) if x <= u)


def pair(a, b):
    # (exact if small, certified upper bound on iterated logarithm)
    x, i = a
    y, j = b
    if x is not None and y is not None:
        bits = (2*x+1).bit_length() + y
        if bits <= 17 and (2*x+1) << y <= 65536:
            return atom((2*x+1) << y)
        if bits <= 65536:
            return None, 5
    return None, max(2, i, j)+2


def syntax(t):
    if t == STAR or t == BOX:
        return atom(7 if t == STAR else 14)
    if t[0] == "v":
        return atom(9+4*t[1])
    return pair(atom(t[0]), pair(syntax(t[1]), syntax(t[2])))


def record_height(r):
    ctx = atom(0)
    for t in reversed(r.ctx):
        ctx = pair(syntax(t), ctx)
    return pair(syntax(r.term), pair(syntax(r.typ), pair(atom(r.rest), ctx)))[1]


def history(x):
    for child in derive(x).calls:
        yield from history(child)
    yield x


def small_counts():
    """Independent short-stream recurrence, only established up to 99."""
    u = [1]
    for x in range(1, 100):
        count = 1 + u[x-1]
        if x & 2:
            w = 0 if x & 4 else x >> (4 if not x & 8 else 5 if not x & 16 else 6)
            count += u[x//2]
            if w:
                count += u[w-1]
            if w & 2:
                count += u[w//2]
        u.append(count)
    return u


def control_tests():
    # One loop per rule. Each nested stream ends in an explicit zero.
    ax = [0]
    intro = [1, 0, 0, 1, 0]
    lam = intro[:-1] + [1, 0, 1, 1, 0, 0]
    pi = intro[:-1] + [1, 0, 1, 0, 0, 0]
    typ = (0, STAR, var(0))
    for bits, t in [(ax, STAR), (intro, var(0)), (lam, (1, STAR, var(0))), (pi, typ)]:
        r = derive(encode(bits), False)
        assert r.term == t and r.rest == 0
    # Apply the polymorphic identity on types, optionally weakening by
    # the same argument. Both operations can consume a single subtree.
    for weak in (0, 1):
        bits = lam[:-1] + [1] + pi + [1, weak] + [0]*weak + [0, 0]
        r = derive(encode(bits), False)
        assert (r.term, r.typ, r.ctx, r.nodes) == (typ, STAR, (typ,)*weak, 7)
        assert r.rest == 0
    print("Control tests passed, including joint application and weakening.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    control_tests()
    print("Events for arguments 0 through 15:", [derive(x).events for x in range(16)])
    for x in range(512):
        r = derive(x)
        assert r.rest <= x // 2 and not (r.rest & 1)
        direct = derive(x, False)
        assert (r.term, r.typ, r.ctx, r.rest, r.nodes) == (
            direct.term, direct.typ, direct.ctx, direct.rest, direct.nodes)
        assert r.nodes <= 4*x.bit_length()+1
        assert r.events >= x+1
        if x:
            assert r.events > derive(x-1).events
    print("D(99) events:", derive(99).events)
    assert small_counts() == [derive(i).events for i in range(100)]
    trace = list(history(99))
    assert len(trace) == derive(99).events == 30418 and trace[0] == 0
    assert all(x < j for j, x in enumerate(trace, 1))
    heights = [record_height(derive(x)) for x in trace]
    assert all(h <= j+3 for j, h in enumerate(heights, 1) if j >= 2)
    print("Record bounds verified. Tower height with base 1:", len(trace)+4)
