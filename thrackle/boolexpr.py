"""Boolean expressions with sharing, and their translation into clauses.

The conditions of the paper are written with the operations of this file (Bool, Not, And, Or, Xor,
If, Sum and == on expressions).  Equal sub-expressions are stored once (`_TABLE`).  A small integer,
such as the sum in condition (K2), is a map from its possible values to the Boolean condition
under which it takes that value (class `I`).

`CNF` turns asserted expressions into clauses in the standard way: one new variable for every
"and" and "xor" node, with the clauses that define it (Tseitin's translation); a negation is the
negated literal.  The order in which nodes are created fixes the numbering of the variables, so a
formula is reproduced bit for bit only if the conditions are generated in the same order.

`reset()` must be called before a new formula is started.
"""

_TABLE = {}
_NAMES = {}


class B:
    __slots__ = ("op", "args", "id")

    def __init__(self, op, args):
        self.op, self.args = op, args
        self.id = len(_TABLE) + 1

    def __eq__(self, other):            # logical equivalence
        return Xor(self, Not(other)) if isinstance(other, B) else NotImplemented

    __hash__ = object.__hash__


def _mk(op, args):
    key = (op,) + tuple(a.id if isinstance(a, B) else a for a in args)
    n = _TABLE.get(key)
    if n is None:
        n = B(op, args)
        _TABLE[key] = n
    return n


TRUE = _mk("const", (True,))
FALSE = _mk("const", (False,))


def reset():
    """Forget all expressions; the next formula starts with the same numbering as the first."""
    global TRUE, FALSE
    _TABLE.clear(); _NAMES.clear()
    TRUE = _mk("const", (True,))
    FALSE = _mk("const", (False,))


def Bool(name):
    if name not in _NAMES:
        _NAMES[name] = _mk("var", (name,))
    return _NAMES[name]


def BoolVal(b):
    return TRUE if b else FALSE


def Not(a):
    if a is TRUE: return FALSE
    if a is FALSE: return TRUE
    if a.op == "not": return a.args[0]
    return _mk("not", (a,))


def And(*xs):
    if len(xs) == 1 and isinstance(xs[0], (list, tuple)): xs = xs[0]
    out = []
    for x in xs:
        if x is FALSE: return FALSE
        if x is TRUE: continue
        out.append(x)
    out = sorted(set(out), key=lambda n: n.id)
    ids = {n.id for n in out}
    for n in out:
        if n.op == "not" and n.args[0].id in ids: return FALSE
    if not out: return TRUE
    if len(out) == 1: return out[0]
    return _mk("and", tuple(out))


def Or(*xs):
    if len(xs) == 1 and isinstance(xs[0], (list, tuple)): xs = xs[0]
    return Not(And([Not(x) for x in xs]))


def Xor(a, b):
    if a is FALSE: return b
    if b is FALSE: return a
    if a is TRUE: return Not(b)
    if b is TRUE: return Not(a)
    if a is b: return FALSE
    neg = False
    if a.op == "not": a, neg = a.args[0], not neg
    if b.op == "not": b, neg = b.args[0], not neg
    if a is b: return TRUE if neg else FALSE
    if a.id > b.id: a, b = b, a
    n = _mk("xor", (a, b))
    return Not(n) if neg else n


class I:
    """bounded integer: dict value -> B (mutually exclusive, exhaustive)"""
    __slots__ = ("d",)

    def __init__(self, d):
        self.d = {v: c for v, c in d.items() if c is not FALSE}

    def __mul__(self, k):
        if isinstance(k, I):
            out = {}
            for v, c in self.d.items():
                for w, e in k.d.items():
                    out[v * w] = Or(out.get(v * w, FALSE), And(c, e))
            return I(out)
        return I({v * k: c for v, c in self.d.items()})

    __rmul__ = __mul__

    def __add__(self, o):
        if isinstance(o, int): o = IntVal(o)
        out = {}
        for v, c in self.d.items():
            for w, e in o.d.items():
                out[v + w] = Or(out.get(v + w, FALSE), And(c, e))
        return I(out)

    __radd__ = __add__

    def __sub__(self, o):
        if isinstance(o, int): o = IntVal(o)
        return self + o * -1

    def __eq__(self, o):
        if isinstance(o, int): return self.d.get(o, FALSE)
        return Or([And(c, o.d[v]) for v, c in self.d.items() if v in o.d])

    __hash__ = object.__hash__


def IntVal(c):
    return I({c: TRUE})


def If(c, a, b):
    if isinstance(a, B) and isinstance(b, B):
        if c is TRUE: return a
        if c is FALSE: return b
        if a is b: return a
        return Or(And(c, a), And(Not(c), b))
    if isinstance(a, int): a = IntVal(a)
    if isinstance(b, int): b = IntVal(b)
    out = {}
    for v, x in a.d.items(): out[v] = Or(out.get(v, FALSE), And(c, x))
    for v, x in b.d.items(): out[v] = Or(out.get(v, FALSE), And(Not(c), x))
    return I(out)


def Sum(terms):
    acc = IntVal(0)
    for t in terms:
        acc = acc + (IntVal(t) if isinstance(t, int) else t)
    return acc


class CNF:
    def __init__(self):
        self.var = {}
        self.clauses = []
        self.nv = 0

    def new(self):
        self.nv += 1
        return self.nv

    def lit(self, n):
        if n.op == "not":
            return -self.lit(n.args[0])
        v = self.var.get(n.id)
        if v is not None: return v
        if n.op == "const":
            v = self.new(); self.var[n.id] = v
            self.clauses.append([v] if n.args[0] else [-v])
            return v
        v = self.new(); self.var[n.id] = v
        if n.op == "var":
            return v
        if n.op == "and":
            ls = [self.lit(a) for a in n.args]
            for l in ls: self.clauses.append([-v, l])
            self.clauses.append([v] + [-l for l in ls])
        elif n.op == "xor":
            a, b = (self.lit(x) for x in n.args)
            self.clauses += [[-v, a, b], [-v, -a, -b], [v, -a, b], [v, a, -b]]
        else:
            raise ValueError(n.op)
        return v

    def assert_true(self, n):
        if n is TRUE: return
        if n.op == "and":
            for a in n.args: self.assert_true(a)
            return
        if n.op == "not" and n.args[0].op == "and":          # an OR of negations: one clause
            self.clauses.append([-self.lit(a) for a in n.args[0].args])
            return
        self.clauses.append([self.lit(n)])
