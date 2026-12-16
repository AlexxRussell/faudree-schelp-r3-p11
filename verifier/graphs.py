"""Standalone graph and partition checks. Uses only the Python standard library."""

from functools import lru_cache
from itertools import combinations
from math import comb
from random import Random
from time import perf_counter


def _require(condition, detail):
    if not condition:
        raise AssertionError(detail)


def adjacency(n, edges):
    """Build neighbour bit masks for an undirected simple graph on range(n)."""
    if n < 0:
        raise ValueError(n)
    rows = [0] * n
    for u, v in edges:
        if not (0 <= u < n and 0 <= v < n and u != v) or rows[u] & (1 << v):
            raise ValueError(f"invalid or repeated edge {(u, v)}")
        rows[u] |= 1 << v
        rows[v] |= 1 << u
    return tuple(rows)


def _vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def _components(rows):
    unseen = (1 << len(rows)) - 1
    result = []
    while unseen:
        pending = unseen & -unseen
        component = []
        while pending:
            u = (pending & -pending).bit_length() - 1
            component.append(u)
            unseen ^= 1 << u
            pending = (pending | rows[u]) & unseen
        result.append(sorted(component))
    return result


def _search(rows, order, cycle):
    if order < (3 if cycle else 1):
        raise ValueError(order)
    if order > len(rows):
        return None

    @lru_cache(maxsize=None)
    def extend(last, used, root):
        if used.bit_count() == order:
            return (last,) if root < 0 or rows[last] & (1 << root) else None
        choices = rows[last] & ~used
        if root >= 0:
            # Rotate a cycle to its least vertex. A path may start anywhere.
            choices &= ~((1 << root) - 1)
        for v in _vertices(choices):
            suffix = extend(v, used | (1 << v), root)
            if suffix is not None:
                return (last,) + suffix
        return None

    try:
        for u in range(len(rows)):
            answer = extend(u, 1 << u, u if cycle else -1)
            if answer is not None:
                return answer
        return None
    finally:
        extend.cache_clear()


def find_path(rows, order=11):
    """Return an ordered tuple witnessing a simple, non-induced path, or None."""
    return _search(rows, order, False)


def find_cycle(rows, order=10):
    """Return a simple cycle of exactly this order, omitting the repeated root."""
    return _search(rows, order, True)


def _check_witness(rows, witness, order, cycle):
    if witness is None:
        return
    _require(len(witness) == len(set(witness)) == order, witness)
    pairs = zip(witness, witness[1:] + (witness[:1] if cycle else ()))
    for u, v in pairs:
        _require(rows[u] & (1 << v), (u, v, witness))


def _inspect(rows):
    path = find_path(rows)
    cycle = find_cycle(rows)
    _check_witness(rows, path, 11, False)
    _check_witness(rows, cycle, 10, True)
    return dict(edges=sum(r.bit_count() for r in rows) // 2,
                components=_components(rows),
                p11=list(path) if path else None, c10=list(cycle) if cycle else None)


def check_coloring(n, edges, digits, colors=2):
    """Check every host edge and every colour. Raise on a monochromatic P11."""
    edges = list(edges)
    host = adjacency(n, edges)
    if not (isinstance(digits, str) and len(digits) == len(edges)
            and 1 <= colors <= 10 and set(digits) <= set('0123456789'[:colors])):
        raise ValueError(f"expected {len(edges)} digits from 0 through {colors - 1}")
    layers = [adjacency(n, (e for e, d in zip(edges, digits) if d == str(c)))
              for c in range(colors)]
    for u in range(n):
        for v in range(n):
            count = sum((row[u] >> v) & 1 for row in layers)
            _require(count == (host[u] >> v) & 1, (u, v, count))
    reports = [_inspect(rows) for rows in layers]
    for color, report in enumerate(reports):
        _require(report["p11"] is None, ("P11", color, report["p11"]))
    return dict(vertices=n, edges=len(edges), colors=reports)


def check_model(name, bits):
    """Independently verify a SAT colouring in lexicographic host-edge order."""
    if name == "k14":
        return check_coloring(14, combinations(range(14), 2), bits)
    left, right, clique = {
        "b10_10": (10, 10, 0), "b8_13": (8, 13, 0), "b8_13_6": (8, 13, 6)
    }[name]
    n = left + right
    edges = [(u, v) for u, v in combinations(range(n), 2)
             if u < left <= v or left <= u < v < left + clique]
    return check_coloring(n, edges, bits)


def _k20():
    def color(u, v):
        if u == v:
            return None
        if u // 10 == v // 10:
            return 0
        return 1 if (u // 5) % 2 == (v // 5) % 2 else 2

    table = [[color(u, v) for v in range(20)] for u in range(20)]
    for u in range(20):
        _require(table[u][u] is None, u)
        for v in range(20):
            if u != v:
                expected = (0, 0, 1, 2)[(u // 5) ^ (v // 5)]
                _require(table[u][v] == table[v][u] == expected, (u, v))
        _require([table[u].count(c) for c in range(3)] == [9, 5, 5], u)
    edges = list(combinations(range(20), 2))
    result = check_coloring(20, edges, ''.join(str(table[u][v]) for u, v in edges), 3)
    _require(result["edges"] == 190, result)
    for layer, count in zip(result["colors"], (90, 50, 50)):
        _require(layer["edges"] == count and layer["c10"] is not None, layer)
        _require(list(map(len, layer["components"])) == [10, 10], layer)
    return result


def _brute(n, edges, order, cycle):
    # Independent reference. Enumerate all ordered simple walks with a tuple stack.
    arcs = set(edges) | {(v, u) for u, v in edges}
    stack = [(v,) for v in range(n)]
    while stack:
        walk = stack.pop()
        if len(walk) == order:
            if not cycle or (walk[-1], walk[0]) in arcs:
                return True
            continue
        for v in range(n):
            if v not in walk and (walk[-1], v) in arcs:
                stack.append(walk + (v,))
    return False


def _cross_tests():
    seed = 211110
    rng = Random(seed)
    counts = {"path": 0, "cycle": 0}

    def compare(n, edges, k, cycle, expected=None):
        rows = adjacency(n, edges)
        actual = (find_cycle if cycle else find_path)(rows, k)
        _check_witness(rows, actual, k, cycle)
        brute = _brute(n, edges, k, cycle)
        _require((actual is not None) == brute and (expected is None or brute == expected),
                 (n, edges, k, cycle, actual, brute, expected))
        counts["cycle" if cycle else "path"] += 1

    trials = 0
    for n in range(1, 9):
        for p in (0, 0.12, 0.30, 0.50, 0.75, 1):
            for _ in range(3):
                edges = [e for e in combinations(range(n), 2) if rng.random() < p]
                for k in range(1, n + 2):
                    compare(n, edges, k, False)
                    if k >= 3:
                        compare(n, edges, k, True)
                trials += 1

    line = [(i, i + 1) for i in range(10)]
    ring = line[:9] + [(0, 9)]
    controls = [
        (11, line, True, False),
        (11, line + [(0, 10)], True, False),  # C11 alone has no C10
        (11, ring, False, True),
        (11, ring + [(4, 10), (0, 5)], True, True),
        (12, [(0, i) for i in range(1, 12)], False, False),
        (11, line[:4] + line[5:] + [(0, 4), (5, 10)], False, False),
        (11, line + [(0, 5), (5, 10)], True, False),  # two cycles sharing one vertex
        (11, [(i, j) for i in range(4) for j in range(4, 11)], False, False),
        (11, [(i, j) for i in range(5) for j in range(5, 11)], True, True),
    ]
    for n, edges, path, cycle in controls:
        compare(n, edges, 11, False, path)
        compare(n, edges, 10, True, cycle)
    return dict(seed=seed, random_graphs=trials, controls=len(controls), comparisons=counts)


def g(s):
    """Candidate connected P11-free edge cap, used conditionally."""
    return comb(s, 2) if s <= 10 else max(s + 27, 4 * s - 9)


def g_no_c10(s):
    return 37 if s == 10 else g(s)


def _witnesses():
    result = []
    for n in range(1, 22):
        if n <= 10:
            candidates = [("clique", list(combinations(range(n), 2)), comb(n, 2))]
        else:
            candidates = []
        if n >= 10:
            leaves = list(combinations(range(9), 2)) + [(0, v) for v in range(9, n)]
            join = [(u, v) for u, v in combinations(range(n), 2) if u < 4 or (u, v) == (4, 5)]
            candidates += [("K9+leaves", leaves, n + 27), ("K4 join", join, 4*n - 9)]
        for kind, edges, expected in candidates:
            report = _inspect(adjacency(n, edges))
            _require(len(report["components"]) == 1 and report["p11"] is None, report)
            _require((report["c10"] is not None) == (n == 10 and kind == "clique"), report)
            _require(report["edges"] == expected, report)
            result.append(dict(s=n, construction=kind, edges=expected, c10=report["c10"]))
        _require(max(e for _, _, e in candidates) == g(n), n)
        _require(max(e for t, _, e in candidates if n != 10 or t != "clique") == g_no_c10(n), n)
    return result


def _partitions(n, upper):
    if n == 0:
        yield ()
    for head in range(min(upper, n), 0, -1):
        for tail in _partitions(n - head, head):
            yield (head,) + tail


def _hits(parts, targets):
    reachable = 1
    for s in parts:
        reachable |= reachable << s
    return tuple(t for t in targets if reachable & (1 << t))


def partition_data(n, cutoff, cap=g, targets=(9, 10)):
    """Enumerate all partitions including (n,), using the given connected cap."""
    if n < 1:
        raise ValueError(n)
    targets = tuple(targets)
    by_first = {}
    survivors = []
    seen = set()
    for parts in _partitions(n, n):
        _require(sum(parts) == n and tuple(sorted(parts, reverse=True)) == parts, parts)
        _require(parts not in seen, parts)
        seen.add(parts)
        total = sum(map(cap, parts))
        summary = by_first.setdefault(parts[0], dict(count=0, maximum=total))
        summary["count"] += 1
        summary["maximum"] = max(total, summary["maximum"])
        if total >= cutoff:
            survivors.append(dict(parts=parts, cap=total, hits=_hits(parts, targets)))
    coefficients = [1] + [0]*n
    for k in range(1, n + 1):
        for j in range(k, n + 1):
            coefficients[j] += coefficients[j-k]
    _require(len(seen) == coefficients[n] and (n,) in seen, (n, len(seen)))
    return dict(n=n, cutoff=cutoff, total=len(seen), surviving=len(survivors),
                survivors=survivors, by_largest=by_first)


def _arithmetic():
    _require(comb(21, 2) == 3 * 70, "K21 edge count")
    full = partition_data(21, 70)
    expected = [
        ((21,), 75), ((20, 1), 71), ((13, 8), 71), ((12, 9), 75),
        ((11, 10), 83), ((11, 9, 1), 74), ((10, 10, 1), 90),
        ((10, 9, 2), 82), ((10, 9, 1, 1), 81), ((10, 8, 3), 76),
        ((10, 8, 2, 1), 74), ((10, 8, 1, 1, 1), 73), ((10, 7, 4), 72),
        ((10, 6, 5), 70), ((9, 9, 3), 75), ((9, 9, 2, 1), 73),
        ((9, 9, 1, 1, 1), 72), ((9, 8, 4), 70),
    ]

    def pairs(data):
        return [(r["parts"], r["cap"]) for r in data["survivors"]]

    _require((full["total"], full["surviving"]) == (792, 18), full)
    _require(pairs(full) == expected, full)
    exceptions = []
    for row in full["survivors"]:
        parts = row["parts"]
        sums = {sum(c) for k in range(len(parts)+1) for c in combinations(parts, k)}
        _require(sorted(sums & {9, 10}) == list(row["hits"]), row)
        if not row["hits"]:
            exceptions.append(parts)
    _require(exceptions == [(21,), (20, 1), (13, 8)], exceptions)
    for first, bound in enumerate((68, 66, 65, 65, 66, 68), 14):
        _require(g(first) + g(21-first) == full["by_largest"][first]["maximum"] == bound, first)
    _require((70-g(8), 70-g(13), 70-g(1)) == (42, 27, 70), "exception thresholds")
    restricted = partition_data(21, 70, g_no_c10)
    _require(pairs(restricted) == [(p, e-8*p.count(10)) for p, e in expected
                                   if e-8*p.count(10) >= 70], restricted)
    thirteen = partition_data(13, 42)
    thirteen_nc = partition_data(13, 42, g_no_c10)
    _require(pairs(thirteen) == [((13,), 43), ((10, 3), 48), ((10, 2, 1), 46),
                                 ((10, 1, 1, 1), 45), ((9, 4), 42)], thirteen)
    _require(pairs(thirteen_nc) == [((13,), 43), ((9, 4), 42)], thirteen_nc)
    return dict(conditional_on_connected_caps=True, g=[g(i) for i in range(1, 22)],
                p11_21=full, p11_c10_21=restricted, p11_13=thirteen, p11_c10_13=thirteen_nc)


def run():
    results = {}
    times = {}
    for label, task in (("k20", _k20), ("cross_tests", _cross_tests),
                        ("arithmetic", _arithmetic), ("witnesses", _witnesses)):
        start = perf_counter()
        results[label] = task()
        times[label] = round(perf_counter()-start, 6)
    results["seconds"] = times
    return results


if __name__ == "__main__":
    import json
    print(json.dumps(run(), indent=2))
