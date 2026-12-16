"""Check base CNFs by matching their clause multisets against graph obligations."""
from collections import Counter
from itertools import combinations, product

from formula import CORE, HOSTS


def need(ok, reason):
    if not ok:
        raise ValueError(reason)


def check(spec):
    # No reliance on group tags, input order or reported clause totals.
    remaining = Counter(tuple(sorted(cl)) for cl in spec.clauses)
    number = {frozenset(pair): i for i, pair in enumerate(spec.edges, 1)}

    def edge(x, y):
        return number[frozenset((x, y))]

    def claim(*lits):
        key = tuple(sorted(lits))
        need(remaining[key] > 0, ('missing axiom', key))
        remaining[key] -= 1

    if spec.name in HOSTS:
        n, a, q, size = HOSTS[spec.name]
        need(spec.variables == len(number) == size, 'edge variables')
        if not a:
            for i in range(1, 9):
                claim(edge(i-1, i))
            switch = edge(8, 9)
            for length in (9, 10):
                path = list(range(length))
                disable = switch if length == 9 else -switch
                for v in range(length, n):
                    links = [edge(u, v) for u in path]
                    for x in (links[0], links[-1]):
                        if x != switch:
                            claim(disable, -x)
                    for x, y in zip(links[1:-2], links[2:-1]):
                        claim(disable, -x, -y)
        else:
            parts = (list(range(1, a)), list(range(a, a+q)), list(range(a+q, n)))
            orbit = parts[1] or parts[2]
            for v in orbit[:len(orbit)-len(orbit)//2]:
                claim(edge(0, v))
            for part in parts:
                for i in range(1, len(part)):
                    x, y = part[i-1], part[i]
                    # The first four common neighbours are in the other
                    # part for every tested bipartite or augmented host.
                    offset = a if x < a else 0
                    for col in range(4):
                        for bits in product((0, 1), repeat=col):
                            mismatch = [(1 - 2*bit) * edge(k, offset+j)
                                        for j, bit in enumerate(bits) for k in (x, y)]
                            claim(*mismatch, edge(x, offset+col), -edge(y, offset+col))
    else:
        target, m = CORE[spec.name]
        b = m or 5
        # Use symbolic variable meanings to audit the underlying gate graph.
        ids = {meaning: z for z, meaning in spec.definitions.items()}
        need(set(ids.values()) == set(range(79, spec.variables+1)), 'aliased gate')
        used = set()

        def gate(variables, rhs):
            z = ids[tuple(variables), rhs]
            used.add(z)
            return z

        for v in range(m):
            neighbors = set(range(m)) - {v}
            for allowed in combinations(neighbors, 4):
                claim(*(edge(v, i) for i in neighbors.difference(allowed)))
        for i, j in combinations(range(b), 2):
            x, y, prev = [], [], []
            for v in range(13):
                if v in (i, j):
                    continue
                x.append(edge(i, v))
                y.append(edge(j, v))
                claim(*prev, x[-1], -y[-1])
                if v != 12:
                    z = gate(x, tuple(y))
                    for sign in (-1, 1):
                        claim(*prev, sign*x[-1], sign*y[-1], z)
                    prev = [-z]
        slots = [edge(i, j) for i in range(b) for j in range(i+1, b)]
        for v in range(b, 13):
            row = [edge(v, u) for u in range(v)]
            for chosen in combinations(row, 5):
                claim(*(-x for x in chosen))
            for j in range(4):
                z = gate(row, j+1)
                slots.append(z)
                for allowed in combinations(row, j):
                    claim(-z, *set(row).difference(allowed))
        need(len(slots) == {0: 42, 6: 43, 7: 45, 8: 48, 9: 52}[m], 'peeling capacity')
        if target == 42:
            for seven in combinations(range(13), 7):
                claim(*(edge(x, y) for x in seven for y in seven if x > y))
        for size in range(1, 7):
            for side in combinations(range(13), size):
                claim(*(edge(x, y) for x in side for y in range(13) if y not in side))
        # Work backwards from the root state. At each split one may keep
        # the same target, or pay for the last slot and reduce the target.
        claim(gate(slots, target))
        frontier = {target}
        for i in reversed(range(len(slots)+1)):
            new = set()
            for j in frontier:
                z = gate(slots[:i], j)
                if i < j or not j:
                    claim(-z if j else z)
                    continue
                same = gate(slots[:i-1], j)
                claim(-z, same, slots[i-1])
                claim(-z, same, gate(slots[:i-1], j-1))
                new.update((j-1, j))
            frontier = new
        need(not frontier and len(used) == len(ids), 'unvisited gate')
    need(not any(remaining.values()), 'extra base clause')
    return len(spec.clauses)
