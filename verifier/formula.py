"""Trusted problem specification. Both generation and independent replay rebuild this input."""
from itertools import combinations
from math import comb

# order, left part (0 means complete), clique in right part, edge count
HOSTS = {
    'k15': (15, 0, 0, 105), 'b10_11': (21, 10, 0, 110),
    'b9_12': (21, 9, 0, 108), 'b8_13_7': (21, 8, 7, 125),
    'k14': (14, 0, 0, 91), 'b10_10': (20, 10, 0, 100),
    'b8_13': (21, 8, 0, 104), 'b8_13_6': (21, 8, 6, 119),
}
SAT = {'k14', 'b10_10', 'b8_13', 'b8_13_6'}
CORE = {f'h13_{t}_{m}': (t, m) for t in (42, 44) for m in (0, 6, 7, 8, 9)}
ALL = list(HOSTS) + list(CORE)


class Input:
    def __init__(self, name):
        self.name = name
        self.groups = {}
        self.definitions = {}
        self.clauses = []
        self.single = name in CORE
        self.n, a, q, size = (13, 0, 0, 78) if self.single else HOSTS[name]
        self.edges = [(u, v) for u, v in combinations(range(self.n), 2)
                      if not a or u < a <= v or a <= u < v < a + q]
        if len(self.edges) != size:
            raise ValueError('host edge count')
        self.index = {p: i for i, p in enumerate(self.edges, 1)}
        self.variables = size
        if self.single:
            self.core(*CORE[name])
        elif not a:
            self.complete()
        else:
            # Swap colours so 0 sees at least half 1's in the first orbit.
            # Then take the lexicographically greatest host edge string
            # under permutations within each of these groups.
            groups = [range(1, a), range(a, a+q), range(a+q, self.n)]
            orbit = next(g for g in groups if g and (0, g[0]) in self.index)
            for y in orbit[:(len(orbit)+1)//2]:
                self.add('majority', [self.edge(0, y)])
            for group in groups:
                for x, y in zip(group, group[1:]):
                    pairs = [(self.edge(x,i), self.edge(y,i)) for i in range(self.n)
                             if i != x and i != y and tuple(sorted((x, i))) in self.index]
                    prefixes = [[]]
                    for u, v in pairs[:4]:
                        for prefix in prefixes:
                            self.add('host_order', prefix+[u, -v])
                        prefixes = [prefix+[sign*u, sign*v]
                                    for prefix in prefixes for sign in [1, -1]]

    def complete(self):
        # Put a longest monochromatic path first, and name its colour 1.
        # The first 0 in the consecutive edges marks its boundary.
        e = self.edge
        for i in range(8):
            self.add('start', [e(i, i+1)])
        for k in range(9, 11):
            guard = [e(8, 9) if k == 9 else -e(8, 9)]
            for y in range(k, self.n):
                for end in [0, k-1]:
                    if (end, y) != (8, 9):
                        self.add('endpoint', guard + [-e(end, y)])
                for x in range(1, k-2):
                    self.add('insert', guard + [-e(x, y), -e(x+1, y)])

    def fresh(self):
        self.variables += 1
        return self.variables

    def edge(self, u, v):
        return self.index[min(u, v), max(u, v)]

    def add(self, group, lits):
        cl = tuple(lits)
        if not cl or len(set(map(abs, cl))) != len(cl) or any(
                not 1 <= abs(lit) <= self.variables for lit in cl):
            raise ValueError((group, cl))
        self.groups[group] = self.groups.get(group, 0) + 1
        self.clauses.append(cl)

    def at_least(self, slots, target):
        # Need j successes in prefix i. A true state requires enough
        # successes in prefix i-1 or one fewer and last slot true.
        states = {}
        def state(i, j):
            if (i, j) in states:
                return states[i, j]
            z = self.fresh()
            states[i, j] = z
            self.definitions[z] = (tuple(slots[:i]), j)
            if j == 0 or j > i:
                self.add('count', [z if j == 0 else -z])
            else:
                same = state(i-1, j)
                less = state(i-1, j-1)
                self.add('count', [-z, same, less])
                self.add('count', [-z, same, slots[i-1]])
            return z
        self.add('target', [state(len(slots), target)])

    def lex(self, first, second):
        # Until the first difference require first >= second, 1 before 0.
        prior = []
        for i, (x, y) in enumerate(zip(first, second, strict=True)):
            self.add('core_order', prior + [x, -y])
            if i + 1 < len(first):
                z = self.fresh()
                self.definitions[z] = (tuple(first[:i+1]), tuple(second[:i+1]))
                self.add('core_order', prior + [x, y, z])
                self.add('core_order', prior + [-x, -y, z])
                prior = [-z]

    def core(self, target, m):
        e = self.edge
        r = range(13)
        # For m=0, five final vertices are unrestricted. Index in reverse
        # deletion order, starting with a core (or these five).
        b = m or 5
        for x in range(m):
            nbr = [e(x, y) for y in range(m) if x != y]
            for cl in combinations(nbr, m-5):
                self.add('min_degree', cl)
        for u, v in combinations(range(b), 2):
            other = [i for i in r if i != u and i != v]
            self.lex([e(u, i) for i in other], [e(v, i) for i in other])
        slots = [e(x, y) for x, y in combinations(range(b), 2)]
        for v in range(b, 13):
            row = [e(i, v) for i in range(v)]
            for five in combinations(row, 5):
                self.add('peel', [-x for x in five])
            for j in range(1, 5):
                z = self.fresh()
                slots.append(z)
                self.definitions[z] = (tuple(row), j)
                for cl in combinations(row, len(row)-j+1):
                    self.add('slot', [-z, *cl])
        self.capacity = comb(b, 2) + 4 * (13-b)
        if self.capacity != len(slots):
            raise ValueError('count capacity')
        if target == 42:
            for seven in combinations(r, 7):
                self.add('alpha', [e(u, v) for u, v in combinations(seven, 2)])
        for mask in range(1, 1 << 12):
            # Nonempty side excluding vertex 12. Include every cut.
            self.add('connected', [i for (u, v), i in self.index.items()
                                   if (mask >> u ^ mask >> v) & 1])

        self.at_least(slots, target)

    def write(self, path):
        with path.open('w', encoding='ascii') as f:
            print(self.n, len(self.edges), self.variables, len(self.clauses), int(self.single), file=f)
            for edge in self.edges:
                print(*edge, file=f)
            for cl in self.clauses:
                print(*cl, 0, file=f)
