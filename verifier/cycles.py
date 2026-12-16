"""Finite checks for the connected, P11-free longest-cycle proof in CYCLES.md."""

from itertools import combinations, product
from math import comb


def _require(condition, detail):
    if not condition:
        raise AssertionError(detail)


def _masks(c):
    """Nonempty rim neighbourhoods that do not insert a vertex into the rim."""
    return [
        frozenset(i for i in range(c) if bits >> i & 1)
        for bits in range(1, 1 << c)
        if not any(bits >> i & 1 and bits >> ((i + 1) % c) & 1 for i in range(c))
    ]


def _edge_allowed(c, left, right):
    # A path through the two ends of an outside edge replaces a rim arc.
    return all(a == b or min((a - b) % c, (b - a) % c) >= 3
               for a in left for b in right)


def _rim(c):
    return {frozenset((i, (i + 1) % c)) for i in range(c)}


def _spokes(x, mask):
    return {frozenset((x, i)) for i in mask}


def _check_walk(walk, edges, order, cycle):
    _require(len(walk) == len(set(walk)) == order, walk)
    following = walk[1:] + (walk[:1] if cycle else ())
    _require(all(frozenset(pair) in edges for pair in zip(walk, following)), walk)


def _arc(c, start, end, step):
    return tuple((start + step * k) % c for k in range(((end - start) * step) % c + 1))


def _chord_losses(c, masks):
    """Exhibit the longer cycle for each forbidden successor/predecessor chord."""
    losses = {}
    for mask in masks:
        available = _rim(c) | _spokes(c, mask)
        missing = set()
        for i, j in combinations(sorted(mask), 2):
            for step in (1, -1):
                chord = frozenset(((i + step) % c, (j + step) % c))
                _require(chord not in available, chord)
                witness = ((c,) + _arc(c, i, j + step, -step)
                           + _arc(c, i + step, j, step))
                _check_walk(witness, available | {chord}, c + 1, True)
                missing.add(chord)
        d = len(mask)
        losses[d] = min(losses.get(d, comb(c, 2)), len(missing))
    return losses


def _check_c9_union():
    # Two *different* outside vertices at consecutive attachment positions.
    for i in range(9):
        j = (i + 1) % 9
        edges = _rim(9) | _spokes(9, [i]) | _spokes(10, [j])
        _check_walk((9,) + _arc(9, i, j, -1) + (10,), edges, 11, False)


def _c8_four(masks):
    """Verify the mixed attachment witnesses, then price exceptional components."""
    even = frozenset(range(0, 8, 2))
    odd = frozenset(range(1, 8, 2))
    _require({m for m in masks if len(m) == 4} == {even, odd}, masks)
    base = _rim(8) | _spokes(8, even)
    witnesses = 0
    for b in odd:
        for j in range(8):
            if j == b or (j - b) % 8 in (1, 7):
                continue
            # Normalize b to 1. Reflect around 1 when the other label is 6.
            direction = -1 if (j - b) % 8 == 5 else 1
            k = (1 + direction * (j - b)) % 8
            if k == 4:
                walk = (1, 9, 4, 3, 2, 8, 6, 7, 0)
            else:
                _require(k in (3, 5, 7), (b, j, k))
                walk = ((0, 8) + _arc(8, k - 1, 1, -1)
                        + (9,) + _arc(8, k, 7, 1))
            actual = tuple((b + direction * (i - 1)) % 8 if i < 8 else i for i in walk)
            _check_walk(actual, base | _spokes(9, [b, j]), 9 if k == 4 else 10, True)
            witnesses += 1

    allowed = [m for m in masks if not m & odd or len(m) == 1]
    # Costs relative to four edges per outside vertex, with the odd rim fixed.
    single_loss = min(4 - len(m) for m in allowed if m & odd)
    pairs = [(a, b) for a, b in product(allowed + [frozenset()], repeat=2)
             if (a or b) and _edge_allowed(8, a, b)]
    pair_loss = min(8 - 1 - len(a) - len(b) for a, b in pairs)
    both_loss = min(8 - 1 - len(a) - len(b) for a, b in pairs if a & odd and b & odd)
    star_loss = min(4 * (1 + leaves) - 4 - leaves for leaves in range(2, 13))
    _require((single_loss, pair_loss, both_loss, star_loss) == (3, 3, 5, 6),
             (single_loss, pair_loss, both_loss, star_loss))
    return witnesses, min(single_loss, pair_loss), min(both_loss, star_loss)


def run():
    """Cross-check the proof's local witnesses and every required integer bound."""
    masks = {c: _masks(c) for c in range(3, 10)}
    for c in range(3, 8):
        _require(max(map(len, masks[c])) <= 3, c)
        for a, b in product(masks[c], repeat=2):
            if _edge_allowed(c, a, b):
                _require(max(len(a), len(b)) <= 2, (c, a, b))
    _check_c9_union()
    loss8 = _chord_losses(8, masks[8])
    loss9 = _chord_losses(9, masks[9])
    _require(loss8 == {1: 0, 2: 2, 3: 5, 4: 6}, loss8)
    _require(loss9 == {1: 0, 2: 2, 3: 5, 4: 9}, loss9)
    pair_max = max(len(a) + len(b) + 1
                   for a, b in product(masks[8] + [frozenset()], repeat=2)
                   if (a or b) and _edge_allowed(8, a, b))
    _require(pair_max == 5, pair_max)
    witnesses, cost_one, cost_two = _c8_four(masks[8])

    # Last missing-pair count that still forces closure on the enlarged rim.
    closure_limit = 2 * (9 - 1) - 1 - 10
    _require(closure_limit == 5, closure_limit)
    targets = {13: (42, 7), 20: (70, 14), 21: (70, 15)}
    rows = []
    for n in range(11, 22):
        s, t = n - 8, n - 9
        # Equality in 2e <= 7(n-1) forces two meeting K7's for n > 7.
        short = (7 * (n - 1) - 1) // 2
        c8 = {
            "d<=2": 28 + pair_max * s // 2,
            "d=3": 28 - loss8[3] + 3 * s,
            "d=4": 28 - loss8[4] + 4 * s,
        }
        c9 = {d: 36 - max(loss9[d], closure_limit + 1 if d >= 2 else 0) + d * t
              for d in loss9}
        cap = max(n + 27, 4 * n - 9)
        upper = max(short, *c8.values(), *c9.values())
        _require(upper <= cap, (n, upper, cap))
        row = {"n": n, "circumference_le_7": short, "c8": c8,
               "c9": {f"d={d}": c9[d] for d in sorted(c9)}, "cap": cap}
        if n in targets:
            threshold, required = targets[n]
            _require(max(short, c8["d<=2"], c8["d=3"]) < threshold, row)
            budget = c8["d=4"] - threshold
            _require(0 <= budget < min(cost_two, 2 * cost_one), row)
            alpha8 = 4 + s - budget // cost_one
            alpha9 = min(t + d for d, bound in c9.items() if bound >= threshold)
            _require(min(alpha8, alpha9) >= required, (row, alpha8, alpha9))
            row["stability"] = {"edge_threshold": threshold, "required_alpha": required,
                                "c8_alpha_lower": alpha8, "c9_alpha_lower": alpha9}
        rows.append(row)
    return {
        "scope": "Connected simple P11-free graphs of order 11 through 21",
        "proof": "CYCLES.md supplies the structural reductions, induction and closure lemma",
        "nonempty_masks": {str(c): len(v) for c, v in masks.items()},
        "c8_mixed_witnesses": witnesses,
        "c8_isolated_edge_max": pair_max,
        "bounds": rows,
    }


if __name__ == "__main__":
    import json
    print(json.dumps(run(), indent=2))
