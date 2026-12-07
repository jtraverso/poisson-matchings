"""Independently check the matching carrier and all partner exchanges in K8."""

from itertools import combinations


def perfect_matchings(vertices):
    """Canonical order: choose the partner of the least unused vertex."""
    if not vertices:
        yield ()
        return
    first, *others = vertices
    for index, partner in enumerate(others):
        remainder = others[:index] + others[index + 1:]
        for tail in perfect_matchings(remainder):
            yield ((first, partner),) + tail


def witness_indices(rows, edges):
    positions = {frozenset(row): index for index, row in enumerate(rows)}
    indices = []
    for row_index, row in enumerate(rows):
        partner = {x: y for a, b in row for x, y in ((a,b), (b,a))}
        for edge in edges:
            if edge in row:
                indices.append(row_index)
                continue
            a, b = edge
            untouched = [other for other in row if a not in other and b not in other]
            added = [edge, tuple(sorted((partner[a], partner[b])))]
            repaired = frozenset(untouched + added)
            target = positions[repaired]
            if not all(other in rows[target] for other in [edge] + untouched):
                raise AssertionError((row_index, edge, target))
            indices.append(target)
    return indices



def partial_matchings(vertices):
    if not vertices:
        yield frozenset()
        return
    first, *remaining = vertices
    yield from partial_matchings(remaining)
    for index, partner in enumerate(remaining):
        other_vertices = remaining[:index] + remaining[index + 1:]
        for rest in partial_matchings(other_vertices):
            yield rest | {(first, partner)}


def main():
    vertices = list(range(8))
    rows = list(perfect_matchings(vertices))
    edges = list(combinations(vertices, 2))
    indices = witness_indices(rows, edges)
    if len(rows) != 105 or len(edges) != 28 or len(indices) != 2940:
        raise AssertionError("Unexpected dimensions for K8")
    subsets = {
        frozenset(subset)
        for row in rows
        for size in range(len(row) + 1)
        for subset in combinations(row, size)
    }
    intrinsic = set(partial_matchings(vertices))
    if subsets != intrinsic or len(intrinsic) != 764:
        raise AssertionError("The partial matching carriers disagree")
    print(f"PASS {len(rows)} perfect matchings × {len(edges)} edges = {len(indices)} witnesses")
    print(f"PASS all {len(intrinsic)} partial matchings are subsets of perfect matchings")


if __name__ == "__main__":
    main()
