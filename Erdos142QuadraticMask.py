"""Exact finite check for the two-band quadratic rectifiers in Erdos142Rectification.md."""

from itertools import combinations, product
from math import prod


def possible_band_words(length, units, low_end, high_start, alternating):
    """All binary words surviving every four-position interpolation inequality.

    The raw coordinate, multiplied by 3*units, belongs to [0,low_end] or
    [high_start,units]. Its alternating term is (-1)^j * alternating.
    """
    bands = ((0, low_end), (high_start, units))
    words = [()]
    for last in range(length):
        forbidden = []
        for previous in combinations(range(last), 3):
            nodes = (*previous, last)
            # A common positive multiple of the divided-difference denominators.
            scale = prod(b - a for a, b in combinations(nodes, 2))
            weights = [
                scale // prod(i - j for j in nodes if j != i) for i in nodes
            ]
            for labels in product((0, 1), repeat=4):
                lower = 0
                upper = 0
                for i, weight, label in zip(nodes, weights, labels):
                    left, right = bands[label]
                    offset = (-1) ** i * alternating
                    ends = (weight * (left - offset), weight * (right - offset))
                    lower += min(ends)
                    upper += max(ends)
                if lower > 0 or upper < 0:
                    forbidden.append((nodes, labels))
        words = [
            word
            for prefix in words
            for label in (0, 1)
            for word in [prefix + (label,)]
            if all(tuple(word[i] for i in nodes) != labels for nodes, labels in forbidden)
        ]
    return set(words)


def check(length, units, low_end, high_start):
    if units % 8 != 0:
        raise ValueError("The integer scale must represent three eighths exactly.")
    for alternating in (-3 * units // 8, 0, 3 * units // 8):
        words = possible_band_words(length, units, low_end, high_start, alternating)
        if alternating == 0:
            expected = {(0,) * length, (1,) * length}
        else:
            expected = {tuple(int(alternating * (-1) ** j > 0) for j in range(length))}
        if words != expected:
            raise ValueError(f"Unexpected band patterns at length {length}: {words ^ expected}")
    print(f"Length {length} verified at density numerator {units + low_end - high_start}/{3 * units}.")


if __name__ == "__main__":
    check(11, 6000, 1853, 3347)
    check(12, 400, 111, 209)
