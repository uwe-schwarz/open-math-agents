"""Certify two finite upper bounds for periodic words by integer edge potentials.

Run with Python 3. The checks use no optimization packages or stored numerical
approximations. Each reported bound covers all periods.
"""

from collections import deque


def history_graph(cutoff, empty_length, period_bound, density_numerator, bonus):
    """Use edge score period_bound * occupied + bonus * empty - numerator."""
    history_mask = (1 << (2 * cutoff)) - 1
    empty_mask = (1 << empty_length) - 1
    states = [0]
    index = {0: 0}
    outgoing = []
    for state in states:
        row = []
        for bit in (0, 1):
            if bit and any(
                (state >> (d - 1)) & (state >> (2 * d - 1)) & 1
                for d in range(1, cutoff + 1)
            ):
                continue
            word = (state << 1) | bit
            target = word & history_mask
            if target not in index:
                index[target] = len(states)
                states.append(target)
            score = period_bound * bit + bonus * (word & empty_mask == 0)
            row.append((index[target], score - density_numerator))
        outgoing.append(row)
    return outgoing


def certify(cutoff, empty_length, denominator, numerator, bonus):
    outgoing = history_graph(cutoff, empty_length, denominator, numerator, bonus)
    count = len(outgoing)
    max_charge = max(charge for row in outgoing for _, charge in row)
    potential_ceiling = (count - 1) * max(0, max_charge)
    potential = [0] * count
    queued = bytearray([1]) * count
    queue = deque(range(count))
    while queue:
        source = queue.popleft()
        queued[source] = 0
        for target, charge in outgoing[source]:
            candidate = potential[source] + charge
            if candidate > potential_ceiling:
                raise ValueError("The proposed bound admits a positive cycle")
            if candidate > potential[target]:
                potential[target] = candidate
                if not queued[target]:
                    queued[target] = 1
                    queue.append(target)

    # Summing these integer inequalities around a periodic word telescopes.
    for source, row in enumerate(outgoing):
        for target, charge in row:
            if potential[source] + charge > potential[target]:
                raise AssertionError((source, target, charge))
    print(
        f"D={cutoff}, length={empty_length}, histories={count}, "
        f"potential range=[0,{max(potential)}]: "
        f"{denominator} * occupied + {bonus} * empty <= {numerator} * period"
    )


if __name__ == "__main__":
    certify(9, 6, 69, 28, 23)
    certify(12, 10, 208, 67, 26)
