#!/usr/bin/env python3
"""Verify Lemma 3.3 (mod-2 homology parity exclusions) across all 488 cases (N = 5..16).

usage:
    python3 tests/parity_check_16.py                # print per-N table and assert paper counts
    python3 tests/parity_check_16.py --list-n16-40  # print comma-separated 40 non-parity-excluded n=16 cases

Needs Python 3 standard library only.
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))
from thrackle import graphs  # noqa: E402


def parity_excluded(kind, params, rot_idx):
    """Return True iff Lemma 3.3 excludes (kind, params, rot_idx) by H_1(S^2; F_2) = 0 parity."""
    if kind == "wedge":
        p, q = params
        # rot0 = touching, rot1 = crossing: (pq - 4) + 1_{rot1} == 0 (mod 2)
        return ((p * q - 4) + rot_idx) % 2 != 0
    if kind == "dumbbell":
        p, q, _ = params
        # both rotations excluded iff pq is odd
        return (p * q) % 2 != 0
    if kind == "theta":
        a, b, c = params
        # rot0 = same cyclic order, rot1 = opposite: ab + bc + ca + 1_{rot0} == 0 (mod 2)
        return ((a * b + b * c + c * a) + (1 if rot_idx == 0 else 0)) % 2 != 0
    raise ValueError(f"unknown graph kind: {kind}")


def main():
    list_only = "--list-n16-40" in sys.argv[1:]
    total_graphs = 0
    total_formulas = 0
    total_excl = 0
    n16_excl_by_kind = {"wedge": 0, "dumbbell": 0, "theta": 0}
    n16_distinct_40 = []

    for N in range(5, 17):
        cs = graphs.cases(N)
        excl = 0
        for kind, params in cs:
            for rot_idx in (0, 1):
                tag = f"{kind}_{'_'.join(map(str, params))}_rot{rot_idx}"
                if parity_excluded(kind, params, rot_idx):
                    excl += 1
                    if N == 16:
                        n16_excl_by_kind[kind] += 1
                elif N == 16:
                    # By Lemma 3.2, dumbbell rot0 and rot1 lie in the same orbit; keep rot0.
                    if kind != "dumbbell" or rot_idx == 0:
                        n16_distinct_40.append(tag)
        total_graphs += len(cs)
        total_formulas += 2 * len(cs)
        total_excl += excl
        if not list_only:
            print(f"N={N:2d}: {len(cs):2d} graphs, {2 * len(cs):3d} formulas, {excl:2d} parity-excluded")

    assert total_graphs == 244, f"expected 244 graphs, got {total_graphs}"
    assert total_formulas == 488, f"expected 488 formulas, got {total_formulas}"
    assert total_excl == 250, f"expected 250 parity-excluded formulas, got {total_excl}"
    assert n16_excl_by_kind == {"wedge": 5, "dumbbell": 24, "theta": 21}, n16_excl_by_kind
    assert len(n16_distinct_40) == 40, f"expected 40 distinct non-parity n=16 cases, got {len(n16_distinct_40)}"

    if list_only:
        print(",".join(n16_distinct_40))
    else:
        print(
            f"TOTAL: {total_graphs} graphs, {total_formulas} formulas, {total_excl} parity-excluded "
            f"(N=16: 50/104 excluded [5 wedge, 24 dumbbell, 21 theta]; "
            f"{len(n16_distinct_40)} distinct non-parity cases up to Lemma 3.2)."
        )


if __name__ == "__main__":
    main()
