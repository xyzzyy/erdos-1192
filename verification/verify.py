#!/usr/bin/env python3
"""Check mixed tiling and measure ordered cyclic energy. Requires NumPy."""

import argparse
import math
import random

import numpy as np


def make_graph(order, prime, depth, seed):
    rng = random.Random(seed)
    size = prime**depth
    coordinates = [np.arange(size, dtype=np.int64)]
    for _ in range(order - 1):
        coordinate = np.zeros(size, dtype=np.int64)
        for place in range(1, depth):
            weight = prime**place
            digits = np.array([rng.randrange(prime) for _ in range(weight)])
            coordinate += weight * np.tile(digits, size // weight)
        coordinates.append(coordinate)
    return np.column_stack(coordinates)


def verify_tiling(colors):
    """Visit every mixed sum with exact integer arithmetic."""
    order = len(colors)
    size = len(colors[0])
    grid = size**order
    guard_base = order * (size - 1) + 1
    if guard_base**order - 1 > np.iinfo(np.int64).max:
        raise ValueError("The mixed sum exceeds the integer range.")
    # The guard base keeps coordinate sums in separate slots.
    guard_weights = np.array([guard_base**i for i in range(order)])
    codes = [color @ guard_weights for color in colors]

    def sums(selected):
        result = np.zeros(1, dtype=np.int64)
        for code in selected:
            result = (result[:, None] + code[None, :]).ravel()
        return result

    left = sums(codes[: order // 2])
    right = sums(codes[order // 2 :])
    row_count = max(1, 2**20 // len(right))
    seen = np.zeros(grid, dtype=bool)
    for start in range(0, len(left), row_count):
        packed = left[start : start + row_count, None] + right[None, :]
        index = np.zeros_like(packed)
        for place in range(order):
            index += (packed % guard_base % size) * size**place
            packed //= guard_base
        seen[index] = True
    # There are exactly as many input tuples as grid points.
    if not seen.all():
        raise AssertionError(f"Mixed tiling misses {grid - np.count_nonzero(seen)} points.")


def cyclic_basis(colors, modulus):
    order = len(colors)
    size = len(colors[0])
    weights = np.array([size**i for i in range(order)])
    return np.unique(np.concatenate([
        (color @ weights - carry * size**(i + 1)) % modulus
        for i, color in enumerate(colors)
        for carry in range(order)
    ]))


def cyclic_energy(basis, modulus, order):
    indicator = np.zeros(modulus, dtype=np.float64)
    indicator[basis] = 1
    spectrum = np.fft.rfft(indicator)
    del indicator
    spectrum **= order
    counts = np.fft.irfft(spectrum, n=modulus)
    del spectrum

    # Check the floating-point transform before computing the integer energy.
    # For small cases, compare every count against integer convolution too.
    exact = None
    if len(basis) * modulus * order <= 10**8:
        exact = np.zeros(modulus, dtype=np.int64)
        exact[0] = 1
        for _ in range(order):
            next_counts = np.zeros_like(exact)
            for element in basis:
                next_counts += np.roll(exact, int(element))
            exact = next_counts

    energy = total = 0
    minimum = len(basis)**(order - 1)
    max_error = 0.0
    for start in range(0, modulus, 2**20):
        block = counts[start : start + 2**20]
        rounded = np.rint(block)
        error = float(np.max(np.abs(block - rounded)))
        if not error < 0.01:
            raise ArithmeticError(f"The FFT rounding error is too large ({error:g}).")
        max_error = max(max_error, error)
        integers = rounded.astype(np.int64)
        if exact is not None and not np.array_equal(integers, exact[start : start + len(block)]):
            raise AssertionError("The FFT counts differ from the integer counts.")
        minimum = min(minimum, int(integers.min()))
        maximum = int(integers.max())
        if maximum > len(basis)**(order - 1) or minimum < 1:
            raise AssertionError("A representation count is out of range.")
        if len(block) * maximum**2 <= np.iinfo(np.int64).max:
            energy += int(integers @ integers)
            total += int(integers.sum())
        else:
            energy += sum(int(value)**2 for value in integers)
            total += sum(map(int, integers))
    if total != len(basis)**order:
        raise AssertionError("The total number of representations is incorrect.")
    return energy, minimum, max_error, exact is not None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("order", type=int)
    parser.add_argument("depths", type=int, nargs="+")
    parser.add_argument("--prime", type=int, default=5)
    parser.add_argument("--seed", type=int, default=1192)
    parser.add_argument("--trials", type=int, default=1)
    parser.add_argument("--modulus", type=int, help="Use this modulus for a single depth.")
    parser.add_argument("--full-modulus", action="store_true", help="Use p^(rk) instead of p^(rk-1).")
    args = parser.parse_args()
    order, prime = args.order, args.prime
    if order < 2 or prime <= order or any(prime % d == 0 for d in range(2, math.isqrt(prime) + 1)):
        parser.error("Use an order of at least 2 and a prime greater than the order.")
    if min(args.depths) < 1 or args.trials < 1:
        parser.error("Depths and trial count must be positive.")
    if args.modulus is not None and (len(args.depths) != 1 or args.full_modulus):
        parser.error("Use --modulus with a single depth and without --full-modulus.")

    print("r,k,m,seed,size,min_reps,E,E/m,E/(m*log(m)),variance,fft_error,integer_check", flush=True)
    for depth in args.depths:
        grid = prime**(order * depth)
        modulus = args.modulus if args.modulus is not None else grid // (1 if args.full_modulus else prime)
        if not max(2, grid // prime**order + 1) <= modulus <= grid:
            parser.error("The modulus must give the specified least depth.")
        for seed in range(args.seed, args.seed + args.trials):
            graph = make_graph(order, prime, depth, seed)
            colors = [np.roll(graph, shift, axis=1) for shift in range(order)]
            verify_tiling(colors)
            basis = cyclic_basis(colors, modulus)
            energy, minimum, error, exact = cyclic_energy(basis, modulus, order)
            variance = (modulus * energy - len(basis)**(2 * order)) / modulus**2
            print(f"{order},{depth},{modulus},{seed},{len(basis)},{minimum},{energy},"
                  f"{energy / modulus:.6f},{energy / (modulus * math.log(modulus)):.6f},"
                  f"{variance:.6f},{error:.3g},{exact}", flush=True)


if __name__ == "__main__":
    main()
