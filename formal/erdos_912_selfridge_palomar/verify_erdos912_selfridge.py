#!/usr/bin/env python3
"""Independent empirical verification for Erdos Problem #912 (OEIS A071626)
and Selfridge's two-sided order bound h(n) = Theta((n / log n)^(1/2)).
"""
import math
import unittest

def sieve_primes(limit: int):
    is_prime = bytearray(b'') * (limit + 1)
    if limit >= 0: is_prime[0] = 0
    if limit >= 1: is_prime[1] = 0
    for p in range(2, int(limit ** 0.5) + 1):
        if is_prime[p]:
            is_prime[p * p : limit + 1 : p] = bytearray(len(range(p * p, limit + 1, p)))
    return [i for i, v in enumerate(is_prime) if v]

def legendre_val(n: int, p: int) -> int:
    s = 0
    q = p
    while q <= n:
        s += n // q
        q *= p
    return s

def h_exact(n: int, primes=None) -> int:
    if n <= 1:
        return 0
    if primes is None:
        primes = sieve_primes(n)
    exps = set()
    for p in primes:
        if p > n:
            break
        exps.add(legendre_val(n, p))
    return len(exps)

def h_bruteforce(n: int) -> int:
    m = math.factorial(n)
    exps = set()
    d = 2
    while d * d <= m:
        if m % d == 0:
            e = 0
            while m % d == 0:
                m //= d
                e += 1
            exps.add(e)
        d += 1 if d == 2 else 2
    if m > 1:
        exps.add(1)
    return len(exps)

class TestErdos912(unittest.TestCase):
    def test_cross_check_factorial_factorization(self):
        primes = sieve_primes(30)
        for n in range(1, 31):
            self.assertEqual(h_exact(n, primes), h_bruteforce(n), f"mismatch at n={n}")

    def test_oeis_A071626_prefix(self):
        expected = [0, 1, 1, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5]
        primes = sieve_primes(20)
        got = [h_exact(n, primes) for n in range(1, 21)]
        self.assertEqual(got, expected)

    def test_two_sided_order_bound(self):
        primes = sieve_primes(100000)
        ratios = []
        for n in [100, 500, 1000, 5000, 10000, 25000, 50000, 100000]:
            hn = h_exact(n, primes)
            L = math.sqrt(n / math.log(n))
            r = hn / L
            ratios.append((n, hn, round(L, 3), round(r, 4)))
            self.assertGreater(r, 1.5)
            self.assertLess(r, 4.0)
        print('RATIOS:', ratios)

if __name__ == '__main__':
    unittest.main(verbosity=2)
