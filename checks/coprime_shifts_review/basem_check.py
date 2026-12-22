#!/usr/bin/env python3
# exact (Fraction/int) re-check of Lemma basem: kappa -> m*kappa in Theorem gap (general K) and Prop oddgap2.
# Thin glue: a few seconds, bounded memory (numbers of a few thousand bits, < 100 elements per instance).
# Re-implements the constructions from the construction of Paper A (Section "Pairwise coprime speeds") independently.
import sys, random, faulthandler, signal
faulthandler.register(signal.SIGUSR1, all_threads=True)
from fractions import Fraction as F
from math import gcd, factorial, ceil

class Skip(Exception): pass

def isprime(n):
    if n < 2: return False
    d = 2
    while d * d <= n:
        if n % d == 0: return False
        d += 1
    return True

def ceilF(x): return -((-x.numerator) // x.denominator)

def gap_instance(K, delta, deltap, a, mult):
    """Theorem gap construction with kappa replaced by mult*kappa. returns (V list, facts ok flag, info)"""
    M, g = K + 1, K + 2
    eps = F(1, M) - delta
    epsp = F(1, M) - deltap
    assert 0 < eps <= epsp < g * eps and epsp < F(2, M * (M + 2)), "hypotheses"
    p, q = eps.numerator, eps.denominator
    lam = epsp / eps
    mm = len(a); A = sum(a)
    T = A + q
    R0 = 2 * lam * mm / (g - lam)
    S = ceilF(g * R0) + mm
    if S > 250: raise Skip()
    kappa = 2 * K * (K + 1) * (K + 2) * factorial(S) * mult
    eta = lambda k: eps / F(g) ** k
    k = 1
    while F(g) ** k / (eps * M * T * kappa) < R0: k += 1
    ks = k
    R = F(g) ** ks / (eps * M * T * kappa)
    s = [ceilF(R) + i for i in range(mm)]
    mi = [T * kappa * si + 1 for si in s]
    L = 1
    for x in mi: L *= x
    ci = [M * L // x for x in mi]
    assert all(M * L % x == 0 for x in mi)
    beta = [a[i] * kappa * s[i] for i in range(mm)]
    u = L + sum(beta[i] * ci[i] for i in range(mm))
    ku = 0
    while lam * eta(ku) > F(1, 2 * M * T): ku += 1
    k0 = 0
    mu = min(F(1, 6 * M * (M + 1) * T), (g - lam) / (4 * K * M * M))
    while not (lam * eta(k0) < mu): k0 += 1
    es, eu, e0 = eta(ks), eta(ku), eta(k0)
    ok = True; why = []
    # G0
    if not all(1 <= x <= S for x in s) or not all(s[i] <= R + mm for i in range(mm)): ok = False; why.append("G0")
    # G1
    if any(gcd(mi[i], mi[j]) != 1 for i in range(mm) for j in range(i + 1, mm)): ok = False; why.append("G1 coprime")
    if not all((x - 1) % (T * kappa) == 0 for x in mi) or kappa % M or any(b % M for b in beta): ok = False; why.append("G1 congr")
    # G2
    if not all(es * M * x >= 1 and lam * es * M * x + K * M * M * lam * e0 < g for x in mi): ok = False; why.append("G2")
    # G3
    E1 = sum(F(a[i], M * T * mi[i]) for i in range(mm))
    E0 = lam * e0 * (1 + M * sum(F(beta[i], mi[i]) for i in range(mm)))
    if not (K * E1 <= eu and lam * eu + E1 + E0 < F(1, M * T)): ok = False; why.append("G3")
    # G5
    if min(ks, ku, k0) < 1: ok = False; why.append("G5")
    # V
    V = set()
    for (c, k_) in [(L, k0)] + [(c, ks) for c in ci] + [(u, ku)]:
        for j in range(1, K + 1):
            for i in range(k_ + 1):
                V.add(c * j * g ** i)
    return V, ok, why, dict(K=K, S=S, kappa_bits=kappa.bit_length(), ks=ks, ku=ku, k0=k0, n=len(V))

def odd_instance(W, delta, deltap, a, mult):
    eps = F(1, 2) - delta
    lam = (F(1, 2) - deltap) / eps
    assert F(1, 4) < deltap <= delta < F(1, 2) and lam < W + 2
    epsp = lam * eps
    q = eps.denominator
    mm = len(a); A = sum(a)
    T = W * A + q
    R0 = 2 * lam * mm / (W + 2 - lam)
    S = ceilF(3 * R0) + mm
    if S > 250: raise Skip()
    kappa = 12 * factorial(S) * mult
    eta = lambda k: eps / F(3) ** k
    k = 1
    while F(3) ** k / (2 * eps * T * kappa) < R0: k += 1
    ks = k
    R = F(3) ** ks / (2 * eps * T * kappa)
    s = [ceilF(R) + i for i in range(mm)]
    mi = [T * kappa * si + 1 for si in s]
    L = 1
    for x in mi: L *= x
    ci = [2 * L // x for x in mi]
    beta = [a[i] * kappa * s[i] for i in range(mm)]
    u = L + sum(beta[i] * ci[i] for i in range(mm))
    ku = 0
    while lam * eta(ku) > F(1, 4 * T): ku += 1
    k0 = 0
    mu = min(F(1, 48 * T), (W + 2 - lam) / 16)
    while not (lam * eta(k0) < mu): k0 += 1
    es, eu, e0 = eta(ks), eta(ku), eta(k0)
    ok = True; why = []
    if any(gcd(mi[i], mi[j]) != 1 for i in range(mm) for j in range(i + 1, mm)): ok = False; why.append("coprime")
    if any(x % 2 == 0 for x in mi) or any(b % 2 for b in beta): ok = False; why.append("parity")
    if not all(2 * es * x >= 1 and 2 * lam * es * x + 4 * lam * e0 < W + 2 for x in mi): ok = False; why.append("H1")
    E1 = sum(F(a[i], 2 * T * mi[i]) for i in range(mm))
    E0 = lam * e0 * (1 + 2 * sum(F(beta[i], mi[i]) for i in range(mm)))
    if not (E1 <= eu and lam * eu + W * E1 + E0 < F(1, 2 * T)): ok = False; why.append("H2")
    if min(ks, ku, k0) < 1: ok = False; why.append("depth")
    V = set()
    for (c, k_) in [(L, k0)] + [(c, ks) for c in ci] + [(u, ku)]:
        for i in range(k_ + 1):
            V.add(c * 3 ** i)
    return V, ok, why, dict(W=W, S=S, ks=ks, ku=ku, k0=k0, n=len(V))

def primes_between(lo, hi): return [x for x in range(lo, hi) if isprime(x)]

def main():
    random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
    cnt = int(sys.argv[2]) if len(sys.argv) > 2 else 200
    print("start", flush=True)
    stat = dict(gap_inst=0, gap_factsfail=0, gap_div_new=0, gap_div_orig_instances=0, odd_inst=0, odd_factsfail=0, odd_div_new=0, odd_div_orig_instances=0)
    for _ in range(cnt):
        K = random.randint(1, 8)
        M, g = K + 1, K + 2
        mm = random.randint(1, 4)
        a = [random.randint(1, 9) for _ in range(mm)]
        # choose eps = p/q, lam in [1,g) rational, with eps' < 2/(M(M+2))
        lam = F(random.randint(100, 100 * g - 60), 100)
        q = random.randint(200, 800)
        pmax = int((F(2, M * (M + 2)) / lam) * q)
        if pmax < 1: continue
        p = random.randint(1, pmax)
        eps = F(p, q)
        if not (eps * lam < F(2, M * (M + 2)) and eps < F(1, M)):
            continue
        delta = F(1, M) - eps; deltap = F(1, M) - eps * lam
        # a prime m > g (several choices, including large)
        import time; t0=time.time()
        m = random.choice(primes_between(g + 1, 40))
        print('inst K=%d lam=%s eps=%s mm=%d'%(K,lam,eps,mm), file=sys.stderr, flush=True)
        # NEW construction (mult = m)
        try:
            V, ok, why, info = gap_instance(K, delta, deltap, a, m)
        except Skip:
            stat['skipped_bigS']=stat.get('skipped_bigS',0)+1; continue
        stat["gap_inst"] += 1
        if not ok:
            stat["gap_factsfail"] += 1; print("GAP FACTS FAIL", K, delta, deltap, a, why)
        bad = [v for v in V if v % m == 0]
        if bad: stat["gap_div_new"] += 1; print("GAP element divisible by m", m, info)
        # ORIGINAL construction (mult = 1) as a control: is some element divisible by m?
        V0, ok0, why0, info0 = gap_instance(K, delta, deltap, a, 1)
        if not ok0: print("GAP orig facts fail (unexpected)", why0)
        if any(v % m == 0 for v in V0): stat["gap_div_orig_instances"] += 1
        # odd gap (K=1 analogue), m >= 5 prime
        W = random.choice([1, 3, 5])
        while True:
            eps2 = F(random.randint(1, 24), random.randint(40, 120))
            lam2 = F(random.randint(100, 100 * (W + 2) - 60), 100)
            if lam2 >= 1 and lam2 < W + 2 and eps2 * lam2 < F(1, 4) and eps2 < F(1, 4):
                break
        d2 = F(1, 2) - eps2; dp2 = F(1, 2) - eps2 * lam2
        if dp2 > F(1, 4) and d2 >= dp2:
            m2 = random.choice([x for x in primes_between(5, 40)])
            try:
                V, ok, why, info = odd_instance(W, d2, dp2, a, m2)
            except Skip:
                stat['skipped_bigS_odd']=stat.get('skipped_bigS_odd',0)+1; continue
            stat["odd_inst"] += 1
            if not ok: stat["odd_factsfail"] += 1; print("ODD FACTS FAIL", W, d2, dp2, a, why)
            if any(v % m2 == 0 for v in V): stat["odd_div_new"] += 1; print("ODD element divisible by m", m2, info)
            V0, ok0, why0, _ = odd_instance(W, d2, dp2, a, 1)
            if any(v % m2 == 0 for v in V0): stat["odd_div_orig_instances"] += 1
    print(stat)

main()
