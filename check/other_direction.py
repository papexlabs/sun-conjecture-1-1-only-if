# Own check of a variant: does the "only if" direction of Sun's Conjecture 1.1 fail as printed?
# S_0=0, S_1=1, S_n = h_n*floor(x/h_n) + (n+2)/2^(n-1) for n>=2, h_n = 2n^2(n+1)/2^n, x = 1/pi; b=c=1, m=2.
from fractions import Fraction as Q
from math import isqrt, comb
import json
# 1/pi enclosure: Chudnovsky partial sums are monotone-alternating; use integer arithmetic to 900 digits.
D = 900; ONE = 10 ** (D + 20)
def chud_inv_pi(terms):
    # 1/pi = 12 * sum (-1)^k (6k)! (13591409+545140134k) / ((3k)! (k!)^3 640320^(3k+3/2))
    from math import factorial as f
    s = Q(0)
    for k in range(terms):
        s += Q((-1) ** k * f(6 * k) * (13591409 + 545140134 * k), f(3 * k) * f(k) ** 3 * 640320 ** (3 * k))
    return s  # times 12/640320^(3/2)
s_lo, s_hi = sorted([chud_inv_pi(70), chud_inv_pi(71)])
# sqrt(640320^3) bounds
N = 640320 ** 3; r = isqrt(N * ONE * ONE); sq_lo, sq_hi = Q(r, ONE), Q(r + 1, ONE)
X_LO, X_HI = 12 * s_lo / sq_hi, 12 * s_hi / sq_lo
assert X_HI - X_LO < Q(1, 10 ** 800) and 0.318309 < float(X_LO) < 0.318310
M = 1500
def z(n):
    h = Q(2 * n * n * (n + 1), 2 ** n); lo, hi = (X_LO / h).__floor__(), (X_HI / h).__floor__(); assert lo == hi, n; return lo
def S(n):
    if n == 0: return Q(0)
    if n == 1: return Q(1)
    return Q(2 * n * n * (n + 1), 2 ** n) * z(n) + Q(n + 2, 2 ** (n - 1))
Ss = [S(n) for n in range(M + 1)]
a = []
for k in range(M):
    v = (Ss[k + 1] - Ss[k]) * 2 ** k / (k + 1); assert v.denominator == 1, k; a.append(int(v))
# closed form for k>=2
assert all(a[k] == (k + 1) * (k + 2) * z(k + 1) - 2 * k * k * z(k) - 1 for k in range(2, M))
primes = [p for p in range(5, M) if all(p % q for q in range(2, isqrt(p) + 1))]
bad = []
for p in primes:
    sp = Ss[p]; assert sp.denominator % p  # p-adic integer
    if (sp.numerator * pow(sp.denominator, -1, p)) % p != 2: bad.append(p)
# excluded family: a_n = A*C(2n,n)*sum_k C(2k,k)^2 C(2(n-k),n-k) x^(n-k): a_0 = A, a_1 = 4A(x+2)
out = dict(coefficients=M, first=a[:8], a1_mod4=a[1] % 4, primes=len(primes), largest_prime=primes[-1], not_2_mod_p=bad,
           max_abs_a_over_k2=max(abs(a[k]) / (k * k) for k in range(2, M)), gap_below_10_to_the=(lambda g: len(str(g.numerator)) - len(str(g.denominator)) + 1)(abs(Ss[M] - X_LO)),
           sum_abs_terms=float(sum(abs(Q((k + 1) * a[k], 2 ** k)) for k in range(M))))
print(json.dumps(out, indent=1))
