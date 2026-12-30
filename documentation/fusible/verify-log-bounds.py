"""Rational enclosure for the third iterated logarithm of f(2).

All inequalities use integers or Fraction. No floating-point logarithms,
large factorials, or evaluations of the recursive function are needed.
"""
from fractions import Fraction as Q


def check(condition, label):
    if not condition:
        raise ArithmeticError(label)


def small_log(x, terms=32):
    """Bound ln x on [1,2] by the atanh series and a geometric tail."""
    check(1 <= x <= 2, 'range reduction')
    z = (x - 1) / (x + 1)
    power = z
    lower = Q(0)
    for i in range(terms):
        lower += 2 * power / (2*i + 1)
        power *= z*z
    return lower, lower + 2*power / ((2*terms+1) * (1-z*z))


ln2_lo, ln2_hi = small_log(Q(2))


def natural_log(x):
    check(x >= 1, 'positive logarithm argument')
    k = x.bit_length() - 1
    lo, hi = small_log(Q(x, 2**k))
    return k*ln2_lo + lo, k*ln2_hi + hi


def integral_i(x, log_x):
    return x**3 * (log_x/3 - Q(4, 9)) + Q(x*x, 2) - Q(1, 18)


def integral_s(x, log_x):
    return x*x * (log_x/2 - Q(3, 4)) + x - Q(1, 4)


def integral_j(x, log_x):
    return x*x * (log_x/2 - Q(1, 4)) + Q(1, 4)


def amp(b, j, e):
    return (j+1)*e + b*j*(j+1)*(2*j+1)//6


m = 1541023937 + 1
start = 31 * 2**31 + 1
check(amp(25, m - 2**25 - 2, 0) == 28547255357195169207377332000, 'lower integer')
check(amp(31, m, start) + 34 == 37815391048965773622309586144, 'upper integer')
log_m_lo, _ = natural_log(m)
_, log_next_hi = natural_log(m+1)
loss = 3*m*(m+1)//2
left = (integral_i(m, log_m_lo) - integral_s(m+1, log_next_hi)) / ln2_hi - loss
right = (integral_i(m+1, log_next_hi) + integral_j(m+1, log_next_hi)) / ln2_lo
right += loss + (m+1)*start + 34
floor_left = left.numerator // left.denominator
ceil_right = -(-right.numerator // right.denominator)
check(2**94 < floor_left < ceil_right < 2**95, 'tower tops')
low = natural_log(floor_left)[0] / ln2_hi
high = natural_log(ceil_right)[1] / ln2_lo
check(Q('94.816588507') < low < high < Q('94.816588519'), 'decimal interval')
print(f'{floor_left} < log2(log2(f(2))) < {ceil_right}')
print('94.816588507 < log2(log2(log2(f(2)))) < 94.816588519')
