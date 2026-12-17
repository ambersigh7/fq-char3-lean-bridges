"""Generate primitive polynomials over F3. Coefficients are low to high."""
from pathlib import Path


def factors(n):
    d = 2
    while d*d <= n:
        if n % d == 0:
            yield d
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        yield n


def digits(n, m):
    return [(n // (3**i)) % 3 for i in range(m)]


def primitive(m):
    L = 3**m-1
    primes = tuple(factors(L))
    for serial in range(1, L+1):
        if serial % 3 == 0:
            continue
        c = digits(serial, m)
        if sum(c) % 3 == 1 and m > 1:
            continue
        one = [1] + [0]*(m-1)
        x = [0, 1] + [0]*(m-2) if m >= 2 else c

        def mul(a, b):
            v = [0]*(2*m-1)
            for i, t in enumerate(a):
                if t:
                    for j, u in enumerate(b):
                        v[i+j] += t*u
            for j in range(2*m-2, m-1, -1):
                if v[j] % 3:
                    for i, t in enumerate(c):
                        v[j-m+i] += (v[j] % 3)*t
            return [t % 3 for t in v[:m]]

        def power(k):
            a, b = one, x
            while k:
                if k % 2:
                    a = mul(a, b)
                b = mul(b, b)
                k //= 2
            return a

        if all(power(L//p) != one for p in primes) and power(L) == one:
            return serial
    raise ArithmeticError(m)


if __name__ == '__main__':
    vals = [0]+[primitive(m) for m in range(1, 18)]
    # In F3[T] / (T^m - sum_i c_i T^i), the element T has exact order
    # 3^m-1. All nonzero residue classes are therefore units.
    header = 'static const unsigned relations[] = {' + ', '.join(map(str, vals)) + '};\n'
    path = Path(__file__).with_name('relations.h')
    if path.exists():
        if path.read_text(encoding='ascii') != header:
            raise ValueError('wrong generator table')
    else:
        path.write_text(header, encoding='ascii')
    print(header.strip())
