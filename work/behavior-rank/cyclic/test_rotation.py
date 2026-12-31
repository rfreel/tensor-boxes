"""Run from the parent with PYTHONPATH=. and pass the shared library path."""
import ctypes as ct
from dataclasses import replace
from itertools import product
from random import Random
import sys

from machine import Machine
from rotation import canonical, compile_rotation, divide, from_record, gcd, query, rotation
from verify_code import verify

U = ct.c_uint64
Ptr = ct.POINTER(U)
lib = ct.CDLL(sys.argv[1])
lib.cyclic_rank.argtypes = [ct.c_uint, ct.c_size_t, Ptr, Ptr]
lib.cyclic_encode.argtypes = [ct.c_uint, Ptr, Ptr, Ptr]


def check(ok):
    if not ok:
        raise AssertionError("mismatch")


def reject(fn, *args):
    try:
        fn(*args)
    except ValueError:
        return
    raise AssertionError("mutant passed")


def elimination(n, sensors):
    # Low pivot first. Generate complete probe rows via modular indices.
    basis = {}
    for a in sensors:
        for t in range(n):
            v = ((a << t) | (a >> (n - t))) & ((1 << n) - 1)
            while v:
                p = v & -v
                if p not in basis:
                    basis[p] = v
                    break
                v ^= basis[p]
        if len(basis) == n:
            break
    return len(basis)


def pack(w, xs):
    return (U * (w * len(xs)))(*(x >> (64*i) for x in xs for i in range(w)))


def unpack(data):
    return sum(x << (64*i) for i, x in enumerate(data))


def native(n, sensors, g, state):
    w = (n + 63) // 64
    out, z = (U * (1 + n // 64))(), (U * w)()
    k = lib.cyclic_rank(n, len(sensors), pack(w, sensors), out)
    check(unpack(out) == g and k == n + 1 - g.bit_length())
    check(lib.cyclic_encode(n, out, pack(w, [state]), z) == k)
    check(unpack(z) == sum((((g << i) & state).bit_count() % 2) << i for i in range(k)))
    return k


def period(n, masks, x):
    values = []
    for _ in range(n):
        values.append(sum(((x & s).bit_count() % 2) << i for i, s in enumerate(masks)))
        x = (x >> 1) | ((x % 2) << (n - 1))
    return values


def family(arity, cap, rng):
    cases = states = queries = 0
    for n in range(1, cap + 1):
        for masks in product(range(1 << n), repeat=arity):
            source = Machine(n, masks, (rotation(n),))
            g, code = compile_rotation(source)
            k = native(n, masks, g, rng.getrandbits(n))
            check(k == code.machine.n == elimination(n, masks))
            cases += 1
            if arity != 2 or n > 5:
                continue
            target, realize = canonical(source, g)
            labels = set()
            for x in range(1 << n):
                ys = period(n, masks, x)
                z = from_record(source, code, ys)
                check(z == code.encode(x) and code.encode(code.realize(z)) == z)
                labels.add(z)
                buf = (U * 1)()
                check(lib.cyclic_encode(n, pack(1, [g]), pack(1, [x]), buf) == k)
                y = buf[0]
                check(period(n, masks, realize(y)) == ys)
                for reading in ys:
                    check(target.read(y) == reading)
                    y = target.step(y, 0)
                check(y == buf[0])
                states += 1
            check(len(labels) == 1 << k)
            for a in range(1 << n):
                value, pair = query(code, 0, a)
                if divide(a, g)[1]:
                    u, v = pair
                    check(period(n, masks, u) == period(n, masks, v))
                    check(((u ^ v) & a).bit_count() % 2 == 1)
                else:
                    check(value == 0 and pair is None)
                queries += 1
    print(arity, "sensors", cases, "cases", states, "states", queries, "targets")


def main():
    rng = Random(0xF75E64CB)
    family(1, 12, rng)
    family(2, 7, rng)
    for n in (1, 2, 31, 32, 63, 64, 65, 120, 127, 128, 129, 255, 256, 257,
              511, 512, 513, 1024, 2048, 4095, 4096):
        s = rng.getrandbits(n)
        for masks in ((), (0,), (1,), (3 if n > 1 else 1,), (s, s),
                      ((1 << n)-1,), (s, rng.getrandbits(n), 1, 0)):
            g = (1 << n) | 1
            for m in masks:
                g = gcd(g, m)
            k = native(n, masks, g, rng.getrandbits(n))
            if n <= 513:
                check(k == elimination(n, masks))
    print("147 native boundary cases")
    for mask, k in [(sum(1 << i for i in range(0, 120, 3)), 3),
                    (1 | (1 << 60), 60), (1, 120), (0, 0)]:
        src = Machine(120, (mask | (1 << 120),), (rotation(120),))
        g, c = compile_rotation(src)
        check(native(120, (mask,), g, 37) == k == c.machine.n)
        x = rng.getrandbits(120)
        target, realize = canonical(src, g)
        buf = (U * 2)()
        check(lib.cyclic_encode(120, pack(2, [g]), pack(2, [x]), buf) == k)
        y = unpack(buf)
        check(c.encode(realize(y)) == c.encode(x))
        for reading in period(120, (mask,), x):
            check(target.read(y) == (reading ^ 1))
            y = target.step(y, 0)
        check(from_record(src, c, [y ^ 1 for y in period(120, (mask,), x)]) == c.encode(x))
    src = Machine(6, (5, 7), (rotation(6),))
    g, c = compile_rotation(src)
    check(g == 1 and verify(src, c) == 6)
    reject(verify, src, replace(c, probes=c.probes[::-1]))
    reject(verify, src, replace(c, machine=replace(c.machine, actions=((0,)*6,))))
    reject(verify, src, replace(c, section=(0,)*6))
    reject(compile_rotation, Machine(6, (1,), (tuple(reversed(rotation(6))),)))
    reject(from_record, src, c, [0]*5)
    reject(from_record, src, c, [1]+[0]*5)
    reject(rotation, 0)
    buf = (U * 2)(8, 0)
    check(lib.cyclic_rank(3, 1, buf, (U * 1)()) == -1)
    check(lib.cyclic_rank(4097, 0, None, buf) == -1)
    check(lib.cyclic_rank(3, 1, None, buf) == -1)
    print("120-bit controls and 10 negative controls passed")


if __name__ == "__main__":
    main()
