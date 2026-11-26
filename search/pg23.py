# Search for a small monotone fan-in-2 circuit separating the edges of the PG(2,3)
# point-line graph from the maximal non-edges (the promise version: L-meta-3773).
# wires 0..12 = points A, 13..25 = lines B; gate j produces wire 26+j.
import random, sys, time
from itertools import combinations

N = 13
D = {0, 1, 3, 9}                      # edge iff (a + b) % 13 in D
edges = [(a, b) for a in range(N) for b in range(N) if (a + b) % N in D]

pairs = {}
for a, b in edges:
    pairs[(1 << a) | (1 << (N + b))] = True
sets = [()] + [(i,) for i in range(N)] + list(combinations(range(N), 2)) + \
       list(combinations(range(N), 3))
for S in sets:
    nonN = frozenset(b for b in range(N) if all((s + b) % N not in D for s in S))
    pairs[sum(1 << s for s in S) + sum(1 << (N + b) for b in nonN)] = False
    pairs[sum(1 << (N + a) for a in nonN) + sum(1 << s for s in S)] = False
tests = list(pairs.items())

wire_in = []
for i in range(2 * N):
    m = 0
    for t, (inp, e) in enumerate(tests):
        if inp >> i & 1:
            m |= 1 << t
    wire_in.append(m)

need_true = need_false = 0
for t, (inp, e) in enumerate(tests):
    if e:
        need_true |= 1 << t
    else:
        need_false |= 1 << t


def masks_of(gates):
    ms = list(wire_in)
    for op, i1, i2 in gates:
        ms.append((ms[i1] & ms[i2]) if op == 0 else (ms[i1] | ms[i2]))
    return ms


def legal(gates):
    for j, (op, a, b) in enumerate(gates):        # a gate reads only wires made before it
        if max(a, b) > 2 * N + j - 1:
            return False
    return True


def cost(gates, out):
    ms = masks_of(gates)
    o = ms[out] if out < len(ms) else 0
    return bin((o ^ need_true) & need_true).count("1") + bin(o & need_false).count("1")


FIRSTGATE = [(0, 0, 13), (1, 0, 1), (1, 0, 13), (1, 0, 2)]


def construction():
    # OR_i AND(p_i, OR_{b in N(i)} q_b): 13*(3+1) + 12 = 64 gates.
    gates = []

    def new(op, a, b):
        gates.append((op, a, b))
        return 2 * N + len(gates) - 1

    terms = []
    for i in range(N):
        nb = [N + b for b in range(N) if (i + b) % N in D]
        a = new(1, nb[0], nb[1]); b = new(1, nb[2], nb[3]); q = new(1, a, b)
        terms.append(new(0, i, q))
    cur = terms[:]
    while len(cur) > 1:
        nxt = []
        for j in range(0, len(cur), 2):
            nxt.append(cur[j] if j + 1 == len(cur) else new(1, cur[j], cur[j + 1]))
        cur = nxt
    return gates, cur[0]


def random_circuit(k, rng):
    gs = []
    for j in range(k):
        wmax = 2 * N + j - 1
        gs.append((rng.randrange(2), rng.randrange(wmax + 1), rng.randrange(wmax + 1)))
    return gs


def anneal(gates, out, rng, iters=700_000, t0=6.0, first=-1):
    cur_g, cur_o = list(gates), out
    cur_c = cost(cur_g, cur_o)
    best = (cur_c, list(cur_g), cur_o)
    lo = 1 if first >= 0 else 0        # gate 0 may be pinned to the desk's shape
    for it in range(iters):
        temp = t0 * (1 - it / iters) ** 2 + 1e-3
        g = list(cur_g); o = cur_o
        j = rng.randrange(lo, len(g))
        r = rng.random()
        op, a, b = g[j]
        if r < 0.10:
            g[j] = (1 - op, a, b)
        elif r < 0.62:
            wmax = 2 * N + j - 1
            ni = rng.randrange(wmax + 1)
            g[j] = (op, ni, b) if rng.random() < 0.5 else (op, a, ni)
        elif r < 0.74:
            wmax = 2 * N + j - 1
            g[j] = (op, rng.randrange(wmax + 1), rng.randrange(wmax + 1))
        elif r < 0.86:
            o = rng.randrange(len(g) + 2 * N)
        else:
            j2 = rng.randrange(lo, len(g))
            op2, a2, b2 = g[j2]
            if j < j2:
                g[j2] = (op2, a if a <= 2 * N + j2 - 1 else a2, b)
                g[j] = (op, a2, b2)
        if not legal(g) or o >= len(g) + 2 * N:
            continue
        nc = cost(g, o)
        if nc <= cur_c or rng.random() < pow(2.718281828, -(nc - cur_c) / temp):
            cur_g, cur_o, cur_c = g, o, nc
            if nc < best[0]:
                best = (nc, list(g), o)
                if nc == 0:
                    return best
    return best


def emit(gates, out):
    print("output wire:", out)
    for j, (op, a, b) in enumerate(gates):
        print("%2d %s %d %d" % (j, "and" if op == 0 else "or ", a, b))


if __name__ == "__main__":
    k = int(sys.argv[1]) if len(sys.argv) > 1 else 63
    mode = sys.argv[2] if len(sys.argv) > 2 else "mix"
    seed = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    budget = float(sys.argv[4]) if len(sys.argv) > 4 else 900.0
    first = int(sys.argv[5]) if len(sys.argv) > 5 else -1   # pin gate 0 to FIRSTGATE[first]
    rng = random.Random(seed)
    print("tests: %d (%d true, %d false)" % (len(tests), bin(need_true).count("1"),
          bin(need_false).count("1")), flush=True)
    g64, o64 = construction()
    print("sanity: the 64-gate construction has %d violations on %d gates"
          % (cost(g64, o64), len(g64)), flush=True)

    best = (10 ** 9, None, None)
    for drop in range(len(g64)):
        op, a, b = g64[drop]

        def fix(w, drop=drop):
            return w - 1 if w >= 2 * N + drop else w

        for repl in (a, b):
            cand = list(g64[:drop]) + [(o2, fix(repl if x == 2 * N + drop else x),
                                       fix(repl if y == 2 * N + drop else y))
                                      for (o2, x, y) in g64[drop + 1:]]
            oo = fix(o64 if o64 != 2 * N + drop else repl)
            cc = cost(cand, oo)
            if cc < best[0]:
                best = (cc, cand, oo)
    print("best one-gate deletion from the construction: %d violations" % best[0], flush=True)

    best_overall = best
    t0 = time.time(); run = 0
    while time.time() - t0 < budget:
        if mode == "rand":
            sg = random_circuit(k, rng)
        elif mode == "c64":
            sg = list(g64[:k - 1])
        else:
            sg = list(g64[:k - 1]) if run % 3 == 0 else random_circuit(k, rng)
        if first >= 0:
            sg = [FIRSTGATE[first]] + [g for g in sg if g != FIRSTGATE[first]][:k - 2] \
                 + [random_circuit(1, rng)[0]]
        oo = 2 * N + len(sg) - 1
        b = anneal(sg, oo, rng, first=first)
        if b[0] < best_overall[0]:
            best_overall = b
            print("run %3d t=%4ds k=%d violations=%d" % (run, time.time() - t0, k, b[0]), flush=True)
            if b[0] == 0:
                break
        run += 1
    print("BEST violations:", best_overall[0], "after", run, "runs,", int(time.time() - t0), "s",
          flush=True)
    if best_overall[1] is not None:
        emit(best_overall[1], best_overall[2])
        with open("best_k%d_f%d_s%d.txt" % (k, first, seed), "w") as fh:
            fh.write("violations %d\noutput %d\n" % (best_overall[0], best_overall[2]))
            for gg in best_overall[1]:
                fh.write("%s %d %d\n" % gg)
