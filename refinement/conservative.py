"""Refine both sides according to 010,100. Run python -B conservative.py."""
from check_prefix import count
from itertools import product, combinations


def split(n=12):
    sides = {}
    for p in ("3012", "3201", "3210"):
        all_, a, b, ab = [count(n, p, f, g)
                          for f, g in [(False, False), (True, False),
                                       (False, True), (True, True)]]
        sides[p] = [(z, x-z, y-z, w-x-y+z) for w,x,y,z in zip(all_,a,b,ab)]
    return sides


def direct(n):
    triples = tuple(combinations(range(n),3))
    quads = tuple(combinations(range(n),4))
    result = {p:[0]*4 for p in ("3012","3201","3210")}
    for e in product(*(range(i+1) for i in range(n))):
        has010 = any(e[i] == e[k] < e[j] for i,j,k in triples)
        has100 = any(e[j] == e[k] < e[i] for i,j,k in triples)
        cell = 2*has010 + has100
        result["3012"][cell] += not any(e[j]<e[k]<e[l]<e[i] for i,j,k,l in quads)
        result["3201"][cell] += not any(e[k]<e[l]<e[j]<e[i] for i,j,k,l in quads)
        result["3210"][cell] += not any(e[l]<e[k]<e[j]<e[i] for i,j,k,l in quads)
    return result


def verify():
    sides = split()
    for i in range(9):
        d = direct(i)
        for p in sides:
            assert sides[p][i] == tuple(d[p])
    for i in range(13):
        a, b, c = (sides[p][i] for p in ("3012","3201","3210"))
        assert a[0] == b[0] == c[0] and a[2] == b[2] == c[2]
        assert sum(a) == sum(b) == sum(c)
        assert a[1]-b[1] == (3 if i == 12 else 0)
    return sides


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    sides = verify()
    print("n","avoided","neither","only100","only010","both",sep="\t")
    for i in range(13):
        for p in sides:
            print(i,p,*sides[p][i],sep="\t")
