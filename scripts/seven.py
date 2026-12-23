"""Direct seven-team check of the uniform 6n rule. Run with ordinary Python (no -O)."""
from itertools import combinations
from check import vector, permcode, rename

def main():
    n = 7
    edges = list(combinations(range(n), 2))
    size = 1 << len(edges)
    assert size == 2097152
    # A separate byte column for each team. Every mass lies between 0 and 42.
    cols = [bytearray(size) for _ in range(n)]
    for m in range(size):
        for i, v in enumerate(vector(n, m, edges, False)):
            cols[i][m] = v
    print('Seven-team mass, normalization and winner checks:', size, flush=True)
    # Compare each edge with its reverse once and check the original inequality
    # in BOTH directions. A clear bit means that i beat j.
    for b, (i, j) in enumerate(edges):
        w = 1 << b
        u, v = cols[i], cols[j]
        for start in range(0, size, 2*w):
            for a in range(start, start+w):
                z = a+w
                x, y = u[a]-u[z], v[z]-v[a]
                if x < 0 or y < 0 or y-x > max(x, -y) or x-y > max(-x, y):
                    raise AssertionError((a, z, i, j, x, y))
    print('Directed flip checks:', size*len(edges), flush=True)
    for k in range(n-1):
        p = list(range(n))
        p[k], p[k+1] = p[k+1], p[k]
        code = permcode(edges, p)
        # Lookup tables split the 21-bit relabeling map into two pieces.
        lo = [rename(a, code) for a in range(1024)]
        hi = [rename(b << 10, code) ^ lo[0] for b in range(size >> 10)]
        for a in range(size):
            z = lo[a & 1023] ^ hi[a >> 10]
            for i, j in enumerate(p):
                if cols[i][a] != cols[j][z]:
                    raise AssertionError((a, z, i, j))
    print('Adjacent transpositions:', (n-1)*size, flush=True)
    print('SEVEN OK')

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    main()
