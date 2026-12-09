# P308 scoping: residual 7-column gain words at rung 3 (sum >= 16) after all certified bounds. Pure arithmetic.
import itertools
L = {1: 3, 2: 6, 3: 7, 4: 10, 5: 11, 6: 14}
def ok(w):
    n = len(w)
    for k, b in L.items():
        for i in range(n - k + 1):
            if sum(w[i:i + k]) > b: return False
    for i in range(n - 1):            # Theorem 23.2: two adjacent gain-3 columns leave neighbours <= 1
        if w[i] == 3 and w[i + 1] == 3:
            if i + 2 < n and w[i + 2] > 1: return False
            if i - 1 >= 0 and w[i - 1] > 1: return False
    return True
ws = [w for w in itertools.product(range(4), repeat=7) if sum(w) >= 16 and ok(w)]
if __name__ == "__main__":
    print(len(ws))
    for w in ws: print(*w, sum(w))
