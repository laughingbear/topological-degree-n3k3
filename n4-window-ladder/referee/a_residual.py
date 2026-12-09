# (a) Referee's own residual-word enumeration. Column gains range over -6..6 (a column has 6 cells);
# words of length K with every sub-window of length k < K obeying sum <= B[k], total >= target.
# Bounds: published Thm 23.5 (k <= 6) plus, for K = 8 / 9, the claimed L(7) = 15 / L(8) = 18.
# Theorem 23.2 ("3 3 forces neighbours <= 1") is optionally added; it is implied by L(3) = 7, which we also check.
import sys, json

def residual(K, B, target, lo=-6, hi=6, thm232=False):
    out = []
    w = []
    def ok_suffix():
        n = len(w)
        for k in range(1, n + 1):
            if k in B and sum(w[n - k:]) > B[k]: return False
        if thm232 and n >= 2:
            # 3 3 x and x 3 3 -> x <= 1
            if n >= 3 and w[-3] == 3 and w[-2] == 3 and w[-1] > 1: return False
            if n >= 3 and w[-2] == 3 and w[-1] == 3 and w[-3] > 1: return False
        return True
    def rec():
        n = len(w)
        if n == K:
            if sum(w) >= target: out.append(tuple(w))
            return
        # prune: remaining columns contribute at most B[K-n] (or 3 each) -> need sum(w)+B[rem] >= target
        rem = K - n
        cap = B.get(rem, 3 * rem)
        if sum(w) + cap < target: return
        for g in range(lo, hi + 1):
            w.append(g)
            if ok_suffix(): rec()
            w.pop()
    rec()
    return out

PUB = {1: 3, 2: 6, 3: 7, 4: 10, 5: 11, 6: 14}
if __name__ == "__main__":
    res = {}
    for K, extra, target in ((7, {}, 16), (8, {7: 15}, 19), (9, {7: 15, 8: 18}, 20)):
        B = dict(PUB); B.update(extra)
        for thm in (False, True):
            ws = residual(K, B, target, thm232=thm)
            neg = [w for w in ws if min(w) < 0]
            print(f"K={K} target>={target} bounds={sorted(B.items())} thm23.2={thm}: {len(ws)} words, {len(neg)} with a negative gain, max gain letter {max((max(w) for w in ws), default=None)}")
            res[f"K{K}_thm{int(thm)}"] = [''.join(map(str, w)) for w in ws]
        # controls (sum == L), gains -6..6
        ctl = [w for w in residual(K, B, target - 1, thm232=False) if sum(w) == target - 1]
        print(f"   controls sum == {target-1}: {len(ctl)} words ({sum(1 for w in ctl if min(w) < 0)} with a negative gain; {sum(1 for w in ctl if min(w) >= 0)} in 0..3)")
        res[f"K{K}_ctl"] = [','.join(map(str, w)) for w in ctl]
    json.dump(res, open(sys.argv[1] if len(sys.argv) > 1 else "a_residual.json", "w"), indent=0)
