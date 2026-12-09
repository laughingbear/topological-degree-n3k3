# Appendix to Addendum 23: a hand proof that 2 2 2 is impossible at the second rung

Rows 1–4 (j = 2), three consecutive columns; "full" = gain 2. This is the case j = 2 of Theorem 23.2 for a third column of gain 2,
written out sign by sign as a worked example of the method (two sign-only lemmas, then propagation through three-term relations). It
uses only the 6-sets {0,2,3,4,c,c+1}, which lie in G₂. It is written for the columns 7, 8, 9; since it uses only the labels 0, …, 5 and
the column vertices, the relabelling argument of Lemma 23.4 gives it for every first column c ≥ 6. Every step was checked by hand by the
reviewer (`referee/REPORT-1-…`, §5 C1). Machine version: `code/p288_proof222.py`, log `code/p288_proof222.log` (each step below is
one clause of that log).

## 0. Conventions
Chirotope χ on sorted 4-sets, extended to ordered tuples by the permutation sign. Cell (i, c) = facet {i, i+1, c, c+1}.
From the sink condition: **(i, c) is a positive sink iff**
  χ(0,i,i+1,c) = +, χ(0,i,i+1,c+1) = −, χ(i,i+1,c,c+1) = +, χ(0,i+1,c,c+1) = −, χ(0,i,c,c+1) = +,
**and a negative sink iff all five signs are opposite**; otherwise σ(i,c) = 0.
3-term GP relation with contraction pair σ = {s,t} and a < b < c < d: the three numbers χ(s,t,a,b)χ(s,t,c,d), −χ(s,t,a,c)χ(s,t,b,d),
χ(s,t,a,d)χ(s,t,b,c) are not all equal. (Signs of unsorted tuples carry the permutation sign; e.g. χ(3,8,4,9) = −χ(3,4,8,9).)
Rows 1–4, columns c = 7, 8, 9; "full column" = gain ≥ 2.

## 1. Lemma 1 (column pattern; sign-only; = Lemma 23.1(c) at j = 2)
A full column of rows 1–4 has exactly two positive sinks, in rows {1,3}, {1,4} or {2,4}, and no negative sink.
Proof. Positive sinks at (i,c) and (i+1,c) would need χ(0,i+1,c,c+1) = − (from the first) and = + (from the second). So positives are
non-adjacent, at most two, in {1,3}, {1,4}, {2,4}; gain = 2 − #negatives ≥ 2 forces no negatives. ∎

## 2. Lemma 2 (consecutive full columns alternate; sign-only; = Lemma 23.1(d))
Positive sinks at (i,c) and (i,c+1) are incompatible (χ(0,i,i+1,c+1) = − and = +). Hence consecutive full columns have disjoint
positive row sets; among the patterns of Lemma 1 the only disjoint pair is {1,3} | {2,4}, so a run of ≥ 2 full columns alternates
{1,3}, {2,4}. **Therefore 222 is one of the two checkerboards: A = {2,4},{1,3},{2,4} or B = {1,3},{2,4},{1,3} (columns 7, 8, 9).** ∎

## 3. Case A: positives (2,7), (4,7), (1,8), (3,8), (2,9), (4,9); claim: (3,9) is a negative sink (contradicting Lemma 1)
Known signs (five per positive sink):
(2,7): χ0237 +, χ0238 −, χ2378 +, χ0378 −, χ0278 +.   (4,7): χ0457 +, χ0458 −, χ4578 +, χ0578 −, χ0478 +.
(1,8): χ0128 +, χ0129 −, χ1289 +, χ0289 −, χ0189 +.   (3,8): χ0348 +, χ0349 −, χ3489 +, χ0489 −, χ0389 +.
(2,9): χ0239 +, χ023(10) −, χ239(10) +, χ039(10) −, χ029(10) +.   (4,9): χ0459 +, χ045(10) −, χ459(10) +, χ059(10) −, χ049(10) +.
(3,9) is a negative sink iff χ0349 −, χ034(10) +, χ349(10) −, χ049(10) +, χ039(10) −. Three of the five already hold (χ0349 −,
χ039(10) −, χ049(10) +). It remains to show χ034(10) = + and χ349(10) = −:
A1. (2,8) is not a negative sink (Lemma 1), and four of its five negative-sink signs hold (χ0238 −, χ0239 +, χ0389 +, χ0289 −),
    so the fifth fails: **χ2389 = +**.
A2. GP σ = {3,8} on {0,2,3,4,8,9} (signs χ0238 −, χ3489 +, χ0348 +, χ2389 +, χ0389 +): **χ2348 = +**.
    [Check: χ(3,8,0,2)χ(3,8,4,9) = (+χ0238)(−χ3489) = +; −χ(3,8,0,4)χ(3,8,2,9) = −(−χ0348)(+χ2389) = +; so χ(3,8,0,9)χ(3,8,2,4) =
    (+χ0389)(−χ2348) must be −, i.e. χ2348 = +.]
A3. GP σ = {3,8} on {0,2,3,4,7,8} (χ0238 −, χ0348 +, χ2378 +, χ0378 −, χ2348 +): **χ3478 = −**.
A4. (3,7) is not a negative sink; four of its negative-sink signs hold (χ0348 +, χ3478 −, χ0478 +, χ0378 −): **χ0347 = +**.
A5. GP σ = {3,7} on {0,2,3,4,7,8} (χ0237 +, χ3478 −, χ0347 +, χ2378 +, χ0378 −): **χ2347 = −**.
A6. GP σ = {3,4} on {0,2,3,4,7,8} (χ3478 −, χ0347 +, χ2348 +, χ0348 +, χ2347 −): **χ0234 = −**.
A7. GP σ = {3,4} on {0,2,3,4,8,9} (χ0234 −, χ3489 +, χ0348 +, χ0349 −, χ2348 +): **χ2349 = −**.
A8. GP σ = {0,3} on {0,2,3,4,9,10} (χ0234 −, χ039(10) −, χ0239 +, χ023(10) −, χ0349 −): **χ034(10) = +**.
A9. GP σ = {3,9} on {0,2,3,4,9,10} (χ0239 +, χ0349 −, χ239(10) +, χ039(10) −, χ2349 −): **χ349(10) = −**.
So (3,9) is a negative sink, and column 9 is not full. Contradiction. ∎

## 4. Case B: positives (1,7), (3,7), (2,8), (4,8), (1,9), (3,9); claim: (2,9) is a negative sink
Known: (1,7): χ0127 +, χ0128 −, χ1278 +, χ0278 −, χ0178 +.   (3,7): χ0347 +, χ0348 −, χ3478 +, χ0478 −, χ0378 +.
(2,8): χ0238 +, χ0239 −, χ2389 +, χ0389 −, χ0289 +.   (4,8): χ0458 +, χ0459 −, χ4589 +, χ0589 −, χ0489 +.
(1,9): χ0129 +, χ012(10) −, χ129(10) +, χ029(10) −, χ019(10) +.   (3,9): χ0349 +, χ034(10) −, χ349(10) +, χ049(10) −, χ039(10) +.
(2,9) is a negative sink iff χ0239 −, χ023(10) +, χ239(10) −, χ039(10) +, χ029(10) −; three hold (χ0239 −, χ039(10) +, χ029(10) −).
B1. (3,8) not negative, four signs hold (χ0348 −, χ0349 +, χ0489 +, χ0389 −): **χ3489 = +**.
B2. GP σ = {3,8} on {0,2,3,4,8,9} (χ0238 +, χ3489 +, χ0348 −, χ2389 +, χ0389 −): **χ2348 = +**.
B3. GP σ = {3,8} on {0,2,3,4,7,8} (χ0238 +, χ3478 +, χ0348 −, χ0378 +, χ2348 +): **χ2378 = −**.
B4. (2,7) not negative, four signs hold (χ0238 +, χ2378 −, χ0378 +, χ0278 −): **χ0237 = +**.
B5. GP σ = {3,7} on {0,2,3,4,7,8} (χ0237 +, χ3478 +, χ0347 +, χ2378 −, χ0378 +): **χ2347 = −**.
B6. GP σ = {2,3} on {0,2,3,4,7,8} (χ2378 −, χ0237 +, χ2348 +, χ0238 +, χ2347 −): **χ0234 = −**.
B7. GP σ = {2,3} on {0,2,3,4,8,9} (χ0234 −, χ2389 +, χ0238 +, χ0239 −, χ2348 +): **χ2349 = −**.
B8. GP σ = {0,3} on {0,2,3,4,9,10} (χ0234 −, χ039(10) +, χ0239 −, χ034(10) −, χ0349 +): **χ023(10) = +**.
B9. GP σ = {3,9} on {0,2,3,4,9,10} (χ0239 −, χ349(10) +, χ0349 +, χ039(10) +, χ2349 −): **χ239(10) = −**.
So (2,9) is a negative sink. Contradiction. ∎

## 5. Reading
The whole argument lives in the three 6-sets {0,2,3,4,c,c+1}, c = 7, 8, 9, and uses only contractions through vertex 3. In words:
after a full checkerboard pair, the next column cannot be full because one of its two middle cells is forced to count −1.
