# Three items for one cold review (2026-12-01, Opus sessions; review planned on Fable)

1. `review-gap2thm-2026-12-01/`: **Theorem G**, the depth law for half-space sets of shape {-2,0,1,3} at odd V >= 9.
   A hand proof plus computer checks. Read `CLAIMS.md`; commands in `logs/COMMANDS.txt`.
   Please check every step of CLAIMS sections 2-3 and rerun the logs. Attack V = 9, the sign identities of section 3,
   and the use of Lemma B's tightness.
2. `scope/`: **scoping of the next proof** (exploratory computer work, no theorem). Read `SCOPING.md`.
   Please check: (a) the covering reformulation in section 1 (deg C = S(U) for EVERY half-space set U; depth <= b at
   odd V; every size from the depth to V - depth occurs); (b) that `hs.py` finds ALL half-space sets (enumeration via
   extreme rays of the dual arrangement); (c) the exhaustive claims of section 3 (rerun `chk.py`, `ablate.py`); (d) the
   survey tables of section 5 (`survey.py`, `survey2.py` read the published survey); (e) whether the conclusions of
   section 6 follow from the data.
Both folders need python-sat and numpy; scope/ also needs the published repo laughingbear/topological-degree-n3k3
cloned at /home/claude/topological-degree-n3k3 (or edit the paths in hs.py, cover.py, survey.py).

3. `thmB/`: **Theorem B**, one block of any length plus far vertices: |S(U)| <= h(V-2-h)/2 when
   E = 4ceil((l-2)/2) + 3k(l-2) + l^2 - (l-2)(V-4) - 6 <= 3 (sufficient: V >= 3k + l + 8). A hand proof plus computer
   checks. Read `CLAIMS-B.md`; commands in `COMMANDS.txt`. Please check L1, L1', L2 and L3 slot by slot (sign
   bookkeeping of the twists; the fold-sequence and segment arguments of L2), the coupling count, and the closed form of
   E. `RECORD.md` there is the earlier groundwork note (context only).
Order of priority for the referee: 1 (Theorem G), 3 (Theorem B), then 2 (scoping, exploratory).
