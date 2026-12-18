# Batch 57: cold write-up review of the fortieth addendum (n4-max-degree-V16-V21)

Referee: Claude subagent, 2026-12-17, cloud container (2 cores, nice 19). Draft /tmp/a40-draft read only (identical, `diff -r`, to
`n4-max-degree-V16-V21/` in the clone). No network, no git commits. Scratch: /home/claude/batch57 (`b16/` V = 16 build and outputs,
`b21/out21.txt` V = 21 build output (CNFs deleted afterwards), `scripts/vars.py`, `pick.txt`, `resolve.log`, `solve.log`, `check.log`).

## Verdict

| item | verdict | errata |
|---|---|---|
| W1 numbers vs logs, sums, referee excerpts, A39; rebuilds; witness | **CONFIRMED** (one wording fix) | E6 |
| W2 mathematics as written (cube split, Lemma A remark, what is known / not claimed) | **CONFIRMED WITH FIXES** | E4, E7, E8 |
| W3 honesty about the evidence standard | **CONFIRMED WITH FIXES** | E1, E2, E5 |
| W4 release integrity (scripts, paths, data, links, edits to the three other files, A39 SHA256SUMS) | **CONFIRMED WITH FIXES** | E3, E9, E10 |
| W5 wording and house style vs A39 | **CONFIRMED WITH FIXES** | E11, E12 |
| Optional: re-solve one V = 16 cube | **done: UNSAT, s VERIFIED** | — |

No critical errors. The result (max |deg| = 21 on C(16,4), 45 on C(21,4)) is unaffected by every erratum below.

## What I checked

**W1.**
- `sha256sum -c SHA256SUMS` in the draft: 12/12 OK. A39 `SHA256SUMS` after the edit: 28/28 OK.
- `build.sh 16` (python-sat 1.9.dev27): base `p cnf 7576 732432`, 17/17 sha256 equal to `cnf.SHA256SUMS` (2.8 s).
  `build.sh 21` (57 GB free; build ~1.9 GB): base `p cnf 27584 3764556`, 17/17 equal. So all 34 match, as stated.
- Every `sha=` prefix in the three logs (16 + 8 + 8) equals the first 16 hex digits of the corresponding line of `cnf.SHA256SUMS`;
  the PC audit JSON full shas and the Instabox audit prefixes also agree. Each of the 16 cube names appears exactly once per V;
  32 lines rc = 20 and `s VERIFIED`.
- Table §3: V = 16 solve 453–757 s, proof 138,560,646–202,336,760 B (139–202 MB), check 236–405 s, wall ≈ 65 min (first cube
  started ≈ 14:00:46, ALL DONE 15:05:57): all correct. V = 21 solve 4,997–17,296 s, proof 669,621,719–888,953,764 B (670–889 MB),
  check 1,038–9,434 s, wall ≈ 9 h (Instabox start ≈ 15:41:04 derived from finish − solve − check, last finish 00:39:57): correct.
- Proof totals: 2.59 GB (V = 16) and 12.46 GB (V = 21): "about 2.6 GB / 12.5 GB" correct. V = 21 solve sum 45.3 h ("≈ 45
  core-hours") correct; check sum 20.0 h.
- The two re-solved sizes (147,890,124 and 166,173,459 B) match both the batch-48 excerpt and the log lines for mpmp / pmmm.
- Cube variables: lexicographic 1-based index in `combinations(range(V),4)` gives 295 = (0,5,6,11), 340 = (0,6,7,12),
  240 = (0,4,5,10), 376 = (0,7,8,13) at V = 16 and 781/859/690/925 = (0,7,8,13)/(0,8,9,14)/(0,6,7,12)/(0,9,10,15) at V = 21,
  and this is `enc.py`'s numbering (`self.var` built in that order). Correct.
- `witness.py 21` (A39 folder): deg = D(V) OK for V = 5..21, including 21 at V = 16 and 45 at V = 21.
- D(16) = C(7,2) = 21, D(21) = C(10,2) = 45; K = 22, 46; encoder args `15 22` and `20 46` agree with build.sh.
- Only inaccuracy: the V = 21 per-cube time estimate in §3 (E6).

**W2.** Cube split: each cube = base header with +4 clauses, base body, four unit clauses; `itertools.product((1,−1), repeat=4)`
gives all 16 sign vectors, and names follow the variable order. Base SAT ⇔ some cube SAT, so 16 UNSAT cubes ⇔ base UNSAT. Sound.
Lemma A remark: at V = 2m + 1 the step is b = ⌊(V−3)/2⌋ = m − 1 (A39 §4 remark 2), and D(20) + 9 = 36 + 9 = 45 = D(21).
Correct. Upper-bound paragraph matches A39 §2. "Exact maximum for every V ≤ 17 and V = 19, 21" is correct given
V ≤ 15 (sparse-and-V14 / A39), 16 (here), 17, 19 (A39), 21 (here). Remark 4 is literally correct but misleading (E4).
Independent check: the extremal map lies in cube `mppm` at V = 21 **and also at V = 16** (`scripts/vars.py`), where `mppm` had
the *shortest* solve (453 s).

**W3.** §3's "Standard of evidence" paragraph is clear and accurate. Weak spots: the front-page entry and the status block do not
say that at V = 21 no cube was independently re-solved (E1); §6 mis-summarises batch 55's minor findings and so hides E5 of that
review, the one minor finding about the evidence itself (E2); the solver version for the V = 21 runs is not in any shipped log
(E5).

**W4.** `build.sh` runs as documented from any directory (it resolves the encoder via `$H/../n4-max-degree-V17-V19/enc.py`) and
writes into the current directory. `sha256sum -c --ignore-missing …/cnf.SHA256SUMS` in the build directory works (17 OK at
V = 16). `drive16.sh` is a record ("as run"): hard-coded `/data/v16`, `cubes/`, arguments CADICAL DRAT-TRIM — acceptable as
labelled. All relative links in the README and in the three edits resolve (n4-same-sign, n4-sparse-and-V14, n4-two-removal,
n4-heptagon-rate, n4-max-degree-V17-V19, n4-max-degree-V16-V21). No secrets, keys, emails or personal names. The referee
excerpts contain sandbox working paths (`/home/claude/...`) — harmless, as in earlier addenda. The batch-55 excerpt, however,
still prints the claims of three other, unpublished items (E3). n4-sparse-and-V14 has no SHA256SUMS, so its edit breaks nothing.

**W5.** Structure, section numbering, status block, "Found with Claude", "No novelty is claimed", "Not claimed" remark and the
references section all follow A39. Small items E11, E12.

**Optional re-solve.** No built CaDiCaL binary was present; I built the local source tree already at /home/claude/cadical (version
3.1.1, 601d873, not 2.1.3) in a copy, no network. Random draw (`secrets`, excluding batch 48's mpmp, pmmm): **cube_mpmm**
(sha prefix 93bc38566dd7835c = log). CaDiCaL 3.1.1: rc 20, s UNSATISFIABLE, 578 s, proof 155,994,839 B; drat-trim 2e3b2dc:
**s VERIFIED**, 210 s. (Proof size differs from the logged 145,969,853 B as expected for a different solver version.) So three of
the 16 V = 16 cubes now have independent DRAT checks, one with a different solver version.

## Errata

**E1 (moderate, W3; front page and status block).** "Cold-reviewed." on the front page, and the status block, do not say that at
V = 21 no cube was re-solved by anyone other than the project's own machines. Suggested front-page replacement for the sentence
"Cold-reviewed. No novelty is claimed beyond the two values.":

> Cold-reviewed (at V = 16 the referees re-solved and re-checked three of the 16 cubes; at V = 21 every cube was rebuilt and every log
> line checked, but no cube was re-solved, about 45 core-hours); write-up reviewed. No novelty is claimed beyond the two values.

and in the front-page sentence on the proofs: "checked by drat-trim (the proofs were not kept; …)" →
"checked by drat-trim on the project's machines (the proofs were not kept; …)".
Status block: replace "(CONFIRMED; formula and all 16 cubes rebuilt byte for byte, exhaustiveness and logs checked)" by
"(CONFIRMED; formula and all 16 cubes rebuilt byte for byte, exhaustiveness and logs checked; no cube re-solved)" and
"Write-up review: pending." by "Write-up reviewed in batch 57 (one further V = 16 cube, `mpmm`, re-solved and re-checked)."
(the last only once the fixes are applied).

**E2 (moderate, W3; §6).** "its minor findings were about the project's records" is not accurate: batch 55's E5 is about the
evidence (the last two Instabox drat-trim checks, mppm 1,836 s and mppp 1,038 s, were 3–9× faster than the others) and E1 about
the encoder copy used on the PC. Replace the last sentence of §6 by:

> Its moderate finding (E3) is the evidence standard of §3, stated here as it recommended. Of its minor findings, one (E5) concerns
> the evidence: the last two Instabox drat-trim checks (mppm 1,836 s, mppp 1,038 s) were 3–9 times faster than the others, probably
> because the machine's load fell; the logs give no other reason for doubt. Another (E1): the PC lane used a copy of `enc.py` with the
> comments removed, which gives the same formula byte for byte. The rest were about the project's records. The write-up review
> (batch 57) re-checked every number, rebuilt all 34 files, and re-solved one more V = 16 cube (`mpmm`, CaDiCaL 3.1.1): UNSAT,
> `s VERIFIED`.

**E3 (moderate, W4; referee/REPORT-batch55-V21.md).** The excerpt's summary table and error list still state the claims of Items
2–4 (mu(7,7) = 31, the real (4,4) window value 11, a stick-link bound "3mn/8 appears new"), which are unpublished and not part of
this addendum; E2 also names internal lanes (names of internal lanes and launch entries). Suggested: keep only the Item 1 row
of the summary table, delete the E4 and E7 lines, and change the header note to "Excerpt from the batch-55 cold review: its
Item 1 (V = 21), the Item 1 row of its summary and its errors E1–E3, E5, E6. Items 2–4 (other work) and their errors are omitted."
Then regenerate `SHA256SUMS`.

**E4 (minor, W2; §4 remark 4).** Juxtaposing "the cube with the longest solve" suggests a link that V = 16 contradicts. Replace
remark 4 by:

> 4. **Where the extremal map sits.** The map C_k = (−1)^k(1, k, k², k³) lies in cube `mppm` at both V = 16 and V = 21 (V = 21:
>    the batch-55 referee's observation; V = 16: checked in the write-up review). At V = 21 that cube had the longest solve, at
>    V = 16 the shortest, so the solve times say nothing about it.

**E5 (minor, W3; §3).** The solver version is not recorded in any shipped log; at V = 16 the batch-48 re-solves with 2.1.3
reproduced the logged proof sizes exactly, which corroborates it there, but nothing corroborates it for the V = 21 runs. Append to
the first sentence of §3: "(the version is not recorded in the logs; at V = 16 the referee's re-solves with this version reproduced
the logged proof sizes exactly)".

**E6 (minor, W1; §3).** "at V = 21 about 3–4 hours plus 1–2 hours" understates the spread (solve 1.4–4.8 h, check 0.3–2.6 h
on the machines used). Replace by "at V = 21 about 1.5–5 hours plus 0.5–2.5 hours on the machines used (about 45 core-hours of
solving for all 16)".

**E7 (minor, W2; §4 remark 2).** "V = 16 is the first even value above 15 to be settled" — V = 14 is the last settled even
value. Replace by "V = 16 is the first even value above 14 to be settled".

**E8 (minor, W2; §3 table / logs).** `V21_pc_lanes.log` contains "START PC lost lane" and "LOST LANE DONE", unexplained in the
README (batch 55 E2 recorded the reassignment). Add after the table: "On the PC the cubes ppmm, pmmm, ppmp, pmmp ran in one
lane and pmpm, pmpp, pppm, pppp in a second ('lost lane' in the log), after an earlier run of those four elsewhere did not finish;
each cube has exactly one completed log line." (coordinator: confirm the cause before using this wording).

**E9 (minor, W4; §2).** Say where `build.sh` writes and how big V = 21 is, as A39 §3 does. After "…prints their sha256
(compare with `cnf.SHA256SUMS`; …)" add: "It writes into the current directory (about 2 GB at V = 21); `sha256sum -c
--ignore-missing PATH/cnf.SHA256SUMS` there checks the files built."

**E10 (minor, W4; A39 README §1 edit).** "V = 17 is now proved, V = 16 is not (see §4; V = 16 is proved in the fortieth
addendum)." reads as a contradiction. Replace by: "V = 17 is now proved; V = 16 is not proved here (see §4; it is proved in the
fortieth addendum, [n4-max-degree-V16-V21/](../n4-max-degree-V16-V21/README.md))." Then regenerate line 1 of A39 `SHA256SUMS`
(currently correct for the draft edit: 28/28 OK).

**E11 (minor, W5; §2 table).** "which minors χ(0,5,6,11) …": label 0 is w = −C_0, not C_0. Add after the table: "(label 0 is
w = −C_0, as in the thirty-ninth addendum §2)".

**E12 (minor, W5; front page).** For consistency with "Not claimed": "V = 18 and 20 are open" → "V = 18, 20 and V ≥ 22 are open".

## Plain-language summary
The write-up is accurate. Every number in it matches the logs. Rebuilding produced all 34 formula files byte for byte. The split
into 16 pieces covers every case. The lower-bound maps really do reach 21 and 45. I also re-solved one more randomly chosen
V = 16 piece from scratch with a newer solver version and had drat-trim verify the proof. The main thing to fix is how the
evidence is described. On the front page and in the status block, say that at V = 21 nobody outside the project's own machines
re-solved any piece. In §6, mention the one minor point batch 55 raised about the evidence: two unusually fast checks. Also cut
the unpublished claims from the batch-55 excerpt. The rest is small wording.
