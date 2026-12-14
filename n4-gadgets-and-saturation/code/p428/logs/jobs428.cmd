2026-12-13 17:03:11 UTC cell1: setup; copied referee om20/lp20/enc20/dend20 unchanged; loaded dend20_all8 (28985), hard10 prefix+s (6609)
2026-12-13 17:03:26 UTC cell2: tab() K1/K2 from referee data all8, h10
2026-12-13 17:03:48 UTC cell3: wrote p428lib.py; classify(8,bandfail 93); classify(10, first 200) timing
2026-12-13 17:04:48 UTC cell4: classify(10, 3533 bandfail) -> out/t1_class8.json, t1_class10.json; summ()
2026-12-13 17:05:54 UTC cell5: W1 corner dictionary N=6 (enum_all(6) via enc20+cadical195; local L LP and full LP per chirotope)
2026-12-13 17:06:39 UTC cell6: W2 half-row certificate patterns on N=10 bandfail (cert_detail)
2026-12-13 17:10:21 UTC cellW4 (fresh kernel): Lemma E' table criterion -> logs/w4_bandprime.log
2026-12-13 17:11:21 UTC python3 k428.py 12 k12_ex1_tables.json k12_ex1.jsonl 25 > logs/k12_ex1.log
2026-12-13 17:12:54 UTC cell7: K3 PEEL: Psi(8,.) on all8; Psi(10,.) on h10 (6609)
2026-12-13 17:13:30 UTC python3 k428.py 12 k12_ex2_tables.json k12_ex2.jsonl 5 > logs/k12_ex2.log
2026-12-13 17:13:38 UTC cell8: W5 window_max CEGAR for P140, P93 at N=8 and corner controls
2026-12-13 17:14:06 UTC cell9: W6a run-of-six dictionary -> out/w6_gadgets6.json
2026-12-13 17:15:10 UTC cell9: K4 SUB at N=8, all chirotopes with U>=11, all sub-tables of size 10..U-1
2026-12-13 17:16:18 UTC python3 k428.py 10 w7_N10_x1_tables.json w7_N10_x1.jsonl 0 > logs/w7_N10_x1.log
2026-12-13 17:17:28 UTC cell10: ktab on k12_ex1/ex2; K4 failures relisted -> out/k4_sub_failures.json
2026-12-13 17:19:11 UTC python3 k428.py 11 w7_N11_x1_tables.json w7_N11_x1.jsonl 0 > logs/w7_N11_x1.log
2026-12-13 17:19:45 UTC cell11: W6b maxpack(blocks + R6 gadgets) on own_hard_N10/11/12 -> logs/w6b_packing.log, out/w6b_still_hard_N*.json
2026-12-13 17:20:36 UTC cell12: W8 N=6 saturated; N=8 U=9 enumeration -> out/w8_N8_U9_masks.json; ktab w7_N10_x1
2026-12-13 17:20:52 UTC python3 k428.py 12 w7_N12_x2_tables.json w7_N12_x2.jsonl 50 > logs/w7_N12_x2.log
2026-12-13 17:20:52 UTC cell13: coupled() tabulation N=8/10/12; N=10 LOCAL failure identified
2026-12-13 17:21:44 UTC python3 k428.py 12 w7_N12_x1_tables.json w7_N12_x1.jsonl 3 > logs/w7_N12_x1.log
2026-12-13 17:24:27 UTC cell14: W8b saturated N=8 -> out/w8_sat8.json; W9(8, sat6)
2026-12-13 17:26:07 UTC cell15: ktab/margins for w7_N11_x1, w7_N12_x2, partial w7_N12_x1; N=8 SPLIT margins
2026-12-13 17:26:22 UTC cell16: PEEL failure check: peel_all(12, 0xaa752ada56cb2456a92d49a6d5552b258cad4da73a5a564b539b13a) all 32 orders exact
2026-12-13 17:26:41 UTC cell17: LP-free check of the 5 run-of-six gadgets on all 11,904 (om20.row_valid, cert_bound)
2026-12-13 17:26:55 UTC python3 k428.py 11 w7_N11_x0_tables.json k11_x0.jsonl 100 1100 > logs/k11_x0.log
2026-12-13 17:27:57 UTC cell18: W10 PsiMix(12,.) on PEEL failures -> out/w10_psimix.json
2026-12-13 17:33:18 UTC cell19: ktab k11_x0
2026-12-13 17:44:29 UTC cell20: final ktab w7_N12_x1 -> logs/w7_N12_x1.summary; PsiMix on all PEEL failures -> out/w10_psimix.json, out/peel_failures_N12.json
2026-12-13 17:44:42 UTC cell21: recheck (D-end) both-ends failures with referee dend20.analyse -> out/dend_both_fail_N12.json
