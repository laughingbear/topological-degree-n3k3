[20:20:18 UTC] # P433 (Fable 5.2), cloud container, 2 cores; python 3.13.18; cells of the Claude Science kernel, cwd results/
[20:20:18 UTC] cell V0: validation of p433lib against r21lib (random real configurations N = 8, 10, 12) -> p433/logs/v0_validate.log
[20:21:35 UTC] T1 control: for N in 7 8 9: python fb433.py --N N --aL N-2 --aR N-2 --nogadget --mode {single | class | class --sym} --out logs/fbctl_{single,class,sym}_NN  (cwd p433)
[20:22:00 UTC] cell S1: T2(a) structure of the saturated masks: conic test (circular orders of the contractions, signs) -> p433/logs/s1_conic.log
[20:22:19 UTC] T1: python fb433.py --N 10 --aL 8 --aR 8 --nogadget --mode class --sym --cap 3600 --out logs/fb_N10 ; then --N 11 --aL 9 --aR 9 ... --out logs/fb_N11 (cwd p433)
[20:23:02 UTC] cell S2: are signed conic configurations free? random circular orders and signs, N = 7..10 -> p433/logs/s2_conic_free.log
[20:25:07 UTC] cell S3: T2(a) formula check: conic family C_t = circular order (0..2t, n, n-1, .., 2t+1), signs (-1)^i ; masks N = 6..12, then N = 14, 16: table, U, free -> p433/logs/s3_family.log
[20:25:36 UTC] cell S4: true heights for the conic family: LP for h with iota_S * sum_k |lambda^S_k| h_k >= 1 on all crossing S (vectors fam_vectors), exact check; eta = sign(sum |lambda| h) on all positive sets checked in Q -> p433/logs/s4_heights.log
[20:27:07 UTC] T2c: python gap433.py 6 600 logs/gap_N6 ; gap433.py 8 600 logs/gap_N8 ; gap433.py 10 3000 logs/gap_N10 (cwd p433)
[20:27:17 UTC] T2c: python gap433.py 12 3000 logs/gap_N12 ; python gap433.py 14 5400 logs/gap_N14 (cwd p433)
[20:31:13 UTC] T4 control: python gad433.py 6 6 600 logs/gad_6.json ; python gad433.py 3,3 4 600 logs/gad_3-3.json (cwd p433)
[20:31:44 UTC] T4: python gadall433.py 6 7 600 logs/gad6 ; python gadall433.py 7 7 900 logs/gad7 (cwd p433)
[20:32:29 UTC] cell S5 (post-hoc): explicit integral eta for the conic family: eta_S = c * eps(first of S in the linear order 0..2t,n..2t+1) * s(#labels of S in block 0..2t); all 32 sign rules s tested at N = 8..16 -> p433/logs/s5_eta_rule.log
[20:33:22 UTC] cell S6 (post-hoc): type-coverage check for "C_t is free for every k, t": types of 6-sets = (#labels in block B, parities in linear order); all types that occur at N = 18, 20 already occur at N <= 16; global sign c constant -> p433/logs/s6_types.log
[20:34:25 UTC] check of the --indE/--indFB options: python fb433.py --N 10 --aL 8 --aR 8 --nogadget --mode class --sym --indE 9 --indFB 9 --out logs/fb_N10_ind ; and --N 9 ... --indE 8 --indFB 8 --mode single (cwd p433)
[20:36:19 UTC] DEG (NOTE 4): bash deg433.sh N for N = 7 8 9 10 -> logs/deg_N*_*.json, logs/deg_summary.log (cwd p433)
[20:37:17 UTC] DEG (NOTE 4), second launch after cancelling the first at N = 8, i = 1 (many free chirotopes, each blocked alone; the statement is already refuted at N = 7): interior i only: python fb433.py --N N --arcs i,i+1 --arcmin n-1 --nogadget --mode class --cap 900 --out logs/degint_N{N}_i{i}, N = 8, 9, 10, i = 2..floor(n/2) -> logs/degint_summary.log
[20:37:58 UTC] cell G1: cross-check of the 8 new 7-label gadgets with the referee library (enc21 CNF, r21lib.Chi / lp_max, is the min value |E|-2 on every chirotope with E crossing) -> p433/logs/g1_gadget_crosscheck.log
[20:37:59 UTC] T2b: python ext433.py 12 t 1500 logs/ext_N12_t{t}.jsonl for t = 0..4 (cwd p433) -> logs/ext_summary.log ; then lev433: python lev433.py 8 0 600 logs/lev_N8_off0 ; 8 -1 ; 10 0 1800 ; 10 -1 1800 -> logs/lev_summary.log
[20:38:19 UTC] cell D1: counterexamples to (DEG1)/(DEG2) re-checked with the referee library r21lib (exact LP, GP test) -> p433/logs/d1_deg_counterexamples.log
[20:39:28 UTC] cell P1: packing with blocks + R6 + the 8 new 6-pair gadgets on the referee residues (still_hard_N10/N12.json, lev_N14_r6_hard.json); exact packing by scipy milp -> p433/logs/p1_packing.log
[20:39:28 UTC] cell P2: candidates C_min, C_avg, C_max on item5_n8.jsonl, item5_split_A/B.jsonl -> p433/logs/p2_candidates.log
[20:41:37 UTC] NOTE 6: python cmax433.py N 0 1800 logs/cmax_N{N} for N = 6 7 8 9 10 (cwd p433) -> logs/cmax_summary.log
[21:13:21 UTC] cell Z1: digest of all driver outputs -> p433/logs/digest.txt
[21:13:30 UTC] T2b at N = 14, only t = 0 and t = 5 (the two members with few extensions; the others are not run, see RESULT): python ext433.py 14 t 900 logs/ext_N14_t{t}.jsonl -> logs/ext14_summary.log
[21:20:36 UTC] cell Z2: digest additions (gap N = 14, ext N = 14, fb N = 11 state) -> appended to p433/logs/digest.txt
[21:23:24 UTC] cell F1: the (FB) counterexamples at N = 11 from logs/fb_N11.json re-checked with the referee library (GP, U, bands, exact LP), minors, conic test, realisability attempt -> p433/logs/f1_fb11_counterexample.log
[21:23:48 UTC] NOTE 7: python fb433.py --N 12 --aL 10 --aR 10 --nogadget --mode class --sym --cap 900 --out logs/fb_N12 (cwd p433)
[21:23:51 UTC] NOTE 7: python fb433.py --N 13 --aL 11 --aR 11 --nogadget --mode class --sym --cap 600 --out logs/fb_N13 (cwd p433)
[21:39:58 UTC] cell F2: (FB) counterexamples at N = 12, 13 re-checked with r21lib; summary of the free candidates at N = 11, 12, 13 (U, bands, U + a vs B(n) + n - 2) -> p433/logs/f2_fb_counterexamples.log ; appended to digest.txt
[21:40:44 UTC] archive: tar -cJf p433_code_logs.tar.xz p433 (excluding __pycache__); record RECORD_P433.md
