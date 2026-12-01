referee-sparse-2026-12-01   (cold review of review-sparse-2026-12-01.zip)
REPORT.md      the report (summary table, details, list of errors, what was not checked)
own/           referee's independent code, exact integer arithmetic; needs python3, and python-sat for mypat.py
  topdeg.py        definitions of CLAIMS.md section 0: facets, signs, degree, link degrees, fans, map generators
  test_all.py      SEED SECONDS VMIN VMAX: per map, every y / sparse X / sparse U: (A1),(A2),(W), Lemma F, X, Theorem P, Corollary, block version
  climb.py         MODE SEED SECONDS VMIN VMAX: hill-climbing attacks (P, X, XB, HS, DEG)
  pairs.py         best |S| for pairs by cyclic distance
  mypat.py         LOGDIR: referee's own pattern-level SAT encoder (Lemma W at pattern level, comparison with the bundle logs, side results)
  analyse_logs.py  LOGDIR: table and readings of section 5 against the bundle's logs
  cert_H.py        BUNDLE_CODE_DIR: certificates that (H) as stated fails for h >= b+2 (V = 7, 8, 10)
  cert_sparse.py   SEED SECONDS BUNDLE_CODE_DIR: sparse half-space sets of size V/2 with |deg| > f (V = 6, 8, 10)
  out/             outputs of all of the above.  Note: in climb_DEG.txt the text "published lower bound ... at odd V"
                   is printed for even V too; the number is only meaningful at odd V.
rerun_logs/    outputs of the bundle's own pat.py (44 of 55 (V,h)), xcheck.py, lemmaX_sat.py 7 8 9 10, lemmaXb.py, re-run by the referee
