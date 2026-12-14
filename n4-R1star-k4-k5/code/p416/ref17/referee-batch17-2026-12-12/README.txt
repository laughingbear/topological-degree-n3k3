Batch-17 referee (2026-12-12): own code and logs.  Report: REPORT-batch17-referee-2026-12-12.md.

Run (python3 with numpy + scipy >= 1.9, gcc):
  sh run_all.sh PATH/TO/batch17-review-2026-12-12/run          # the package's run/ folder made by its setup.sh
  sh run_all.sh PATH/TO/batch17-review-2026-12-12/run quick    # skips the 30-min (V2) hunt and the chirotope walks
Only input data (paths, stored witnesses, stored exact Phi_true) are read from run/; no package code is imported.
New logs go to logs_rerun/; compare with logs/.  Searches are seeded but wall-clock limited, so their counts differ between machines.

code/
  core17.py        chirotope, positive 4-sets, iota, crossing pairs of paths and minors, cells, H-cells, Theorem C, phiH wrapper
  phiH.c           exact Phi_H (integer iterative deepening branch and bound); compiled by run_all.sh
  milp17.py        own edge-rule MILP (descent encoding)
  realise17.py     exact height realisability (LP point rechecked in Fractions / exactly verified Gordan certificate); exact Phi_true
  om17.py          own 5-set tables (sector method) and Phi_OM MILP (pattern-selection formulation)
  test_core17.py   controls: phiH vs brute force; H-cell candidates vs all 6-sets; combinatorial vs geometric cell order
  item1_phiH.py    item 1(b)-(d): exact Phi_H on game paths, Theorem C, all 600 samples; Phi_G (two definitions); orders seen
  item1c_orders.py item 1(c): exhaustive enumeration of cells -> only three shapes, cyclic orders forced by the crossing set
  item1d_eq.py     item 1(d): equality path: Phi_H, Phi_edge, exact Phi_true
  item2_ldel.py    item 2: (L-del) over all 384 chirotopes on 5 labels and on paths; single-crossing counts (E3)
  item3_v1.py      item 3: (V1) witnesses, OM max-min, exact realisability certificates
  item4_v2.py      item 4: D2 samples, (AV2), hunt mode;  run_hunts.sh: the 2 x 30 min hunt
  item4_exhaustive6.py  (V2), (V1), Phi_edge, Phi_H at N = 6 over all 23,808 chirotopes
  item5_om.py      item 5: tables vs random/exact heights, 3-element form, 5-set => edge on 6-point configs, Phi_OM on 3 gap paths
  item5_omk5.py    Phi_OM at k = 5 (extended formulation)
  item6_alt.py     item 6: Theorem C alternating; zigzag = Theorem C
  item9_chiro.py   item 9: chirotope walk (mutations + reorientations, 3-term GP) on Phi_H - k^2
logs/   all outputs of the runs reported (h415_rerun/ = the package's p415/h415.py rerun, item 7)
