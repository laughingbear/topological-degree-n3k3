Referee package for the cold review of topdeg-rung3-lock-closure-2026-12-08.md (P287). python-sat required.
ref_f6.py                 own encoder (chirotope vars, GP clauses, sinks, geometric eps, totalizer cardinality, interface)
item1_interface.py        interface between consecutive columns; eps = +1 on staircase cells; -> item1.log
item2_start.py            recount of the 54,630 start states; -> own_start.log
item2_certificate.py      certificate with the own encoder for given anchor vectors (8 requested); -> own_cert8.log, item2_cert_100010.json
item2_certificate_all.py  same, remaining 56 vectors (fresh solver per source); -> own_cert_all.log, item2_cert_all.json
item3_translation.py      transition relation at J=9/V=16 vs J=12/V=20 vs package encoder on 300 states; -> item3.log
                          (needs p287g_closure_lib.py = the package's definitions without the phase dispatch, in the package folder)
item4_sink_soundness.py   sink encoding exact for 'gain >= g' (exhaustive per cell, random per column); -> item4.log
item5_controls.py         direct SAT: 233, 23133, 2322223 UNSAT, 33 SAT, sharper ranges, all-GP control; -> item5.log
symmetry_check.py         reversal symmetry Phi: mirror data == complemented forward data; -> symmetry.log
verify.log, mirror.log    the package's own phases re-run here (64/64, byte-identical JSON)
Usage: see the Commands block at the top of the REPORT.
