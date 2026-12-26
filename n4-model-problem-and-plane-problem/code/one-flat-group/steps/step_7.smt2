(set-logic QF_NRA)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun al () Real)
(declare-fun be () Real)
(declare-fun si () Real)
(declare-fun rho () Real)
(declare-fun X () Real)
(declare-fun Gv () Real)
(declare-fun dp () Real)
(declare-fun S () Real)
(assert
 (> al 0.0))
(assert
 (> be 0.0))
(assert
 (> si 0.0))
(assert
 (> rho 0.0))
(assert
 (> X 0.0))
(assert
 (= S (- (* (- al) dp) (* X Gv))))
(assert
 (< dp 0.0))
(assert
 (< Gv 0.0))
(assert
 (<= S 0.0))
(check-sat)
