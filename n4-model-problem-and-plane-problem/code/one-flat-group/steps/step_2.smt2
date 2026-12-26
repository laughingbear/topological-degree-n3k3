(set-logic QF_NRA)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun al () Real)
(declare-fun be () Real)
(declare-fun si () Real)
(declare-fun rho () Real)
(declare-fun X () Real)
(declare-fun Gv () Real)
(declare-fun dp1 () Real)
(declare-fun dq1 () Real)
(declare-fun dp () Real)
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
 (= (- (+ (* al dp) (* be dq1)) dp1) (* (- X) Gv)))
(assert
 (< dp1 0.0))
(assert
 (> dp 0.0))
(assert
 (> dq1 0.0))
(assert
 (>= Gv 0.0))
(check-sat)
