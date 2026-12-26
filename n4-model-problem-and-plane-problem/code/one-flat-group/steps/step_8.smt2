(set-logic QF_NRA)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun al () Real)
(declare-fun be () Real)
(declare-fun si () Real)
(declare-fun rho () Real)
(declare-fun dp1 () Real)
(declare-fun dq1 () Real)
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
 (= S (- (* be dq1) dp1)))
(assert
 (= dp1 0.0))
(assert
 (< dq1 0.0))
(assert
 (>= S 0.0))
(check-sat)
