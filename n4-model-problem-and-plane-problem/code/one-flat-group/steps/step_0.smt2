(set-logic QF_NRA)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun al () Real)
(declare-fun be () Real)
(declare-fun si () Real)
(declare-fun rho () Real)
(declare-fun yp () Real)
(declare-fun yq () Real)
(declare-fun yp1 () Real)
(declare-fun yq1 () Real)
(assert
 (> al 0.0))
(assert
 (> be 0.0))
(assert
 (> si 0.0))
(assert
 (> rho 0.0))
(assert
 (> yp 0.0))
(assert
 (> yq 0.0))
(assert
 (> yp1 0.0))
(assert
 (> yq1 0.0))
(assert
 (= yp1 (+ (* al yp) (* be yq1))))
(assert
 (= yq1 (+ (* si yp1) (* rho yq))))
(assert
 (<= (- 1.0 (* be si)) 0.0))
(check-sat)
