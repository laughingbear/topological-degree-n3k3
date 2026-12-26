(set-logic QF_NRA)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun al () Real)
(declare-fun be () Real)
(declare-fun si () Real)
(declare-fun rho () Real)
(declare-fun X () Real)
(declare-fun Hv () Real)
(declare-fun dp1 () Real)
(declare-fun dq () Real)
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
 (let ((?x46 (* be si)))
 (let ((?x48 (- 1.0 ?x46)))
 (> ?x48 0.0))))
(assert
 (> X 0.0))
(assert
 (let ((?x91 (- (+ (* al dp) (* (* be rho) dq)) (* (- 1.0 (* be si)) dp1))))
 (= ?x91 (* (- X) Hv))))
(assert
 (> dp1 0.0))
(assert
 (< dp 0.0))
(assert
 (< dq 0.0))
(assert
 (<= Hv 0.0))
(check-sat)
