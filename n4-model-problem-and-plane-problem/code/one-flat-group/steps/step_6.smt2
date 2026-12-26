(set-logic QF_NRA)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun al () Real)
(declare-fun be () Real)
(declare-fun si () Real)
(declare-fun rho () Real)
(declare-fun X () Real)
(declare-fun Fv () Real)
(declare-fun dq () Real)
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
 (let ((?x46 (* be si)))
 (let ((?x48 (- 1.0 ?x46)))
 (> ?x48 0.0))))
(assert
 (> X 0.0))
(assert
 (let ((?x44 (* X Fv)))
 (let ((?x113 (* si S)))
 (= ?x113 (+ (+ (* (- (- 1.0 (* be si))) dq1) (* rho dq)) ?x44)))))
(assert
 (< dq1 0.0))
(assert
 (> dq 0.0))
(assert
 (> Fv 0.0))
(assert
 (<= S 0.0))
(check-sat)
