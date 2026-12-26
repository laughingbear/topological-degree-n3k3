(set-logic QF_NRA)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun al () Real)
(declare-fun be () Real)
(declare-fun si () Real)
(declare-fun rho () Real)
(declare-fun t1 () Real)
(declare-fun s1 () Real)
(declare-fun t2 () Real)
(declare-fun s2 () Real)
(declare-fun f1 () Real)
(declare-fun f0 () Real)
(declare-fun g1 () Real)
(declare-fun g0 () Real)
(assert
 (> al 0.0))
(assert
 (> be 0.0))
(assert
 (> si 0.0))
(assert
 (> rho 0.0))
(assert
 (< s1 t1))
(assert
 (< t1 t2))
(assert
 (< t2 s2))
(assert
 (let ((?x123 (+ f0 (* f1 s1))))
 (> ?x123 0.0)))
(assert
 (let ((?x85 (+ g0 (* g1 s2))))
 (< ?x85 0.0)))
(assert
 (< (+ (+ g0 (* g1 t1)) (* be (+ f0 (* f1 t1)))) 0.0))
(assert
 (> (+ (+ g0 (* g1 t2)) (* be (+ f0 (* f1 t2)))) 0.0))
(assert
 (or (<= (+ f0 (* f1 t1)) 0.0) (>= (+ g0 (* g1 t2)) 0.0)))
(check-sat)
