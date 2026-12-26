(set-logic QF_NRA)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun ta () Real)
(declare-fun tA () Real)
(declare-fun te () Real)
(declare-fun tO () Real)
(declare-fun tB () Real)
(declare-fun p0 () Real)
(declare-fun p1 () Real)
(declare-fun q0 () Real)
(declare-fun q1 () Real)
(declare-fun dx2 () Real)
(declare-fun dx3 () Real)
(declare-fun dx1 () Real)
(declare-fun dx0 () Real)
(declare-fun w3 () Real)
(declare-fun w2 () Real)
(declare-fun w1 () Real)
(declare-fun w0 () Real)
(declare-fun q3 () Real)
(declare-fun q2 () Real)
(declare-fun p3 () Real)
(declare-fun p2 () Real)
(declare-fun dy2 () Real)
(declare-fun dy3 () Real)
(declare-fun dy1 () Real)
(declare-fun dy0 () Real)
(declare-fun dz2 () Real)
(declare-fun dz3 () Real)
(declare-fun dz1 () Real)
(declare-fun dz0 () Real)
(declare-fun dk02 () Real)
(declare-fun dk03 () Real)
(declare-fun dk01 () Real)
(declare-fun dk00 () Real)
(declare-fun dk12 () Real)
(declare-fun dk13 () Real)
(declare-fun dk11 () Real)
(declare-fun dk10 () Real)
(assert
 (< tA ta))
(assert
 (< ta te))
(assert
 (< te tO))
(assert
 (< tO tB))
(assert
 (> p0 0.0))
(assert
 (< p1 0.0))
(assert
 (< q0 0.0))
(assert
 (> q1 0.0))
(assert
 (> (- (* p0 q1) (* p1 q0)) 0.0))
(assert
 (< (- (* dx3 ta) dx2) 0.0))
(assert
 (> (- (* dx3 te) dx2) 0.0))
(assert
 (let ((?x592 (+ (- (+ (* dx0 0.0) (* dx1 1.0)) (* dx2 0.0)) (* dx3 0.0))))
 (< ?x592 0.0)))
(assert
 (let ((?x559 (+ (- (+ (* dx0 w0) (* dx1 w1)) (* dx2 w2)) (* dx3 w3))))
 (< ?x559 0.0)))
(assert
 (let ((?x129 (* dx3 q3)))
 (> (+ (- (+ (* dx0 q0) (* dx1 q1)) (* dx2 q2)) ?x129) 0.0)))
(assert
 (let ((?x130 (+ (- (+ (* dx0 p0) (* dx1 p1)) (* dx2 p2)) (* dx3 p3))))
 (> ?x130 0.0)))
(assert
 (< (- (* dy3 te) dy2) 0.0))
(assert
 (> (- (* dy3 tO) dy2) 0.0))
(assert
 (let ((?x140 (* dy3 0.0)))
 (> (+ (- (+ (* dy0 0.0) (* dy1 1.0)) (* dy2 0.0)) ?x140) 0.0)))
(assert
 (let ((?x140 (* dy3 0.0)))
 (> (+ (- (+ (* dy0 1.0) (* dy1 0.0)) (* dy2 0.0)) ?x140) 0.0)))
(assert
 (let ((?x96 (* dy3 q3)))
 (< (+ (- (+ (* dy0 q0) (* dy1 q1)) (* dy2 q2)) ?x96) 0.0)))
(assert
 (let ((?x135 (+ (- (+ (* dy0 p0) (* dy1 p1)) (* dy2 p2)) (* dy3 p3))))
 (< ?x135 0.0)))
(assert
 (< (- (* dz3 ta) dz2) 0.0))
(assert
 (> (- (* dz3 tO) dz2) 0.0))
(assert
 (let ((?x184 (* dz3 0.0)))
 (= (+ (- (+ (* dz0 0.0) (* dz1 1.0)) (* dz2 0.0)) ?x184) 0.0)))
(assert
 (let ((?x193 (+ (- (+ (* dz0 w0) (* dz1 w1)) (* dz2 w2)) (* dz3 w3))))
 (< ?x193 0.0)))
(assert
 (let ((?x184 (* dz3 0.0)))
 (> (+ (- (+ (* dz0 1.0) (* dz1 0.0)) (* dz2 0.0)) ?x184) 0.0)))
(assert
 (= dz0 (+ dx0 dy0)))
(assert
 (= dz1 (+ dx1 dy1)))
(assert
 (= dz2 (+ dx2 dy2)))
(assert
 (= dz3 (+ dx3 dy3)))
(assert
 (< (- (* dk03 tO) dk02) 0.0))
(assert
 (> (- (* dk03 tB) dk02) 0.0))
(assert
 (let ((?x224 (* dk03 0.0)))
 (let ((?x225 (+ (- (+ (* dk00 0.0) (* dk01 1.0)) (* dk02 0.0)) ?x224)))
 (= ?x225 0.0))))
(assert
 (let ((?x224 (* dk03 0.0)))
 (let ((?x239 (+ (- (+ (* dk00 1.0) (* dk01 0.0)) (* dk02 0.0)) ?x224)))
 (< ?x239 0.0))))
(assert
 (let ((?x504 (+ (- (+ (* dk00 p0) (* dk01 p1)) (* dk02 p2)) (* dk03 p3))))
 (> ?x504 0.0)))
(assert
 (< (- (* dk13 tA) dk12) 0.0))
(assert
 (> (- (* dk13 ta) dk12) 0.0))
(assert
 (let ((?x264 (* dk13 0.0)))
 (let ((?x265 (+ (- (+ (* dk10 0.0) (* dk11 1.0)) (* dk12 0.0)) ?x264)))
 (> ?x265 0.0))))
(assert
 (let ((?x548 (+ (- (+ (* dk10 q0) (* dk11 q1)) (* dk12 q2)) (* dk13 q3))))
 (< ?x548 0.0)))
(assert
 (let ((?x264 (* dk13 0.0)))
 (let ((?x271 (+ (- (+ (* dk10 1.0) (* dk11 0.0)) (* dk12 0.0)) ?x264)))
 (< ?x271 0.0))))
(assert
 (let ((?x257 (+ (- (+ (* dk10 w0) (* dk11 w1)) (* dk12 w2)) (* dk13 w3))))
(> ?x257 0.0)))
(check-sat)
