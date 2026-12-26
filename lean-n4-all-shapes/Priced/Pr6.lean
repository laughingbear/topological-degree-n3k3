import Priced.OccP
/-! generated: pattern 6 of P881, price 3 -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace Shapes.P707.Priced
open Shapes.P707
def Q6_l0 : Learn := ⟨[0,3,5,6],true,[(31,true)],[([15],0x40000000),([20],0x10000000000)],
  (.node 0x0 .nil .nil),
  [[7,3,56,48,40,32,60,52,36,76,64,80,68,92,72,84,88,16,20,44,8,12,28,4,24]],
  ([25,20],0x4020000000000)⟩
def Q6_o : Obj := ⟨5,[[0,1,2,3],[0,1,3,4]],[(true,[1,3,4],some [false,false,true,false,false]),(false,[0,1,2],none),(false,[0,2,3],none),(false,[0,3,4],none)],[(false,[0,1,2]),(false,[0,2,3]),(false,[0,3,4])],[(0,1),(1,2),(3,4)],[]⟩
def Q6_k : CertP := ⟨(.node 155 (.node 188 (.node 186 (.node 236 (.node 182 (.node 105 .nil .nil) .nil) (.node 124 .nil .nil)) (.node 110 (.node 31 .nil .nil) (.node 94 .nil .nil))) (.node 158 (.node 206 (.node 234 .nil .nil) (.node 121 .nil .nil)) (.node 61 (.node 62 .nil .nil) (.node 55 .nil .nil)))) (.node 157 (.node 185 (.node 109 (.node 174 .nil .nil) (.node 16489 .nil .nil)) (.node 173 (.node 143 .nil .nil) (.node 107 .nil .nil))) (.node 79 (.node 205 (.node 230 .nil .nil) (.node 122 .nil .nil)) (.node 233 (.node 118 .nil .nil) (.node 103 .nil .nil))))),
 (.node (.o (.sp [0,2,3,4,5,6] [0,1,3,5] true),[24,26,9,14],0x21000020080000) (.node (.o (.sp [1,2,3,4,5,6] [0,1,2,4] false),[24,27,23,28],0x242800000000000) (.node (.o (.fa 5 1 3 false),[30,14],0x2000000010000000) (.node (.o (.sn 1),[30],0x1000000000000000) .nil .nil) (.node (.su [0,3,5,6] true,[25,32,29,9,26],0x10818000000080000) .nil .nil)) (.node (.o (.fa 7 0 6 true),[20,28],0x100020000000000) (.node (.o (.sn 4),[29],0x400000000000000) .nil .nil) .nil)) (.node (.o (.fa 3 0 4 true),[29,27],0x880000000000000) (.node (.o (.fa 6 1 3 false),[31,9],0x8000000000040000) (.node (.o (.sn 3),[20],0x10000000000) .nil .nil) (.node (.o (.ki 0 1 true),[29,32],0x20800000000000000) .nil .nil)) (.node (.o (.fa 8 0 6 true),[30,23],0x2000400000000000) (.node (.o (.sn 5),[31],0x4000000000000000) .nil .nil) .nil))),
 (.node (.gp7 [0,1,2,3,4,5,7] 32 false true true false,[1,2,3,4,5,6],0x2698) (.node (.gp7 [0,1,2,3,5,6,7] 26 true true true true,[7,8,9,10,11,12],0x2698000) (.node (.sp [0,2,3,5,6,7] [0,1,3,5] true,[8,15,11,9],0x80890000) (.node (.fa 0 4 7 true,[20,21],0x60000000000) (.node (.fa 8 3 7 true,[22,16],0x200100000000) .nil .nil) .nil) (.node (.fa 4 1 7 false,[20,3],0x20000000040) (.node (.fa 10 6 7 true,[24,2],0x2000000000010) .nil .nil) .nil)) (.node (.sp [1,2,3,4,5,7] [1,2,3,4] false,[4,16,17,6],0x600002100) (.node (.fa 1 2 7 true,[20,1],0x20000000004) (.node (.fa 9 4 7 true,[23,19],0x804000000000) .nil .nil) .nil) (.node (.fa 7 0 7 true,[20,6],0x20000001000) (.node (.fa 11 1 7 false,[12,8],0x1010000) .nil .nil) .nil))) (.node (.sp [0,2,3,4,5,7] [0,1,3,5] true,[2,5,13,14],0x28000810) (.node (.sp [0,2,3,5,6,7] [0,1,4,5] true,[8,15,13,9],0x84090000) (.node (.fa 0 6 7 false,[7,21],0x80000004000) (.node (.fa 8 6 7 false,[23,16],0x400200000000) .nil .nil) .nil) (.node (.fa 4 5 7 false,[14,3],0x10000080) (.node (.fa 11 0 7 false,[9,8],0x50000) .nil .nil) .nil)) (.node (.sp [1,2,3,5,6,7] [1,2,3,4] false,[18,19,10,17],0x9800100000) (.node (.fa 3 2 7 false,[12,18],0x2002000000) (.node (.fa 10 1 7 true,[22,2],0x200000000020) .nil .nil) .nil) (.node (.fa 7 5 7 false,[22,6],0x100000002000) (.node (.fa 11 4 7 false,[24,8],0x1000000020000) .nil .nil) .nil)))),
 [Q6_l0],
 (.node 0x0 .nil .nil),
 [[32,36,40,44,16,28,24,2,12,52,20,8,48,4]]⟩
theorem Q6_ok : certP (mkCtx Q6_o) 3 Q6_k [] [] = true := by decide +kernel
theorem Q6_obj : okObj Q6_o = true := by decide +kernel
end Shapes.P707.Priced
#print axioms Shapes.P707.Priced.Q6_ok
