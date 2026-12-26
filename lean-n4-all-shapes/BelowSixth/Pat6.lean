import BelowSixth.Occ
/-! generated: refutations of pattern 6 -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace Shapes.P707
def P6_l0 : Learn := ⟨[0,3,5,6],true,[(31,true)],[([24],0x1000000000000),([25],0x4000000000000)],
  (.node 0x0 .nil .nil),
  [[7,3,44,48,52,56,60,68,72,100,96,76,12,104,64,80,84,108,36,88,28,32,24,40,92,4,8,20,16]],
  ([29,25],0x408000000000000)⟩
def P6_o : Obj := ⟨5,[[0,1,2,3],[0,1,3,4]],[(true,[1,3,4],some [false,false,true,false,false]),(false,[0,1,2],none),(false,[0,2,3],none),(false,[0,3,4],none)],[(false,[0,1,2]),(false,[0,2,3]),(false,[0,3,4])],[(0,1),(1,2),(3,4)],[]⟩
def P6_k : Cert := ⟨(.node 79 (.node 229 (.node 205 (.node 185 (.node 143 (.node 105 .nil .nil) .nil) (.node 233 .nil .nil)) (.node 61 (.node 227 .nil .nil) (.node 124 .nil .nil))) (.node 109 (.node 181 (.node 167 .nil .nil) (.node 62 .nil .nil)) (.node 155 (.node 173 .nil .nil) (.node 121 .nil .nil)))) (.node 103 (.node 199 (.node 59 (.node 182 .nil .nil) (.node 31 .nil .nil)) (.node 158 (.node 188 .nil .nil) (.node 16489 .nil .nil))) (.node 55 (.node 179 (.node 230 .nil .nil) (.node 118 .nil .nil)) (.node 151 (.node 236 .nil .nil) (.node 107 .nil .nil))))),
 (.node (.sp [0,2,3,4,5,6] [0,1,3,5] true,[28,30,6,12],0x2100000002002000) (.node (.fa 4 1 5 false,[25,12],0x8000001000000) (.node (.fa 10 0 6 true,[12,28],0x200000002000000) (.node (.su [0,3,5,6] true,[29,32,31,6,30],0x19800000000002000) .nil .nil) .nil) (.node (.sn 5,[3],0x40) .nil .nil)) (.node (.fa 6 1 3 false,[3,6],0x1080) (.node (.sn 3,[25],0x4000000000000) (.node (.ki 0 1 true,[31,32],0x28000000000000000) .nil .nil) .nil) (.node (.sn 4,[31],0x4000000000000000) .nil .nil))),
 (.node (.gp7 [0,1,2,3,5,6,7] 7 true false false true,[1,2,3,4,5,6],0x29a8) (.node (.gp7 [0,1,2,3,4,5,7] 12 false true true false,[7,8,9,10,11,12],0x2698000) (.node (.sp [0,1,2,4,5,7] [0,2,3,4] false,[17,11,18,15],0x1880800000) (.node (.sp [0,2,3,5,6,7] [0,1,3,5] true,[23,24,4,6],0x2400000002200) (.node (.fa 5 1 7 false,[7,10],0x108000) .nil .nil) (.node (.fa 10 0 6 true,[12,28],0x200000002000000) .nil .nil)) (.node (.fa 0 4 7 true,[25,16],0x8000100000000) (.node (.fa 8 0 6 true,[7,27],0x40000000008000) .nil .nil) .nil)) (.node (.sp [0,2,3,4,5,7] [0,1,3,5] true,[21,8,22,12],0x240002020000) (.node (.fa 2 2 7 true,[3,20],0x10000000080) (.node (.fa 7 0 7 true,[25,13],0x8000004000000) .nil .nil) (.node (.fa 11 0 4 false,[6,28],0x100000000001000) .nil .nil)) (.node (.fa 1 2 7 true,[25,14],0x8000010000000) (.node (.fa 9 0 4 false,[3,27],0x80000000000040) .nil .nil) .nil))) (.node (.sp [0,1,2,3,4,7] [0,2,3,4] false,[13,14,15,16],0x268000000) (.node (.sp [0,1,2,5,6,7] [0,2,3,4] false,[19,20,5,18],0x2a000000400) (.node (.sp [0,2,3,5,6,7] [0,1,4,5] true,[23,24,22,6],0x2500000002000) (.node (.fa 7 0 5 true,[25,26],0x18000000000000) .nil .nil) (.node (.fa 10 0 7 true,[12,21],0x80002000000) .nil .nil)) (.node (.fa 1 2 5 true,[25,9],0x8000000040000) (.node (.fa 8 0 7 true,[7,17],0x400008000) .nil .nil) .nil)) (.node (.sp [0,2,3,5,6,7] [0,1,2,5] true,[23,24,2,6],0x2400000002010) (.node (.fa 0 4 6 true,[25,1],0x8000000000004) (.node (.fa 8 0 3 false,[7,26],0x20000000004000) .nil .nil) (.node (.fa 11 0 7 true,[6,23],0x800000002000) .nil .nil)) (.node (.fa 4 1 5 false,[25,12],0x8000001000000) (.node (.fa 9 0 7 true,[3,19],0x4000000080) .nil .nil) .nil)))),
 [P6_l0],
 (.node 0x0 .nil .nil),
 [[20,24,28,8,2,12,36,16,32,4]]⟩
theorem P6_ok : certOk (mkCtx P6_o) P6_k [] [] = true := by decide +kernel
theorem P6_obj : okObj P6_o = true := by decide +kernel
end Shapes.P707
#print axioms Shapes.P707.P6_ok
