import sys
R='/home/claude/addenda/release-final3/'
L=[
('n4-grid-theorem/README.md',"Repeating one fixed linear map gives at most four rows (for strips that are infinite in both directions), and no placing of the infinite grid is symmetric under two shifts that act linearly."),
('n4-model-problem-and-plane-problem/README.md',"one side bent, one ratio, no uphill condition, slopes of the b's or of the hubs spread out in the plane (54.29)"),
('n4-model-problem-and-plane-problem/README.md',"With one ratio and one bent side a family of order n² is excluded if the slopes of the points of the second or the third group are spread out in the plane."),
('n4-all-edges-below-one-sixth/README.md',"So (i) to (iii) hold for all these T, up to O(ηV²) of these edges."),
('n4-all-edges-below-one-sixth/README.md',"The first three points were checked by one reader (B403); who checked the others is said there."),
('n4-all-edges-below-one-sixth/README.md',"found by reader B547, checked again by the session that put it in; no other reader"),
]
for f,o in L: print(open(R+f).read().count(o),f,o[:60])
