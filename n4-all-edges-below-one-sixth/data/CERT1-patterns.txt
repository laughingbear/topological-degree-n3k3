pattern 0
nodes 5 0,1,3,4 3,4,1,2
rho 1
T p 4 1 2 *
T q 3 1 2 *
M p 3 2 4
M p 0 4 1
mode nopar
pattern 1
nodes 5 0,1,3,4 3,4,1,2
rho 1
T p 4 1 2 *
T q 3 1 2 *
T q 0 1 3 *
T q 0 3 4 5
M p 3 2 4
mode nopar
pattern 2
nodes 5 0,1,3,4 2,3,0,1
rho 3
T q 2 0 1 *
M p 2 1 3
H p 0 1 4
H p 1 3 4
mode nopar
pattern 3
nodes 5 0,1,3,4 0,1,2,3
rho 1
T q 0 3 4 5
T q 0 2 3 *
M q 1 0 2
M p 0 4 1
mode nopar
pattern 4
nodes 5 0,1,3,4 2,3,0,1
rho 1
T q 2 0 1 *
M p 0 4 1
H p 2 3 1
H p 1 3 4
mode nopar
pattern 5
nodes 5 0,1,3,4 0,1,2,3
rho 1
T q 0 2 3 *
M p 0 4 1
H q 0 3 4
H q 0 1 2
mode nopar
pattern 6
nodes 5 0,1,2,3 0,1,3,4
rho 3
T p 1 3 4 1:1
M q 1 0 2
H q 0 2 3
H q 0 3 4
mode nopar
pattern 7
nodes 5 0,2,3,4 0,1,2,4
rho 3
T q 0 2 3 1:0
M p 3 2 4
H p 0 1 4
H p 1 2 4
mode nopar
pattern 8
nodes 6 0,1,2,5 0,2,4,5 4,5,2,3
rho 2
T p 5 2 3 *
T p 1 2 5 *
M p 0 5 1
M p 4 3 5
M q 5 4 0
mode nopar
pattern 9
nodes 6 0,1,4,5 4,5,1,3 1,2,3,5
rho 2
T p 2 3 5 *
T p 1 2 5 *
M p 0 5 1
M p 4 3 5
M q 5 4 0
mode nopar
pattern 10
nodes 6 0,1,4,5 0,1,2,4 2,3,4,1
rho 1
M q 5 4 0
M q 3 2 4
H q 0 2 4
mode nopar
pattern 11
nodes 6 0,1,4,5 4,5,1,3 3,5,1,2
rho 1
T p 4 5 3 *
T p 0 1 5 *
T q 0 1 4 *
M q 2 1 3
M q 5 4 0
H p 3 5 2
mode nopar
pattern 12
nodes 6 0,1,4,5 4,5,1,3 2,3,4,1
rho 1
T q 2 4 1 *
T q 0 4 5 *
M p 0 5 1
H p 2 3 1
H p 5 1 3
mode nopar
pattern 13
nodes 6 0,1,4,5 4,5,1,2 4,5,2,3
rho 1
T q 4 2 3 *
T q 4 1 2 *
T q 0 1 4 *
T p 5 1 2 1:5
M q 5 4 0
M p 4 3 5
mode nopar
pattern 14
nodes 6 0,1,2,5 5,1,2,4 2,3,4,1
rho 1
T q 5 2 4 *
T q 0 2 5 *
M q 1 0 2
M q 3 2 4
M p 2 1 3
mode nopar
pattern 15
nodes 6 0,1,4,5 0,1,2,4 2,3,4,1
rho 1
T q 0 4 5 5
T p 3 4 1 *
M q 3 2 4
M p 0 5 1
H q 0 1 2
mode nopar
pattern 16
nodes 6 0,1,4,5 4,5,1,2 4,5,2,3
rho 1
T q 4 1 2 *
T q 4 2 3 *
M p 4 3 5
M p 0 5 1
M q 5 4 0
mode nopar
pattern 17
nodes 6 0,1,2,3 2,3,5,0 4,5,2,3
rho 1
T p 1 2 3 *
T p 0 1 3 *
T p 3 5 0 *
T q 2 5 0 *
M p 4 3 5
M q 3 2 4
mode nopar
pattern 18
nodes 6 0,1,2,3 0,1,3,5 3,4,5,1
rho 1
T q 0 3 5 *
T p 1 2 3 *
M q 1 0 2
M q 4 3 5
M p 0 5 1
mode nopar
pattern 19
nodes 6 0,1,3,5 1,2,3,5 3,4,5,2
rho 1
T q 1 2 3 *
T p 4 5 2 *
H q 0 1 3
H q 0 3 5
M q 4 3 5
M p 3 2 4
mode nopar
pattern 20
nodes 6 0,1,3,5 2,3,0,1 5,1,3,4
rho 1
T p 1 3 4 *
T p 0 1 5 *
T q 5 3 4 *
M p 2 1 3
M q 1 0 2
H p 5 1 4
mode nopar
pattern 21
nodes 6 0,1,2,4 3,4,0,2 3,4,5,0
rho 1
T p 4 5 0 *
T p 0 1 4 *
T p 1 2 4 X
T q 3 0 2 *
M p 3 2 4
M q 4 3 5
mode nopar
pattern 22
nodes 6 0,1,2,3 0,1,3,5 3,4,5,1
rho 1
T q 0 3 5 X
T p 1 2 3 *
M q 4 3 5
H q 0 2 3
H p 3 4 1
mode nopar
pattern 23
nodes 6 0,1,2,5 0,2,4,5 4,5,2,3
rho 1
T p 1 2 5 *
T q 0 2 4 *
M p 0 5 1
M q 5 4 0
M q 3 2 4
mode nopar
pattern 24
nodes 6 0,1,3,5 1,2,3,5 3,4,5,2
rho 1
T p 1 2 5 *
T p 4 5 2 *
T q 1 2 3 *
T q 0 1 3 *
T q 0 3 5 *
T q 3 4 5 *
M p 3 2 4
mode nopar
pattern 25
nodes 6 0,1,2,5 3,5,0,2 4,5,0,3
rho 1
T p 1 2 5 *
T p 4 5 3 *
M p 0 5 1
H q 3 0 2
H p 3 5 2
M q 5 4 0
mode nopar
pattern 26
nodes 6 0,1,4,5 4,5,1,3 3,5,1,2
rho 1
T q 0 1 4 *
T p 4 5 3 *
T p 5 1 2 X
M q 5 4 0
M p 0 5 1
H p 3 5 2
mode nopar
pattern 27
nodes 6 0,1,2,5 5,1,2,4 3,4,5,2
rho 1
T p 1 2 4 *
H q 0 1 2
H q 0 2 5
H q 3 5 2
M p 3 2 4
mode nopar
pattern 28
nodes 6 0,1,2,3 0,1,3,5 5,1,3,4
rho 1
T p 1 2 3 *
T p 1 3 4 *
H q 0 2 3
H q 0 3 5
H q 5 3 4
mode nopar
pattern 29
nodes 6 0,1,4,5 0,1,3,4 0,1,2,3
rho 1
T p 1 2 3 *
T p 1 3 4 *
T p 1 4 5 X
T q 0 3 4 *
M p 0 5 1
M q 1 0 2
mode nopar
pattern 30
nodes 6 0,1,2,3 3,4,0,1 3,4,5,0
rho 1
T q 3 5 0 X
T p 1 2 3 *
M q 4 3 5
H q 0 2 3
H p 3 4 1
mode nopar
pattern 31
nodes 6 0,2,3,5 1,2,3,0 3,4,5,2
rho 1
T p 0 2 5 *
M q 2 1 3
M p 1 0 2
H p 3 4 2
H p 4 5 2
mode nopar
pattern 33
nodes 6 0,1,3,5 3,4,5,1 1,2,3,4
rho 3
T q 0 3 5 *
M p 0 5 1
H p 4 5 1
H p 1 2 4
H p 2 3 4
mode nopar
pattern 34
nodes 6 0,1,4,5 4,5,1,3 2,3,4,1
rho 1
S 1 2
H q 0 4 5
M p 0 5 1
H p 5 1 3
H q 2 4 1
mode nopar
pattern 35
nodes 6 0,1,2,3 3,4,0,1 3,4,5,0
rho 1
T p 1 2 3 *
T q 3 4 5 *
H q 0 2 3
H p 3 4 1
H q 3 4 5
H q 3 5 0
mode nopar
pattern 36
nodes 6 0,2,3,5 0,3,4,5 0,1,2,5
rho 1
T p 2 3 5 *
M q 5 4 0
H p 3 4 5
M p 0 5 1
H p 1 2 5
mode nopar
pattern 37
nodes 6 0,1,2,5 2,3,5,1 4,5,2,3
rho 1
T p 4 5 3 *
T q 0 2 5 *
M q 3 2 4
H p 2 3 1
H p 3 5 1
mode nopar
pattern 38
nodes 6 0,1,3,5 3,5,1,2 3,4,5,2
rho 1
S 4 5
T p 5 1 2 *
H q 0 3 5
M p 0 5 1
H q 3 1 2
H p 4 5 2
mode nopar
pattern 39
nodes 7 0,1,5,6 5,6,1,4 2,4,5,1 3,4,5,2
rho 1
T p 6 1 4 X
T q 0 5 6 *
T q 0 1 5 1:5
T q 2 5 1 *
T q 3 5 2 *
T q 3 4 5 *
M p 5 4 6
mode nopar
pattern 40
nodes 7 0,1,5,6 5,6,1,4 5,1,3,4 5,1,2,3
rho 1
T p 6 1 4 X
T q 0 5 6 *
T q 0 1 5 1:5
T q 5 1 2 *
T q 5 2 3 *
T q 5 3 4 *
M p 5 4 6
mode nopar
pattern 41
nodes 7 0,1,5,6 5,6,1,4 1,2,4,6 2,3,4,6
rho 1
T p 5 6 4 *
T p 1 2 6 *
M q 6 5 0
M q 3 2 4
M p 0 6 1
H q 5 1 4
mode nopar
pattern 43
nodes 7 0,1,3,6 3,6,1,2 3,4,6,2 6,2,4,5
rho 2
T q 3 1 2 *
M p 3 2 4
M p 0 6 1
M q 5 4 6
H p 6 2 5
H q 0 3 6
mode nopar
pattern 44
nodes 7 0,1,2,6 6,1,2,4 5,6,2,4 2,3,4,1
rho 1
T q 5 2 4 *
T q 5 6 2 *
T q 0 2 6 X
M q 1 0 2
M q 3 2 4
M p 2 1 3
mode nopar
pattern 45
nodes 7 0,1,5,6 5,6,1,4 5,1,3,4 5,1,2,3
rho 1
S 1 2
T q 0 5 6 *
M q 4 3 5
M p 0 6 1
H q 5 2 3
H q 5 1 2
H p 6 1 4
mode nopar
pattern 46
nodes 7 0,1,2,6 2,3,6,1 2,3,4,6 5,6,2,4
rho 2
T p 3 4 6 *
T q 0 2 6 X
T q 0 1 2 *
M p 2 1 3
M p 5 4 6
M q 3 2 4
mode nopar
pattern 47
nodes 7 0,3,4,6 4,0,2,3 1,2,4,0 4,5,6,3
rho 1
T q 1 2 4 *
T q 1 4 0 *
T q 0 4 6 X
M q 5 4 6
M q 3 2 4
M p 4 3 5
mode nopar
pattern 49
nodes 7 0,1,5,6 5,6,1,4 2,4,5,1 3,4,5,2
rho 1
S 1 2
T q 0 5 6 *
M q 4 3 5
M p 0 6 1
H q 3 5 2
H q 2 5 1
H p 6 1 4
mode nopar
pattern 50
nodes 7 0,1,5,6 5,6,1,4 5,1,2,4 3,4,5,2
rho 1
T q 5 1 2 *
T q 0 1 5 *
T q 0 5 6 *
M p 5 4 6
M p 3 2 4
M q 4 3 5
mode nopar
pattern 51
nodes 7 0,1,5,6 5,6,1,2 2,3,5,6 5,6,3,4
rho 1
T p 6 1 2 *
T p 2 3 6 *
T p 6 3 4 X
M p 5 4 6
M p 0 6 1
M q 6 5 0
mode nopar
pattern 52
nodes 7 0,1,4,6 4,5,6,1 1,2,4,5 4,5,2,3
rho 1
T q 4 5 6 *
T q 0 4 6 X
T q 0 1 4 *
T q 1 2 4 *
T p 1 2 5 *
M q 3 2 4
M p 4 3 5
mode nopar
pattern 53
nodes 7 0,1,5,6 0,1,4,5 0,1,3,4 2,3,0,1
rho 1
T q 0 3 4 *
T q 0 4 5 *
T q 0 5 6 *
M p 0 6 1
M p 2 1 3
M q 1 0 2
mode nopar
pattern 54
nodes 7 0,1,5,6 0,1,4,5 0,1,2,4 3,4,0,2
rho 1
T p 1 2 4 *
T q 0 4 5 X
T q 0 5 6 *
M p 0 6 1
M p 3 2 4
M q 1 0 2
mode nopar
pattern 55
nodes 7 0,1,2,6 6,1,2,4 4,5,6,1 2,3,4,1
rho 1
T q 0 2 6 *
T p 5 6 1 *
M q 3 2 4
M q 5 4 6
M p 2 1 3
H q 0 1 2
mode nopar
pattern 56
nodes 7 0,1,5,6 0,1,4,5 0,1,2,4 2,3,4,1
rho 1
T p 2 3 1 5
T p 3 4 1 *
T p 1 4 5 *
T p 1 5 6 X
T q 0 4 5 *
M p 0 6 1
M q 1 0 2
mode nopar
pattern 57
nodes 7 0,1,5,6 0,1,2,5 5,1,2,3 4,5,2,3
rho 1
S 4 5
T q 0 1 2 *
M q 6 5 0
H p 1 5 6
H q 0 1 2
H q 0 2 5
H q 4 5 2
mode nopar
pattern 58
nodes 7 0,1,2,6 2,5,6,1 5,1,2,4 2,3,4,1
rho 1
T q 0 1 2 *
T q 0 2 6 X
T q 2 5 6 *
T q 5 2 4 *
T p 5 1 4 *
M q 3 2 4
M p 2 1 3
mode nopar
pattern 59
nodes 7 0,3,4,5 4,0,2,3 1,2,4,0 0,3,5,6
rho 1
S 0 1
T q 0 4 5 X
T p 3 5 6 *
H q 1 4 0
M q 6 5 0
H p 0 3 6
mode nopar
pattern 60
nodes 7 0,1,4,6 1,3,4,6 2,3,4,1 4,5,6,3
rho 1
T q 0 1 4 *
T q 0 4 6 *
T q 4 5 6 *
M p 4 3 5
M p 2 1 3
M q 3 2 4
mode nopar
pattern 62
nodes 7 0,3,4,6 2,3,4,0 2,3,0,1 4,5,6,3
rho 1
T p 5 6 3 *
T p 0 3 6 *
T p 3 0 1 X
M p 2 1 3
M p 4 3 5
M q 3 2 4
mode nopar
pattern 63
nodes 7 0,1,2,6 2,4,6,1 3,4,6,2 5,6,3,4
rho 1
T p 3 4 2 *
T q 5 6 3 *
H q 0 2 6
H p 0 1 6
H p 4 6 1
M q 4 3 5
M p 5 4 6
mode nopar
pattern 64
nodes 7 0,1,4,6 1,2,4,6 3,4,1,2 6,2,4,5
rho 1
T q 0 4 6 X
T q 0 1 4 *
T p 1 2 6 *
M q 2 1 3
M q 5 4 6
M p 3 2 4
mode nopar
pattern 65
nodes 7 0,1,2,6 4,6,0,2 5,6,0,4 2,3,4,6
rho 1
T p 0 1 6 *
H p 1 2 6
M q 6 5 0
M p 5 4 6
M q 3 2 4
H p 2 3 6
mode nopar
pattern 66
nodes 7 0,4,5,6 3,4,5,0 3,4,0,2 1,2,3,0
rho 1
T p 0 4 6 *
H q 0 5 6
H q 3 5 0
H p 4 0 2
H q 1 3 0
M p 1 0 2
mode nopar
pattern 67
nodes 7 0,4,5,6 3,4,5,0 3,4,0,2 1,2,3,0
rho 1
T p 0 4 6 *
H q 0 5 6
H q 3 5 0
M p 3 2 4
H p 4 0 2
H q 1 3 0
H p 1 2 0
mode nopar
pattern 68
nodes 7 0,1,2,6 2,3,6,1 2,3,4,6 6,3,4,5
rho 1
T p 6 3 5 *
H q 0 2 6
H p 0 1 6
H p 3 6 1
H q 2 3 4
H q 2 4 6
H q 6 4 5
mode nopar
pattern 69
nodes 7 0,1,4,6 4,6,1,2 2,3,4,6 4,5,6,3
rho 3
T q 0 1 4 *
M p 0 6 1
H p 6 1 2
H p 2 3 6
H p 4 5 3
H p 5 6 3
mode nopar
pattern 70
nodes 7 0,1,3,6 3,6,1,2 3,4,6,2 6,2,4,5
rho 1
S 5 6
T p 3 4 2 *
H q 0 3 6
M p 0 6 1
M q 2 1 3
H p 6 2 5
H p 2 4 5
mode nopar
pattern 71
nodes 7 0,1,2,6 2,4,6,1 3,4,6,2 3,4,5,6
rho 1
S 5 6
T q 0 1 2 *
M p 0 6 1
H p 4 6 1
H p 4 5 6
mode nopar
pattern 72
nodes 7 0,1,4,6 0,1,2,4 3,4,0,2 6,1,4,5
rho 1
H q 0 4 6
M q 1 0 2
H q 3 4 0
M p 3 2 4
H q 6 4 5
H p 1 4 5
mode nopar
pattern 73
nodes 7 0,1,3,6 3,6,1,2 3,5,6,2 3,4,5,2
rho 3
H q 0 3 6
M p 0 6 1
H p 6 1 2
H p 5 6 2
M p 3 2 4
H p 4 5 2
mode nopar
pattern 74
nodes 7 0,1,5,6 5,6,1,2 2,4,5,6 2,3,4,6
rho 3
T q 0 1 5 1:5
M p 0 6 1
H p 6 1 2
H p 4 5 6
H p 2 3 6
H p 3 4 6
mode nopar
pattern 75
nodes 7 0,1,5,6 5,6,1,2 1,2,4,5 4,5,2,3
rho 1
S 5 6
H p 5 6 2
M p 4 3 5
H p 5 2 3
mode nopar
pattern 76
nodes 7 0,2,3,6 4,6,0,3 5,6,0,4 2,6,0,1
rho 1
T q 2 0 1 5
T q 0 2 3 *
T q 4 0 3 *
T q 5 0 4 X
T p 4 6 3 *
M q 6 5 0
M p 0 6 1
mode nopar
pattern 77
nodes 7 0,1,2,6 2,3,6,1 2,3,4,6 6,3,4,5
rho 1
T p 0 1 6 *
H q 0 2 6
H p 3 6 1
M q 3 2 4
H q 2 4 6
H q 6 4 5
H p 6 3 5
mode nopar
pattern 78
nodes 7 0,1,2,5 0,1,5,6 2,3,5,1 2,3,4,5
rho 1
T p 2 3 1 *
T p 3 4 5 *
H q 0 2 5
H q 0 5 6
H p 1 5 6
H p 3 5 1
H q 2 4 5
mode nopar
pattern 80
nodes 7 0,1,5,6 0,1,2,5 2,3,5,1 2,3,4,5
rho 1
T p 3 4 5 *
H q 0 5 6
H p 1 5 6
M q 1 0 2
H q 0 2 5
M p 2 1 3
H q 2 4 5
mode nopar
pattern 81
nodes 7 0,1,5,6 5,6,1,4 3,4,5,1 1,2,3,4
rho 1
S 1 2
H q 0 5 6
M p 0 6 1
H p 6 1 4
H p 1 2 4
mode nopar
pattern 82
nodes 7 0,3,5,6 0,1,3,6 0,1,2,3 3,4,5,6
rho 1
T q 0 3 5 *
T p 4 5 6 *
H p 1 3 6
H q 0 2 3
H p 1 2 3
M q 4 3 5
H p 3 4 6
mode nopar
pattern 83
nodes 7 0,1,3,6 3,6,1,2 6,2,3,4 6,2,4,5
rho 1
S 5 6
T p 2 4 5 *
H q 0 3 6
M p 0 6 1
M q 2 1 3
H q 6 3 4
H p 6 2 5
mode nopar
pattern 84
nodes 7 0,1,2,4 0,2,3,4 3,4,5,0 5,6,0,4
rho 1
T q 3 4 5 *
H p 0 1 4
H p 1 2 4
M p 3 2 4
H q 3 5 0
H p 5 6 4
H p 6 0 4
mode nopar
pattern 85
nodes 7 0,1,5,6 5,6,1,4 5,1,3,4 3,4,1,2
rho 1
T p 4 1 2 *
H q 0 1 5
M p 0 6 1
H p 5 6 4
H q 5 1 3
H q 3 1 2
mode nopar
pattern 86
nodes 8 0,1,6,7 6,7,1,3 2,3,6,1 2,3,4,6 4,5,6,3
rho 1
S 6 7
T p 7 1 3 *
T p 4 5 3 *
M q 5 4 6
H q 2 6 1
H q 2 4 6
H p 6 7 3
mode nopar
pattern 87
nodes 8 0,1,2,7 2,3,7,1 2,3,4,7 4,5,7,3 4,5,6,7
rho 1
S 0 7
H q 0 2 7
M q 3 2 4
H q 2 4 7
H p 5 7 3
H q 4 6 7
M p 6 5 7
mode nopar
pattern 90
nodes 8 0,1,6,7 6,7,1,5 4,5,6,1 4,5,1,3 1,2,3,5
rho 1
S 1 2
H q 0 6 7
M p 0 7 1
H p 7 1 5
H p 1 2 5
mode nopar
pattern 91
nodes 8 0,5,6,7 0,4,5,7 3,4,5,0 3,4,0,2 1,2,3,0
rho 1
S 7 0
H p 0 4 7
H q 3 5 0
M p 3 2 4
H p 4 0 2
H q 1 3 0
H p 1 2 0
mode nopar
pattern 92
nodes 8 0,1,2,7 2,4,7,1 3,4,7,2 5,7,3,4 6,7,3,5
rho 1
S 6 7
T q 0 1 2 *
M p 0 7 1
H p 4 7 1
H q 3 7 2
H q 6 7 3
mode nopar
pattern 93
nodes 8 0,1,2,3 2,3,4,0 4,5,0,3 4,5,6,0 0,5,6,7
rho 1
S 0 1
T p 0 5 7 *
H p 0 1 3
H p 4 5 3
H p 5 0 3
H q 4 5 6
H q 4 6 0
H q 0 6 7
mode nopar
pattern 95
nodes 8 0,1,5,7 0,1,2,5 5,1,2,4 2,3,4,1 6,7,0,5
rho 1
S 5 6
M q 1 0 2
H q 0 2 5
H q 5 2 4
H p 5 1 4
M p 2 1 3
H p 3 4 1
H q 6 0 5
mode nopar
pattern 96
nodes 8 0,1,2,7 0,2,3,7 3,4,7,2 3,4,5,7 7,4,5,6
rho 1
S 7 0
H q 0 3 7
H p 3 4 2
H q 3 4 5
H q 3 5 7
H q 7 5 6
H p 7 4 6
mode nopar
pattern 97
nodes 9 0,1,7,8 7,8,1,3 2,3,7,1 2,3,5,7 3,4,5,7 7,4,5,6
rho 1
T q 0 7 8 *
M p 2 1 3
M p 0 8 1
M q 6 5 7
H p 7 8 3
H q 2 5 7
mode nopar
pattern 99
nodes 9 0,1,3,8 3,8,1,2 3,4,8,2 3,4,5,8 5,6,8,4 5,6,7,8
rho 1
S 0 8
H q 0 3 8
M q 4 3 5
H q 3 5 8
H p 6 8 4
H q 5 7 8
M p 7 6 8
mode nopar
pattern 100
nodes 9 0,1,2,8 5,8,0,2 5,8,2,3 5,8,3,4 5,6,8,4 8,4,6,7
rho 1
S 8 0
H q 5 8 0
H p 8 3 4
M p 5 4 6
M q 7 6 8
H p 8 4 7
mode nopar
pattern 101
nodes 9 0,1,3,8 7,8,0,3 7,8,3,6 5,6,7,3 5,6,3,4 3,8,1,2
rho 1
S 2 3
T p 6 3 4 *
H p 7 8 6
H p 8 3 6
H q 5 6 7
H q 5 7 3
H q 5 3 4
H p 3 8 2
mode nopar
pattern 103
nodes 9 0,1,2,3 8,0,2,3 2,3,4,8 4,5,8,3 4,5,6,8 7,8,4,6
rho 1
S 7 8
H p 0 1 3
M p 2 1 3
H q 8 0 2
H p 8 0 3
M q 3 2 4
H q 2 4 8
H q 7 8 4
mode nopar
pattern 104
nodes 9 0,3,4,8 5,8,0,4 7,8,0,5 7,8,5,6 3,8,0,2 0,1,2,8
rho 1
T p 3 8 2 *
T p 3 4 8 X
T p 5 8 4 5
T p 8 5 6 X
T q 5 0 4 5
M p 7 6 8
M p 0 8 1
M q 8 7 0
M q 1 0 2
mode nopar
pattern 108
nodes 5 0,1,2,4 2,3,4,1
rho 1
T p 2 3 1 *
H q 0 1 2
H q 0 2 4
H q 2 3 4
mode nopar
pattern 110
nodes 7 0,4,5,6 3,4,5,0 0,1,3,4 1,2,3,4
rho 1
T p 4 5 6 *
T p 1 2 4 *
T p 0 4 6 *
T p 0 1 4 *
H q 0 3 5
M p 3 2 4
H q 4 3 5
mode nopar
pattern 111
nodes 7 0,1,3,6 3,5,6,1 3,4,5,1 1,2,3,4
rho 1
S 0 1
T q 1 2 3 *
H p 1 2 4
T p 1 5 6 *
H q 0 3 6
H q 0 1 3
H q 3 5 6
mode nopar
pattern 112
nodes 7 0,2,5,6 1,2,5,0 1,2,3,5 1,3,4,5
rho 1
T p 2 5 6 *
T q 1 2 3 *
H q 0 5 6
H q 0 1 5
H q 1 4 5
M p 4 3 5
mode nopar
pattern 113
nodes 7 0,1,2,6 2,5,6,1 2,3,5,1 2,3,4,5
rho 1
T q 2 3 4 *
H q 2 5 6
H q 0 2 6
T q 2 4 5 *
H p 2 1 3
M q 1 0 2
mode nopar
pattern 114
nodes 5 0,1,2,4 0,2,3,4
rho 3
T q 0 2 3 1:0
H p 1 2 4
H p 2 3 4
H p 0 1 4
mode nopar
pattern 119
nodes 8 0,1,5,7 5,6,7,1 0,1,2,5 2,3,5,1 2,3,4,5
rho 1
S 5 6
H p 1 5 6
T p 3 4 5 *
H q 0 2 5
H q 2 4 5
M p 2 1 3
T q 1 0 2 *
mode nopar
pattern 120
nodes 7 0,2,3,6 3,4,6,2 3,4,5,6 1,2,3,0
rho 1
H q 0 1 3
H q 0 3 6
H q 3 5 6
M q 2 1 3
M q 4 3 5
mode nopar
pattern 121
nodes 6 1,2,5,0 1,2,4,5 2,3,4,5
rho 3
H p 3 4 5
H p 2 3 5
H p 0 2 5
M p 1 0 2
mode nopar
pattern 122
nodes 8 0,1,2,7 0,2,6,7 2,5,6,7 4,5,6,2 2,3,4,5
rho 1
T q 2 3 4 *
H p 2 5 7
H p 1 2 7
H p 2 3 5
H p 6 5 7
T q 1 0 2 *
mode nopar
pattern 124
nodes 7 1,2,5,0 0,2,5,6 1,2,3,5 1,3,4,5
rho 1
T p 3 4 5 *
T p 2 5 6 *
H p 2 3 5
H q 0 1 5
H q 1 4 5
H q 0 5 6
mode nopar
pattern 126
nodes 7 1,2,6,0 1,2,5,6 1,2,3,5 3,4,5,2
rho 1
T q 1 3 5 1:3
H p 2 4 5
H q 1 5 6
M p 1 0 2
M p 3 2 4
H q 2 1 3
mode nopar
pattern 128
nodes 7 0,2,3,6 1,2,3,0 3,4,6,2 4,5,6,2
rho 1
T p 0 2 6 *
T p 2 5 6 *
H p 0 1 2
T p 2 4 5 *
M p 3 2 4
H q 2 1 3
mode nopar
pattern 129
nodes 7 0,1,5,6 1,4,5,6 3,4,5,1 1,2,3,4
rho 1
H p 1 4 6
H p 1 2 4
T p 0 1 6 *
T q 1 2 3 *
H q 0 1 5
H p 5 4 6
mode nopar
pattern 130
nodes 8 0,1,2,3 0,1,3,7 0,3,6,7 3,5,6,7 4,5,6,3
rho 1
T p 3 4 5 *
T p 1 2 3 *
H p 3 5 7
H p 1 3 7
H q 3 4 6
H q 0 3 6
H q 0 2 3
mode nopar
pattern 131
nodes 8 2,6,7,0 0,1,2,6 2,3,6,1 2,3,4,6 4,5,6,3
rho 1
S 6 7
H q 2 4 6
H q 2 6 7
H q 0 2 7
H p 2 1 3
M q 5 4 6
mode nopar
pattern 132
nodes 8 0,1,2,3 0,1,3,7 0,3,6,7 3,5,6,7 3,4,5,7
rho 1
S 3 4
T p 5 6 7 *
T p 1 2 3 *
H p 3 4 7
H p 1 3 7
H p 4 5 7
H q 0 3 6
H q 0 2 3
mode nopar
pattern 133
nodes 7 2,5,6,0 0,1,2,5 2,3,5,1 3,4,5,1
rho 1
T p 0 1 5 X
T p 1 4 5 *
T p 0 5 6 *
H q 2 5 6
H q 3 4 5
H q 2 3 5
mode nopar
pattern 134
nodes 6 0,1,2,3 2,3,4,0 0,3,4,5
rho 3
H p 0 1 3
H p 0 3 5
H p 1 2 3
H p 4 3 5
mode nopar
pattern 135
nodes 8 2,6,7,0 0,1,2,6 2,3,6,1 2,3,4,6 4,5,6,3
rho 1
S 6 7
T p 3 5 6 *
H q 2 4 6
H q 4 5 6
H q 2 6 7
H q 0 2 7
H p 2 1 3
mode nopar
pattern 136
nodes 9 0,1,2,7 2,7,8,0 4,7,8,2 2,3,4,7 6,7,8,4 4,5,6,7
rho 1
T p 3 4 7 *
T p 2 3 7 *
T p 5 6 7 *
T p 4 5 7 *
M p 8 0 7
H q 7 6 8
M q 1 0 2
mode nopar
pattern 137
nodes 6 0,1,2,4 2,4,5,0 3,4,5,2
rho 1
S 2 3
H p 1 2 4
H q 2 3 5
H q 3 4 5
H q 1 0 2
pattern 138
nodes 7 1,4,6,0 4,5,6,0 1,2,4,0 1,2,3,4
rho 1
T q 4 5 6 *
T q 1 2 3 *
H p 0 4 5
H p 0 2 4
M p 3 2 4
pattern 139
nodes 5 0,1,2,3 2,3,4,0
rho 2
M q 1 0 2
H p 2 1 3
M p 4 0 3
H q 3 2 4
pattern 140
nodes 6 0,3,4,5 2,3,4,0 0,1,2,3
rho 2
H q 0 4 5
H p 4 3 5
H q 3 2 4
H q 1 0 2
H p 2 1 3
pattern 141
nodes 7 0,1,2,3 2,3,4,0 0,3,4,5 0,3,5,6
rho 1
S 6 0
H q 0 2 4
H p 3 5 6
H p 0 3 6
M q 1 0 2
T p 2 1 3 *
pattern 142
nodes 7 0,1,2,5 0,2,4,5 2,3,4,5 4,5,6,0
rho 1
T p 2 3 5 *
H p 0 5 6
M q 1 0 2
M p 4 3 5
H q 5 4 6
pattern 143
nodes 7 0,1,2,6 2,5,6,1 2,3,5,1 2,3,4,5
rho 2
T q 0 2 6 *
T q 2 5 6 *
T p 1 5 6 *
H q 1 0 2
M p 2 1 3
M p 4 3 5
pattern 144
nodes 7 0,2,5,6 1,2,5,0 1,2,3,5 3,4,5,2
rho 2
S 5 6
H p 2 5 6
H q 1 3 5
M p 1 0 2
M q 4 3 5
M p 3 2 4
pattern 145
nodes 7 0,1,2,5 2,5,6,0 4,5,6,2 3,4,6,2
rho 1
S 2 3
H p 1 2 5
T p 2 4 5 *
H q 3 4 6
H q 2 3 6
M q 1 0 2
pattern 146
nodes 7 0,3,4,6 0,1,3,6 1,2,3,6 4,5,6,3
rho 1
S 2 3
T p 1 2 6 *
H p 2 3 6
H p 3 5 6
M p 4 3 5
pattern 147
nodes 8 0,4,6,7 3,4,6,0 0,1,3,4 1,2,3,4 4,5,6,7
rho 1
T q 4 5 6 *
H q 3 4 6
T q 0 1 3 *
T p 0 1 4 *
T p 1 2 4 *
H p 4 5 7
M p 3 2 4
pattern 148
nodes 8 0,1,2,6 2,6,7,0 5,6,7,2 2,4,5,6 3,4,5,2
rho 1
H p 1 2 6
H p 2 4 6
M q 1 0 2
H q 6 5 7
M p 3 2 4
pattern 149
nodes 6 0,1,3,4 0,1,2,3 3,4,5,0
rho 3
T p 1 3 4 *
H q 0 2 3
H q 0 1 2
H q 0 3 5
H q 3 4 5
pattern 150
nodes 7 0,1,5,6 1,4,5,6 1,3,4,6 1,2,3,6
rho 1
S 0 1
S 1 2
H q 0 5 6
H q 0 1 5
T q 1 3 4 *
H p 3 4 6
H p 2 3 6
H p 1 2 6
pattern 151
nodes 7 0,1,4,6 4,5,6,1 0,1,3,4 1,2,3,4
rho 1
T q 4 5 6 *
H p 1 4 5
H p 1 2 4
M p 3 2 4
pattern 152
nodes 7 1,3,6,0 1,2,3,0 3,5,6,0 4,5,6,3
rho 1
T p 0 2 3 *
H q 1 3 6
H q 1 2 3
H p 0 5 6
H p 3 4 5
H q 3 4 6
pattern 153
nodes 7 2,5,6,0 2,3,5,0 2,3,4,5 1,2,6,0
rho 1
S 1 2
H p 0 2 3
T q 2 4 5 *
H q 1 2 6
H q 0 1 6
M q 3 2 4
pattern 154
nodes 8 1,2,7,0 1,2,3,7 1,3,6,7 3,4,6,7 4,5,6,7
rho 1
T q 0 1 7 *
H p 0 2 7
H q 1 3 6
H q 1 6 7
T p 3 4 7 *
T p 4 5 7 *
M p 6 5 7
pattern 155
nodes 8 1,3,7,0 2,3,7,1 2,3,4,7 4,5,7,3 4,5,6,7
rho 1
T q 0 1 7 *
H p 0 3 7
T q 1 2 7 *
H p 3 5 7
T p 3 4 5 *
H q 4 6 7
H q 3 2 4
T p 6 5 7 *
pattern 156
nodes 7 0,1,2,3 2,3,5,0 3,4,5,0 2,5,6,0
rho 1
T q 2 5 6 *
T p 0 3 4 *
H p 0 4 5
H q 0 2 6
M q 1 0 2
H p 2 1 3
pattern 157
nodes 8 0,1,2,3 2,3,4,0 2,4,5,0 0,4,5,6 0,4,6,7
rho 1
S 7 0
H q 0 2 5
H p 0 4 7
M q 1 0 2
T p 2 1 3 *
H p 5 4 6
pattern 158
nodes 8 0,1,2,7 0,2,5,7 5,6,7,2 2,4,5,6 2,3,4,6
rho 1
S 2 3
H p 1 2 7
H p 2 6 7
T p 3 4 6 *
H p 2 3 6
H q 1 0 2
M p 5 4 6
pattern 159
nodes 7 0,1,2,6 0,2,4,6 4,5,6,2 2,3,4,5
rho 1
T q 0 2 4 X
H p 1 2 6
H p 2 5 6
T q 2 3 4 *
H p 2 3 5
T q 1 0 2 *
pattern 160
nodes 8 0,1,4,5 1,3,4,5 2,3,4,1 4,5,7,0 4,5,6,7
rho 1
T q 0 1 4 *
T q 1 2 4 *
T q 0 4 7 *
H q 4 6 7
H p 4 3 5
M q 3 2 4
M q 5 4 6
pattern 161
nodes 8 1,3,4,0 0,3,4,7 4,5,7,3 4,5,6,7 2,3,4,1
rho 1
T q 0 1 4 *
T q 0 4 7 *
H q 4 6 7
H q 4 5 6
H q 1 2 4
H p 4 3 5
M q 3 2 4
pattern 162
nodes 7 0,1,2,3 2,3,4,0 2,4,5,0 0,4,5,6
rho 1
H q 0 2 5
T q 0 5 6 *
H p 0 4 6
M q 1 0 2
T p 2 1 3 *
pattern 163
nodes 8 1,2,3,0 0,2,3,7 0,3,4,7 0,4,6,7 4,5,6,7
rho 1
S 1 2
T q 0 1 3 *
H p 0 2 7
H p 2 3 7
T p 3 4 7 *
H q 0 3 4
T p 4 5 7 *
T p 5 6 7 *
H q 7 0 6
pattern 164
nodes 7 1,2,3,0 1,3,5,0 0,3,5,6 3,4,5,6
rho 1
H p 0 2 3
T q 0 1 5 *
H p 0 3 6
H q 3 4 5
H p 3 4 6
T q 2 1 3 *
pattern 165
nodes 8 0,1,2,7 0,2,5,7 5,6,7,2 2,4,5,6 2,3,4,6
rho 1
S 2 3
T q 0 1 2 *
H p 1 2 7
H p 2 6 7
H p 2 3 6
H p 3 4 6
H p 5 4 6
pattern 166
nodes 9 0,1,2,3 2,3,8,0 2,3,4,8 2,4,7,8 4,5,7,8 5,6,7,8
rho 1
T q 0 2 8 *
H q 2 7 8
T p 3 4 8 *
H q 4 5 7
H p 5 6 8
M q 1 0 2
H p 2 1 3
M p 7 6 8
pattern 167
nodes 9 0,4,7,8 3,4,7,0 0,1,3,4 1,2,3,4 3,4,5,7 5,6,7,4
rho 1
T p 0 4 8 *
T p 0 1 4 *
T p 4 7 8 *
T p 4 6 7 *
H p 1 2 4
H q 4 3 5
M p 5 4 6
M p 3 2 4
pattern 168
nodes 8 0,1,5,7 1,4,5,7 2,4,5,1 3,4,5,2 0,5,6,7
rho 1
T p 5 6 7 *
T q 0 1 5 *
H q 0 5 6
H p 1 4 7
T p 1 2 4 *
H q 1 2 5
H q 2 3 5
H q 3 4 5
H p 4 5 7
pattern 169
nodes 8 2,6,7,0 0,1,2,6 5,6,7,2 2,4,5,6 3,4,5,2
rho 1
S 1 2
H p 0 1 6
H p 1 2 6
H q 2 5 7
H q 2 3 5
H q 6 5 7
T p 3 2 4 *
