from fractions import Fraction
def det(M):
    M=[[Fraction(x) for x in r] for r in M]; n=len(M); s=1; prev=1
    for i in range(n-1):
        if M[i][i]==0:
            for r in range(i+1,n):
                if M[r][i]!=0: M[i],M[r]=M[r],M[i]; s=-s; break
            else: return 0
        for r in range(i+1,n):
            for c in range(i+1,n): M[r][c]=(M[r][c]*M[i][i]-M[r][i]*M[i][c])/prev
        prev=M[i][i]
    return s*M[-1][-1]
sg=lambda x:(x>0)-(x<0)
