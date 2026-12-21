/* Batch 89 referee: fast exact lk for small-integer polygons (|coord| <= 2^12), int128 arithmetic.
   Same definitions as core89.py: lk(K,L) = sum over arcs of K of signed crossings with cone_c(L).
   Structural non-transversal cases handled exactly; any other degeneracy -> error flag. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <math.h>
typedef __int128 i128; typedef long long ll;
static inline ll det3(const ll*a,const ll*b,const ll*c){
  return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0]);}
static inline i128 det4(const ll*a,const ll*b,const ll*c,const ll*d){
  /* expand along coordinate 3 */
  ll A[3],B[3],C[3],D[3]; for(int i=0;i<3;i++){A[i]=a[i];B[i]=b[i];C[i]=c[i];D[i]=d[i];}
  i128 s=0;
  s += -(i128)a[3]*det3(B,C,D);
  s +=  (i128)b[3]*det3(A,C,D);
  s += -(i128)c[3]*det3(A,B,D);
  s +=  (i128)d[3]*det3(A,B,C);
  return s;
}
static inline int sgn(i128 x){return (x>0)-(x<0);}
static const ll AUX[4]={1009,-997,1013,-1019};
static int degflag;
/* sign-coefficients (times |dn|, sign-normalised) of q in span(a,b,c) */
static inline void coeffs(const ll*q,const ll*a,const ll*b,const ll*c,int*o){
  i128 dn=det4(a,b,c,AUX); if(dn==0){degflag=1;o[0]=o[1]=o[2]=0;return;}
  int s=sgn(dn);
  o[0]=s*sgn(det4(q,b,c,AUX)); o[1]=s*sgn(det4(a,q,c,AUX)); o[2]=s*sgn(det4(a,b,q,AUX));
}
static inline int isneg(const ll*u,const ll*v){for(int i=0;i<4;i++) if(u[i]!=-v[i]) return 0; return 1;}
static int arc_tri(const ll*q0,const ll*q1,const ll*a,const ll*b,const ll*c){
  i128 d0=det4(a,b,c,q0), d1=det4(a,b,c,q1);
  if(d0==0||d1==0){
    if(d0==0&&d1==0){
      /* arc in the hyperplane: structural case arc [u,w] vs cone(c,-u,-w) is disjoint */
      if((isneg(q0,b)&&isneg(q1,c))||(isneg(q0,c)&&isneg(q1,b))) return 0;
      degflag=1; return 0;
    }
    int o[3]; coeffs(d0==0?q0:q1,a,b,c,o);
    if(o[0]<0||o[1]<0||o[2]<0) return 0;
    degflag=1; return 0;
  }
  if((d0>0)==(d1>0)) return 0;
  i128 dn=det4(a,b,c,AUX); if(dn==0){degflag=1;return 0;}
  i128 w0=d1<0?-d1:d1, w1=d0<0?-d0:d0;
  /* overflow guard: |w|<2^60 and |det| < 2^60 assumed (coords < 2^12, c < 2^12) */
  i128 al=w0*det4(q0,b,c,AUX)+w1*det4(q1,b,c,AUX);
  i128 be=w0*det4(a,q0,c,AUX)+w1*det4(a,q1,c,AUX);
  i128 ga=w0*det4(a,b,q0,AUX)+w1*det4(a,b,q1,AUX);
  int s=sgn(dn); int A=s*sgn(al),B=s*sgn(be),G=s*sgn(ga);
  if(A==0||B==0||G==0){ if(A<0||B<0||G<0) return 0; degflag=1; return 0;}
  if(A>0&&B>0&&G>0) return sgn(d1);
  return 0;
}
static ll CONE[4]={1237,-2011,977,3001};
int lk(const ll*K,int n,const ll*L,int m){
  int tot=0;
  for(int i=0;i<n;i++){const ll*q0=K+4*i,*q1=K+4*((i+1)%n);
    for(int k=0;k<m;k++) tot+=arc_tri(q0,q1,CONE,L+4*k,L+4*((k+1)%m));}
  return tot;
}
/* quantities: out[0]=x, out[1]=x2, out[2]=x(G*), out[3]=x2(G*), out[4]=sigma ; returns 0 ok, 1 degenerate */
static ll T[4*64],N[4*64],H[4*32],Q[4*32],NH[4*32],NQ[4*32];
static void negv(const ll*s,ll*d,int n){for(int i=0;i<4*n;i++) d[i]=-s[i];}
static void xx2(const ll*G,int V,int*x,int*x2){
  negv(G,N,V); *x=lk(G,V,N,V);
  int h=V/2; for(int i=0;i<h;i++){ memcpy(H+4*i,G+4*(2*i+1),4*sizeof(ll)); memcpy(Q+4*i,G+4*(2*i),4*sizeof(ll)); }
  /* 0-based position 2i+1 = label 2i+2 (even) ; position 2i = label 2i+1 (odd) */
  negv(H,NH,h); negv(Q,NQ,h);
  *x2=lk(G,V,NH,h)+lk(G,V,NQ,h);
}
int quant(const ll*G,int V,int*out){
  degflag=0;
  int x,x2,xs,x2s;
  xx2(G,V,&x,&x2);
  int h=V/2; int sH=lk(H,h,NH,h), sQ=lk(Q,h,NQ,h);
  for(int i=0;i<V;i++) for(int t=0;t<4;t++) T[4*i+t]=(i%2==0)?-G[4*i+t]:G[4*i+t]; /* negate odd labels */
  xx2(T,V,&xs,&x2s);
  out[0]=x;out[1]=x2;out[2]=xs;out[3]=x2s;out[4]=sH+sQ;
  return degflag;
}
int set_cone(const ll*c){memcpy(CONE,c,4*sizeof(ll));return 0;}
/* all 4x4 minors involving vertex k nonzero? */
int minors_ok_vertex(const ll*G,int V,int k){
  for(int a=0;a<V;a++){ if(a==k) continue;
   for(int b=a+1;b<V;b++){ if(b==k) continue;
    for(int c=b+1;c<V;c++){ if(c==k) continue;
      if(det4(G+4*k,G+4*a,G+4*b,G+4*c)==0) return 0; }}}
  return 1;
}
int minors_ok(const ll*G,int V){
  for(int a=0;a<V;a++)for(int b=a+1;b<V;b++)for(int c=b+1;c<V;c++)for(int d=c+1;d<V;d++)
    if(det4(G+4*a,G+4*b,G+4*c,G+4*d)==0) return 0;
  return 1;
}
