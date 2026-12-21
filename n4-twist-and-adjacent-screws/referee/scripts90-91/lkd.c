/* Batch 90 referee: certified floating-point linking numbers.
   Same convention as batch-89 core89.py: lk(K,L) = sum over arcs q0->q1 of K, triangles cone(c,l_k,l_{k+1}) of L,
   sign sg det(c,l_k,l_{k+1},q1) at a transversal crossing.
   Each point carries an exact identifier (u,w) mod NID; neg(id) = (u+NID/2, w+NID/2).  Exact zeros of det(c,l_k,l_{k+1},q)
   are recognised ONLY structurally (q = +-l_k or +-l_{k+1} by identifier); every other |quantity| below threshold -> DEG.
   Arithmetic in long double; all inputs are unit-size; the a-priori rounding error of every det is < 1e-15, thresholds 1e-10. */
#include <math.h>
#include <stdlib.h>
typedef long double LD;
static long NID;
static int deg;
static LD C[4], AUX[4];
static LD det4(const LD*a,const LD*b,const LD*c,const LD*d){
  LD m01=c[0]*d[1]-c[1]*d[0], m02=c[0]*d[2]-c[2]*d[0], m03=c[0]*d[3]-c[3]*d[0];
  LD m12=c[1]*d[2]-c[2]*d[1], m13=c[1]*d[3]-c[3]*d[1], m23=c[2]*d[3]-c[3]*d[2];
  LD A0=a[1]*m23-a[2]*m13+a[3]*m12, A1=a[0]*m23-a[2]*m03+a[3]*m02, A2=a[0]*m13-a[1]*m03+a[3]*m01, A3=a[0]*m12-a[1]*m02+a[2]*m01;
  /* det = sum_j (-1)^j b_j * cofactor... use Laplace on rows a,b with 2x2 minors of c,d */
  LD a01=a[0]*b[1]-a[1]*b[0], a02=a[0]*b[2]-a[2]*b[0], a03=a[0]*b[3]-a[3]*b[0];
  LD a12=a[1]*b[2]-a[2]*b[1], a13=a[1]*b[3]-a[3]*b[1], a23=a[2]*b[3]-a[3]*b[2];
  (void)A0;(void)A1;(void)A2;(void)A3;
  return a01*m23 - a02*m13 + a03*m12 + a12*m03 - a13*m02 + a23*m01;
}
static int sgT(LD x, LD th){ if(x>th) return 1; if(x<-th) return -1; deg=1; return 0; }
#define TH 1e-10L
static int same(const long*x,const long*y){return ((x[0]-y[0])%NID==0)&&((x[1]-y[1])%NID==0);}
static int isneg(const long*x,const long*y){return ((x[0]-y[0]-NID/2)%NID==0)&&((x[1]-y[1]-NID/2)%NID==0);}
static int arc_tri(const LD*q0,const long*i0,const LD*q1,const long*i1,const LD*b,const long*ib,const LD*c,const long*ic){
  /* triangle (C,b,c) */
  int z0 = isneg(i0,ib)||isneg(i0,ic), z1 = isneg(i1,ib)||isneg(i1,ic);
  if(same(i0,ib)||same(i0,ic)||same(i1,ib)||same(i1,ic)){deg=1;return 0;} /* curves touch */
  LD d0=det4(C,b,c,q0), d1=det4(C,b,c,q1);
  if(z0&&z1){ /* arc [-b,-c] or [-c,-b] vs cone(C,b,c): disjoint (coefficients of points are <=0 on b,c) */
    if((isneg(i0,ib)&&isneg(i1,ic))||(isneg(i0,ic)&&isneg(i1,ib))) return 0; deg=1; return 0; }
  if(z0){ sgT(d1,TH); return 0; }   /* endpoint q0 = -b or -c lies on the hyperplane outside the closed triangle; short arc meets hyperplane only there */
  if(z1){ sgT(d0,TH); return 0; }
  int s0=sgT(d0,TH), s1=sgT(d1,TH); if(!s0||!s1) return 0;
  if(s0==s1) return 0;
  LD dn=det4(C,b,c,AUX); int sd=sgT(dn,TH); if(!sd) return 0;
  LD w0=fabsl(d1), w1=fabsl(d0);
  LD tht=TH*(w0+w1);
  int A=sd*sgT(w0*det4(q0,b,c,AUX)+w1*det4(q1,b,c,AUX),tht);
  int B=sd*sgT(w0*det4(C,q0,c,AUX)+w1*det4(C,q1,c,AUX),tht);
  int G=sd*sgT(w0*det4(C,b,q0,AUX)+w1*det4(C,b,q1,AUX),tht);
  if(!A||!B||!G) return 0;
  if(A>0&&B>0&&G>0) return s1;
  return 0;
}
/* K: n points (4 LD each, from double input), ids 2 longs each */
int lk(const double*K,const long*IK,int n,const double*L,const long*IL,int m,const double*cc,const double*aux,long nid,int*degout){
  NID=nid; deg=0; for(int i=0;i<4;i++){C[i]=cc[i];AUX[i]=aux[i];}
  LD *k=malloc(sizeof(LD)*4*n),*l=malloc(sizeof(LD)*4*m);
  for(int i=0;i<4*n;i++) k[i]=K[i]; for(int i=0;i<4*m;i++) l[i]=L[i];
  int tot=0;
  for(int i=0;i<n;i++){int i2=(i+1)%n;
    if(isneg(IK+2*i,IK+2*i2)||same(IK+2*i,IK+2*i2)) deg=1;
    for(int j=0;j<m;j++){int j2=(j+1)%m;
      if(isneg(IL+2*j,IL+2*j2)||same(IL+2*j,IL+2*j2)) deg=1;
      tot+=arc_tri(k+4*i,IK+2*i,k+4*i2,IK+2*i2,l+4*j,IL+2*j,l+4*j2,IL+2*j2);}}
  free(k);free(l); *degout=deg; return tot;
}
