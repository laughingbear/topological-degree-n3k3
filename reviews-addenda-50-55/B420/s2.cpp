#include <bits/stdc++.h>
using namespace std; typedef double D; mt19937_64 g;
int n; D P[8][3],Q[8][3],T[8],H[8];
D U(){return (g()>>11)*0x1p-53;} D N(){return sqrt(-2*log(U()+1e-300))*cos(6.283185307*U());}
int E[600][3],m;
void enumr(){ m=0; for(int i=0;i<n;i++)for(int j=0;j<n;j++)for(int x=0;x<n;x++){
  D a=P[i][0]+T[x]*Q[j][0],b=P[i][1]+T[x]*Q[j][1],c=P[i][2]+T[x]*Q[j][2]-H[x],s=a*a+b*b; if(s<1e-12)continue;
  D x0=-a*c/s,y0=-b*c/s,dx=-b/sqrt(s),dy=a/sqrt(s),lo=-1e9,hi=1e9; bool ok=1;
  auto f=[&](D A,D B,D C){D k=A*dx+B*dy,v=A*x0+B*y0+C; if(fabs(k)<1e-12){if(v<=1e-9)ok=0;} else if(k>0)lo=max(lo,-v/k); else hi=min(hi,-v/k); if(hi-lo<1e-6)ok=0;};
  for(int k=0;k<n&&ok;k++){ if(k!=i)f(P[k][0]-P[i][0],P[k][1]-P[i][1],P[k][2]-P[i][2]); if(ok&&k!=j)f(Q[k][0]-Q[j][0],Q[k][1]-Q[j][1],Q[k][2]-Q[j][2]);
   if(ok&&k!=x)f(-(P[i][0]+T[k]*Q[j][0]),-(P[i][1]+T[k]*Q[j][1]),-(P[i][2]+T[k]*Q[j][2]-H[k]));}
  if(ok){E[m][0]=i;E[m][1]=j;E[m][2]=x;m++;} } }
int pack(){ int best=0; static int o[600]; for(int r=0;r<12;r++){ bool A[8][8]={},B[8][8]={},C[8][8]={}; for(int i=0;i<m;i++)o[i]=i; shuffle(o,o+m,g); int c=0;
  for(int z=0;z<m;z++){int*e=E[o[z]]; if(A[e[0]][e[1]]||B[e[0]][e[2]]||C[e[1]][e[2]])continue; A[e[0]][e[1]]=B[e[0]][e[2]]=C[e[1]][e[2]]=1;c++;} best=max(best,c);} return best;}
int main(int c,char**v){ n=atoi(v[1]); g.seed(atoi(v[2])); D lim=atof(v[3]); int goal=atoi(v[4]); int gb=0; auto t0=chrono::steady_clock::now(); auto el=[&]{return chrono::duration<D>(chrono::steady_clock::now()-t0).count();};
 while(el()<lim&&gb<goal){ for(int i=0;i<n;i++){for(int k=0;k<3;k++)P[i][k]=N(),Q[i][k]=N(); T[i]=exp(N());H[i]=N();}
  auto sc=[&]{enumr();return pack()+0.02*m;}; D cur=sc();
  for(int it=0;it<120000&&gb<goal;it++){ D temp=0.25*(1-it/120000.)+0.01; int w=g()%4,i=g()%n; D sv[3]; D s=pow(10,-3.5*U()); D*A=w==0?P[i]:w==1?Q[i]:0;
   if(A){memcpy(sv,A,24); for(int k=0;k<3;k++)A[k]+=s*N();} else {sv[0]=T[i];sv[1]=H[i];T[i]*=exp(s*N());H[i]+=s*N();}
   D nw=sc(); int pk=(int)floor(nw-0.02*m+0.5);
   if(pk>gb){gb=pk; printf("BEST %d",gb); for(int a=0;a<n;a++)printf(" %.12g %.12g %.12g",P[a][0],P[a][1],P[a][2]); for(int a=0;a<n;a++)printf(" %.12g %.12g %.12g",Q[a][0],Q[a][1],Q[a][2]); for(int a=0;a<n;a++)printf(" %.12g %.12g",T[a],H[a]); puts("");fflush(stdout);}
   if(nw>=cur||U()<exp((nw-cur)/temp))cur=nw; else {if(A)memcpy(A,sv,24); else {T[i]=sv[0];H[i]=sv[1];}} } } }
