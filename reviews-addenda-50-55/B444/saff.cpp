#include <bits/stdc++.h>
using namespace std; typedef array<double,4> V; mt19937_64 R;
double U(){return uniform_real_distribution<double>(0,1)(R);} double N(){return normal_distribution<double>()(R);}
double d3(const V&a,const V&b,const V&c,int i,int j,int k){return a[i]*(b[j]*c[k]-b[k]*c[j])-a[j]*(b[i]*c[k]-b[k]*c[i])+a[k]*(b[i]*c[j]-b[j]*c[i]);}
double det(const V&a,const V&b,const V&c,const V&d){return a[0]*d3(b,c,d,1,2,3)-a[1]*d3(b,c,d,0,2,3)+a[2]*d3(b,c,d,0,1,3)-a[3]*d3(b,c,d,0,1,2);}
int p,m,flat; vector<V>P; int A(int i){return i+m-1;} int B(int j){return p+m-1+j-1;} int C(int k){return 2*p+m-1+k-1;}
bool opp(double a,double b,double x,double y){return a*b>0&&x*y>0&&a*x<0;}
bool ee(int a,int b,int x,int y){ // planar ab edges in H (coords 0,1,2)
 const V&p1=P[a],&p2=P[b],&q1=P[x],&q2=P[y];
 double c1=d3(p2,q1,q2,0,1,2),c2=-d3(p1,q1,q2,0,1,2),c3=d3(p1,p2,q2,0,1,2),c4=-d3(p1,p2,q1,0,1,2); return opp(c1,c2,c3,c4);}
void dep(int*v,double*c){for(int i=0;i<5;i++){int w[4],n=0;for(int j=0;j<5;j++)if(j!=i)w[n++]=v[j];c[i]=(i%2?-1:1)*det(P[w[0]],P[w[1]],P[w[2]],P[w[3]]);}}
int et(int a,int b,int x,int y,int z){int v[5]={a,b,x,y,z};double c[5];dep(v,c);return opp(c[0],c[1],c[2],c[3])&&c[3]*c[4]>0;}
int cost(){int n=0;vector<array<int,3>>T;for(int j=1;j<=p;j++)for(int k=1;k<=m;k++)T.push_back({A(j-k),B(j),C(k)});
 for(size_t s=0;s<T.size();s++)for(size_t t=0;t<s;t++){auto&a=T[s],&b=T[t];int sh=-1;for(int i=0;i<3;i++)if(a[i]==b[i])sh=i;
  if(sh>=0){int q=(sh+1)%3,r=(sh+2)%3; if(flat&&sh==2)n+=ee(a[q],a[r],b[q],b[r]); else {int v[5]={a[sh],a[q],a[r],b[q],b[r]};double c[5];dep(v,c);n+=opp(c[1],c[2],c[3],c[4]);}}
  else {int x=0;if(flat)x+=ee(a[0],a[1],b[0],b[1]);for(int i=0;i<3;i++){if(flat&&i==0)continue;int q=(i+1)%3,r=(i+2)%3;// edge omitting... edges (q? )
     int e1=i==0?0:(i==1?1:0),e2=i==0?1:2; x+=et(a[e1],a[e2],b[0],b[1],b[2])+et(b[e1],b[e2],a[0],a[1],a[2]);}
   if(!flat)x+=0; n+=x;}}
 return n;}
int main(int c,char**v){p=atoi(v[1]);m=atoi(v[2]);flat=atoi(v[3]);double lim=atof(v[4]);R.seed(atoi(v[5]));int L=3*p+0; (void)L;int n=2*(p+m)-1+0; n=(p+m-1)+p+m;
 clock_t t0=clock();int best=1e9,runs=0;while((clock()-t0)/(double)CLOCKS_PER_SEC<lim){runs++;P.assign(n,V());
  for(int i=0;i<n;i++){for(double&x:P[i])x=N(); if(flat&&i<2*p+m-1)P[i][3]=0;P[i][0]=fabs(P[i][0])+0.02;}
  int cur=cost(),IT=60000;for(int it=0;it<IT&&cur;it++){double T=1.5*pow(0.1,(double)it/IT);int i=R()%n;V o=P[i];
   double s=pow(10,-2.5*U()+.3);for(int d=0;d<4;d++)P[i][d]+=s*N();if(flat&&i<2*p+m-1)P[i][3]=0;P[i][0]=fabs(P[i][0])+0.02;
   double nn=0;for(double x:P[i])nn+=x*x;for(double&x:P[i])x/=sqrt(nn);
   int w=cost();if(w<=cur||U()<exp((cur-w)/T))cur=w;else P[i]=o;}
  if(cur<best){best=cur;fprintf(stderr,"%dx%d flat=%d run %d best %d\n",p,m,flat,runs,best);}
  if(!cur){for(auto&x:P)printf("%.6f %.6f %.6f %.6f\n",x[0],x[1],x[2],x[3]);break;}}
 fprintf(stderr,"%dx%d flat=%d runs=%d best=%d\n",p,m,flat,runs,best);}
