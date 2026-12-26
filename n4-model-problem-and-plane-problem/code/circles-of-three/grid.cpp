// crossing-free grids: hubs t_h, points p_j (P cone, x-order: j larger = farther from Q), q_k (k larger = farther from P)
// member (j,k) at hub: mode 0 (alpha): h=k-j ; mode 1 (beta): h=j-k. hill climb on number of crossing pairs / margin
#include <bits/stdc++.h>
using namespace std; typedef double D;
mt19937_64 R; D U(){return uniform_real_distribution<D>(0,1)(R);} D G(){return normal_distribution<D>(0,1)(R);}
struct V{D x,y;};
// margin LP: maximize e s.t. normalized constraints. use angular/time param: scan small LP by vertex enumeration in (wx,wy,tau)
// constraints a.(w,tau) >= c. scaled to unit normals after scaling w by unit s, tau by t.
D feas(V p1,V q1,D t1,V p2,V q2,D t2,bool sp,bool sq,bool st){
  // variables w (2), tau.  scaled so that geometric mean time=1
  D T=sqrt(t1*t2); p1.x*=T;p1.y*=T;p2.x*=T;p2.y*=T; // w'=w/T, tau'=tau/T -> w'.(T p)=1, w'.q=tau'
  D a=t1/T,b=t2/T;
  D N[6][4]={{p1.x,p1.y,0,1},{-p2.x,-p2.y,0,-1},{-q1.x,-q1.y,1,0},{q2.x,q2.y,-1,0},{0,0,1,a},{0,0,-1,-b}};
  bool eq[6]={0,0,0,0,0,0};
  // interior feasible iff exists point; enumerate vertices of closed polyhedron, then need nonempty interior: average of feasible vertices strict check w/ rel tol
  for(int i=0;i<6;i++){D s=fabs(N[i][0])+fabs(N[i][1])+fabs(N[i][2]);for(int k=0;k<4;k++)N[i][k]/=s;}
  D best=-1e9; D sx=0,sy=0,sz=0;int cnt=0;
  int tight0= sp?0:-1, tight1= sq?2:-1; // shared corners -> equality p1=p2, q1=q2 
  for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)for(int k=j+1;k<6;k++){
    if(sp && !(i==0||j==0||k==0)) continue; if(sq && !(i==2||j==2||k==2)) continue;
    D*A=N[i],*B=N[j],*C=N[k];
    D d=A[0]*(B[1]*C[2]-B[2]*C[1])-A[1]*(B[0]*C[2]-B[2]*C[0])+A[2]*(B[0]*C[1]-B[1]*C[0]);
    if(fabs(d)<1e-14) continue;
    D x=(A[3]*(B[1]*C[2]-B[2]*C[1])-A[1]*(B[3]*C[2]-B[2]*C[3])+A[2]*(B[3]*C[1]-B[1]*C[3]))/d;
    D y=(A[0]*(B[3]*C[2]-B[2]*C[3])-A[3]*(B[0]*C[2]-B[2]*C[0])+A[2]*(B[0]*C[3]-B[3]*C[0]))/d;
    D z=(A[0]*(B[1]*C[3]-B[3]*C[1])-A[1]*(B[0]*C[3]-B[3]*C[0])+A[3]*(B[0]*C[1]-B[1]*C[0]))/d;
    D m=1e18; for(int l=0;l<6;l++){ D s=fabs(N[l][0]*x)+fabs(N[l][1]*y)+fabs(N[l][2]*z)+fabs(N[l][3]); D v=(N[l][0]*x+N[l][1]*y+N[l][2]*z-N[l][3])/s; m=min(m,v);}
    best=max(best,m);
    if(m>-1e-10){sx+=x;sy+=y;sz+=z;cnt++;}
  }
  if(!cnt) return best; // negative
  sx/=cnt;sy/=cnt;sz/=cnt; D m=1e18;
  for(int l=0;l<6;l++){ if(sp&&l<2)continue; if(sq&&(l==2||l==3))continue; if(st&&l>=4)continue;
    D s=fabs(N[l][0]*sx)+fabs(N[l][1]*sy)+fabs(N[l][2]*sz)+fabs(N[l][3]); m=min(m,(N[l][0]*sx+N[l][1]*sy+N[l][2]*sz-N[l][3])/s);}
  return m;
}
int J,K,mode;
struct Conf{vector<D> bl,be,cl,ga,tl;}; // logs
struct M{int h,j,k;}; vector<M> mem;
D pairm(const M&a,const M&b,const Conf&c){
  auto P=[&](int j){D b_=exp(c.bl[j]),be=exp(c.be[j]);return V{-be/b_,1/b_};};
  auto Q=[&](int k){D c_=exp(c.cl[k]),g=exp(c.ga[k]);return V{g/c_,1/c_};};
  M x=a,y=b; if(x.h>y.h) swap(x,y);
  D m=feas(P(x.j),Q(x.k),exp(c.tl[x.h]),P(y.j),Q(y.k),exp(c.tl[y.h]),x.j==y.j,x.k==y.k,x.h==y.h);
  if(x.h==y.h) m=max(m,feas(P(y.j),Q(y.k),exp(c.tl[x.h]),P(x.j),Q(x.k),exp(c.tl[y.h]),0,0,1));
  return m;}
D cost(const Conf&c,int&bad){D s=0;bad=0;for(size_t a=0;a<mem.size();a++)for(size_t b=a+1;b<mem.size();b++){D m=pairm(mem[a],mem[b],c);if(m<=1e-9){bad++;s+=1+min(1.0,sqrt(max(0.0,-m)));}}return s;}
int main(int c,char**v){J=atoi(v[1]);K=atoi(v[2]);mode=atoi(v[3]);D sec=atof(v[4]);R.seed(atoi(v[5]));D S=atof(v[6]);
 int H=J+K-1;for(int j=0;j<J;j++)for(int k=0;k<K;k++)mem.push_back({mode==0?k-j+J-1:j-k+K-1,j,k});
 int gb=999;clock_t t0=clock();int rs=0;
 while((clock()-t0)/(D)CLOCKS_PER_SEC<sec&&gb>0){rs++;
  Conf x;D s=S*(0.2+U());x.bl.resize(J);x.be.resize(J);x.cl.resize(K);x.ga.resize(K);x.tl.resize(H);
  for(auto&y:x.bl)y=s*G();for(auto&y:x.cl)y=s*G();for(auto&y:x.be)y=s*G()*0.7;for(auto&y:x.ga)y=s*G()*.7;for(auto&y:x.tl)y=s*G();
  auto fix=[&](Conf&x){sort(x.be.begin(),x.be.end());sort(x.ga.begin(),x.ga.end());sort(x.tl.begin(),x.tl.end());};fix(x);
  int bad;D cx=cost(x,bad);D Tm=0.6;int it=0,IT=atoi(v[7]);
  for(it=0;it<IT&&bad>0;it++){Tm=0.6*pow(0.02,it/(D)IT);Conf y=x;int n=1+(U()<.3);while(n--){int w=R()%5;auto&z=w==0?y.bl:w==1?y.be:w==2?y.cl:w==3?y.ga:y.tl;z[R()%z.size()]+=s*G()*pow(10,-2.5*U());}
   fix(y);int b2;D cy=cost(y,b2);if(cy<cx||U()<exp((cx-cy)/Tm)){x=y;cx=cy;bad=b2;}}
  if(bad<gb){gb=bad;printf("bad %d restart %d t %.0f s=%.2f\n",bad,rs,(clock()-t0)/(D)CLOCKS_PER_SEC,s);fflush(stdout);
   if(bad==0){auto pr=[&](const char*n,vector<D>&z){printf("%s",n);for(D q:z)printf(" %.6f",q);puts("");};pr("logb",x.bl);pr("logbeta",x.be);pr("logc",x.cl);pr("loggam",x.ga);pr("logt",x.tl);}}
 }
 printf("J%d K%d mode%d best bad %d of members %zu restarts %d\n",J,K,mode,gb,mem.size(),rs);}
