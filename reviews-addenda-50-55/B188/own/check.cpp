// B188, own program. Exact whole numbers (128 bit) for all geometry; averages compared with rational arithmetic in long double + exact __int128 where noted.
// corners: whole-number points in 4-space; every tetrahedron (4 corners) and each of its two sides: j = number of corners beyond.
#include <bits/stdc++.h>
using namespace std; typedef __int128 L; typedef long long ll;
mt19937_64 rng;
ll rnd(ll a,ll b){return a+(ll)(rng()%(unsigned long long)(b-a+1));}
int sg(L x){return (x>0)-(x<0);}
L det3(const ll*a,const ll*b,const ll*c){return (L)a[0]*((L)b[1]*c[2]-(L)b[2]*c[1])-(L)a[1]*((L)b[0]*c[2]-(L)b[2]*c[0])+(L)a[2]*((L)b[0]*c[1]-(L)b[1]*c[0]);}
L det4(const ll*a,const ll*b,const ll*c,const ll*d){L r=0;const ll*R[4]={a,b,c,d};for(int k=0;k<4;k++){ll m[3][3];for(int i=1;i<4;i++){int q=0;for(int j=0;j<4;j++)if(j!=k)m[i-1][q++]=R[i][j];}L t=det3(m[0],m[1],m[2])*R[0][k];r+=(k&1)?-t:t;}return r;}
typedef array<ll,4> P4;
int V; vector<P4> X,C;
struct T{int c[4];int j;int beyond;int o;}; // o = orientation sign so that order c, times o, is the outward orientation of that side
vector<T> all; // all with j stored (every level)
int orient(int a,int b,int c,int d,int e){ll m[4][4];int id[4]={b,c,d,e};for(int i=0;i<4;i++)for(int k=0;k<4;k++)m[i][k]=X[id[i]][k]-X[a][k];return sg(det4(m[0],m[1],m[2],m[3]));}
bool build(){all.clear();for(int a=0;a<V;a++)for(int b=a+1;b<V;b++)for(int c=b+1;c<V;c++)for(int d=c+1;d<V;d++){int np=0,nn=0,lp=-1,ln=-1;for(int e=0;e<V;e++)if(e!=a&&e!=b&&e!=c&&e!=d){int s=orient(a,b,c,d,e);if(!s)return false;if(s>0){np++;lp=e;}else{nn++;ln=e;}}
  all.push_back({{a,b,c,d},np,lp,1});   // rest on negative side, np beyond (positive)
  all.push_back({{a,b,c,d},nn,ln,-1});}
 vector<char> on(V,0);for(auto&t:all)if(t.j==0)for(int k:t.c)on[k]=1;for(int v=0;v<V;v++)if(!on[v])return false;return true;}
struct Val{int s;int neg;}; // sign of tetra (own side), number of negative coefficients of u
int vecs[4];
bool coefs(const T&t,const P4&u,int&s,int&neg,int*cs=0){const ll*c[4];for(int i=0;i<4;i++)c[i]=C[t.c[i]].data();int D=sg(det4(c[0],c[1],c[2],c[3]));if(!D)return false;s=D*t.o;neg=0;for(int i=0;i<4;i++){const ll*e[4]={c[0],c[1],c[2],c[3]};e[i]=u.data();int q=sg(det4(e[0],e[1],e[2],e[3]))*D;if(cs)cs[i]=q;if(q==0)return false;neg+=q<0;}return true;}
long nrule=0,nviol=0,ntests=0,npairs=0; double winmax=-1e9,worstA=-1e9,worstS=-1e9,bestB=-1e9;
struct Res{ll d,A1,p,q,F,E,M,I,Sdef,B,H2,D2,LA,RA;ll n[5][2];double thB;bool ok;ll dm;};
#define CHK(x,msg) do{ntests++;if(!(x)){nviol++;printf("VIOLATION %s V=%d\n",msg,V);}}while(0)
bool analyse(Res&r,int nu,bool levels,bool full){ memset(&r,0,sizeof r);
 ll A1first=0;ll H2first=0;
 vector<vector<L>>bin;
 // links: edges
 vector<vector<char>> e(V,vector<char>(V,0));
 vector<ll> hole(V,0);vector<ll> m(V,0);
 for(auto&t:all){if(t.j==0){r.F++;for(int i=0;i<4;i++)for(int k=0;k<4;k++)if(i!=k)e[t.c[i]][t.c[k]]=1;}else if(t.j==1)hole[t.beyond]++;}
 for(int a=0;a<V;a++)for(int b=0;b<V;b++)m[a]+=e[a][b];for(auto x:m)r.E+=x;r.E/=2;CHK(r.F==r.E-V,"F=E-V");
 r.M=(ll)V*(V-1)/2-r.E;for(int v=0;v<V;v++){r.I+=hole[v]-(m[v]-3);}
 for(int iu=0;iu<nu;iu++){P4 u;for(auto&x:u)x=rnd(-1000000,1000000);
  ll A[5]={0},p=0,q=0,evenodd=0,H2=0,Sdef=0,B=0,Sg=0,Sc=0;ll n[5][2];memset(n,0,sizeof n);
  vector<ll> zin(V,0),dA(V,0),wv(V,0),hv(V,0),dd(V,0),gv(V,0),d5(V,0);
  map<array<int,3>,int> dummy;
  for(auto&t:all)if(t.j<=1){int s,neg;if(!coefs(t,u,s,neg))return false;
   int term=(s>0&&(neg&1))||(s<0&&!(neg&1)); // twice the D-term
   if(t.j==0){A[neg]+=s;if(s>0)p++;else q++;evenodd+=term; for(int i=0;i<4;i++){dA[t.c[i]]+=(neg==1)*s;dd[t.c[i]]+=(neg==0)*s;}
     int cs[4],s2,n2;coefs(t,u,s2,n2,cs);for(int i=0;i<4;i++){bool g=true;for(int k=0;k<4;k++)if(k!=i&&cs[k]<0)g=false;if(g)wv[t.c[i]]+=s;}}
   else{int v=t.beyond;H2+=term;dA[v]-=(neg==1)*s;dd[v]-=(neg==0)*s;
     // five signs: relation among C_v,C_T. lambda_v = -s. sign lambda_i = -s * sign of (-coefficient of C_i in C_v)... = s*sgn(coef)
     // relation: C_v - sum c_i C_i = 0, mu_v=1, mu_i=-c_i; lambda proportional to mu, lambda_v=-s  => lambda_i = -s*(-sgn c_i)= s*sgn c_i
     int cs[4],s2,n2;P4 cv=C[v];if(!coefs(t,cv,s2,n2,cs))return false;int lv=-s,a=0;for(int i=0;i<4;i++)a+=(s*cs[i]>0);
     int pos=a+(lv>0);int g=pos>=4?1:pos<=1?-1:0;int c=a==4?1:a==0?-1:0;n[a][lv>0]++;if((a==4&&lv>0)||(a==1&&lv<0)){bool holds=(a==4)?(n2&1):!(n2&1);CHK(!holds,"parity at z=v fails for every rule pair");nrule++;}for(int i=0;i<4;i++)zin[t.c[i]]++;Sdef+=a-1-3*c;B+=(pos%2==0);Sg+=g;Sc+=c;hv[v]+=c;gv[v]+=g;d5[v]+=pos==5?1:pos==0?-1:0;npairs++;}
  }
  CHK(A[0]==A[4],"A0=A4");CHK(A[1]==A[3],"A1=A3");if(iu==0){r.d=A[0];r.A1=A[1];r.p=p;r.q=q;r.Sdef=Sdef;r.B=B;r.H2=H2;r.D2=evenodd;memcpy(r.n,n,sizeof n);}
  CHK(A[0]==r.d,"d indep");CHK(A[1]==r.A1,"A1 indep of direction");
  for(int v=0;v<V;v++){CHK(wv[v]==hv[v],"w_v=sum c");if(V>=6){CHK(dA[v]==gv[v],"T2/T3 A1 diff = sum g");CHK(dd[v]==d5[v],"d diff");}}
  CHK(Sc==4*A[0]+A[1],"T1 sum w");if(V>=7)for(int z=0;z<V;z++)if(m[z]==V-1)CHK(zin[z]==4*V-16,"z in T: 4V-16 pairs when all edges at z present");
  CHK(evenodd==2*A[1]+q,"D=A1+q/2, term by term");
  if(V>=6){CHK(H2==-2*Sg+(n[0][1]+n[1][1]+n[2][1]+n[3][1]+n[4][1])+8*A[1],"step2 hole total");
  CHK(12*A[0]*2==8*r.F+2*r.I-2*V-5*q-3*evenodd-2*Sdef,"12d identity");
  CHK(H2+B==4*evenodd+r.I-V,"NEW identity 2H+#even = 8D+I-V");
  ll LA=8*A[0]+2*A[1]-Sg,RA=2*r.E-3*V+r.I;r.LA=LA;r.RA=RA;CHK(LA<=RA,"Theorem A");CHK(2*llabs(A[1])<=r.F,"2|A1|<=F");if(V>=7)CHK(r.I<=3*r.M,"I<=3M");
  // rule: exceptions
  ll exc=0;for(int a=0;a<5;a++)for(int l=0;l<2;l++)if(!((a==4&&l==1)||(a==1&&l==0)))exc+=n[a][l];CHK(exc<=4*evenodd+r.I-V+Sdef,"rule exceptions <= 8D+I-V+def");}
 }
 if(!levels)return true;
 // averages for each size s through levels: average of a sum over side-tetrahedra = Sum_j N_j * C(V-4-j,s-4)/C(V,s)
 P4 u;for(auto&x:u)x=rnd(-1000000,1000000);vector<ll> F(V,0),dj(V,0),aj(V,0);for(auto&t:all){int s,neg;if(!coefs(t,u,s,neg))return false;F[t.j]++;if(neg==0)dj[t.j]+=s;if(neg==1)aj[t.j]+=s;}
 // exact fractions with common denominator C(V,s): use long double for large V, __int128 for V<=30
 vector<long double> d(V+1),a(V+1),ms(V+1);
 bool ex=V<=26;vector<vector<L>> b(V+1,vector<L>(V+1,0));for(int i=0;i<=V&&V<=100;i++){b[i][0]=1;for(int k=1;k<=i;k++)b[i][k]=b[i-1][k-1]+(k<=i-1?b[i-1][k]:0);}
 vector<L> nd(V+1),na(V+1),nm(V+1);
 for(int s=5;s<=V;s++){L sd=0,sa=0,sf=0;for(int j=0;j<=V-4;j++)if(V-4-j>=s-4){L w=b[V-4-j][s-4];sd+=w*dj[j];sa+=w*aj[j];sf+=w*F[j];}
  L tot=b[V][s];nd[s]=sd;na[s]=sa;nm[s]=(L)(s*(s-1)/2-s)*tot-sf;d[s]=(long double)sd/tot;a[s]=(long double)sa/tot;ms[s]=(long double)nm[s]/tot;}
 r.thB=0;for(int s=6;s<=V;s++){ // multiply inequality by C(V,s)*(V-s+1); C(V,s-1)=C(V,s)*s/(V-s+1)
  // x_{s-1}=n_{s-1}/C(V,s-1)= n_{s-1}(V-s+1)/(s C(V,s)); multiply everything by C(V,s)
  L lhs=8*nd[s]+(2-s)*na[s]+(L)(V-s+1)*na[s-1];L rhs=(L)(s*(s-1)-3*s)*b[V][s]+(L)(s-4)*nm[s]-(L)(V-s+1)*nm[s-1];
  CHK(lhs<=rhs,"averaged inequality");worstS=max(worstS,(double)((long double)lhs/rhs));
  r.thB+=(d[s]/(s*(s-1.0L))-0.125L)/(s-2);
  CHK(8*r.thB<=(a[V]/(V*(V-1.0L))+ms[V]/(V*(V-1.0L))-a[5]/20-ms[5]/20)+1e-12||s<V,"telescoped sum");}
 {long double run=0;for(int e=6;e<=V;e++){run=0;for(int s=e;s>=6;s--){run+=(d[s]/(s*(s-1.0L))-0.125L)/(s-2);CHK(run<=0.09375L,"Theorem B in every window, 3/32");winmax=max(winmax,(double)run);}}}
 CHK(r.thB<=0.125,"Theorem B");CHK(r.thB<=3.0/32,"Theorem B with 3/32");bestB=max(bestB,r.thB);
 if(full){printf(" s: d_s/(s(s-1)):");for(int s=5;s<=V;s++)printf(" %d:%.4Lf",s,d[s]/(s*(s-1.0L)));puts("");}
 return true;}
bool shape(int kind){X.assign(V,{});if(kind==0){for(auto&p:X)for(auto&x:p)x=rnd(-60,60);}
 else if(kind==1){for(auto&p:X){double g[4],n=0;normal_distribution<double>N;for(auto&y:g){y=N(rng);n+=y*y;}for(int i=0;i<4;i++)p[i]=llround(g[i]/sqrt(n)*100000);}}
 else if(kind==2){for(int i=0;i<V;i++){ll t=i-V/2;X[i]={t,t*t,t*t*t,t*t*t*t};}}
 else if(kind==3){for(int i=0;i<V;i++){double w=2*M_PI*(i+.013*i*i/V)/V;X[i]={llround(1e6*cos(w)),llround(1e6*sin(w)),llround(1e6*cos(2*w)),llround(1e6*sin(2*w))};}}
 else if(kind==4){ // stacked-like / many missing edges: product of two circles
   for(int i=0;i<V;i++){double w=rnd(0,1000000)*2*M_PI/1e6,z=rnd(0,1000000)*2*M_PI/1e6;double al=(rng()%3)*0.7+.1;X[i]={llround(1e5*cos(al)*cos(w)),llround(1e5*cos(al)*sin(w)),llround(1e5*sin(al)*cos(z)),llround(1e5*sin(al)*sin(z))};}}
 return build();}
void vect(int kind0){int kind=kind0%10;C.assign(V,{});if(kind==0)for(auto&c:C)for(auto&x:c)x=rnd(-1000000,1000000);
 else if(kind==1)for(int i=0;i<V;i++){double t=(2.0*i-V+1)/V;int s=i&1?-1:1;double q=1;for(int k=0;k<4;k++){C[i][k]=s*llround(1e6*q)+rnd(-2,2);q*=t;}}
 else if(kind==2)for(int i=0;i<V;i++){for(int k=0;k<4;k++)C[i][k]=X[i][k]*(i&1?-1:1)+rnd(-2,2);}
 else if(kind==3){double w0=2*M_PI/V;int k=V/2;for(int i=0;i<V;i++){double w=w0*i;C[i]={llround(1e6*cos(k*w))+rnd(-3,3),llround(1e6*sin(k*w))+rnd(-3,3),llround(1e6*cos((k-1)*w))+rnd(-3,3),llround(1e6*sin((k-1)*w))+rnd(-3,3)};}}
 if(kind0>=10)for(auto&c:C)c[3]=-c[3]; }
void show(const char*w,Res&r){printf("%s V=%d d=%lld d/V2=%.4f A1=%lld q=%lld M=%lld I=%lld  A: %lld<=%lld  def=%lld even=%lld 2H=%lld 2D=%lld sumB=%.4f | a,lv:",w,V,r.d,r.d/(double)(V*V),r.A1,r.q,r.M,r.I,r.LA,r.RA,r.Sdef,r.B,r.H2,r.D2,r.thB);for(int a=0;a<5;a++)printf(" %lld/%lld",r.n[a][0],r.n[a][1]);puts("");}
int main(int c,char**v){string mode=v[1];rng.seed(atoi(v[2]));int A=atoi(v[3]),B=atoi(v[4]),N=atoi(v[5]);
 if(mode=="random"){for(V=A;V<=B;V++){ll sh=0,mp=0,miss=0;ll md=0;double mr=-9,mb=-9;while(sh<N){int k=rng()%5;if(k==0&&V>11)k=1;if(k==2)k=(rng()%4)?1:2;if(!shape(k))continue;sh++;Res r;bool any=false;for(int i=0;i<12;i++){vect(rng()%4+10*(rng()%2));if(!analyse(r,2,true,false))continue;mp++;any=r.M>0;md=max(md,(ll)llabs(r.d));mr=max(mr,r.LA/(double)r.RA);mb=max(mb,r.thB);}miss+=any;}
  printf("V=%d shapes %lld (missing edges %lld) maps %lld max|d| %lld max ratio Thm A %.4f max sum Thm B %.4f violations %ld\n",V,sh,miss,mp,md,mr,mb,nviol);fflush(stdout);}}
 if(mode=="special"){for(V=A;V<=B;V+=N)for(int k=2;k<=3;k++)for(int q:{1,2,3,11,12,13}){if(!shape(k))continue;vect(q);Res r;if(!analyse(r,2,true,q!=0&&V==B)){puts("degenerate");continue;}char w[50];sprintf(w,"shape%d map%d",k,q);show(w,r);}}
 if(mode=="climb"){ // hill climbing: N steps; objective 0: d, 1: gap of Thm A, 2: Theorem B sum
  int obj=atoi(v[6]);for(V=A;V<=B;V++){for(int k=1;k<=3;k++){while(!shape(k));Res r,s;vect(k==1?0:(rng()%2)*10+1+rng()%3);if(!analyse(r,1,true,false)){k--;continue;}auto f=[&](Res&z){return obj==0?z.d+0.001*z.thB:obj==1?-(double)(z.RA-z.LA)+0.01*z.d:z.thB;};
   for(int i=0;i<N;i++){auto Cs=C;auto Xs=X;auto As=all;int w=rng()%V;bool mv=k==1&&rng()%4==0;if(mv){auto save=X[w];double g[4],n=0;normal_distribution<double>G;for(auto&y:g){y=G(rng);n+=y*y;}for(int l=0;l<4;l++)X[w][l]=llround(g[l]/sqrt(n)*100000);if(!build()){X=Xs;all=As;continue;}}
     else if(rng()%3==0){for(auto&x:C[w])x=rnd(-1000000,1000000);}else if(rng()%4==0){for(auto&x:C[w])x=-x;}else for(auto&x:C[w])x+=rnd(-300000,300000);
     bool g=true;for(auto x:C[w])if(llabs(x)>3000000)g=false;if(!g||!analyse(s,1,true,false)||f(s)<f(r)){C=Cs;if(mv){X=Xs;all=As;}}else r=s;}
   char nm[40];sprintf(nm,"climb obj%d shape%d",obj,k);show(nm,r);fflush(stdout);}}}
 printf("tests %ld pairs %ld violations %ld; largest ratio averaged inequality %.4f; largest Theorem-B sum %.4f; largest over windows %.4f\n",ntests,npairs,nviol,worstS,bestB,winmax);}
