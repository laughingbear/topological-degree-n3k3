// catalogue of n-point planar integer sets without hull 4; prints unique count vectors with coordinates
#include <bits/stdc++.h>
using namespace std; typedef long long ll; typedef pair<ll,ll> P;
mt19937_64 rng;double U(){return uniform_real_distribution<double>(0,1)(rng);}double Gs(){return normal_distribution<double>(0,1)(rng);}
int n,mode;
bool ev(const vector<P>&p,vector<ll>&out){static unsigned long long L[64][64];
 for(int a=0;a<n;a++)for(int b=0;b<n;b++)L[a][b]=0;
 for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)for(int c=0;c<n;c++)if(c!=a&&c!=b){ll d=(p[b].first-p[a].first)*(p[c].second-p[a].second)-(p[b].second-p[a].second)*(p[c].first-p[a].first);if(!d)return false;if(d>0)L[a][b]|=1ull<<c;else L[b][a]|=1ull<<c;}
 out.assign((n-2)/2+1,0);for(int a=0;a<n;a++)for(int b=a+1;b<n;b++){int l=__builtin_popcountll(L[a][b]);out[min(l,n-2-l)]++;}
 if(out[0]==4)return false;
 if(mode)for(int k=5;k<=7;k++){vector<ll>h(8,0);vector<int>c(k);iota(c.begin(),c.end(),0);
  while(1){unsigned long long S=0;for(int x:c)S|=1ull<<x;int hs=0;for(int i=0;i<k;i++)for(int j=0;j<k;j++)if(i!=j){unsigned long long R=S&~(1ull<<c[i])&~(1ull<<c[j]);if((R&~L[c[i]][c[j]])==0){hs++;break;}}
   h[hs]++;int i=k-1;while(i>=0&&c[i]==n-k+i)i--;if(i<0)break;c[i]++;for(int j=i+1;j<k;j++)c[j]=c[j-1]+1;}
  for(int i=3;i<=k;i++)out.push_back(h[i]);}
 return true;}
int main(int c,char**v){n=atoi(v[1]);mode=atoi(v[2]);double T=atof(v[3]);rng.seed(atoi(v[4]));set<vector<ll>>seen;clock_t t0=clock();
 const double R=1<<24;
 while((clock()-t0)/(double)CLOCKS_PER_SEC<T){
  int h=U()<.5?3:(U()<.6?5:(int)(5+U()*(n-4)));if(h==4)h=5; vector<pair<double,double>>q;
  vector<double>an;double ph=U()*6.28;for(int i=0;i<h;i++)an.push_back(ph+6.283185307*(i+.3*(U()-.5))/h);
  for(double a:an)q.push_back({cos(a),sin(a)});
  bool bal=U()<.6;double dep=pow(2.0,-6*U()),noise=U()<.5?0:pow(2.0,-3-10*U());int ne=1+rng()%h;int off=rng()%h;
  vector<int>cnt(h,0);for(int i=0;i<n-h;i++)cnt[bal?(i%ne+off)%h:(rng()%ne+off)%h]++;
  double cen=U();
  for(int e=0;e<h;e++){auto A=q[e],B=q[(e+1)%h];double d=U()<.7?dep:pow(2.0,-6*U());for(int i=0;i<cnt[e];i++){double t=(i+1.0+.2*Gs()*(U()<.3))/(cnt[e]+1);if(U()<.0)t=U();double b=1-d*4*t*(1-t);
    if(cen<.25)b=1-d*(1-fabs(2*t-1)); // spike
    double x=(A.first*(1-t)+B.first*t)*b,y=(A.second*(1-t)+B.second*t)*b;q.push_back({x+noise*Gs(),y+noise*Gs()});}}
  vector<P>p;for(auto&x:q)p.push_back({(ll)(R*x.first),(ll)(R*x.second)});
  vector<ll>o;if(!ev(p,o))continue;
  int inner=20;for(int k=0;k<=inner;k++){ if(seen.insert(o).second){for(ll x:o)printf("%lld ",x);printf("|");for(auto&x:p)printf(" %lld %lld",x.first,x.second);puts("");}
   auto r=p;vector<ll>o2;int i=rng()%n;double s=R*pow(2.0,-10*U());r[i].first+=(ll)(s*Gs());r[i].second+=(ll)(s*Gs());if(llabs(r[i].first)>(1<<26)||llabs(r[i].second)>(1<<26))continue;if(ev(r,o2)){p=r;o=o2;}}
 }}
