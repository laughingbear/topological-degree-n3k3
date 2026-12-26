#include <bits/stdc++.h>
using namespace std; typedef long long ll; typedef pair<ll,ll> P;
mt19937_64 rng;double U(){return uniform_real_distribution<double>(0,1)(rng);}double Gs(){return normal_distribution<double>(0,1)(rng);}
int n,J;
bool ev(const vector<P>&p,vector<int>&o){o.assign(J,0);for(int a=0;a<n;a++)for(int b=a+1;b<n;b++){int l=0;ll x=p[a].first,y=p[a].second,u=p[b].first-x,w=p[b].second-y;for(int c=0;c<n;c++)if(c!=a&&c!=b){ll d=u*(p[c].second-y)-w*(p[c].first-x);if(!d)return false;l+=d>0;}o[min(l,n-2-l)]++;}return o[0]!=4;}
int main(int c,char**v){int V=atoi(v[1]);double T=atof(v[2]);rng.seed(atoi(v[3]));n=V-2;J=(n-2)/2+1;int m=(V-1)/2;vector<ll>t(J);for(int j=0;j<J;j++)t[j]=atoll(v[4+j]);
 clock_t t0=clock();const double R=1<<24;
 // hull sizes: 3s,5s with some 6 to reach t0
 while((clock()-t0)/(double)CLOCKS_PER_SEC<T){
 vector<int>h(m,5);int s=5*m;while(s<t[0]){h[rng()%m]++;s=accumulate(h.begin(),h.end(),0);}
 vector<vector<P>>X(m);vector<vector<int>>E(m);
 for(int i=0;i<m;i++)do{X[i].clear();for(int k=0;k<h[i];k++){double a=6.2831853*(k+.1*U())/h[i];X[i].push_back({(ll)(R*cos(a)),(ll)(R*sin(a))});}
   for(int k=0;k<n-h[i];k++){int e=k%h[i];double f=.1+.8*U();auto A=X[i][e],B=X[i][(e+1)%h[i]];double b=1-.4*4*f*(1-f)*U();X[i].push_back({(ll)((A.first*(1-f)+B.first*f)*b),(ll)((A.second*(1-f)+B.second*f)*b)});}}while(!ev(X[i],E[i])||E[i][0]!=h[i]);
 auto cost=[&](const vector<ll>&S){ll C=0,q=0;for(int j=0;j<J;j++){C+=S[j]-t[j];q+=llabs(C)+(j==0?2*llabs(C):0);}return q;};
 vector<ll>S(J,0);for(auto&e:E)for(int j=0;j<J;j++)S[j]+=e[j];ll co=cost(S);double temp=3;vector<int>o;
 for(long it=0;it<3000000&&(clock()-t0)/(double)CLOCKS_PER_SEC<T;it++){temp=max(.25,temp*.99998);int i=rng()%m;auto r=X[i];int k=rng()%n;double sc=R*pow(2.,-12*U());r[k].first+=(ll)(sc*Gs());r[k].second+=(ll)(sc*Gs());if(llabs(r[k].first)>(1<<26)||llabs(r[k].second)>(1<<26))continue;if(!ev(r,o))continue;auto S2=S;for(int j=0;j<J;j++)S2[j]+=o[j]-E[i][j];ll c2=cost(S2);if(c2<=co||U()<exp((co-c2)/temp)){co=c2;S=S2;X[i]=r;E[i]=o;}
  if(co==0){printf("[");for(int a=0;a<m;a++){printf("%s[",a?",":"");for(int b=0;b<n;b++)printf("%s[%lld,%lld]",b?",":"",X[a][b].first,X[a][b].second);printf("]");}puts("]");return 0;}}
 fprintf(stderr,"V=%d end cost %lld\n",V,co);}
 return 1;}
