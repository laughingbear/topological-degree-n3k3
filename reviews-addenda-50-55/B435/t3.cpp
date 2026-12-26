// own exact tests for P742
#include <bits/stdc++.h>
using namespace std; typedef __int128 L; typedef long long ll; mt19937_64 R;
int V; int id5[1<<16>>16]; 
int bin[40][8];
int rk(const int*a,int m){int r=0;for(int i=0;i<m;i++)r+=bin[a[i]][i+1];return r;} // sorted ascending
vector<signed char> chi; // 5-subsets
int sortsgn(int*a,int m){int s=1;for(int i=0;i<m;i++)for(int j=i+1;j<m;j++){if(a[i]==a[j])return 0;if(a[i]>a[j]){swap(a[i],a[j]);s=-s;}}return s;}
int X5(int a,int b,int c,int d,int e){int t[5]={a,b,c,d,e};int s=sortsgn(t,5);return s?s*chi[rk(t,5)]:0;}
L det(vector<vector<L>> m){int n=m.size();L p=1;int s=1;for(int k=0;k<n-1;k++){if(m[k][k]==0){int i=k+1;while(i<n&&m[i][k]==0)i++;if(i==n)return 0;swap(m[i],m[k]);s=-s;}
 for(int i=k+1;i<n;i++)for(int j=k+1;j<n;j++)m[i][j]=(m[i][j]*m[k][k]-m[i][k]*m[k][j])/p;p=m[k][k];}return s*m[n-1][n-1];}
int sg(L x){return x>0?1:x<0?-1:0;}
struct T4{int v[4];unsigned pos,neg,m;int r;};
vector<T4> Q;
bool build(){Q.clear();Q.resize(bin[V][4]);for(int d=0;d<V;d++)for(int c=0;c<d;c++)for(int b=0;b<c;b++)for(int a=0;a<b;a++){T4 t;t.v[0]=a;t.v[1]=b;t.v[2]=c;t.v[3]=d;t.r=rk(t.v,4);t.m=1u<<a|1u<<b|1u<<c|1u<<d;t.pos=t.neg=0;for(int e=0;e<V;e++)if(!(t.m>>e&1)){int s=X5(a,b,c,d,e);if(!s)return 0;(s>0?t.pos:t.neg)|=1u<<e;}Q[t.r]=t;}
 return 1;}
unsigned cornersOf(unsigned X){unsigned c=0;for(auto&t:Q)if((t.m&X)==t.m&&(!(t.pos&X)||!(t.neg&X)))c|=t.m;return c;}
bool fromPts(vector<vector<ll>>&P){chi.assign(bin[V][5],0);for(int e=0;e<V;e++)for(int d=0;d<e;d++)for(int c=0;c<d;c++)for(int b=0;b<c;b++)for(int a=0;a<b;a++){int t[5]={a,b,c,d,e};vector<vector<L>>m;for(int i:t){vector<L>r={1};for(ll x:P[i])r.push_back(x);m.push_back(r);}int s=sg(det(m));if(!s)return 0;chi[rk(t,5)]=s;}return 1;}
vector<int> par;
int facets(unsigned X){int f=0;for(auto&t:Q)if((t.m&X)==t.m&&(!(t.pos&X)||!(t.neg&X)))f++;return f;}
// lexicographic growth; returns with V corners
void grow(int n,int tries){V=5;par.assign(5,-1);chi.assign(1,1);while(V<n){int V0=V;auto c0=chi;vector<signed char>best;int bf=-1,bp=-1;for(int tr=0;tr<tries||bf<0;tr++){int A[5],S[5];vector<int>p(V0);iota(p.begin(),p.end(),0);shuffle(p.begin(),p.end(),R);for(int i=0;i<5;i++)A[i]=p[i],S[i]=(i==0||R()%2)?1:-1;
   V=V0;chi=c0;vector<signed char>nw(bin[V0+1][5]);copy(c0.begin(),c0.end(),nw.begin());
   for(int d=0;d<V0;d++)for(int c=0;c<d;c++)for(int b=0;b<c;b++)for(int a=0;a<b;a++){int s=0;for(int i=0;i<5&&!s;i++)s=S[i]*X5(a,b,c,d,A[i]);int t[5]={a,b,c,d,V0};nw[rk(t,5)]=s;}
   chi=nw;V=V0+1;if(!build())abort();if(cornersOf((1u<<V)-1)!=(1u<<V)-1)continue;int f=facets((1u<<V)-1);if(f>bf){bf=f;best=nw;bp=A[0];}}
  chi=best;V=V0+1;par.push_back(bp);}build();}

map<string,ll> cnt; double worst=0,minD=9;
bool isF(const T4&t,unsigned X){return (t.m&X)==t.m&&(!(t.pos&X)||!(t.neg&X));}
int main(int ac,char**av){R.seed(atoi(av[1]));int N0=atoi(av[2]);for(int i=0;i<40;i++){bin[i][0]=1;for(int j=1;j<8;j++)bin[i][j]=i?bin[i-1][j-1]+bin[i-1][j]:0;}
for(int it=0;it<N0;it++){grow(9+R()%10,it%3==0?1:it%3==1?6:40);unsigned A=(1u<<V)-1;cnt["shapes"]++;
 vector<T4>F;for(auto&t:Q)if(isF(t,A))F.push_back(t);int f=F.size();
 vector<vector<int>>dg(V,vector<int>(V,0));for(auto&t:F)for(int a:t.v)for(int b:t.v)dg[a][b]++;int D=0;for(int a=0;a<V;a++)for(int b=0;b<a;b++)D=max(D,dg[a][b]);
 bool nb=f==V*(V-3)/2;if(nb){cnt["all edges"]++;if(dg[V-1][par[V-1]]!=V-2)cnt["BAD last edge V-2"]++;if(D!=V-2)cnt["BAD D"]++;}
 auto im=[&](int x,int T){while(x>=T)x=par[x];return x;};
 for(int T=5;T<=V;T++){map<unsigned,int>c;for(auto&t:F){unsigned m=0;for(int x:t.v)m|=1u<<im(x,T);if(__builtin_popcount(m)==4)c[m]++;}unsigned X=(1u<<T)-1;int g=0;for(auto&t:Q)if(isF(t,X)){g++;if(c[t.m]!=1)cnt["BAD fact"]++;}if((int)c.size()!=g)cnt["BAD fact size"]++;cnt["moments"]++;}
 // binary tree below a root with 5 children. node id: (p,T)= corner p after moment T; split of node when p gets child x at time x
 // nodes: 0 root; create
 struct Nd{vector<int>ch;int born,lab,sz;};vector<Nd>n(1);n[0].born=0;n[0].lab=-1;vector<int>cur(V);for(int i=0;i<5;i++){n.push_back({{},5,i,0});n[0].ch.push_back(i+1);cur[i]=i+1;}
 for(int x=5;x<V;x++){int p=par[x],o=cur[p];int a=n.size();n.push_back({{},x+1,p,0});n.push_back({{},x+1,x,0});n[o].ch={a,a+1};cur[p]=a;cur[x]=a+1;}
 vector<vector<int>>lv(n.size());for(int i=n.size()-1;i>=0;i--){if(n[i].ch.empty())lv[i]={n[i].lab};else for(int c:n[i].ch)lv[i].insert(lv[i].end(),lv[c].begin(),lv[c].end());}
 for(int N=2;N<=6;N++){auto big=[&](int i){return (int)lv[i].size()>=N;};auto bc=[&](int i){vector<int>r;for(int c:n[i].ch)if(big(c))r.push_back(c);return r;};
  vector<int>cl(V,-1),st={0};int u=0,seg=0,br=0,bigch=0;vector<int>bot,isb;while(!st.empty()){int x=st.back();st.pop_back();auto b=bc(x);if(b.size()>=2){for(int c:n[x].ch)if(!big(c))for(int l:lv[c])cl[l]=u;br++;bigch+=b.size();bot.push_back(-1);isb.push_back(1);u++;for(int c:b)st.push_back(c);continue;}
    int col=0;while(1){for(int c:n[x].ch)if(!big(c)){for(int l:lv[c])cl[l]=u;col+=lv[c].size();}auto q=bc(x);if(q.empty()){bot.push_back(-1);break;}if(col>=N||bc(q[0]).size()>=2){bot.push_back(q[0]);st.push_back(q[0]);break;}x=q[0];}isb.push_back(0);seg++;u++;}
  if(seg*N>3*V||bigch*N>2*V)cnt["BAD seg/bigch"]++;vector<int>sz(u,0);for(int l=0;l<V;l++){if(cl[l]<0)cnt["BAD unclustered"]++;else sz[cl[l]]++;}ll near=0;for(int i=0;i<u;i++){near+=sz[i]*(sz[i]-1)/2;if(sz[i]>6*N)cnt["BAD size"]++; if(!isb[i]&&i>0&&sz[i]>3*N)cnt["BAD size k=2 seg"]++;}
  int far=0;vector<map<unsigned,int>>pery(n.size());for(auto&t:F){set<int>s;for(int x:t.v)s.insert(cl[x]);if(s.size()<4)continue;far++;
    // last split separating two images: smallest T with 4 different images
    int T=5;while(1){unsigned m=0;for(int x:t.v)m|=1u<<im(x,T);if(__builtin_popcount(m)==4)break;T++;}
    if(T==5){cnt["far at root"]++;continue;}
    int x=T-1,p=par[x];int v=-1;for(int i=0;i<(int)n.size();i++)if(n[i].ch.size()==2&&n[n[i].ch[1]].lab==x&&n[n[i].ch[1]].born==T)v=i;
    int y=-1;if(bc(v).size()>=2){for(int c:bc(v))for(int l:t.v)if(count(lv[c].begin(),lv[c].end(),l))y=c;cnt["far case b"]++;}
    else{cnt["far case a"]++;for(int c:n[v].ch)if(!big(c)){/*segment id = cluster of its leaves*/y=bot[cl[lv[c][0]]];}int in=0;if(y>=0)for(int l:t.v)in+=count(lv[y].begin(),lv[y].end(),l);if(y<0||in!=1){cnt["BAD case a"]++;continue;}}
    if(y<0){cnt["BAD case b"]++;continue;}
    int By=n[y].born;unsigned m=0;bool has=0;for(int l:t.v){int q=im(l,By);m|=1u<<q;if(q==n[y].lab)has=1;}if(__builtin_popcount(m)!=4||!has)cnt["BAD birth"]++;if(++pery[y][m]>1)cnt["BAD injective"]++;}
  for(size_t y=0;y<n.size();y++)if(pery[y].size()>=2u*V)cnt["BAD 2V"]++;
  if(far*(double)N>10.*V*V+N*5)cnt["BAD far"]++;worst=max(worst,far*(double)N/V/V);if(D*near<f-far)cnt["BAD W1"]++;
 }
 minD=min(minD,D/(double)V);}
 for(auto&p:cnt)printf("%-30s %lld\n",p.first.c_str(),p.second);printf("max F_far N/V^2 %.3f  min D/V %.3f\n",worst,minD);}
