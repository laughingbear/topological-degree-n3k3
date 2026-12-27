// B634 second own encoding: a_k,b_l,x_i,Q=e',P=e ; each hub sees only a's,b's,Q,P (at most HM hubs together)
// extra unknowns D[T][U][y] = sign(f_U(y)-f_T(y)), T earlier than U (total order of the member forms at every vector y)
#include <bits/stdc++.h>
using namespace std; int n,M,H0,P,Q,HM; long bin[64][8]; FILE*o; long cnt=0; int nv; unordered_map<int,int> id; bool F3=false; 
bool hub(int p){return p>=H0&&p<H0+n;}
int var(int*t){int s=1;for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)if(t[i]>t[j]){swap(t[i],t[j]);s=-s;}int r=0;for(int i=0;i<5;i++)r+=bin[t[i]][i+1];auto it=id.find(r);if(it==id.end()){id[r]=++nv;return s*nv;}return s*it->second;}
int L(int a,int b,int c,int d,int e){int t[5]={a,b,c,d,e};return var(t);}
void cl(vector<int> c){sort(c.begin(),c.end());c.erase(unique(c.begin(),c.end()),c.end());for(int x:c)if(binary_search(c.begin(),c.end(),-x))return;for(int x:c)fprintf(o,"%d ",x);fputs("0\n",o);cnt++;}
struct Sg{int c;int v;}; // constant sign c in{-1,0,1} if v==0, else literal v; c==9: element not usable
// functional with these signs (cond = extra literals): no 6 vectors with positive relation. mu = max number of variable signs in a subset
void functional(const vector<Sg>&s,int mu,const vector<int>&cond={}){vector<int>E;for(int i=0;i<M;i++)if(s[i].v||s[i].c!=9)E.push_back(i);int m=E.size();vector<int>z;for(int i:E)if(!s[i].v&&s[i].c==0)z.push_back(i);
 int F[6];function<void(int,int,int,int,int)>go=[&](int k,int from,int h,int u,int nz){ if(k==6){
   if(nz==0)return; if(F3){int z0=0;for(int i=0;i<6;i++)z0+=(!s[F[i]].v&&s[F[i]].c==0);if(z0<3)return;} vector<int>pc,vl,vs;for(int i=0;i<6;i++){auto&g=s[F[i]];if(!g.v&&!g.c)continue;int t[5],q=0;for(int j=0;j<6;j++)if(j!=i)t[q++]=F[j];int l=var(t)*(i%2?-1:1);if(g.v){vl.push_back(l);vs.push_back(g.v);}else pc.push_back(l*g.c);}
   int r=vl.size();for(int w=0;w<(1<<r);w++){vector<int>c1=cond,c2=cond;for(int x:pc){c1.push_back(x);c2.push_back(-x);}for(int i=0;i<r;i++){int sg=(w>>i&1)?1:-1; // case sign variable = sg
      c1.push_back(-sg*vs[i]);c2.push_back(-sg*vs[i]);c1.push_back(sg*vl[i]);c2.push_back(-sg*vl[i]);}cl(c1);cl(c2);}return;}
   for(int i=from;i<m;i++){int p=E[i];int h2=h+hub(p),u2=u+(s[p].v!=0);if(h2>HM||u2>mu)continue;F[k]=p;go(k+1,i+1,h2,u2,nz+(s[p].v||s[p].c));}};
 go(0,0,0,0,0);}
int main(int c,char**v){ // out HM useD mu trans cells
 o=fopen(v[1],"w");HM=atoi(v[2]);int useD=atoi(v[3]),mu=atoi(v[4]),tr=atoi(v[5]);vector<array<int,2>>C;for(int i=6;i<c;i++)C.push_back({v[i][0]-'0',v[i][1]-'0'});n=C.size();H0=8;P=H0+n;Q=P+1;M=Q+1;
 for(int i=0;i<64;i++){bin[i][0]=1;for(int k=1;k<8;k++)bin[i][k]=i?bin[i-1][k-1]+bin[i-1][k]:0;}
 fprintf(o,"p cnf %-9d %-12d\n",0,0);
 auto in=[&](int T,int y){return y==C[T][0]||y==4+C[T][1]||y==H0+T;};
 for(int a=0;a<4;a++)for(int b=4;b<8;b++)for(int x=0;x<n;x++)cl({L(a,b,H0+x,Q,P)});
 // D
 vector<vector<vector<Sg>>>D(n,vector<vector<Sg>>(n,vector<Sg>(M,{9,0})));
 for(int T=0;T<n;T++)for(int U=T+1;U<n;U++)for(int y=0;y<M;y++){Sg g={9,0};if(y==P)g={0,0};else if(y==Q)g={1,0};else if(in(T,y)&&in(U,y))g={0,0};else if(in(T,y))g={1,0};else if(in(U,y))g={-1,0};else if(useD)g={0,++nv};D[T][U][y]=g;}
 // transitivity: f_T<f_U & f_U<f_V => f_T<f_V
 if(useD)for(int y=0;y<P;y++)for(int T=0;T<n;T++)for(int U=T+1;U<n;U++)for(int V=U+1;V<n;V++){Sg p=D[T][U][y],q=D[U][V][y],r=D[T][V][y];if((!p.v&&!p.c)||(!q.v&&!q.c)||(!r.v&&!r.c))continue;
   for(int s=-1;s<2;s+=2){vector<int>k;bool sat=false;auto put=[&](Sg g,int sg){if(g.v)k.push_back(sg*g.v);else if(g.c==sg)sat=true;};put(p,-s);put(q,-s);put(r,s);if(!sat)cl(k);}}
 for(int T=0;T<n;T++){vector<Sg>s(M,{1,0});s[Q]={9,0};for(int y=0;y<P;y++)if(in(T,y))s[y]={0,0};F3=getenv("FACE3");functional(s,0);F3=false;}
 for(int T=0;T<n;T++)for(int U=T+1;U<n;U++)functional(D[T][U],mu);
 // three members T<U<V: g=l f_T+m f_V-f_U is 0 on P,Q; sign known when f_U is above/below both
 if(!tr){for(int U=0;U<n;U++)for(int p=0;p<8;p++)if(!in(U,p)){bool f=0,l=0;for(int T=0;T<n;T++)if(in(T,p)){if(T<U)f=1;if(T>U)l=1;}if(f&&l){vector<Sg>s(M,{9,0});s[P]=s[Q]={0,0};s[p]={-1,0};for(int y=0;y<P;y++)if(in(U,y))s[y]={1,0};functional(s,0);}}}
if(!getenv("NOGP")){ int A[3];for(A[0]=0;A[0]<M;A[0]++)for(A[1]=A[0]+1;A[1]<M;A[1]++)for(A[2]=A[1]+1;A[2]<M;A[2]++){int h=hub(A[0])+hub(A[1])+hub(A[2]);if(h>HM)continue;vector<int>r;for(int i=0;i<M;i++)if(i!=A[0]&&i!=A[1]&&i!=A[2])r.push_back(i);int m=r.size();
  for(int a=0;a<m;a++)for(int b=a+1;b<m;b++)for(int d=b+1;d<m;d++)for(int e=d+1;e<m;e++){if(h+hub(r[a])+hub(r[b])+hub(r[d])+hub(r[e])>HM)continue;auto l=[&](int x,int y){return L(A[0],A[1],A[2],r[x],r[y]);};
   int R[3][2]={{l(a,b),l(d,e)},{-l(a,d),l(b,e)},{l(a,e),l(b,d)}};
   for(int g=-1;g<2;g+=2)for(int w=0;w<8;w++){int q[6];for(int j=0;j<3;j++){int s=(w>>j&1)?1:-1;q[2*j]=-s*R[j][0];q[2*j+1]=-s*g*R[j][1];}fprintf(o,"%d %d %d %d %d %d 0\n",q[0],q[1],q[2],q[3],q[4],q[5]);cnt++;}}}
}
if(getenv("MAP")){FILE*mf=fopen(getenv("MAP"),"w");for(auto&k:id){long r=k.first;int t[5];for(int i=4;i>=0;i--){int x=0;while(bin[x+1][i+1]<=r)x++;t[i]=x;r-=bin[x][i+1];}fprintf(mf,"%d %d %d %d %d %d\n",k.second,t[0],t[1],t[2],t[3],t[4]);}fclose(mf);}
 rewind(o);fprintf(o,"p cnf %-9d %-12ld\n",nv,cnt);fclose(o);fprintf(stderr,"vars %d clauses %ld\n",nv,cnt);}
