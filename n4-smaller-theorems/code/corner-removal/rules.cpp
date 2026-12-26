// rules.cpp -- which simple rule picks a corner that is cheap to take out?  Shapes with all edges present, given by their
// lists of tetrahedra only.  Cost of x = beta(P) - beta(P - x), from the hole formula (P652 Prop. 1).
// Growth: new corner infinitely close to a1 on the way to a2, ... (P652): p = a1 + d s a2 - d^2 s a3 + d^3 t a4 - d^4 t a5, with
// a1a2 an edge in V-2 tetrahedra.  A tetrahedron is seen by p exactly if the first a_i that is not one of its corners has sign -.
// usage: rules grow TARGET V1 cand seed [every]   TARGET = rule number to be made expensive (or -1 random, 20 min, 21 mean, 22 max, 23 beta)
//        rules gale N count seed                  Gale-sewn shapes from a polygon with N corners
//        rules file F                             lines "V k  a b c d ..." from cr fac
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <array>
#include <algorithm>
#include <random>
#include <string>
#include <cmath>
using namespace std; typedef mt19937_64 Rng; const int MX=170; typedef array<unsigned char,4> T;
struct S{int V;vector<T> f;};
const int NR=8; const char*NAME[NR]={"end of longest edge","fewest degree-3 edges","fewest edges not of degree 4","longest edge, then fewest not-4","largest fan in the hole","most long edges (>=V/2)","fewest ears+branch dist","smallest sum |deg-4| capped"};
struct Res{int beta;double mean;int mn,mx,E3,E4,mdeg,tied[NR],worst[NR],best[NR];vector<int> c,b;};
static int deg[MX][MX];
static bool eval(const S&P,Res&R){ int V=P.V; for(int i=0;i<V;i++)memset(deg[i],0,V*sizeof(int)); static vector<int> at[MX]; for(int i=0;i<V;i++)at[i].clear();
  for(size_t q=0;q<P.f.size();q++)for(int i=0;i<4;i++){at[P.f[q][i]].push_back(q);for(int j=0;j<4;j++)if(i!=j)deg[P.f[q][i]][P.f[q][j]]++;}
  R.beta=R.E3=R.E4=R.mdeg=0; for(int i=0;i<V;i++)for(int j=i+1;j<V;j++){int d=deg[i][j]; if(!d)return false; R.beta+=d!=4;R.E3+=d==3;R.E4+=d==4;R.mdeg=max(R.mdeg,d);}
  R.c.assign(V,0);R.b.assign(V,0); vector<double> key[NR]; for(auto&k:key)k.assign(V,0); static int adj[MX][MX],s[MX][MX]; int dg[MX]; static bool init=false; if(!init){memset(adj,0,sizeof adj);memset(s,0,sizeof s);init=true;}
  double sum=0; R.mn=1<<30;R.mx=-R.mn;
  for(int x=0;x<V;x++){ if((int)at[x].size()!=2*V-6)return false; for(int i=0;i<V;i++)dg[i]=0; vector<pair<int,int>> es; for(int q:at[x]){int b[3],m=0;for(int i=0;i<4;i++)if(P.f[q][i]!=x)b[m++]=P.f[q][i];for(int i=0;i<3;i++)for(int j=i+1;j<3;j++)if(!adj[b[i]][b[j]]){adj[b[i]][b[j]]=adj[b[j]][b[i]]=1;dg[b[i]]++;dg[b[j]]++;es.push_back({b[i],b[j]});}}
    vector<array<int,4>> D; vector<char> gone(V,0); gone[x]=1; vector<int> st; int left=V-1; for(int i=0;i<V;i++)if(i!=x&&dg[i]==3)st.push_back(i); vector<vector<int>> nb(V); for(auto&e:es){nb[e.first].push_back(e.second);nb[e.second].push_back(e.first);} bool ok=true;
    while(left>4){ if(st.empty()){ok=false;break;} int u=st.back();st.pop_back();if(gone[u]||dg[u]!=3)continue; array<int,4>q;q[0]=u;int m=1;for(int w:nb[u])if(!gone[w]){if(m<4)q[m]=w;m++;} if(m!=4){ok=false;break;} D.push_back(q);gone[u]=1;left--;for(int k=1;k<4;k++)if(--dg[q[k]]==3)st.push_back(q[k]); }
    if(ok){array<int,4>q;int m=0;for(int i=0;i<V;i++)if(!gone[i]){if(m<4)q[m]=i;m++;} if(m!=4)ok=false; else D.push_back(q);} for(auto&e:es)adj[e.first][e.second]=adj[e.second][e.first]=0; if(!ok)return false;
    for(auto&q:D)for(int i=0;i<4;i++)for(int j=0;j<4;j++)if(i!=j)s[q[i]][q[j]]++;
    int c=0,b=0,lg=0,d3=0,lo=0;double dev=0; for(int u=0;u<V;u++)if(u!=x){int d=deg[x][u];b+=d!=4;d3+=d==3;lg=max(lg,d);lo+=2*d>=V;dev+=min(4,abs(d-4));} c=b; int fan=0;
    for(auto&e:es){int a=e.first,w=e.second;int d=deg[a][w],o=d-2+s[a][w];fan=max(fan,s[a][w]);c+=(d!=4)-(o!=4);s[a][w]=s[w][a]=0;}
    R.c[x]=c;R.b[x]=b;sum+=c;R.mn=min(R.mn,c);R.mx=max(R.mx,c);
    key[0][x]=-lg;key[1][x]=d3;key[2][x]=b;key[3][x]=-lg*1000+b;key[4][x]=-fan;key[5][x]=-lo;key[6][x]=d3*1000+b;key[7][x]=dev; }
  R.mean=sum/V; for(int r=0;r<NR;r++){double m=1e18;for(int x=0;x<V;x++)m=min(m,key[r][x]);R.tied[r]=0;R.worst[r]=-9999;R.best[r]=9999;for(int x=0;x<V;x++)if(key[r][x]==m){R.tied[r]++;R.worst[r]=max(R.worst[r],R.c[x]);R.best[r]=min(R.best[r],R.c[x]);}}
  return true; }
static S cyclic(int V){S P;P.V=V;for(int i=0;i<V;i++)for(int j=i+2;j<V;j++){if(i==0&&j==V-1)continue;T t={(unsigned char)i,(unsigned char)(i+1),(unsigned char)j,(unsigned char)((j+1)%V)};sort(t.begin(),t.end());P.f.push_back(t);}return P;}
static bool extend(const S&P,const int*a,const int*sg,S&N){ int V=P.V;N.V=V+1;N.f.clear(); static vector<int> cnt; cnt.assign(V*V*V,0); vector<array<int,3>> tr; int seen=0;
  for(auto&t:P.f){int i=0;while(i<5&&(a[i]==t[0]||a[i]==t[1]||a[i]==t[2]||a[i]==t[3]))i++; if(sg[i]>0){N.f.push_back(t);continue;} seen++; for(int k=0;k<4;k++){array<int,3>e;int m=0;for(int j=0;j<4;j++)if(j!=k)e[m++]=t[j];sort(e.begin(),e.end());if(cnt[(e[0]*V+e[1])*V+e[2]]++==0)tr.push_back(e);}}
  if(seen!=V-3)return false; for(auto&e:tr)if(cnt[(e[0]*V+e[1])*V+e[2]]==1)N.f.push_back({(unsigned char)e[0],(unsigned char)e[1],(unsigned char)e[2],(unsigned char)V}); return (int)N.f.size()==(V+1)*(V-2)/2; }
static void show(const S&P,const Res&R,const char*tag){ printf("%s V %d beta %d E3 %d E4 %d maxdeg %d cost min %d mean %.1f max %d |",tag,P.V,R.beta,R.E3,R.E4,R.mdeg,R.mn,R.mean,R.mx); for(int r=0;r<NR;r++)printf(" %d:%d/%d(%d)",r,R.best[r],R.worst[r],R.tied[r]); printf("\n"); }
static double score(const Res&R,int tg,Rng&g){ double u=1e-3*(g()%1000); if(tg<0)return u; if(tg<NR)return R.worst[tg]+0.02*R.mean+u*0.1; if(tg==20)return R.mn+0.05*R.mean+u*.1; if(tg==21)return R.mean; if(tg==22)return R.mx+.02*R.mean+u*.1; return R.beta+u; }
static bool randext(const S&P,Rng&g,S&N){ int V=P.V; static vector<pair<int,int>> un; un.clear(); for(int i=0;i<V;i++)for(int j=0;j<V;j++)if(i!=j&&deg[i][j]==V-2)un.push_back({i,j}); if(un.empty())return false; (void)N; return true; }
int main(int c,char**a){ string m=a[1]; Rng g(c>5?atoll(a[5]):1);
  if(m=="grow"){ int tg=atoi(a[2]),V1=atoi(a[3]),K=atoi(a[4]),ev=c>6?atoi(a[6]):8; S P=cyclic(7),N,B;Res R,Q; if(getenv("START")){FILE*i=fopen(getenv("START"),"r");int V,F,want=atoi(getenv("LINE")),l=0;while(fscanf(i,"%d %d",&V,&F)==2){S Z;Z.V=V;for(int k=0;k<F;k++){int x[4];if(fscanf(i,"%d %d %d %d",x,x+1,x+2,x+3)!=4)return 1;Z.f.push_back({(unsigned char)x[0],(unsigned char)x[1],(unsigned char)x[2],(unsigned char)x[3]});} if(l++==want){P=Z;break;}} fclose(i);} if(!eval(P,R))return 1; char tag[40];snprintf(tag,40,"grow[%d]",tg);
    while(P.V<V1){ eval(P,R); int V=P.V; vector<pair<int,int>> un; for(int i=0;i<V;i++)for(int j=0;j<V;j++)if(i!=j&&deg[i][j]==V-2)un.push_back({i,j}); double bs=-1e18; for(int k=0;k<K;k++){ auto e=un[g()%un.size()]; int q[5]={e.first,e.second,0,0,0}; for(int z=2;z<5;z++){bool bad;do{q[z]=g()%V;bad=false;for(int y=0;y<z;y++)bad|=q[y]==q[z];}while(bad);} int s=g()&1?1:-1,t=g()&1?1:-1; int sg[6]={1,s,-s,t,-t,1};
          if(!extend(P,q,sg,N)||!eval(N,Q))continue; double sc=score(Q,tg,g); if(sc>bs){bs=sc;B=N;} } if(bs<-1e17){printf("%s stuck at V %d\n",tag,V);break;} P=B; if(P.V%ev==0||P.V==V1){eval(P,R);show(P,R,tag);fflush(stdout);} } 
    if(getenv("OUT")){FILE*o=fopen(getenv("OUT"),"a");fprintf(o,"%d %d",P.V,(int)P.f.size());for(auto&t:P.f)for(int i=0;i<4;i++)fprintf(o," %d",t[i]);fprintf(o,"\n");fclose(o);} }
  else if(m=="gale"){ int N=atoi(a[2]),K=atoi(a[3]); g.seed(atoll(a[4])); // list of tetrahedra from the polygon order (NEW-WAYS R5, gs.py)
    double bm=-1; Res R,W; S BP; for(int k=0;k<K;k++){ vector<int> ord(N);for(int i=0;i<N;i++)ord[i]=i;shuffle(ord.begin(),ord.end(),g);int r=N-3;vector<char> low(r);int mode=g()%3;for(int i=0;i<r;i++)low[i]=mode==0?g()&1:mode==1?(i&1):((i/ (1+k%5))&1);
      S P;P.V=N+2;int p=N,q=N+1; auto add=[&](int x,int y,int z,int w){P.f.push_back({(unsigned char)x,(unsigned char)y,(unsigned char)z,(unsigned char)w});}; for(int i=0;i<N;i++)add(p,q,i,(i+1)%N);
      auto tri=[&](vector<int> cy,int j,bool want,int apex){ while(cy.size()>3){int x=ord[j];int kk=find(cy.begin(),cy.end(),x)-cy.begin(),M=cy.size(); if((bool)low[j]==want){for(int s=1;s<M-1;s++)add(apex,x,cy[(kk+s)%M],cy[(kk+s+1)%M]);return;} add(apex,cy[(kk+M-1)%M],x,cy[(kk+1)%M]);cy.erase(cy.begin()+kk);j++;} add(apex,cy[0],cy[1],cy[2]); };
      vector<int> cy(N);for(int i=0;i<N;i++)cy[i]=i; tri(cy,0,true,q);tri(cy,0,false,p); for(int i=0;i<r;i++){cy.erase(find(cy.begin(),cy.end(),ord[i]));tri(cy,i+1,low[i],ord[i]);}
      if((int)P.f.size()!=P.V*(P.V-3)/2||!eval(P,R)){printf("bad list\n");return 1;} double sc=R.mx-R.mn; if(sc>bm){bm=sc;W=R;BP=P;} } show(BP,W,"gale(widest)"); if(getenv("OUT")){FILE*o=fopen(getenv("OUT"),"a");fprintf(o,"%d %d",BP.V,(int)BP.f.size());for(auto&t:BP.f)for(int i=0;i<4;i++)fprintf(o," %d",t[i]);fprintf(o,"\n");fclose(o);} }
  else if(m=="file"){ FILE*i=fopen(a[2],"r"); int V,F; while(fscanf(i,"%d %d",&V,&F)==2){S P;P.V=V;for(int k=0;k<F;k++){int x[4];if(fscanf(i,"%d %d %d %d",x,x+1,x+2,x+3)!=4)return 1;P.f.push_back({(unsigned char)x[0],(unsigned char)x[1],(unsigned char)x[2],(unsigned char)x[3]});}Res R;if(!eval(P,R))printf("bad\n");else show(P,R,"file");} }
}
