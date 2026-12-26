// Independent check of the finite statement for a p x m grid: loops over all position orders of b and c,
// direct clauses, own CDCL solver. No library solver.
#include <bits/stdc++.h>
using namespace std; typedef vector<int> V;
struct CDCL{ // literals 2v, 2v+1(neg)
  int n; vector<V> cl; vector<vector<int>> w; vector<signed char> val; vector<int> lev,rea,tr,lim; vector<double> act; double inc=1; size_t qh=0; bool bad=false; vector<signed char> ph; vector<char> seen; long conf=0;
  CDCL(int n):n(n),w(2*n),val(2*n,0),lev(n,0),rea(n,-1),act(n,0),ph(n,0),seen(n,0){}
  bool enq(int l,int r){ if(val[l]==1) return true; if(val[l]==-1) return false; val[l]=1;val[l^1]=-1;lev[l>>1]=lim.size();rea[l>>1]=r;tr.push_back(l);return true;}
  void add(V c){ sort(c.begin(),c.end());c.erase(unique(c.begin(),c.end()),c.end());
    for(size_t i=0;i+1<c.size();i++) if(c[i+1]==(c[i]^1)) return;
    if(c.empty()){bad=true;return;} if(c.size()==1){ if(!enq(c[0],-1)) bad=true; return;}
    cl.push_back(c);w[c[0]].push_back(cl.size()-1);w[c[1]].push_back(cl.size()-1);}
  int prop(){ while(qh<tr.size()){ int f=tr[qh++]^1; auto&W=w[f]; size_t j=0;
      for(size_t i=0;i<W.size();i++){ int ci=W[i]; V&c=cl[ci]; if(c[0]==f) swap(c[0],c[1]);
        if(val[c[0]]==1){W[j++]=ci;continue;} bool mv=false;
        for(size_t k=2;k<c.size();k++) if(val[c[k]]!=-1){swap(c[1],c[k]);w[c[1]].push_back(ci);mv=true;break;}
        if(mv) continue; W[j++]=ci;
        if(!enq(c[0],ci)){ for(size_t k=i+1;k<W.size();k++) W[j++]=W[k]; W.resize(j); return ci; } }
      W.resize(j);} return -1;}
  void back(int L){ if((int)lim.size()<=L) return; for(int i=tr.size()-1;i>=lim[L];i--){int l=tr[i];val[l]=val[l^1]=0;ph[l>>1]=(l&1)?-1:1;} tr.resize(lim[L]);lim.resize(L);qh=tr.size();}
  void bump(int v){act[v]+=inc;if(act[v]>1e100){for(auto&a:act)a*=1e-100;inc*=1e-100;}}
  bool solve(){ if(bad) return false; long rl=100,cc=0;
    while(true){ int c=prop();
      if(c>=0){ conf++;cc++; if(lim.empty()) return false; V L(1);int cnt=0,p=-1,i=tr.size()-1,r=c;
        do{ for(int q:cl[r]) if(q!=p){int v=q>>1; if(!seen[v]&&lev[v]>0){seen[v]=1;bump(v); if(lev[v]==(int)lim.size())cnt++; else L.push_back(q);}}
          while(!seen[tr[i]>>1]) i--; p=tr[i];i--;seen[p>>1]=0;r=rea[p>>1];cnt--; }while(cnt>0);
        L[0]=p^1; for(int q:L) seen[q>>1]=0; int bl=0; for(size_t k=1;k<L.size();k++) if(lev[L[k]>>1]>bl){bl=lev[L[k]>>1];} 
        for(size_t k=1;k<L.size();k++) if(lev[L[k]>>1]==bl){swap(L[1],L[k]);break;}
        back(bl); if(L.size()==1){ if(!enq(L[0],-1)) return false; } else { cl.push_back(L);w[L[0]].push_back(cl.size()-1);w[L[1]].push_back(cl.size()-1);enq(L[0],cl.size()-1);} inc*=1.05; }
      else { if(cc>rl){cc=0;rl=rl*1.2;back(0);continue;}
        int b=-1; for(int v=0;v<n;v++) if(!val[2*v]&&(b<0||act[v]>act[b])) b=v; if(b<0) return true;
        lim.push_back(tr.size()); enq(ph[b]>0?2*b:2*b+1,-1);} } } };
int p,m,H; bool uJ,uK,uM;
int main(int ac,char**av){ p=atoi(av[1]);m=atoi(av[2]);string o=av[3];uJ=o.find('J')!=string::npos;uK=o.find('K')!=string::npos; int N=p+m;H=p+m-1; long tot=0,sat=0,conf=0; V pb(p),pc(m); iota(pb.begin(),pb.end(),0);
  map<array<int,3>,int> tid; for(int a=0;a<N;a++)for(int b=a+1;b<N;b++)for(int c=b+1;c<N;c++){int s=tid.size();tid[{a,b,c}]=s;} int nt=tid.size(); int nv=H*nt+H*H;
  do{ iota(pc.begin(),pc.end(),0); do{ // pb[j] = place of b_j from the left (0 = outermost); place of c_k = p+pc[k] (larger = outer)
    CDCL S(nv); auto O=[&](int i,int a,int b,int c){return 2*(i*nt+tid[{a,b,c}]);}; // true: middle point below the segment of the outer two
    auto T=[&](int i,int j){return i<j?2*(H*nt+i*H+j):(2*(H*nt+j*H+i)^1);}; // t_i<t_j
    auto PB=[&](int j){return pb[j];}; auto PC=[&](int k){return p+pc[k];}; auto hub=[&](int j,int k){return j-k+m-1;};
    // Bl(i,k,j,j2): b_j lies below the line b_j2 c_k ; Cl(i,j,k,k2): c_k lies below the line b_j c_k2
    auto Bl=[&](int i,int k,int j,int j2){return PB(j)>PB(j2)?O(i,PB(j2),PB(j),PC(k)):(O(i,PB(j),PB(j2),PC(k))^1);};
    auto Cl=[&](int i,int j,int k,int k2){return PC(k)<PC(k2)?O(i,PB(j),PC(k),PC(k2)):(O(i,PB(j),PC(k2),PC(k))^1);};
    for(int i=0;i<H;i++)for(int j=0;j<H;j++)for(int k=0;k<H;k++) if(i!=j&&j!=k&&i!=k) S.add({T(i,j)^1,T(j,k)^1,T(i,k)});
    for(int i=0;i<H;i++) for(int a=0;a<N;a++)for(int b=a+1;b<N;b++)for(int c=b+1;c<N;c++)for(int d=c+1;d<N;d++){ int s[4]={O(i,a,b,c),O(i,a,b,d),O(i,a,c,d),O(i,b,c,d)};
      for(int x=0;x<4;x++)for(int y=x+1;y<4;y++)for(int z=y+1;z<4;z++){S.add({s[x]^1,s[y],s[z]^1});S.add({s[x],s[y]^1,s[z]});} }
    for(auto&q:tid) for(int i=0;i<H;i++)for(int j=0;j<H;j++)for(int k=0;k<H;k++) if(i!=j&&j!=k&&i!=k){ int a=2*(i*nt+q.second),b=2*(j*nt+q.second),c=2*(k*nt+q.second); S.add({T(i,j)^1,T(j,k)^1,a^1,b,c^1});S.add({T(i,j)^1,T(j,k)^1,a,b^1,c});}
    // left/right test that (j,k) lies below (j2,k2)
    auto L=[&](int i,int j,int k,int j2,int k2){return PB(j2)>PB(j)? (Bl(i,k,j2,j)^1) : Bl(i,k2,j,j2);};
    auto R=[&](int i,int j,int k,int j2,int k2){return PC(k2)<PC(k)? (Cl(i,j,k2,k)^1) : Cl(i,j2,k,k2);};
    for(int j=0;j<p;j++)for(int k=0;k<m;k++)for(int j2=0;j2<p;j2++)for(int k2=0;k2<m;k2++) if(j!=j2||k!=k2){ int h=hub(j,k),g=hub(j2,k2);
      if(h==g){ int l=L(h,j,k,j2,k2),r=R(h,j,k,j2,k2); S.add({l^1,r});S.add({l,r^1}); 
        // lemmas: (j2,k2) = T2 below (j,k) = T1  [l,r false]; up: T2 above T1
        for(int up=0;up<2;up++){ int bs= up? (l^1):l, bs2= up?(r^1):r; auto F=[&](int x){return up?x:(x^1);}; // F(x): negation of "x" (up=0) or of "not x" (up=1)
          for(int e=0;e<max(p,m);e++){
            if(e<p&&e!=j){ int g3=hub(e,k); int od=up?T(g3,h):T(h,g3); // negation of t3<t (up=0)
              if(uK&&PC(k)<PC(k2)) S.add({bs,bs2,od,F(Bl(h,k,j,j2)),F(Cl(h,j,k2,k)),F(Cl(g3,j,k2,k))});
              if(uJ&&PC(k)<PC(k2)&&e!=j2) S.add({bs,bs2,od,F(Cl(h,e,k,k2)),F(Bl(h,k,j2,e)),F(Bl(g3,k,j2,e))}); }
            if(e<m&&e!=k){ int g3=hub(j,e); int od=up?T(g3,h):T(h,g3);
              if(uK&&PB(j)>PB(j2)) S.add({bs,bs2,od,F(Cl(h,j,k,k2)),F(Bl(h,k,j2,j)),F(Bl(g3,k,j2,j))});
              if(uJ&&PB(j)>PB(j2)&&e!=k2) S.add({bs,bs2,od,F(Bl(h,e,j,j2)),F(Cl(h,j,k2,e)),F(Cl(g3,j,k2,e))}); } } } }
      else { int nc=T(h,g)^1; if(j==j2) S.add({nc,Cl(h,j,k,k2),Cl(g,j,k,k2)}); else if(k==k2) S.add({nc,Bl(h,k,j,j2),Bl(g,k,j,j2)});
        else { S.add({nc,L(h,j,k,j2,k2),L(g,j,k,j2,k2)});S.add({nc,R(h,j,k,j2,k2),R(g,j,k,j2,k2)}); } } }
    bool r=S.solve(); tot++;sat+=r;conf+=S.conf; if(tot%500==0){printf("%ld cases, %ld satisfiable, %ld conflicts\n",tot,sat,conf);fflush(stdout);} if(sat>=20) goto end;
  }while(next_permutation(pc.begin(),pc.end())); }while(next_permutation(pb.begin(),pb.end()));
  end: printf("p=%d m=%d %s: %ld position orders, %ld satisfiable, %ld conflicts\n",p,m,av[3],tot,sat,conf);}
