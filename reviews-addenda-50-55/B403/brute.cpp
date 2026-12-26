// direct enumeration of all stars of degree k with total < limit ; explicit ring numbering, no frames, no memory
#include <bits/stdc++.h>
using namespace std; typedef long long ll; const ll SC=20000000;
ll wm=-15820780,wu=-3715646,wa1=19097974,wa2=28625472,wM=-11755000,wXb=-12197344,wh=-6000512,wb2=22686326,wbs=54409042,wbi=62451566,wOM=73134414,c0=-62587882;
struct Tet{array<int,4> c;}; // circular a,b,c,d ; ac q-side
struct Tri{int q;int c[3];int kk,pc,su;};
struct Pat{int id,n,rho;vector<array<int,4>>T;vector<Tri> tri;vector<array<int,2>> ring;};
vector<Pat> P; set<int> TY; int k;
typedef vector<array<int,4>> Tree;
array<int,4> canonT(array<int,4> t){ // rotate by two /reflect so min first
  array<int,4> best=t;auto tr=[&](array<int,4>x){best=min(best,x);};auto a=t;tr({a[2],a[3],a[0],a[1]});tr({a[0],a[3],a[2],a[1]});tr({a[2],a[1],a[0],a[3]});return best;}
Tree canon(const Tree&t,int n){Tree best;for(int r=0;r<n;r++)for(int m=0;m<2;m++)for(int s=0;s<2;s++){Tree x;for(auto&a:t){array<int,4>b;for(int i=0;i<4;i++)b[i]=((m?-a[i]:a[i])+r+n)%n; if(s)b={b[1],b[2],b[3],b[0]};x.push_back(canonT(b));}sort(x.begin(),x.end());if(best.empty()||x<best)best=x;}return best;}
// star data
int nT; Tree W; map<array<int,3>,vector<pair<int,int>>> fm; // triangle -> (tet,isq)
array<int,3> srt(int a,int b,int c){array<int,3>x={a,b,c};sort(x.begin(),x.end());return x;}
int tyq[20][20]; bool rs[20][20]; int lab[20][20]; // label 0R 1P 2Q ; sign seen from inside arc for diagonals; for ring side the sign
int sg[20][20]; bool setl[20][20];
map<array<int,3>,int> tid; vector<array<int,3>> tris; vector<int> sp,sq,known,stat,surfb,kindc; // stat -1 none,0 OM,1 clean ; kindc 0..6
vector<int> dmg; ll best,limit; long long nleaf=0,nfeas=0; vector<vector<int>> tt; vector<ll> lb;
int seen(int x,int y,int z){ if(x>y)swap(x,y); if(rs[x][y])return sg[x][y]; return (z>x&&z<y)?sg[x][y]:-sg[x][y];}
bool occurs(){
  for(auto&p:P){ if((int)p.T.size()>nT)continue;
    map<array<int,3>,vector<int>> pf; for(int i=0;i<(int)p.T.size();i++){auto&t=p.T[i];for(int o=0;o<4;o++){int f[3],m=0;for(int j=0;j<4;j++)if(j!=o)f[m++]=t[j];pf[srt(f[0],f[1],f[2])].push_back(i);}}
    static const int al[8][4]={{0,1,2,3},{1,2,3,0},{2,3,0,1},{3,0,1,2},{3,2,1,0},{2,1,0,3},{1,0,3,2},{0,3,2,1}};
    for(int s=0;s<nT;s++)for(int a=0;a<8;a++){
      vector<int> mp(p.n,-1),tm(p.T.size(),-1);bool swp=a%2; // rotation by one or reflection variants: decide by diagonal
      for(int j=0;j<4;j++)mp[p.T[0][j]]=W[s][al[a][j]]; tm[0]=s;
      auto isq=[&](int x,int y,array<int,4>&t){return (x==t[0]&&y==t[2])||(x==t[2]&&y==t[0]);};
      swp=!isq(mp[p.T[0][0]],mp[p.T[0][2]],W[s]);
      bool ok=true;vector<int> qu={0};
      for(size_t h=0;h<qu.size()&&ok;h++){int i=qu[h];auto&t=p.T[i];
        for(int o=0;o<4&&ok;o++){int f[3],m=0;for(int j=0;j<4;j++)if(j!=o)f[m++]=t[j];auto&v=pf[srt(f[0],f[1],f[2])];if(v.size()<2)continue;int j=v[0]==i?v[1]:v[0];if(tm[j]>=0)continue;
          auto it=fm.find(srt(mp[f[0]],mp[f[1]],mp[f[2]])); if(it==fm.end()||it->second.size()<2){ok=false;break;} int u=it->second[0].first==tm[i]?it->second[1].first:it->second[0].first;
          int nc=-1,uc=-1;for(int c:p.T[j])if(c!=f[0]&&c!=f[1]&&c!=f[2])nc=c;for(int c:W[u])if(c!=mp[f[0]]&&c!=mp[f[1]]&&c!=mp[f[2]])uc=c;
          mp[nc]=uc;tm[j]=u; bool qd=isq(mp[p.T[j][0]],mp[p.T[j][2]],W[u]),pd=isq(mp[p.T[j][1]],mp[p.T[j][3]],W[u]); if(!(swp?pd:qd)){ok=false;break;} qu.push_back(j);} }
      if(!ok)continue; int d=0;for(int x:tm){d+=dmg[x];for(int t:tt[x])if(stat[t]==0)ok=false;} if(!ok||d>=p.rho)continue;
      for(auto&t:p.tri){int id=tid[srt(mp[t.c[0]],mp[t.c[1]],mp[t.c[2]])]; if(stat[id]!=1){ok=false;break;} // must be border&clean
        int kd=kindc[id];if(t.su&&!surfb[id])ok=false; if(t.kk==1&&kd!=5)ok=false; if(t.kk==2&&kd!=6)ok=false; if(t.kk==3&&!(kd<5&&tris[id][kd]==mp[t.pc]))ok=false; if(!ok)break;}
      if(!ok)continue; for(auto&r:p.ring){int x=min(mp[r[0]],mp[r[1]]),y=max(mp[r[0]],mp[r[1]]); if(!(lab[x][y]==0&&rs[x][y])){ok=false;break;}}
      if(ok)return true; } }
  return false;}
void rec(int i,ll cost);
void faces(int i,int j,ll cost){ // assign faces of tet i starting at j-th
  if(cost+lb[i+1]+(4-j)*wm>=min(best,limit+1))return;
  if(j==4){ // sides and types
    auto&t=W[i]; bool un=false;for(int x:tt[i])if(stat[x]==0)un=true;
    bool okT=true; if(!un){ auto S=[&](int x,int y,int z){return seen(t[x],t[y],t[z])<0;}; int x=0; x=x*2+S(0,1,2);x=x*2+S(0,2,1);x=x*2+S(1,2,0);x=x*2+S(1,3,0);x=x*2+S(0,3,2);x=x*2+S(2,3,0);
      int F[4][3]={{0,1,2},{0,2,3},{0,1,3},{1,2,3}};int g=0;for(int f=0;f<4;f++){int id=tid[srt(t[F[f][0]],t[F[f][1]],t[F[f][2]])];g|=(sp[id]<0)<<(2*f)|(sq[id]<0)<<(2*f+1);} okT=TY.count(x*256+g);}
    for(int D=0;D<4;D++){ if(!un&&!okT&&D<3)continue; if(un&&D>0)break; dmg[i]=D; rec(i+1,cost+D*SC);} dmg[i]=0; return;}
  int id=tt[i][j]; auto&v=fm[tris[id]];
  vector<pair<int,int>> ch; if(known[id])ch.push_back({sp[id],sq[id]}); else for(int a=1;a>=-1;a-=2)for(int b=1;b>=-1;b-=2)ch.push_back({a,b});
  bool kn=known[id];
  for(auto&c:ch){ sp[id]=c.first;sq[id]=c.second;known[id]=1;
    if(v.size()==2){faces(i,j+1,cost);}
    else { stat[id]=0;faces(i,j+1,cost+wOM); // OM
      int q=v[0].second,own=q?2:1; auto&T=tris[id]; int L[3],s[3],inner=0;bool bad=false; for(int z=0;z<3;z++){int x=T[(z+1)%3],y=T[(z+2)%3];if(x>y)swap(x,y);L[z]=lab[x][y];s[z]=seen(x,y,T[z]);if(L[z]&&L[z]!=own)bad=true;inner+=L[z]!=0;}
      if(!bad){int hid=q?c.second:c.first,ts=q?c.first:c.second;int np=(s[0]>0)+(s[1]>0)+(s[2]>0)+(hid>0)+(ts>0);
        auto go=[&](int kd,int su,ll w){stat[id]=1;kindc[id]=kd;surfb[id]=su;faces(i,j+1,cost+w);};
        if(np==5){ll A[4]={0,wm,wa1,wbs},B[4]={0,wu,wa2,wbi};go(5,1,A[inner]);go(5,0,B[inner]);}
        else if(np==1&&hid>0&&inner==3){go(6,1,wXb);go(6,0,wh);}
        else if(np==1&&hid<0&&ts<0){for(int z=0;z<3;z++)if(s[z]>0){bool in=true;for(int y=0;y<3;y++)if(y!=z&&!L[y])in=false;if(in)go(z,0,L[z]?wb2:wM);}}}
      stat[id]=-1; }
    known[id]=kn; }
}
void sides(int i,int j,ll cost){ // assign side labels of tet i
  static const int E[6][2]={{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
  if(j==6){faces(i,0,cost);return;}
  int x=min(W[i][E[j][0]],W[i][E[j][1]]),y=max(W[i][E[j][0]],W[i][E[j][1]]);
  if(setl[x][y]){sides(i,j+1,cost);return;}
  setl[x][y]=true;
  if(rs[x][y]){ for(int l=0;l<3;l++)for(int s=1;s>=-1;s-=2){if(l==0&&s<0)continue;lab[x][y]=l;sg[x][y]=s;sides(i,j+1,cost);} }
  else {lab[x][y]=tyq[x][y]?2:1;for(int s=1;s>=-1;s-=2){sg[x][y]=s;sides(i,j+1,cost);}}
  setl[x][y]=false;}
void rec(int i,ll cost){ if(i==nT){ if(cost>=min(best,limit+1))return; nleaf++; if(!occurs()){nfeas++;best=cost;} return;} sides(i,0,cost);}
int main(int c,char**v){ k=atoi(v[1]); limit=(ll)(atof(v[2])*SC);
  {ifstream f("types.txt");int x;while(f>>x)TY.insert(x);} {ifstream f("pats.txt");int n;f>>n;while(n--){Pat p;int a,b,d;f>>p.id>>p.n>>p.rho>>a>>b>>d;while(a--){array<int,4>t;for(int&x:t)f>>x;p.T.push_back(t);}while(b--){Tri t;f>>t.q>>t.c[0]>>t.c[1]>>t.c[2]>>t.kk>>t.pc>>t.su;p.tri.push_back(t);}while(d--){array<int,2>r;f>>r[0]>>r[1];p.ring.push_back(r);}P.push_back(p);}}
  set<Tree> cur;cur.insert(canon({{0,1,2,3}},4));
  for(int n=4;n<k;n++){set<Tree> nx;for(auto&t:cur){ map<array<int,3>,vector<int>>m;for(auto&a:t){m[srt(a[0],a[1],a[2])].push_back(1);m[srt(a[0],a[2],a[3])].push_back(1);m[srt(a[0],a[1],a[3])].push_back(0);m[srt(a[1],a[2],a[3])].push_back(0);}
    for(auto&f:m)if(f.second.size()==1)for(int z=0;z<3;z++){int x=f.first[z],y=f.first[(z+1)%3],w=f.first[(z+2)%3]; if((x+1)%n!=y){ if((y+1)%n==x)swap(x,y); else continue;}
      // new corner between x and y (=x+1)
      auto sh=[&](int a){return a>x?a+1:a;}; Tree u;for(auto&a:t){array<int,4>b;for(int i=0;i<4;i++)b[i]=sh(a[i]);u.push_back(b);} int e=x+1; int X=x,Y=sh(y),Z=sh(w); if(y==0)Y=0;
      // circular X e Y Z ; side XY has kind opposite: f is q in its tet => p side now
      if(f.second[0])u.push_back({e,Y,Z,X}); else u.push_back({X,e,Y,Z}); nx.insert(canon(u,n+1)); } } cur=nx;}
  printf("k=%d trees up to symmetry %zu\n",k,cur.size());fflush(stdout);
  best=(ll)4e18; ll gbest=4e18;
  for(auto&t:cur){ W=t; // order tets connected
    nT=W.size(); {Tree o={W[0]};vector<char>us(nT,0);us[0]=1;while((int)o.size()<nT)for(int i=0;i<nT;i++)if(!us[i]){for(auto&a:o){int cm=0;for(int x:a)for(int y:W[i])cm+=x==y;if(cm==3){us[i]=1;o.push_back(W[i]);break;}}}W=o;}
    fm.clear();tid.clear();tris.clear();tt.assign(nT,{});memset(setl,0,sizeof setl);memset(rs,0,sizeof rs);
    for(int i=0;i<k;i++){int x=i,y=(i+1)%k;rs[min(x,y)][max(x,y)]=1;}
    lb.assign(nT+1,0);
    for(int i=0;i<nT;i++){auto&a=W[i];tyq[min(a[0],a[2])][max(a[0],a[2])]=1;tyq[min(a[1],a[3])][max(a[1],a[3])]=0; array<int,3>F[4]={srt(a[0],a[1],a[2]),srt(a[0],a[2],a[3]),srt(a[0],a[1],a[3]),srt(a[1],a[2],a[3])};for(int f=0;f<4;f++){fm[F[f]].push_back({i,f<2});if(!tid.count(F[f])){tid[F[f]]=tris.size();tris.push_back(F[f]);}tt[i].push_back(tid[F[f]]);}}
    for(int i=nT-1;i>=0;i--){int nbd=0;for(int x:tt[i])nbd+=fm[tris[x]].size()==1;lb[i]=lb[i+1]+nbd*wm;}
    sp.assign(tris.size(),0);sq=known=surfb=kindc=sp;stat.assign(tris.size(),-1);dmg.assign(nT,0);
    best=4e18;rec(0,-c0);gbest=min(gbest,best);}
  printf("k=%d least total (if below limit) %lld = %.9f ; complete assignments below bound tested %lld\n",k,gbest,(double)gbest/SC,nleaf);
}
