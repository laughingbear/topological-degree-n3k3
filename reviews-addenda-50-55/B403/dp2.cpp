// own dynamic program for (H). usage: dp items.txt mode[fix|layers N] certno [noprune]
#include <bits/stdc++.h>
using namespace std; typedef long long ll; typedef unsigned long long u64;
const ll SC=20000000, INF=4e18;
ll w_m,w_u,w_a1,w_a2,w_M,w_Xb,w_h,w_b2,w_bs,w_bi,w_OM,c0;
ll fr(ll n,ll d){ if((n*(SC/ d))/ (SC/d)!=n|| SC%d) {puts("scale");exit(1);} return n*(SC/d);}
void cert(int c){
 if(c==2){c0=fr(-31293941,10000000);w_m=fr(-791039,1000000);w_u=fr(-1857823,10000000);w_a1=fr(9548987,10000000);w_a2=fr(447273,312500);w_M=fr(-2351,4000);w_Xb=fr(-381167,625000);w_h=fr(-46879,156250);w_b2=fr(11343163,10000000);w_bs=fr(27204521,10000000);w_bi=fr(31225783,10000000);w_OM=fr(36567207,10000000);}
}
const int BW=13; typedef array<u64,BW> Mem;
struct Cond{int t,a,b;}; struct Item{int typ,out,D,rm;Cond c[4];};
vector<Item> items; int nb; vector<int> bdl,brho;
vector<int> IT[3]; int W[3];            // item ids by damage; top items first
int ntop[3];
typedef vector<u64> BS;
struct State{ll cost;Mem m;int born;bool dead;};
vector<State> ST[80]; // interface
int ifc(int third,int sab,int sac,int sp,int sq){return third*16+(sab<0)*8+(sac<0)*4+(sp<0)*2+(sq<0);}
struct Opt{ll cost;int kind;/*0..6 border bits, 7 child*/int own;const Mem*m;int isnew;};
int lsgn(int l){return (l==0||l==1||l==3)?1:-1;} int ltyp(int l){return l==0?0:(l<=2?1:2);} // 0 R 1 P 2 Q
int swp(int l){static int s[5]={0,3,4,1,2};return s[l];}
// face f in 0..3 ; sides: diag (X,Y), other corner Z. FACES corner order as in compile.py
// side ids: ab0 ac1 ad2 bc3 bd4 cd5
struct FaceDef{int q;int s_diag;int s1,s2;/*other sides*/ int opp[3];/*side opposite FACES corner i*/};
FaceDef FD[4]={ {1,1,0,3,{3,1,0}}, /*abc: opposite a=bc,b=ac,c=ab*/
                {1,1,2,5,{5,2,1}}, /*acd: a->cd, c->ad, d->ac*/
                {0,4,0,2,{4,2,0}}, /*abd: a->bd,b->ad,d->ab*/
                {0,4,3,5,{5,4,3}}};/*bcd: b->cd,c->bd,d->bc*/
// signs seen from the face for diag given as sd ; labels l1,l2
void border(int f,int sd,int l1,int l2,int sp,int sq,vector<Opt>&o,ll&om){
  om=w_OM; int own=FD[f].q?2:1; // own fan type for sides
  if((ltyp(l1)&&ltyp(l1)!=own)||(ltyp(l2)&&ltyp(l2)!=own)) return;
  int hid=FD[f].q?sq:sp, t=FD[f].q?sp:sq; // hidden face = own end + t ; the other = 4-set T itself
  int s1=lsgn(l1),s2=lsgn(l2); int inner=1+(l1!=0)+(l2!=0);
  int npos=(sd>0)+(s1>0)+(s2>0)+(hid>0)+(t>0);
  auto add=[&](int k,ll c){o.push_back({c,k,0,nullptr,0});};
  if(npos==5){ if(inner==1){add(0,w_m);add(1,w_u);} if(inner==2){add(0,w_a1);add(1,w_a2);} if(inner==3){add(0,w_bs);add(1,w_bi);} }
  else if(npos==1&&hid>0){ if(inner==3){add(2,w_Xb);add(3,w_h);} }  // negative sides must be inner; R is positive so automatically
  else if(npos==1&&t<0){ // positive side
    int ps= sd>0?FD[f].s_diag:(s1>0?FD[f].s1:FD[f].s2);
    int c=0;for(int i=0;i<3;i++)if(FD[f].opp[i]==ps)c=i;
    add(4+c, inner==2?w_M:w_b2); if(inner<2) {puts("inner?");exit(1);} }
}
void childs(int f,int sd,int l1,int l2,int sp,int sq,int maxborn,int layer,vector<Opt>&o,ll&mn){
  int need=FD[f].q?1:2;
  for(int k=0;k<2;k++){ int own=k?l2:l1,th=k?l1:l2; if(ltyp(own)!=need)continue;
    int I= FD[f].q? ifc(swp(th),sd,lsgn(own),sq,sp): ifc(th,sd,lsgn(own),sp,sq);
    for(auto&s:ST[I]) if(!s.dead&&(layer<0?s.born<maxborn:s.born==layer)){ o.push_back({s.cost,7,k?FD[f].s2:FD[f].s1,&s.m,s.born==maxborn-1}); mn=min(mn,s.cost);} }
}
bool typeok[2][2][5][2][5][5][2][2][2][2][2][2][2][2];
int g5sign(vector<int> t){ // corners p=0 q=1 a..d=2..5 ; base values
  int s=1;for(size_t i=0;i<5;i++)for(size_t j=0;j<i;j++)if(t[j]>t[i])s=-s; // all base g are +1: g(pqxyz), g(pabcd), g(qabcd)
  return s; }
bool typecalc(int sab,int sac,int sbc,int sbd,int sad,int scd,int sg[4][2]){
  // sac seen from abc, sbd seen from abd. sg[f][0]=p+t,[1]=q+t  signs in simplex p,q,t
  // recover chi of all 4-sets
  auto lamfac=[&](vector<int> S,int i){return (i%2?-1:1)*g5sign(S);}; // chi(S minus i)=fac*lambda
  map<vector<int>,int> chi; int F[4][3]={{2,3,4},{2,4,5},{2,3,5},{3,4,5}};
  auto put=[&](vector<int>k,int v){auto it=chi.find(k); if(it==chi.end())chi[k]=v; else if(it->second!=v){puts("inconsistent chi");exit(1);} };
  map<pair<int,int>,int> sd; 
  for(int f=0;f<4;f++){ vector<int>S={0,1,F[f][0],F[f][1],F[f][2]};
    put({1,F[f][0],F[f][1],F[f][2]},lamfac(S,0)*sg[f][1]); put({0,F[f][0],F[f][1],F[f][2]},lamfac(S,1)*sg[f][0]);
    for(int i=0;i<3;i++){vector<int>x={0,1};for(int j=0;j<3;j++)if(j!=i)x.push_back(F[f][j]);
      int A=x[2]-2,B=x[3]-2,s; if(A==0&&B==1)s=sab; else if(A==0&&B==2)s=(f==0?sac:-sac); else if(A==0&&B==3)s=sad; else if(A==1&&B==2)s=sbc; else if(A==1&&B==3)s=(f==2?sbd:-sbd); else s=scd;
      put(x,lamfac(S,2+i)*s);} }
  for(int e=-1;e<=1;e+=2){ chi[{2,3,4,5}]=e; bool ok=true;
    for(int v=0;v<2&&ok;v++){ vector<int>S={v,2,3,4,5};int np=0;for(int i=0;i<5;i++){vector<int>x;for(int j=0;j<5;j++)if(j!=i)x.push_back(S[j]);np+=(i%2?-1:1)*chi[x]>0;} if(np%2==0)ok=false;}
    auto X=[&](int a,int b,int c,int d){vector<int>t={a,b,c,d};int s=1;for(int i=0;i<4;i++)for(int j=0;j<i;j++)if(t[j]>t[i])s=-s;sort(t.begin(),t.end());return s*chi[t];};
    for(int a=0;a<6&&ok;a++)for(int b=a+1;b<6&&ok;b++){vector<int>r;for(int i=0;i<6;i++)if(i!=a&&i!=b)r.push_back(i);
      int u=X(a,b,r[0],r[1])*X(a,b,r[2],r[3]),v=-X(a,b,r[0],r[2])*X(a,b,r[1],r[3]),w=X(a,b,r[0],r[3])*X(a,b,r[1],r[2]); if(u==v&&v==w)ok=false;}
    if(ok)return true;}
  return false;}
bool sub(const Mem&a,const Mem&b){for(int i=0;i<BW;i++)if(a[i]&~b[i])return false;return true;}
bool insert(int I,ll c,const Mem&m,int born,bool sameborn=false){
  for(auto&s:ST[I])if(!s.dead&&(!sameborn||s.born==born)&&s.cost<=c&&sub(s.m,m))return false;
  for(auto&s:ST[I])if(!s.dead&&(!sameborn||s.born==born)&&c<=s.cost&&sub(m,s.m))s.dead=true;
  ST[I].push_back({c,m,born,false});return true;}
struct PO{ll c;int nw;BS b;};
ll rootmin; long nroot;
BS condbits(int D,int f,const Opt&o){ BS r(W[D],0);
  for(size_t i=0;i<IT[D].size();i++){const Cond&c=items[IT[D][i]].c[f];bool ok; if(c.t<=1)ok=true; else if(c.t==2)ok=o.kind<7&&(c.a>>o.kind&1); else ok=o.kind==7&&o.own==c.b&&((*o.m)[c.a>>6]>>(c.a&63)&1); if(ok)r[i>>6]|=1ull<<(i&63);} return r;}
void reduce(vector<PO>&v){ sort(v.begin(),v.end(),[](const PO&a,const PO&b){return a.c!=b.c?a.c<b.c:a.nw<b.nw;}); vector<PO> o;
  for(auto&x:v){bool d=false;for(auto&y:o){bool s=true;for(size_t i=0;i<x.b.size();i++)if(y.b[i]&~x.b[i]){s=false;break;} if(s){d=true;break;}} if(!d)o.push_back(x);} v.swap(o);}
int main(int argc,char**argv){
  FILE*f=fopen(argv[1],"r");int n;fscanf(f,"%d",&nb);bdl.resize(nb);brho.resize(nb);for(int i=0;i<nb;i++)fscanf(f,"%d %d",&bdl[i],&brho[i]); if(nb>BW*64){puts("bits");return 1;}
  fscanf(f,"%d",&n);items.resize(n);for(auto&x:items){fscanf(f,"%d %d %d %d",&x.typ,&x.out,&x.D,&x.rm);for(int k=0;k<4;k++)fscanf(f,"%d %d %d",&x.c[k].t,&x.c[k].a,&x.c[k].b);}
  bool layers=!strcmp(argv[2],"layers");int N=layers?atoi(argv[3]):0; cert(2);
  // items: type 0 = memory item (or top item usable below: typ 1 with c[0] FREE); root items treated apart
  for(int D=0;D<3;D++){ for(int p=0;p<2;p++)for(int i=0;i<n;i++)if(items[i].D==D){bool top=items[i].typ==1; if(p==0&&top)IT[D].push_back(i); if(p==1&&!top)IT[D].push_back(i);} ntop[D]=0;for(int i:IT[D])ntop[D]+=items[i].typ; W[D]=(IT[D].size()+63)/64; printf("D%d items %zu top %d\n",D,IT[D].size(),ntop[D]); }
  // type table
  long nt=0,nok=0; vector<char> TY; auto tid=[&](int sab,int sac,int lbc,int sbd,int lad,int lcd,int sg){return ((((sab<0)*2+(sac<0))*2+(lsgn(lbc)<0))*2+(sbd<0))*4*256+((lsgn(lad)<0)*2+(lsgn(lcd)<0))*256+sg;};
  TY.assign(64*256,0);
  for(int x=0;x<64;x++)for(int g=0;g<256;g++){int s[6];for(int i=0;i<6;i++)s[i]=(x>>(5-i)&1)?-1:1;int sg[4][2];for(int i=0;i<4;i++)for(int k=0;k<2;k++)sg[i][k]=(g>>(2*i+k)&1)?-1:1;
    // order: sab sac sbc sbd sad scd
    TY[x*256+g]=typecalc(s[0],s[1],s[2],s[3],s[4],s[5],sg);nt++;nok+=TY[x*256+g];}
  printf("sign types %ld allowed %ld\n",nt,nok);
  int L5=5; ll rounds=0; int maxr=layers?N:1000; double T0=clock();
  // main rounds
  for(int rd=0;rd<maxr;rd++){
    long added=0,comb=0; vector<tuple<int,ll,Mem>> pend; 
    vector<vector<array<int,3>>> sizes; vector<array<int,3>> parts;
    if(layers){for(int a=0;a<=rd;a++)for(int b=0;a+b<=rd;b++)parts.push_back({a-1,b-1,rd-a-b-1});} else parts.push_back({0,0,0});
    for(auto&pt:parts){
    // option lists per face with key (sd,l1,l2,sp,sq)
    struct FO{ll mincl,minall;vector<PO> po[3];bool anynew;ll minnew;};
    vector<FO> fo[4]; auto key=[&](int sd,int l1,int l2,int sp,int sq){return ((((sd<0)*5+l1)*5+l2)*2+(sp<0))*2+(sq<0);};
    for(int fc=1;fc<4;fc++){fo[fc].resize(200);
     for(int sd=1;sd>=-1;sd-=2)for(int l1=0;l1<5;l1++)for(int l2=0;l2<5;l2++)for(int sp=1;sp>=-1;sp-=2)for(int sq=1;sq>=-1;sq-=2){
      FO&F=fo[fc][key(sd,l1,l2,sp,sq)];F.mincl=F.minall=F.minnew=INF;F.anynew=false; vector<Opt>o;ll om=INF,mn=INF;
      if(fc==2&&ltyp(l1)!=1)continue; // ab is the P diagonal of the parent
      if(!layers||pt[fc-1]==-1){border(fc,sd,l1,l2,sp,sq,o,om);}
      if(!layers)childs(fc,sd,l1,l2,sp,sq,rd,-1,o,mn); else if(pt[fc-1]>=0)childs(fc,sd,l1,l2,sp,sq,0,pt[fc-1],o,mn);
      for(auto&x:o){F.mincl=min(F.mincl,x.cost);if(x.isnew||(!layers&&rd==0)){F.anynew=true;F.minnew=min(F.minnew,x.cost);}}
      F.minall=min(F.mincl,om);
      for(int D=0;D<3;D++){vector<PO>v;for(auto&x:o)v.push_back({x.cost,(!layers&&rd==0)?1:x.isnew,condbits(D,fc,x)});reduce(v);F.po[D]=v;}
     }}
    for(int sab=1;sab>=-1;sab-=2)for(int sac=1;sac>=-1;sac-=2)for(int lbc=0;lbc<5;lbc++)for(int sbd=1;sbd>=-1;sbd-=2)for(int lad=0;lad<5;lad++)for(int lcd=0;lcd<5;lcd++){
     int lab=sab>0?1:2; int rm=(lbc==0)*8|(lad==0)*4|(lcd==0)*32; // ab,ac,bd never ring
     BS im[3];for(int D=0;D<3;D++){im[D].assign(W[D],0);for(size_t i=0;i<IT[D].size();i++){const Item&x=items[IT[D][i]]; if((x.rm&~rm)==0&&(x.typ==0||x.c[0].t==1))im[D][i>>6]|=1ull<<(i&63);}}
     for(int g=0;g<64;g++){ int s[6];for(int i=0;i<6;i++)s[i]=(g>>i&1)?-1:1;
      FO&A=fo[1][key(-sac,lad,lcd,s[0],s[1])],&B=fo[2][key(sbd,lab,lad,s[2],s[3])],&C=fo[3][key(-sbd,lbc,lcd,s[4],s[5])];
      if(A.minall>=INF||B.minall>=INF||C.minall>=INF)continue;
      int tb=tid(sab,sac,lbc,sbd,lad,lcd,0);
      bool any=layers||A.anynew||B.anynew||C.anynew; if(!any)continue;
      int okm=0;for(int h=0;h<4;h++)if(TY[tb+h+4*g])okm|=1<<h;
      // unclean or damage 3 : empty memory
      Mem z;z.fill(0); ll omc=INF; ll sa=A.minall+B.minall+C.minall;
      { ll c3=(A.mincl<INF&&B.mincl<INF&&C.mincl<INF)?A.mincl+B.mincl+C.mincl+3*SC:INF; omc=c3; 
        bool ba=!layers||pt[0]==-1,bb=!layers||pt[1]==-1,bc=!layers||pt[2]==-1; if(ba)omc=min(omc,w_OM+B.minall+C.minall); if(bb)omc=min(omc,w_OM+A.minall+C.minall); if(bc)omc=min(omc,w_OM+A.minall+B.minall);}
      for(int h=0;h<4;h++){int I=ifc(lbc,sab,sac,h&1?-1:1,h&2?-1:1); if(omc<INF)if(insert(I,omc,z,rd,layers))added++;}
      if(!okm)continue;
      for(int D=0;D<3;D++){ ll dc=D*SC; int w=W[D]; BS t1(w),t2(w);
       ll cut=-INF; for(int h=0;h<4;h++)if(okm>>h&1){int I=ifc(lbc,sab,sac,h&1?-1:1,h&2?-1:1);ll ce=INF;for(auto&x:ST[I])if(!x.dead&&(!layers||x.born==rd)){bool e=true;for(auto y:x.m)if(y)e=false;if(e)ce=min(ce,x.cost);} cut=max(cut,ce);}
       auto&PA=A.po[D];auto&PB=B.po[D];auto&PC=C.po[D]; if(PA.empty()||PB.empty()||PC.empty())continue; ll mb=PB[0].c,mc=PC[0].c;
       for(auto&a:PA){ if(a.c+mb+mc+dc>=cut)break; for(int i=0;i<w;i++)t1[i]=a.b[i]&im[D][i];
        for(auto&b:PB){ if(a.c+b.c+mc+dc>=cut)break; if(!layers&&!a.nw&&!b.nw&&!C.anynew)continue; for(int i=0;i<w;i++)t2[i]=t1[i]&b.b[i];
         for(auto&c:PC){ ll cc=a.c+b.c+c.c+dc; if(cc>=cut)break; if(!layers&&!(a.nw||b.nw||c.nw))continue; comb++;
          Mem m;m.fill(0);bool bad=false; int nt=ntop[D];
          for(int i=0;i<w&&!bad;i++){u64 x=t2[i]&c.b[i]; while(x){int k=__builtin_ctzll(x);x&=x-1;int id=i*64+k; if(id<nt){bad=true;break;} int ob=items[IT[D][id]].out;m[ob>>6]|=1ull<<(ob&63);}}
          if(bad)continue;
          for(int i=0;i<nb;i++)if(m[i>>6]>>(i&63)&1)for(int j=i+1;j<nb&&bdl[j]>0;j++)m[j>>6]|=1ull<<(j&63);
          for(int h=0;h<4;h++)if(okm>>h&1){int I=ifc(lbc,sab,sac,h&1?-1:1,h&2?-1:1); if(insert(I,cc,m,rd,layers))added++;}
         }}}}
     }}
    }
    long live=0,tot=0;ll mn=INF;for(auto&v:ST){for(auto&x:v){tot++;if(!x.dead){live++;mn=min(mn,x.cost);}}}
    // root: leaf tetrahedron with borders abc,abd,bcd and the glued face acd (or nothing for k=4)
    rootmin=INF;long rc=0;
    for(int lab=0;lab<5;lab++)for(int lbc=0;lbc<5;lbc++)for(int lad=0;lad<5;lad++)for(int lcd=0;lcd<5;lcd++)for(int sac=1;sac>=-1;sac-=2)for(int sbd=1;sbd>=-1;sbd-=2)for(int g=0;g<256;g++){
      int s[8];for(int i=0;i<8;i++)s[i]=(g>>i&1)?-1:1; vector<Opt>o0,o1,o2,o3;ll om,mn1=INF,mnc[4]; 
      static int rdc=-1; childs(1,-sac,lad,lcd,s[2],s[3],rd+1,layers?rd:-1,o1,mn1); if(o1.empty())continue;
      border(0,sac,lab,lbc,s[0],s[1],o0,om);border(2,sbd,lab,lad,s[4],s[5],o2,om);border(3,-sbd,lbc,lcd,s[6],s[7],o3,om);
      auto mi=[&](vector<Opt>&v){ll r=INF;for(auto&x:v)r=min(r,x.cost);return r;}; ll m0=mi(o0),m2=mi(o2),m3=mi(o3);
      ll A0=min(m0,w_OM),A2=min(m2,w_OM),A3=min(m3,w_OM); ll un=min({w_OM+A2+A3,A0+w_OM+A3,A0+A2+w_OM}); 
      rootmin=min(rootmin,mn1+un-c0); if(m0<INF&&m2<INF&&m3<INF){ rootmin=min(rootmin,mn1+m0+m2+m3+3*SC-c0);
        int x=((((lsgn(lab)<0)*2+(sac<0))*2+(lsgn(lbc)<0))*2+(sbd<0))*4+(lsgn(lad)<0)*2+(lsgn(lcd)<0);
        if(TY[x*256+g]){ int rm=(lab==0)|(lbc==0)*8|(lad==0)*4|(lcd==0)*32;
         for(auto&y1:o1)for(auto&y0:o0)for(auto&y2:o2)for(auto&y3:o3)for(int D=0;D<3;D++){ ll c=y0.cost+y1.cost+y2.cost+y3.cost+D*SC-c0; if(c>=rootmin)continue; rc++;
          bool bad=false; const Opt*O[4]={&y0,&y1,&y2,&y3};
          for(int ii=0;ii<ntop[D]&&!bad;ii++){const Item&it=items[IT[D][ii]]; if(it.rm&~rm)continue; bool ok=true;for(int k=0;k<4&&ok;k++){const Cond&q=it.c[k]; if(q.t==1)continue; if(q.t==2)ok=O[k]->kind<7&&(q.a>>O[k]->kind&1); else ok=O[k]->kind==7&&O[k]->own==q.b&&((*O[k]->m)[q.a>>6]>>(q.a&63)&1);} if(ok)bad=true;}
          if(!bad)rootmin=c; } } } }
    printf("round %d: added %ld live %ld (stored %ld) least open %.8f  least total %s %lld/%lld = %.9f  comb %ld t %.0fs\n",rd+1,added,live,tot,(double)mn/SC,layers?("k="+to_string(rd+5)).c_str():"",rootmin,SC,(double)rootmin/SC,comb,(clock()-T0)/CLOCKS_PER_SEC);fflush(stdout);
    if(!layers){ if(!added){ static int full=0; if(!full){full=1;puts("FIXED POINT; now one complete pass with every state counted as new");for(auto&v:ST)for(auto&x:v)x.born=rd;FILE*q=fopen("types_dp.txt","w");for(size_t i=0;i<TY.size();i++)if(TY[i])fprintf(q,"%zu ",i);fclose(q);continue;} puts("COMPLETE PASS ADDS NOTHING");break;} for(auto&v:ST)v.erase(remove_if(v.begin(),v.end(),[](const State&s){return s.dead;}),v.end()); }
  }
}
