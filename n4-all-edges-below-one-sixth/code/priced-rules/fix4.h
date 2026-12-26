// fixed point for all degrees. fix FILE.pat WEIGHTS mode... ; WEIGHTS = file with 11 integers: constant, then the ten features
#include <omp.h>
ll Wt[12]; 
struct Arm{BS s;ll cost;int prod;int ch[4];bool alive;};
vector<Arm> arms; vector<int> byBase[80];
struct Ent{BS s;ll cost;int arm;bool fresh,dead;};
struct View{int base;BS mask;vector<Ent>e;unordered_map<BS,int,H>ix;int nfresh=0;};
vector<View> views; map<pair<int,BS>,int> viewId;
int view(int b,const BS&m){auto k=make_pair(b,m);auto it=viewId.find(k);if(it!=viewId.end())return it->second;View v;v.base=b;v.mask=m;views.push_back(v);return viewId[k]=views.size()-1;}
inline bool sub(const BS&a,const BS&b){for(int i=0;i<NW;i++)if(a[i]&~b[i])return false;return true;}
void starOf(int a,Fe&fe,int&n,int&open){if(arms[a].prod<0){open++;return;}n++;const Prod&p=prods[arms[a].prod];for(int f=1;f<4;f++){if(p.fs[f]>0)fe[p.kind[f]]++;else starOf(arms[a].ch[f],fe,n,open);}}
// write out a star: ids of corners by gluing; line "tree T:a,b,c,d,swap:kinds..."
struct TN{int c[4];int sw;const Prod*p;};
void grow(int a,int u,int v,int w,int sw,int&next,vector<TN>&T,map<int,pair<int,int>>&nb){if(arms[a].prod<0)return;const Prod&p=prods[arms[a].prod];int d=next++;TN t;t.c[0]=u;t.c[1]=v;t.c[2]=w;t.c[3]=d;t.sw=sw;t.p=&p;T.push_back(t);
 for(int f=1;f<4;f++)if(p.fs[f]==0){int D0=EC[FD[f]][0],D1=EC[FD[f]][1];int e=p.ch[f];int U=(EC[e][0]==D0||EC[e][0]==D1)?EC[e][0]:EC[e][1],W=EC[e][0]==U?EC[e][1]:EC[e][0],VV=U==D0?D1:D0;grow(arms[a].ch[f],t.c[U],t.c[VV],t.c[W],sw^(f<2),next,T,nb);}}
void printTree(int ri,int a,int f){const Prod&p=rootp[ri];vector<TN>T;map<int,pair<int,int>>nb;TN t;for(int i=0;i<4;i++)t.c[i]=i;t.sw=0;t.p=&p;T.push_back(t);int next=4;
 {int D0=EC[FD[f]][0],D1=EC[FD[f]][1];int e=p.ch[f];int U=(EC[e][0]==D0||EC[e][0]==D1)?EC[e][0]:EC[e][1],W=EC[e][0]==U?EC[e][1]:EC[e][0],VV=U==D0?D1:D0;grow(a,U,VV,W,(f<2),next,T,nb);}
 printf("tree");for(auto&x:T){printf(" %d,%d,%d,%d,%d",x.c[0],x.c[1],x.c[2],x.c[3],x.sw);for(int g=0;g<4;g++)printf(",%d,%d",x.p->fs[g]>0?x.p->kind[g]:-1,x.p->fs[g]>0?x.p->neg[g]:0);printf(",%d",x.p->dm);}printf("\n");}
int modeOther(string m,int c,char**v){
 {ifstream in(v[3]);for(int i=0;i<12;i++)if(!(in>>Wt[i])){fprintf(stderr,"weights?\n");return 1;}}
 ll D=-1,cut=LLONG_MIN,EPS=0,stopBelow=0;int maxr=100000,want=12;bool stop=false,trees=false;
 for(int i=4;i<c;i++){string a=v[i];if(a=="open")D=atoll(v[++i]);else if(a=="eps")EPS=atoll(v[++i]);else if(a=="rounds")maxr=atoi(v[++i]);else if(a=="stopbelow"){stop=true;stopBelow=atoll(v[++i]);}else if(a=="trees")trees=true;else if(a=="want")want=atoi(v[++i]);}
 vector<ll>pw(prods.size());vector<array<int,4>>pv(prods.size());
 auto weight=[&](const Prod&p){ll s=p.dm?DMG[p.dm-1]:0;for(int f=0;f<4;f++)if(p.fs[f]>0)s+=Wt[1+p.kind[f]];return s;};
 auto mkviews=[&](const Prod&p,array<int,4>&V){for(int f=0;f<4;f++){V[f]=-1;if(p.fs[f]!=0)continue;BS mk(NW,0);for(auto*l:{&p.cond,&p.forb})for(auto&q:*l)if(q.need[f]>=0)mk[q.need[f]>>6]|=1ull<<(q.need[f]&63);V[f]=view(p.cb[f],mk);}};
 for(size_t i=0;i<prods.size();i++){pw[i]=weight(prods[i]);mkviews(prods[i],pv[i]);}
 vector<array<int,4>>rv(rootp.size());for(size_t i=0;i<rootp.size();i++)mkviews(rootp[i],rv[i]);
 vector<vector<int>>vb(80);for(size_t i=0;i<views.size();i++)vb[views[i].base].push_back(i);
 vector<int>fresh;ll total=0;
 auto addArm=[&](int base,BS&&s,ll cost,int prod,const int*ch)->bool{for(int a:byBase[base])if(arms[a].cost<=cost&&sub(arms[a].s,s))return false;
   auto&B=byBase[base];size_t w=0;for(size_t i=0;i<B.size();i++){int a=B[i];if(cost<=arms[a].cost&&sub(s,arms[a].s)){arms[a].alive=false;}else B[w++]=a;}B.resize(w);
   Arm x;x.s=move(s);x.cost=cost;x.prod=prod;for(int f=0;f<4;f++)x.ch[f]=ch?ch[f]:-1;x.alive=true;arms.push_back(x);B.push_back(arms.size()-1);fresh.push_back(arms.size()-1);return true;};
 if(D>=0)for(int b=0;b<80;b++)addArm(b,BS(NW,0),D,-1,0);
 ll best=LLONG_MAX;int nbad=0;auto t0=chrono::steady_clock::now();
 for(int r=0;r<maxr;r++){
  // views take the new arms
  vector<vector<int>>fb(80);for(int a:fresh)if(arms[a].alive){int b=arms[a].prod<0?-1:prods[arms[a].prod].base;if(b<0)b=a;fb[b].push_back(a);}
  fresh.clear();bool anyf=false;
  #pragma omp parallel for schedule(dynamic)
  for(size_t vi_=0;vi_<views.size();vi_++){View&V=views[vi_];V.nfresh=0;bool dd=false;for(auto&e:V.e)e.fresh=false;
   for(int a:fb[V.base]){BS s(NW);for(int i=0;i<NW;i++)s[i]=arms[a].s[i]&V.mask[i];ll co=arms[a].cost;bool dom=false;for(auto&e:V.e)if(!e.dead&&e.cost<=co&&sub(e.s,s)){dom=true;break;}if(dom)continue;
     for(auto&e:V.e)if(!e.dead&&co<=e.cost&&sub(s,e.s)){e.dead=true;dd=true;}V.e.push_back({s,co,a,true,false});}
   if(dd)V.e.erase(remove_if(V.e.begin(),V.e.end(),[](const Ent&e){return e.dead;}),V.e.end());
   stable_partition(V.e.begin(),V.e.end(),[](const Ent&e){return e.fresh;});for(auto&e:V.e)V.nfresh+=e.fresh;}
  for(auto&V:views)if(V.nfresh)anyf=true;
  // complete stars
  vector<tuple<ll,int,int,int>>bad;
  for(size_t i=0;i<rootp.size();i++){const Prod&p=rootp[i];if(p.dead)continue;static const BS none(NW,0);for(int f=0;f<4;f++){if(p.fs[f]!=0)continue;View&V=views[rv[i][f]];int no=0;for(int h=0;h<4;h++)no+=(h!=f&&p.fs[h]==0);for(int j=0;j<V.nfresh;j++){const BS*ch[4]={0,0,0,0};for(int h=0;h<4;h++)if(p.fs[h]==0)ch[h]=&none;ch[f]=&V.e[j].s;if(!combine(p,ch,0))continue;ll t=V.e[j].cost+weight(p)+Wt[0]+no*D;if(t<best)best=t;if(t<EPS)bad.push_back({t,(int)i,V.e[j].arm,f});}}}
  if(!bad.empty()){sort(bad.begin(),bad.end());set<Fe>seen;for(auto&[t,i,a,f]:bad){Fe fe{};int n=1,o=-1;for(int g=0;g<4;g++)o+=rootp[i].fs[g]==0;for(int g=0;g<4;g++)if(rootp[i].fs[g]>0)fe[rootp[i].kind[g]]++;starOf(a,fe,n,o);if(!seen.insert(fe).second)continue;int nd[4]={0,0,0,0};function<void(int)>cd=[&](int x){if(arms[x].prod<0)return;nd[prods[arms[x].prod].dm]++;for(int g=1;g<4;g++)if(prods[arms[x].prod].fs[g]==0)cd(arms[x].ch[g]);};cd(a);nd[rootp[i].dm]++;printf("star k %d open %d F %lld dmg %d %d %d :",n+3,o,t,nd[1],nd[2],nd[3]);for(int x:fe)printf(" %d",x);printf("\n");if(trees&&o==0&&n<900)printTree(i,a,f);if((int)seen.size()>=want)break;}fflush(stdout);if(stop&&best<stopBelow){printf("STOPPED round %d best %lld\n",r,best);return 0;}}
  size_t al=0,ve=0;for(auto&B:byBase)al+=B.size();for(auto&V:views)ve+=V.e.size();
  ll mn=0;for(auto&B:byBase)for(int a:B)mn=min(mn,arms[a].cost);
  fprintf(stderr,"round %d arms alive %zu made %zu views %zu entries %zu best %lld least arm %lld  %.0fs\n",r,al,arms.size(),views.size(),ve,best==LLONG_MAX?-1:best,mn,chrono::duration<double>(chrono::steady_clock::now()-t0).count());
  if(r>0&&!anyf&&getenv("DUMP")){ofstream o(getenv("DUMP"));auto bits=[&](const BS&b){string s;for(size_t e=0;e<EA.size();e++)if(has(b,e))s+=" "+to_string(e);return s;};
   for(int b=0;b<80;b++)for(int a:byBase[b])o<<"arm "<<b<<" "<<arms[a].cost<<bits(arms[a].s)<<"\n";
   for(int z=0;z<2;z++)for(auto&p:(z?rootp:prods)){if(p.dead)continue;o<<(z?"root ":"prod ")<<p.base<<" "<<weight(p)<<" |";for(int f=0;f<4;f++)o<<" "<<(p.fs[f]==0?p.cb[f]:-1);o<<" |";for(int e:p.own)o<<" "<<e;o<<" |";for(auto&q:p.cond){o<<" "<<q.e;for(int x:q.need)o<<" "<<x;}o<<" |";for(auto&q:p.forb)for(int x:q.need)o<<" "<<x;o<<"\n";}}
  if(r>0&&!anyf){printf("FIXED round %d least total %lld arms %zu least arm %lld\n",r,best,al,mn);return 0;}
  // new arms
  struct Cand{int base;BS s;ll cost;int prod;int ch[4];};
  int nt=omp_get_max_threads();vector<vector<Cand>>out(nt);
  #pragma omp parallel for schedule(dynamic,4)
  for(size_t i=0;i<prods.size();i++){const Prod&p=prods[i];if(p.dead)continue;auto&O=out[omp_get_thread_num()];int g[3],ng=0;for(int f=1;f<4;f++)if(p.fs[f]==0)g[ng++]=f;
   if(ng==0){if(r==0){Cand x;x.base=p.base;const BS*ch[4]={0,0,0,0};if(!combine(p,ch,&x.s))continue;x.cost=pw[i];x.prod=i;for(int&y:x.ch)y=-1;O.push_back(x);}continue;}
   View*V[3];bool em=false;for(int j=0;j<ng;j++){V[j]=&views[pv[i][g[j]]];em|=V[j]->e.empty();}if(em)continue;
   unordered_map<BS,int,H>loc;vector<Cand>L;
   for(int first=0;first<ng;first++){ // first = first glued face with a fresh entry
    size_t lo[3]={0,0,0},hi[3]={1,1,1};for(int j=0;j<ng;j++){lo[j]=j<first?V[j]->nfresh:0;hi[j]=j==first?V[j]->nfresh:V[j]->e.size();}
    const BS*ch[4]={0,0,0,0};BS s;for(size_t a=lo[0];a<hi[0];a++){ch[g[0]]=&V[0]->e[a].s;for(size_t b=lo[1];b<hi[1];b++){if(ng>1)ch[g[1]]=&V[1]->e[b].s;for(size_t d=lo[2];d<hi[2];d++){if(ng>2)ch[g[2]]=&V[2]->e[d].s;
      if(!combine(p,ch,&s))continue;ll co=pw[i]+V[0]->e[a].cost+(ng>1?V[1]->e[b].cost:0)+(ng>2?V[2]->e[d].cost:0);
      auto it=loc.find(s);if(it!=loc.end()&&L[it->second].cost<=co)continue;Cand x;x.base=p.base;x.s=s;x.cost=co;x.prod=i;for(int&y:x.ch)y=-1;x.ch[g[0]]=V[0]->e[a].arm;if(ng>1)x.ch[g[1]]=V[1]->e[b].arm;if(ng>2)x.ch[g[2]]=V[2]->e[d].arm;
      if(it!=loc.end())L[it->second]=x;else{loc[s]=L.size();L.push_back(x);}}}}}
   for(auto&x:L){bool dom=false;for(int a:byBase[x.base])if(arms[a].cost<=x.cost&&sub(arms[a].s,x.s)){dom=true;break;}if(!dom)O.push_back(x);} }
  vector<Cand*>all;for(auto&O:out)for(auto&x:O)all.push_back(&x);sort(all.begin(),all.end(),[](Cand*a,Cand*b){return tie(a->cost,a->base,a->prod,a->s)<tie(b->cost,b->base,b->prod,b->s);});
  for(Cand*x:all)addArm(x->base,move(x->s),x->cost,x->prod,x->ch);
 }
 return 0;}
