// modes: count (exact numbers of rooted stars by features, small k), eval (is a given star free of patterns), fix (fixed point for all degrees)
typedef array<short,10> Fe;
struct Out{bool ok;BS s;};
bool combine(const Prod&p,const BS*const ch[4],BS*res){auto sat=[&](const Prod::C&c){for(int f=0;f<4;f++)if(c.need[f]>=0&&!has(*ch[f],c.need[f]))return false;return true;};
 for(auto&c:p.forb)if(sat(c))return false;if(res){res->assign(NW,0);for(int e:p.own)(*res)[e>>6]|=1ull<<(e&63);for(auto&c:p.cond)if(sat(c))(*res)[c.e>>6]|=1ull<<(c.e&63);}return true;}
void modeCount(int K){ // arms[n][base]: map (set,features)->number
 typedef map<pair<BS,Fe>,ll> M;vector<vector<M>>A(K,vector<M>(96));
 auto run=[&](const Prod&p,int n,function<void(const BS*const*,const Fe&,ll)>cb){ // children sizes sum n-1
  if(p.dead)return;vi g;Fe f0{};for(int f=0;f<4;f++){if(p.fs[f]==0)g.push_back(f);else if(p.fs[f]>0)f0[p.kind[f]]++;}
  const BS*ch[4]={0,0,0,0};function<void(size_t,int,Fe,ll)>rec=[&](size_t i,int left,Fe fe,ll num){if(i==g.size()){if(left==0)cb(ch,fe,num);return;}
   int lo=(i+1==g.size())?left:1;for(int m=max(lo,1);m<=left-(int)(g.size()-i-1);m++)for(auto&kv:A[m][p.cb[g[i]]]){ch[g[i]]=&kv.first.first;Fe z=fe;for(int t=0;t<10;t++)z[t]+=kv.first.second[t];rec(i+1,left-m,z,num*kv.second);}};
  rec(0,n-1,f0,1);};
 for(int n=1;n<=K-3;n++){ if(n>=2){map<Fe,ll>R;for(auto&p:rootp)run(p,n,[&](const BS*const*ch,const Fe&fe,ll c){if(combine(p,ch,0))R[fe]+=c;});
   for(auto&kv:R){printf("k %d",n+3);for(int x:kv.first)printf(" %d",x);printf(" : %lld\n",kv.second);}}
  if(n<K-3)for(auto&p:prods)run(p,n,[&](const BS*const*ch,const Fe&fe,ll c){BS s;if(combine(p,ch,&s))A[n][p.base][{s,fe}]+=c;});}}
