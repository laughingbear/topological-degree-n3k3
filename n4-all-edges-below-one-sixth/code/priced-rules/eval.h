// eval: stars from stdin "k n  tets(4n)  m  triangles: fan a b c surf nneg (x y)*": prints 1 if the automaton lets the star through, else 0
struct SS{int k;vector<array<int,4>>T;map<array<int,3>,array<int,2>>tri;map<pair<int,int>,int>neg;set<pair<int,int>>side[2];};
map<vector<int>,vector<int>> pIx,rIx;
vector<int> pk(const Prod&p){vector<int>v(p.lab,p.lab+4);v.push_back(p.ac);v.push_back(p.bd);for(int f=0;f<4;f++){v.push_back(p.fs[f]);v.push_back(p.fs[f]==0?p.ch[f]:-1);}return v;}
bool frameProd(SS&S,const array<int,4>&fr,int sw,int entry,Prod&p,array<int,4>nb[4]){auto srt=[](int a,int b){return a<b?make_pair(a,b):make_pair(b,a);};
 set<int>me(fr.begin(),fr.end());auto lb=[&](int x,int y){int d=(x-y+S.k)%S.k;if(d==1||d==S.k-1)return 0;auto e=srt(x,y);int s=S.side[0].count(e)?0:1;int z=S.neg[e];auto arc=[&](int c){return c>e.first&&c<e.second;};int o=-1;for(int c:fr)if(c!=x&&c!=y)o=c;bool in=arc(z)==arc(o);s^=sw;return s==0?(in?2:1):(in?3:4);};
 for(int e=0;e<4;e++)p.lab[e]=lb(fr[EC[e][0]],fr[EC[e][1]]);
 {auto e=srt(fr[0],fr[2]);int z=S.neg[e];auto arc=[&](int c){return c>e.first&&c<e.second;};p.ac=arc(z)==arc(fr[1])?0:1;}
 {auto e=srt(fr[1],fr[3]);int z=S.neg[e];auto arc=[&](int c){return c>e.first&&c<e.second;};p.bd=arc(z)==arc(fr[2])?1:0;}
 for(int f=0;f<4;f++){array<int,3>t={fr[FC[f][0]],fr[FC[f][1]],fr[FC[f][2]]};sort(t.begin(),t.end());p.ch[f]=-1;if(f==entry){p.fs[f]=-1;continue;}auto it=S.tri.find(t);if(it!=S.tri.end()){p.fs[f]=it->second[1]?2:1;continue;}
  p.fs[f]=0;for(auto&U:S.T){set<int>u(U.begin(),U.end());if(u==me)continue;if(!(u.count(t[0])&&u.count(t[1])&&u.count(t[2])))continue;
   // diagonal of U inside t that is a side of the other kind
   int D0=EC[FD[f]][0],D1=EC[FD[f]][1];for(int e:FE[f]){int l=p.lab[e];vector<int>w(U.begin(),U.end());sort(w.begin(),w.end());auto e2=srt(fr[EC[e][0]],fr[EC[e][1]]);bool diag=(e2==make_pair(w[0],w[2])||e2==make_pair(w[1],w[3]));if(diag&&l){p.ch[f]=e;int Ux=(EC[e][0]==D0||EC[e][0]==D1)?EC[e][0]:EC[e][1],W=EC[e][0]==Ux?EC[e][1]:EC[e][0],V=Ux==D0?D1:D0;int d=-1;for(int c:U)if(c!=t[0]&&c!=t[1]&&c!=t[2])d=c;nb[f]={fr[Ux],fr[V],fr[W],d};}}}
  if(p.ch[f]<0)return false;}
 return true;}
vector<pair<int,BS>> evalArm(SS&S,array<int,4>fr,int sw){Prod q;array<int,4>nb[4];vector<pair<int,BS>>R;if(!frameProd(S,fr,sw,0,q,nb))return R;vector<pair<int,BS>>C[4];for(int f=1;f<4;f++)if(q.fs[f]==0)C[f]=evalArm(S,nb[f],sw^(f<2));
 for(int i:pIx[pk(q)]){const Prod&p=prods[i];vector<const BS*>o[4];for(int f=0;f<4;f++){if(p.fs[f]==0){for(auto&c:C[f])if(c.first==p.cb[f])o[f].push_back(&c.second);}else o[f].push_back(0);}
  for(auto a:o[1])for(auto b:o[2])for(auto c:o[3]){const BS*ch[4]={0,a,b,c};BS s;if(combine(p,ch,&s))R.push_back({p.base,s});}}return R;}
int modeEval(){for(size_t i=0;i<prods.size();i++)pIx[pk(prods[i])].push_back(i);for(size_t i=0;i<rootp.size();i++)rIx[pk(rootp[i])].push_back(i);
 SS S;int n;while(scanf("%d %d",&S.k,&n)==2){S.T.assign(n,{});S.tri.clear();S.neg.clear();S.side[0].clear();S.side[1].clear();for(auto&t:S.T)for(int&x:t)scanf("%d",&x);int m;scanf("%d",&m);while(m--){int f,a[3],s,nn;scanf("%d %d %d %d %d %d",&f,a,a+1,a+2,&s,&nn);array<int,3>t={a[0],a[1],a[2]};S.tri[t]={f,s};for(int i=0;i<3;i++)for(int j=i+1;j<3;j++)S.side[f].insert({a[i],a[j]});while(nn--){int x,y;scanf("%d %d",&x,&y);int z=a[0]+a[1]+a[2]-x-y;S.neg[{x,y}]=z;}}
  // root: a leaf, frame with ac a side of fan 1
  int ok=0;for(auto&T:S.T){int g=0;vector<int>w(T.begin(),T.end());sort(w.begin(),w.end());for(int i=0;i<4;i++){array<int,3>t;int z=0;for(int j=0;j<4;j++)if(j!=i)t[z++]=w[j];g+=!S.tri.count(t);}if(g!=1)continue;
   array<int,4>fr={w[0],w[1],w[2],w[3]};if(!S.side[1].count({w[0],w[2]}))fr={w[1],w[2],w[3],w[0]};Prod q;array<int,4>nb[4];if(!frameProd(S,fr,0,-1,q,nb)){ok=-1;break;}int f=0;while(q.fs[f]!=0)f++;auto C=evalArm(S,nb[f],(f<2));
   for(int i:rIx[pk(q)])for(auto&c:C)if(c.first==rootp[i].cb[f]){const BS*ch[4]={0,0,0,0};ch[f]=&c.second;if(combine(rootp[i],ch,0))ok=1;}break;}
  printf("%d\n",ok);fflush(stdout);}return 0;}
