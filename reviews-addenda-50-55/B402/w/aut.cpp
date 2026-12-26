// own tree automaton for (H), all degrees. usage: aut D
#include "hlib.h"
struct Need{int st;int kind;int pos;bool hid;}; // st 0 free,1 glued,2 clean ; kind 0 any,1 '5',2 X,3 1:pos(x=0,y=1,z=2)
struct Node{Need n[4];bool ring[4];int nb[4];int nr[4];}; // nb neighbour node, nr=neighbour's entry face
struct Rule{Node N;int ent;int ch[4];int res;int rho;int m;}; // ent -1.. : entry face(0..3 in this frame) ; ch class per face or -1 ; res class or -1 violation
vector<Rule> R;map<string,int> cls;vector<int> cmax;
struct PP{int id,rho,m;Node nd[12];};vector<PP> Q;
void build(){for(auto&p:P){PP q;q.id=p.id;q.rho=p.rho;q.m=p.m;map<pair<int,int>,int> ringpairs;
  auto addS=[&](int a,int b){ringpairs[{min(a,b),max(a,b)}]=1;};for(auto&o:p.o){if(o.t==3)addS(o.c[0],o.c[1]);if(o.t==2){addS(o.c[0],o.c[1]);addS(o.c[0],o.c[2]);}}
  map<pair<int,int>,int> seen;map<vector<int>,int> tri;
  for(int i=0;i<p.m;i++){Node&n=q.nd[i];for(int f=0;f<4;f++){n.n[f]={0,0,0,false};n.nb[f]=p.nb[i][f];n.nr[f]=-1;if(p.nb[i][f]>=0){n.n[f].st=1;int j=p.nb[i][f];for(int g=0;g<4;g++)if(p.nb[j][g]==i)n.nr[f]=g;}
     int a=p.nd[i][f],b=p.nd[i][(f+1)%4];n.ring[f]=ringpairs.count({min(a,b),max(a,b)});if(n.ring[f])seen[{min(a,b),max(a,b)}]=1;}
    for(auto&o:p.o)if(o.t<3)for(int f=0;f<4;f++){if(f%2!=o.s)continue;int c=0;for(int k=0;k<4;k++)if(k!=f)for(int l=0;l<3;l++)c+=o.c[l]==p.nd[i][k];if(c!=3)continue;Need&N=n.n[f];if(N.st==1)abort();N.st=2;if(o.t>=1)N.hid=true;int kk=o.kind,ps=0;if(kk==3){for(int l=0;l<3;l++)if(p.nd[i][(f+1+l)%4]==o.c[0])ps=l;}if(o.t==2&&p.nd[i][(f+2)%4]!=o.c[0])abort();if(kk){if(N.kind&&(N.kind!=kk||N.pos!=ps))abort();N.kind=kk;N.pos=ps;}}}
  if(seen.size()!=ringpairs.size()){fprintf(stderr,"ring pair not a side p%d\n",p.id);abort();}
  Q.push_back(q);}
 // classes: node i entered through face e, frame rotated so that e in {0,1}
 function<string(PP&,int,int)> str=[&](PP&q,int i,int e)->string{int r=e>=2?2:0;Node&n=q.nd[i];string s="("+to_string(e%2);for(int f=0;f<4;f++){int F=(f+r)%4;s+=n.ring[F]?"R":"-";if(F==e){s+="e";continue;}Need&N=n.n[F];if(N.st==1)s+=str(q,n.nb[F],n.nr[F]);else if(N.st==2)s+="c"+to_string(N.kind)+to_string(N.pos)+(N.hid?"h":"");else s+=".";}return s+")";};
 auto cl=[&](PP&q,int i,int e){string s=str(q,i,e);auto it=cls.find(s);if(it==cls.end()){it=cls.insert({s,(int)cls.size()}).first;cmax.push_back(0);}cmax[it->second]=max(cmax[it->second],q.rho);return it->second;};
 set<string> have;
 for(auto&q:Q)for(int i=0;i<q.m;i++)for(int e=-1;e<4;e++){if(e>=0&&q.nd[i].n[e].st==2)continue; // listed border face cannot be the entry
   bool up=e>=0&&q.nd[i].n[e].st==1;
   for(int r=0;r<4;r+=2){Rule u;u.ent=e<0?-1:(e+4-r)%4;for(int f=0;f<4;f++){int F=(f+r)%4;u.N.n[f]=q.nd[i].n[F];u.N.ring[f]=q.nd[i].ring[F];u.ch[f]=(F!=e&&q.nd[i].n[F].st==1)?cl(q,q.nd[i].nb[F],q.nd[i].nr[F]):-1;}
    u.rho=q.rho;u.m=q.m;u.res=up?cl(q,i,e):-1;if(up)u.rho=0;
    string k=to_string(u.ent)+"|"+to_string(u.res)+"|"+to_string(u.rho);for(int f=0;f<4;f++)k+="|"+to_string(u.ch[f])+","+(u.N.ring[f]?"R":"-")+to_string(u.N.n[f].st)+to_string(u.N.n[f].kind)+to_string(u.N.n[f].pos)+(u.N.n[f].hid?"h":"");
    if(have.insert(k).second)R.push_back(u);}}
 fprintf(stderr,"classes %zu rules %zu\n",cls.size(),R.size());}
bool local(const Rule&u,const Pr&p){for(int f=0;f<4;f++){if(u.N.ring[f]&&p.side[f]!=0)return false;const Need&n=u.N.n[f];if(n.st==0)continue;const Face&g=p.f[f];if(n.st==1){if(g.st!=0)return false;continue;}if(g.st!=1)return false;if(n.hid&&!g.hid)return false;if(n.kind==1&&g.pat!=0)return false;if(n.kind==2&&g.pat!=1)return false;if(n.kind==3&&g.pat!=2+n.pos)return false;}return true;}
struct CR{short ch[3];short res;short rho;}; // compact rule, children slots
struct CP{float cost;int n;int st[3];int dmg;int rl;}; // rl index of rule list
vector<vector<CR>> RL;map<vector<array<short,5>>,int> rlid;
struct S{D c;vector<int> m;int gen;bool alive;};vector<S> V[NS];
bool leq(const vector<int>&a,const vector<int>&b){ // a at least as good as b : every item of a is in b with dmg_a>=dmg_b
 size_t j=0;for(int x:a){while(j<b.size()&&(b[j]>>2)<(x>>2))j++;if(j==b.size()||(b[j]>>2)!=(x>>2)||(x&3)<(b[j]&3))return false;}return true;}
long ins=0;int gen_=0;bool changed;
void insert(int st,D c,vector<int>&m){for(auto&s:V[st])if(s.alive&&s.c<=c+1e-9&&leq(s.m,m))return;for(auto&s:V[st])if(s.alive&&c<=s.c&&leq(m,s.m))s.alive=false;V[st].push_back({c,m,gen_,true});ins++;changed=true;}
int lk(const vector<int>&m,int c){for(int x:m){if((x>>2)==c)return x&3;}return -1;}
// evaluate: returns false if violated
bool eval(const CP&p,const S**ch,vector<int>&out){out.clear();for(auto&r:RL[p.rl]){int d=p.dmg;bool ok=true;for(int k=0;k<p.n&&ok;k++)if(r.ch[k]>=0){int z=lk(ch[k]->m,r.ch[k]);if(z<0)ok=false;else d+=z;}if(!ok)continue;if(r.res<0){if(d<r.rho)return false;}else if(d<cmax[r.res]){out.push_back(r.res*4+d);}}
 sort(out.begin(),out.end());size_t w=0;for(size_t i=0;i<out.size();i++){if(w&&(out[w-1]>>2)==(out[i]>>2))continue;out[w++]=out[i];}out.resize(w);return true;}
vector<CP> comp(vector<Pr>&L,D cap,bool root){ // compress
 map<vector<int>,D> best;vector<int> dummy;
 // index rules by entry
 for(auto&p:L){if(p.cost>cap)continue;vector<int> g;for(int f=0;f<4;f++)if(f!=p.f0&&p.f[f].st==0)g.push_back(f);if(root&&g.size()!=1)continue;
  vector<array<short,5>> rl;if(!p.dirty)for(auto&u:R){if(u.ent!=(root?-1:p.f0))continue;if(!local(u,p))continue;array<short,5>a={-1,-1,-1,(short)u.res,(short)u.rho};for(size_t k=0;k<g.size();k++)a[k]=u.ch[g[k]];rl.push_back(a);}
  if(!root&&!p.dirty){ // patterns whose top is this tetra but entry face unlisted : have ent=f0,res=-1 (included above)
  }
  sort(rl.begin(),rl.end());rl.erase(unique(rl.begin(),rl.end()),rl.end());auto it=rlid.find(rl);if(it==rlid.end()){it=rlid.insert({rl,(int)RL.size()}).first;vector<CR> v;for(auto&a:rl)v.push_back({{a[0],a[1],a[2]},a[3],a[4]});RL.push_back(v);}
  vector<int> key={it->second,rl.empty()?0:p.dmg};for(int f:g)key.push_back(stOf(p,f));auto b=best.find(key);if(b==best.end())best[key]=p.cost;else b->second=min(b->second,(D)p.cost);}
 vector<CP> o;for(auto&b:best){CP c;c.cost=b.second;c.rl=b.first[0];c.dmg=b.first[1];c.n=b.first.size()-2;for(int k=0;k<c.n;k++)c.st[k]=b.first[k+2];o.push_back(c);}
 sort(o.begin(),o.end(),[](const CP&a,const CP&b){return a.cost<b.cost;});return o;}
int main(int c,char**v){D Dd=atof(v[1]);int drop=c>2?atoi(v[2]):-1;ifstream f("weights.json");string s((istreambuf_iterator<char>(f)),{});auto ge=[&](string k){size_t i=s.find("\""+k+"\":");i=s.find('"',i+k.size()+3)+1;D x,y;sscanf(s.c_str()+i,"%lf/%lf",&x,&y);return x/y;};
 c0=ge("c0");wm=ge("m");wu=ge("u");wa1=ge("a1");wa2=ge("a2");wM=ge("M");wXb=ge("Xb");wh=ge("h");wb2=ge("b2");wbs=ge("bs");wbi=ge("bi");wOM=ge("OM");
 mktab(false);rd("patterns.pat");if(drop>=0){vector<Pat>Z;for(auto&p:P)if(p.id!=drop)Z.push_back(p);P=Z;}build();
 D low=-3;vector<CP> pr[NS];size_t z=0;for(int s=0;s<NS;s++){mkprod(s);if(prod[s].empty())continue;pr[s]=comp(prod[s],Dd+6,false);z+=pr[s].size();vector<Pr>().swap(prod[s]);}
 fprintf(stderr,"compressed productions %zu rule lists %zu\n",z,RL.size());
 int sdn[4]={-1,-1,-1,-1};vector<Pr> root;gen(0,0,0,0,0,0,sdn,-1,0,root);auto rt=comp(root,1e9,true);fprintf(stderr,"roots %zu\n",rt.size());
 vector<int> e;for(int s=0;s<NS;s++)if(!pr[s].empty())V[s].push_back({Dd,e,0,true});
 auto T0=chrono::steady_clock::now();vector<int> out;
 for(gen_=1;gen_<400;gen_++){changed=false;long combos=0;D mn=1e9;
  // children sorted by cost
  vector<vector<const S*>> C(NS);vector<vector<S>> cp(NS);for(int s=0;s<NS;s++){for(auto&x:V[s])if(x.alive)cp[s].push_back(x);sort(cp[s].begin(),cp[s].end(),[](const S&a,const S&b){return a.c<b.c;});for(auto&x:cp[s]){C[s].push_back(&x);mn=min(mn,x.c);}V[s]=cp[s];}
  size_t tot=0;for(int s=0;s<NS;s++)tot+=C[s].size();
  // closed value
  D cl=1e9;for(auto&p:rt)for(auto x:C[p.st[0]]){if(p.cost+x->c>=cl)break;const S*ch[3]={x,0,0};if(eval(p,ch,out))cl=p.cost+x->c;}
  printf("round %d states %zu least open %.6f closed %.6f  (%.0fs)\n",gen_,tot,mn,cl-c0,chrono::duration<D>(chrono::steady_clock::now()-T0).count());fflush(stdout);
  auto capof=[&](int s){D z=Dd;for(auto&x:V[s])if(x.alive&&x.m.empty())z=min(z,x.c);return z;};
  // new-only sorted lists
  vector<vector<const S*>> Nw(NS),Ol(NS);for(int s=0;s<NS;s++)for(auto x:C[s])(x->gen==gen_-1?Nw:Ol)[s].push_back(x);
  for(int s=0;s<NS;s++){if(pr[s].empty())continue;D cap=capof(s);
   for(auto&p:pr[s]){if(p.cost-6>=cap)break;const S*ch[3]={0,0,0};
    auto leaf=[&](D w){combos++;if(eval(p,ch,out)){vector<int> m=out;insert(s,w,m);if(m.empty()&&w<cap)cap=w;}};
    if(p.n==0){if(gen_==1&&p.cost<cap)leaf(p.cost);continue;}
    // pick position of the first new child : earlier ones old, later ones any
    for(int t=0;t<p.n;t++){const vector<const S*>*l[3];bool em=false;D mm[4]={0,0,0,0};for(int k=0;k<p.n;k++){l[k]=k<t?&Ol[p.st[k]]:k==t?&Nw[p.st[k]]:&C[p.st[k]];if(l[k]->empty())em=true;}if(em)continue;for(int k=p.n-1;k>=0;k--)mm[k]=mm[k+1]+(*l[k])[0]->c;
     if(p.cost+mm[0]>=cap)continue;
     for(auto x:*l[0]){D w0=p.cost+x->c;if(w0+mm[1]>=cap)break;ch[0]=x;if(p.n==1){leaf(w0);continue;}
      for(auto y:*l[1]){D w1=w0+y->c;if(w1+mm[2]>=cap)break;ch[1]=y;if(p.n==2){leaf(w1);continue;}
       for(auto z_:*l[2]){D w2=w1+z_->c;if(w2>=cap)break;ch[2]=z_;leaf(w2);}}}}}
   vector<S> kk;for(auto&x:V[s])if(x.alive)kk.push_back(x);V[s].swap(kk);}
  if(!changed){printf("FIXED. combos last %ld\n",combos);break;}printf("   combos %ld inserts %ld\n",combos,ins);}
}
