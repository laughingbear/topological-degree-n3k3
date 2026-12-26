// small CDCL solver with lazy 3-term Grassmann-Pluecker clauses (uniform chirotope rank 4, variables identified by a class map)
#include <bits/stdc++.h>
using namespace std; typedef vector<int> VI;
// literals: 2v (true), 2v+1 (false), v from 0
struct Cl{vector<int> l;float act;bool learnt;};
struct W{int c,b;};
int nv;vector<Cl*> cls;vector<vector<W>> wt;vector<signed char> val;VI lev,reason,trail,tlim,seen;size_t qh=0;vector<double> act;double inc=1;vector<char> ph;
vector<Cl*> pool; bool ok=true; vector<int> learntIdx;
VI heap,hpos;
bool lt(int a,int b){return act[a]>act[b];}
void up(int i){int x=heap[i];while(i){int p=(i-1)/2;if(!lt(x,heap[p]))break;heap[i]=heap[p];hpos[heap[i]]=i;i=p;}heap[i]=x;hpos[x]=i;}
void down(int i){int x=heap[i];int n=heap.size();while(2*i+1<n){int c=2*i+1;if(c+1<n&&lt(heap[c+1],heap[c]))c++;if(!lt(heap[c],x))break;heap[i]=heap[c];hpos[heap[i]]=i;i=c;}heap[i]=x;hpos[x]=i;}
void hins(int v){if(hpos[v]>=0)return;hpos[v]=heap.size();heap.push_back(v);up(hpos[v]);}
int hpop(){int x=heap[0];int y=heap.back();heap.pop_back();hpos[x]=-1;if(heap.size()){heap[0]=y;hpos[y]=0;down(0);}return x;}
inline int V(int l){int v=val[l>>1];return v<0?-1:(v^(l&1));} // 1 true 0 false -1 un
void enq(int l,int r){val[l>>1]=!(l&1);lev[l>>1]=tlim.size();reason[l>>1]=r;trail.push_back(l);}
void attach(int c){auto&l=cls[c]->l;wt[l[0]].push_back({c,l[1]});wt[l[1]].push_back({c,l[0]});} // watch lists indexed by literal; visited when literal becomes false
int prop(){
  while(qh<trail.size()){int p=trail[qh++]^1;auto&w=wt[p];size_t i=0,j=0;
    for(;i<w.size();){W x=w[i++];if(V(x.b)==1){w[j++]=x;continue;}
      Cl*c=cls[x.c];if(!c)continue;auto&l=c->l;if(l[0]==p)swap(l[0],l[1]);
      if(l[0]!=x.b&&V(l[0])==1){w[j++]={x.c,l[0]};continue;}
      bool f=false;for(size_t k=2;k<l.size();k++)if(V(l[k])!=0){swap(l[1],l[k]);wt[l[1]].push_back({x.c,l[0]});f=true;break;}
      if(f)continue;w[j++]={x.c,l[0]};
      if(V(l[0])==0){while(i<w.size())w[j++]=w[i++];w.resize(j);qh=trail.size();return x.c;}
      enq(l[0],x.c);}
    w.resize(j);}
  return -1;}
void bump(int v){if((act[v]+=inc)>1e100){for(auto&a:act)a*=1e-100;inc*=1e-100;}if(hpos[v]>=0)up(hpos[v]);}
void cancel(int L){if((int)tlim.size()<=L)return;for(int i=trail.size()-1;i>=tlim[L];i--){int v=trail[i]>>1;ph[v]=val[v];val[v]=-1;reason[v]=-1;hins(v);}trail.resize(tlim[L]);tlim.resize(L);qh=trail.size();}
int analyze(int c,VI&out){out.assign(1,0);int cnt=0,p=-1,i=trail.size()-1;VI cl;
  do{for(int q:cls[c]->l)if(q!=p&&!seen[q>>1]&&lev[q>>1]>0){int v=q>>1;seen[v]=1;cl.push_back(v);bump(v);if(lev[v]>=(int)tlim.size())cnt++;else out.push_back(q);}
    if(cls[c]->learnt)cls[c]->act+=1;
    while(!seen[trail[i]>>1])i--;p=trail[i--];c=reason[p>>1];seen[p>>1]=0;cnt--;}while(cnt>0);
  out[0]=p^1;
  // minimise (local)
  size_t j=1;for(size_t k=1;k<out.size();k++){int r=reason[out[k]>>1];bool red=r>=0;if(red)for(int q:cls[r]->l)if(q!=(out[k]^1)&&!seen[q>>1]&&lev[q>>1]>0){red=false;break;}if(!red)out[j++]=out[k];}
  out.resize(j);for(int v:cl)seen[v]=0;int bl=0;if(out.size()>1){int m=1;for(size_t k=2;k<out.size();k++)if(lev[out[k]>>1]>lev[out[m]>>1])m=k;swap(out[1],out[m]);bl=lev[out[1]>>1];}return bl;}
bool addc(VI l){ // at level 0
  sort(l.begin(),l.end());l.erase(unique(l.begin(),l.end()),l.end());VI o;for(size_t i=0;i<l.size();i++){if(i+1<l.size()&&l[i+1]==(l[i]^1))return true;int v=V(l[i]);if(v==1)return true;if(v<0)o.push_back(l[i]);}
  if(o.empty())return ok=false;if(o.size()==1){enq(o[0],-1);if(prop()>=0)return ok=false;return true;}
  cls.push_back(new Cl{o,0,false});attach(cls.size()-1);return true;}
void reduce(){vector<int> L;for(int c:learntIdx)if(cls[c])L.push_back(c);sort(L.begin(),L.end(),[](int a,int b){return cls[a]->act<cls[b]->act;});
  vector<char> lock(0);set<int> rs;for(int l:trail)if(reason[l>>1]>=0)rs.insert(reason[l>>1]);
  size_t h=L.size()/2;for(size_t i=0;i<L.size();i++){int c=L[i];if(i<h&&cls[c]->l.size()>2&&!rs.count(c)){delete cls[c];cls[c]=nullptr;L[i]=-1;}else cls[c]->act*=0.5;}
  learntIdx.clear();for(int c:L)if(c>=0)learntIdx.push_back(c);
  for(auto&w:wt){size_t j=0;for(auto&x:w)if(cls[x.c])w[j++]=x;w.resize(j);}}
double T0;double now(){return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();}
long confl=0;size_t maxl=20000;
int solve(double lim){ // 1 sat 0 unsat -1 time
  if(!ok)return 0;long rc=0;int rn=1;auto luby=[](int x){int k;for(k=1;(1<<k)-1<x;k++);while((1<<k)-1!=x){x-=(1<<(k-1))-1;for(k=1;(1<<k)-1<x;k++);}return 1<<(k-1);};long next=100*luby(rn);
  while(1){int c=prop();if(c>=0){confl++;rc++;if(tlim.empty()){ok=false;return 0;}VI o;int bl=analyze(c,o);cancel(bl);if(o.size()==1)enq(o[0],-1);else{cls.push_back(new Cl{o,1,true});int id=cls.size()-1;learntIdx.push_back(id);attach(id);enq(o[0],id);}inc/=0.95;
      if((confl&1023)==0&&now()-T0>lim)return -1;}
    else{if(rc>=next){cancel(0);rc=0;next=100*luby(++rn);if(learntIdx.size()>maxl){reduce();maxl=maxl*1.05;}continue;}
      int v=-1;while(heap.size()){v=hpop();if(val[v]<0)break;v=-1;}if(v<0)return 1;tlim.push_back(trail.size());enq(2*v+(ph[v]?0:1),-1);}}}
int main(int argc,char**argv){ // file: n nv ; C(n,4) signed vars (1-based) lexicographic ; then protocol on stdin
  ifstream f(argv[1]);int n,nv0;f>>n>>nv0;nv=nv0;int gp=argc>2?atoi(argv[2]):1;
  vector<int> id(n*n*n*n,0);for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)for(int c=b+1;c<n;c++)for(int d=c+1;d<n;d++)f>>id[((a*n+b)*n+c)*n+d];
  int NV=nv+200000; NV=nv; wt.resize(2*NV);val.assign(NV,-1);lev.assign(NV,0);reason.assign(NV,-1);seen.assign(NV,0);act.assign(NV,0);ph.assign(NV,0);hpos.assign(NV,-1);
  mt19937 rg(argc>3?atoi(argv[3]):1);for(int i=0;i<NV;i++){ph[i]=rg()&1;act[i]=1e-6*(rg()%1000);}for(int i=0;i<NV;i++)hins(i);
  auto chi=[&](int a,int b,int c,int d){int x[4]={a,b,c,d};int s=1;for(int i=0;i<4;i++)for(int j=0;j<3-i;j++)if(x[j]>x[j+1]){swap(x[j],x[j+1]);s=-s;}return s*id[((x[0]*n+x[1])*n+x[2])*n+x[3]];};
  auto mv=[&](int l){return (val[abs(l)-1]==1)==(l>0);}; // truth of signed lit
  auto L=[&](int l){return l>0?2*(l-1):2*(-l-1)+1;};
  if(argc>4&&atoi(argv[4])){set<array<int,6>> all;for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)for(int p=0;p<n;p++)if(p!=a&&p!=b)for(int q=p+1;q<n;q++)if(q!=a&&q!=b)for(int u=q+1;u<n;u++)if(u!=a&&u!=b)for(int v=u+1;v<n;v++)if(v!=a&&v!=b){array<int,6> g={chi(a,b,p,q),chi(a,b,u,v),chi(a,b,p,u),chi(a,b,q,v),chi(a,b,p,v),chi(a,b,q,u)};if(!all.insert(g).second)continue;
    for(int m=0;m<16;m++){int t=m&1?1:-1,x=m&2?1:-1,y=m&4?1:-1,z=m&8?1:-1;addc({L(-x*g[0]),L(-x*t*g[1]),L(-y*g[2]),L(y*t*g[3]),L(-z*g[4]),L(-z*t*g[5])});}}}
  string s;while(cin>>s){
    if(s=="C"){VI l;int x;while(cin>>x&&x)l.push_back(L(x));cancel(0);addc(l);}
    else if(s=="S"){double lim;cin>>lim;T0=now();long rounds=0,added=0;int r;
      while(1){r=solve(lim);if(r!=1||!gp)break;rounds++;
        // check GP
        set<array<int,6>> viol;size_t cap=rounds<30?300:3000;static int off=0;
        VI ord(n*n);iota(ord.begin(),ord.end(),0);shuffle(ord.begin(),ord.end(),rg);
        for(int ab:ord){int a=ab/n,b=ab%n;if(a>=b)continue;if(viol.size()>=cap)break;
          // sign table
          static vector<int> t;t.assign(n*n,0);for(int p=0;p<n;p++)for(int q=p+1;q<n;q++)if(p!=a&&p!=b&&q!=a&&q!=b)t[p*n+q]=chi(a,b,p,q);
          int got=0;
          for(int p=0;p<n&&got<200;p++)if(p!=a&&p!=b)for(int q=p+1;q<n;q++)if(q!=a&&q!=b)for(int u=q+1;u<n;u++)if(u!=a&&u!=b)for(int v=u+1;v<n;v++)if(v!=a&&v!=b){
            int l1=t[p*n+q],l2=t[u*n+v],l3=t[p*n+u],l4=t[q*n+v],l5=t[p*n+v],l6=t[q*n+u];
            bool A=mv(l1)==mv(l2),B=mv(l3)!=mv(l4),C=mv(l5)==mv(l6);if(A==B&&B==C){if(viol.insert({l1,l2,l3,l4,l5,l6}).second)got++;}}}
        if(viol.empty())break;added+=viol.size();cancel(0);
        for(auto&g:viol)for(int m=0;m<16;m++){int t=m&1?1:-1,x=m&2?1:-1,y=m&4?1:-1,z=m&8?1:-1;addc({L(-x*g[0]),L(-x*t*g[1]),L(-y*g[2]),L(y*t*g[3]),L(-z*g[4]),L(-z*t*g[5])});if(!ok)break;}
        if(now()-T0>lim){r=-1;break;}}
      cout<<(r==1?"SAT":r==0?"UNSAT":"TIME")<<" "<<rounds<<" "<<added<<" "<<confl<<" "<<now()-T0<<"\n";
      if(r==1){for(int i=0;i<nv;i++)cout<<(val[i]==1?1:0);cout<<"\n";}cout.flush();cancel(0);}
    else if(s=="Q")break;}
}
