// small CDCL solver with lazy 3-term Grassmann-Pluecker clauses (uniform chirotope rank 4, variables identified by a class map)
#include <bits/stdc++.h>
using namespace std; typedef vector<int> VI;
// literals: 2v (true), 2v+1 (false), v from 0
struct Cl{vector<int> l;float act;bool learnt;int orig=-1;vector<int> ante;};vector<int> ANT;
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
int analyze(int c,VI&out){out.assign(1,0);int cnt=0,p=-1,i=trail.size()-1;VI cl;ANT.clear();
  do{ANT.push_back(c);for(int q:cls[c]->l)if(q!=p&&!seen[q>>1]&&lev[q>>1]>0){int v=q>>1;seen[v]=1;cl.push_back(v);bump(v);if(lev[v]>=(int)tlim.size())cnt++;else out.push_back(q);}
    if(cls[c]->learnt)cls[c]->act+=1;
    while(!seen[trail[i]>>1])i--;p=trail[i--];c=reason[p>>1];seen[p>>1]=0;cnt--;}while(cnt>0);
  out[0]=p^1;
  // minimise (local)
  size_t j=1;for(size_t k=1;k<out.size();k++){int r=reason[out[k]>>1];bool red=r>=0;if(red)for(int q:cls[r]->l)if(q!=(out[k]^1)&&!seen[q>>1]&&lev[q>>1]>0){red=false;break;}if(red)ANT.push_back(r);if(!red)out[j++]=out[k];}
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
int FINAL=-1;long confl=0;size_t maxl=20000;
int solve(double lim){ // 1 sat 0 unsat -1 time
  if(!ok)return 0;long rc=0;int rn=1;auto luby=[](int x){int k;for(k=1;(1<<k)-1<x;k++);while((1<<k)-1!=x){x-=(1<<(k-1))-1;for(k=1;(1<<k)-1<x;k++);}return 1<<(k-1);};long next=100*luby(rn);
  while(1){int c=prop();if(c>=0){confl++;rc++;if(tlim.empty()){ok=false;FINAL=c;return 0;}VI o;int bl=analyze(c,o);cancel(bl);{cls.push_back(new Cl{o,1,true});cls.back()->ante=ANT;}if(o.size()==1){enq(o[0],cls.size()-1);}else{int id=cls.size()-1;learntIdx.push_back(id);attach(id);enq(o[0],id);}inc/=0.95;
      if((confl&1023)==0&&now()-T0>lim)return -1;}
    else{if(rc>=next){cancel(0);rc=0;next=100*luby(++rn);if(0){reduce();maxl=maxl*1.05;}continue;}
      int v=-1;while(heap.size()){v=hpop();if(val[v]<0)break;v=-1;}if(v<0)return 1;tlim.push_back(trail.size());enq(2*v+(ph[v]?0:1),-1);}}}

int main(int argc,char**argv){ // core.cnf-in seed limit > ids of core clauses (0-based)
  FILE*f=fopen(argv[1],"r");int m;if(fscanf(f,"p cnf %d %d",&nv,&m)!=2)return 1;int NV=nv;wt.resize(2*NV);val.assign(NV,-1);lev.assign(NV,0);reason.assign(NV,-1);seen.assign(NV,0);act.assign(NV,0);ph.assign(NV,0);hpos.assign(NV,-1);
  mt19937 rg(atoi(argv[2]));for(int i=0;i<NV;i++){ph[i]=rg()&1;act[i]=1e-6*(rg()%1000);}for(int i=0;i<NV;i++)hins(i);
  VI units;for(int i=0;i<m;i++){VI l;int x;while(fscanf(f,"%d",&x)==1&&x)l.push_back(x>0?2*(x-1):2*(-x-1)+1);cls.push_back(new Cl{l,0,false});cls.back()->orig=i;if(l.size()==1)units.push_back(i);else attach(i);}
  for(int u:units){int l=cls[u]->l[0];if(V(l)==0){fprintf(stderr,"unit conflict\n");return 1;}if(V(l)<0)enq(l,u);}
  T0=now();int r=solve(atof(argv[3]));fprintf(stderr,"%s conflicts %ld time %.1f\n",r==1?"SAT":r==0?"UNSAT":"TIME",confl,now()-T0);
  if(r!=0){if(r==1){for(int i=0;i<nv;i++)printf("%d",val[i]==1);printf("\n");}return 0;}
  vector<char> mk(cls.size(),0);VI st={FINAL};for(int l:trail)if(reason[l>>1]>=0)st.push_back(reason[l>>1]);
  // only level-0 reasons actually needed: walk from the conflict; clause c needs reasons of its false level-0 literals
  st={FINAL};vector<char> vs(nv,0);
  while(st.size()){int c=st.back();st.pop_back();if(mk[c])continue;mk[c]=1;for(int q:cls[c]->l)if(val[q>>1]>=0&&lev[q>>1]==0&&!vs[q>>1]){vs[q>>1]=1;if(reason[q>>1]>=0)st.push_back(reason[q>>1]);}for(int a:cls[c]->ante){st.push_back(a);}}
  for(size_t i=0;i<cls.size();i++)if(mk[i]&&cls[i]->orig>=0)printf("%d\n",cls[i]->orig);
}
