// B563: own forward checker for binary DRAT files. Every added clause must follow by unit propagation (RUP); deletions are honoured except for
// clauses that are the reason of a permanent unit. A clause that fails is reported. usage: rup file.cnf file.drat
#include <bits/stdc++.h>
using namespace std; typedef vector<int> V;
struct C{int*l;int n;bool dead;};
vector<V> cls; vector<char> dead; vector<vector<int>> W; vector<signed char> val; vector<int> tr; size_t qh=0; vector<int> reason;
inline int ix(int l){return l>0?2*l:-2*l+1;} inline int value(int l){return l>0?val[l]:-val[-l];}
bool enq(int l,int r){int v=value(l);if(v>0)return true;if(v<0)return false;val[abs(l)]=l>0?1:-1;reason[abs(l)]=r;tr.push_back(l);return true;}
bool prop(){ // false on conflict
  while(qh<tr.size()){int f=-tr[qh++];auto&w=W[ix(f)];size_t j=0;for(size_t i=0;i<w.size();i++){int c=w[i];if(dead[c])continue;V&x=cls[c];if(x[0]==f)swap(x[0],x[1]);
      if(value(x[0])>0){w[j++]=c;continue;}bool mv=false;for(size_t k=2;k<x.size();k++)if(value(x[k])>=0){swap(x[1],x[k]);W[ix(x[1])].push_back(c);mv=true;break;}
      if(mv)continue;w[j++]=c;if(!enq(x[0],c)){for(i++;i<w.size();i++)w[j++]=w[i];w.resize(j);return false;}}w.resize(j);}return true;}
unordered_multimap<size_t,int> H; size_t hs(V x){sort(x.begin(),x.end());size_t h=x.size();for(int l:x)h=h*1000003u^(size_t)(l+5000000)*0x9E3779B97F4A7C15ull;return h;}
bool add(V x){sort(x.begin(),x.end());x.erase(unique(x.begin(),x.end()),x.end());for(int l:x)if(binary_search(x.begin(),x.end(),-l))return true;
  int id=cls.size();H.emplace(hs(x),id);stable_partition(x.begin(),x.end(),[](int l){return value(l)>0;});stable_partition(x.begin(),x.end(),[](int l){return value(l)>=0;});cls.push_back(x);dead.push_back(0);
  if(x.empty())return false;if(x.size()==1||value(x[1])<0){if(x.size()>1){W[ix(x[0])].push_back(id);W[ix(x[1])].push_back(id);}if(!enq(x[0],id))return false;return prop();}
  W[ix(x[0])].push_back(id);W[ix(x[1])].push_back(id);return true;}
int main(int c,char**v){ifstream f(v[1]);string s;int n;long m;f>>s>>s>>n>>m;n+=10;W.resize(2*n+2);val.assign(n+1,0);reason.assign(n+1,-1);bool ok=true;V x;int l;long nc=0;
  while(nc<m&&f>>l){if(l)x.push_back(l);else{nc++;if(ok)ok=add(x);x.clear();}} if(nc!=m){puts("bad cnf");return 1;}
  ifstream d(v[2],ios::binary);string b((istreambuf_iterator<char>(d)),{});size_t p=0;long na=0,nd=0;if(!ok){puts("conflict already by propagation: VERIFIED");return 0;}
  while(p<b.size()){char t=b[p++];x.clear();while(1){unsigned u=0;int sh=0;while(1){unsigned char q=b.at(p++);u|=(q&127u)<<sh;sh+=7;if(!(q&128))break;}if(!u)break;x.push_back(u&1?-(int)(u/2):(int)(u/2));}
    if(t=='d'){nd++;auto r=H.equal_range(hs(x));V y=x;sort(y.begin(),y.end());for(auto i=r.first;i!=r.second;++i){V z=cls[i->second];sort(z.begin(),z.end());if(z==y){int id=i->second;bool rs=false;for(int k:x)if(reason[abs(k)]==id)rs=true;if(!rs){dead[id]=1;H.erase(i);}break;}}continue;}
    if(t!='a'){puts("bad proof");return 1;} na++;size_t t0=tr.size();bool conf=false;for(int k:x)if(!enq(-k,-1)){conf=true;break;} if(!conf)conf=!prop();
    while(tr.size()>t0){val[abs(tr.back())]=0;reason[abs(tr.back())]=-1;tr.pop_back();}qh=t0;
    if(!conf){printf("clause %ld NOT implied by propagation: NOT VERIFIED\n",na);return 1;}
    if(x.empty()||!add(x)){printf("empty clause reached after %ld added, %ld deleted: VERIFIED\n",na,nd);return 0;}}
  puts("no empty clause: NOT VERIFIED");return 1;}
