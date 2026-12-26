// B448 own forward RUP checker (deletions ignored: sound). usage: rup cnf proof
#include <cstdio>
#include <fstream>
#include <sstream>
#include <iostream>
#include <vector>
using namespace std; typedef vector<int> C;
vector<C> cl; vector<vector<int>> w; vector<signed char> val; vector<int> tr; size_t qh=0; bool dead=false;
int id(int l){return l>0?2*l:-2*l+1;}
int V(int l){int v=val[abs(l)];return l>0?v:-v;}
bool put(int l){ if(V(l)>0)return true; if(V(l)<0)return false; val[abs(l)]=l>0?1:-1; tr.push_back(l); return true;}
bool prop(){ while(qh<tr.size()){ int f=-tr[qh++]; auto&L=w[id(f)]; size_t j=0; for(size_t i=0;i<L.size();i++){ int c=L[i]; C&K=cl[c]; if(K[0]==f)swap(K[0],K[1]);
  if(V(K[0])>0){L[j++]=c;continue;} bool mv=false; for(size_t k=2;k<K.size();k++) if(V(K[k])>=0){swap(K[1],K[k]);w[id(K[1])].push_back(c);mv=true;break;}
  if(mv)continue; L[j++]=c; if(!put(K[0])){ for(i++;i<L.size();i++)L[j++]=L[i]; L.resize(j); return false;} } L.resize(j);} return true;}
void add(C c){ // called at top level, fully propagated
  C d; for(int l:c){bool s=false;for(int m:d){if(m==l)s=true; if(m==-l)return;} if(!s)d.push_back(l);}
  C e; for(int l:d){ if(V(l)>0)return; if(V(l)==0)e.push_back(l);} // top-level simplification
  if(e.empty()){dead=true;return;} if(e.size()==1){ if(!put(e[0])||!prop())dead=true; return;}
  cl.push_back(e); w[id(e[0])].push_back(cl.size()-1); w[id(e[1])].push_back(cl.size()-1);}
int main(int a,char**v){ ifstream f(v[1]); string s; getline(f,s); stringstream h(s); string x,y;int n,m;h>>x>>y>>n>>m; val.assign(n+1,0);w.resize(2*n+4); int cnt=0;
  while(getline(f,s)){stringstream t(s);C c;int l;while(t>>l&&l)c.push_back(l);add(c);cnt++;} printf("read %d of %d clauses, trivial conflict %d\n",cnt,m,dead);
  ifstream g(v[2]); int k=0,del=0; bool empty=false; while(getline(g,s)){ if(s.empty())continue; if(s[0]=='d'){del++;continue;} stringstream t(s);C c;int l;while(t>>l&&l)c.push_back(l); k++;
    if(!dead){ size_t mark=tr.size(); bool ok=false; for(int q:c) if(!put(-q)){ok=true;break;} if(!ok)ok=!prop(); while(tr.size()>mark){val[abs(tr.back())]=0;tr.pop_back();} qh=mark; if(!ok){printf("step %d NOT RUP\n",k);return 1;} }
    if(c.empty())empty=true; add(c);} 
  printf("steps %d deletions ignored %d, conflict derived %d, empty clause listed %d => %s\n",k,del,dead,empty,dead?"VERIFIED":"NOT VERIFIED"); return !dead;}
