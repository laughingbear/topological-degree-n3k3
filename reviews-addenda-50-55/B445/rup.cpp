// B445: forward RUP checker, own code. usage: rup file.cnf file.proof  (proof lines: clause 0 ; "d clause 0" ignored = safe)
#include <cstdio>
#include <vector>
#include <cstdlib>
#include <cstring>
#include <algorithm>
using namespace std; typedef vector<int> C;
vector<C> cl; vector<vector<int>> w; vector<signed char> val; vector<int> tr; size_t qh=0; bool contra=false;
inline int ix(int l){return l>0?2*l:-2*l+1;} inline int V(int l){int v=val[abs(l)];return l>0?v:-v;}
void as(int l){val[abs(l)]=l>0?1:-1;tr.push_back(l);}
void grow(int v){ if((int)val.size()<=v){val.resize(v+1,0);w.resize(2*v+2);} }
bool prop(){ // returns true on conflict
  while(qh<tr.size()){int f=-tr[qh++];auto&W=w[ix(f)];size_t j=0;
    for(size_t i=0;i<W.size();i++){int c=W[i];C&x=cl[c]; if(x[0]==f)swap(x[0],x[1]);
      if(V(x[0])>0){W[j++]=c;continue;} bool mv=false;
      for(size_t k=2;k<x.size();k++) if(V(x[k])>=0){swap(x[1],x[k]);w[ix(x[1])].push_back(c);mv=true;break;}
      if(mv)continue; W[j++]=c;
      if(V(x[0])<0){for(i++;i<W.size();i++)W[j++]=W[i];W.resize(j);return true;}
      as(x[0]);}
    W.resize(j);} return false;}
void add(C x){ sort(x.begin(),x.end());x.erase(unique(x.begin(),x.end()),x.end()); for(int l:x)grow(abs(l));
  for(int l:x)for(int m:x)if(l==-m)return;
  // top level: put non-false literals first
  stable_sort(x.begin(),x.end(),[](int a,int b){return V(a)>V(b);});
  if(x.empty()||V(x[0])<0){contra=true;return;}
  if(x.size()==1||V(x[1])<0){ if(V(x[0])==0){as(x[0]); if(prop())contra=true;} if(x.size()==1)return; }
  cl.push_back(x);int c=cl.size()-1;w[ix(x[0])].push_back(c);w[ix(x[1])].push_back(c);}
int main(int a,char**b){ FILE*f=fopen(b[1],"r");static char s[1<<20];long nc=0,np=0; grow(1);
  while(fgets(s,sizeof s,f)){if(s[0]=='c'||s[0]=='p')continue;C x;for(char*p=strtok(s," \n");p;p=strtok(0," \n")){int l=atoi(p);if(l)x.push_back(l);}add(x);nc++;}
  if(contra){printf("input %ld clauses: contradiction by unit propagation alone\nVERIFIED\n",nc);return 0;}
  f=fopen(b[2],"r"); while(fgets(s,sizeof s,f)){if(s[0]=='d')continue;C x;char*p=strtok(s," \n");if(!p)continue;for(;p;p=strtok(0," \n")){int l=atoi(p);if(l)x.push_back(l);}
    np++; for(int l:x)grow(abs(l)); size_t mark=tr.size();bool ok=false;
    for(int l:x){if(V(l)>0){ok=true;break;} if(V(l)==0)as(-l);} if(!ok)ok=prop();
    while(tr.size()>mark){val[abs(tr.back())]=0;tr.pop_back();} qh=mark;
    if(!ok){printf("proof line %ld is NOT RUP\nFAILED\n",np);return 1;}
    add(x); if(contra){printf("clauses %ld, proof lines used %ld: empty clause reached\nVERIFIED\n",nc,np);return 0;}}
  printf("end of proof without the empty clause\nFAILED\n");return 1;}
