// forward RUP checker (B447): rup file.cnf file.drup ; deletions ignored
#include <cstdio>
#include <vector>
#include <cstdlib>
using namespace std; typedef vector<int> C;
vector<C> cl; vector<vector<int>> w; vector<signed char> val; vector<int> trail; size_t qh=0; bool bad=false;
int ix(int l){return l>0?2*l:-2*l+1;}
int V(int l){int v=val[abs(l)];return l>0?v:-v;}
bool enq(int l){int v=V(l);if(v<0)return false;if(!v){val[abs(l)]=l>0?1:-1;trail.push_back(l);}return true;}
bool prop(){while(qh<trail.size()){int f=-trail[qh++];auto&ws=w[ix(f)];size_t j=0;
 for(size_t i=0;i<ws.size();i++){int c=ws[i];C&k=cl[c];if(k[0]==f)swap(k[0],k[1]);
  if(V(k[0])>0){ws[j++]=c;continue;}bool m=false;
  for(size_t t=2;t<k.size();t++)if(V(k[t])>=0){swap(k[1],k[t]);w[ix(k[1])].push_back(c);m=true;break;}
  if(m)continue;ws[j++]=c;if(!enq(k[0])){for(i++;i<ws.size();i++)ws[j++]=ws[i];ws.resize(j);return false;}}
 ws.resize(j);}return true;}
void undo(size_t n){while(trail.size()>n){val[abs(trail.back())]=0;trail.pop_back();}qh=n;}
void add(C k){ // at top level; move non-false literals first
 size_t p=0;for(size_t i=0;i<k.size()&&p<2;i++)if(V(k[i])>=0)swap(k[p++],k[i]);
 if(p==0){bad=true;return;} if(p==1){if(!enq(k[0])||!prop())bad=true;return;}
 int c=cl.size();cl.push_back(k);w[ix(k[0])].push_back(c);w[ix(k[1])].push_back(c);}
int main(int a,char**v){FILE*f=fopen(v[1],"r");int n,m;if(fscanf(f,"p cnf %d %d",&n,&m)!=2)return 2;
 w.resize(2*n+4);val.assign(n+2,0);C k;int x,cnt=0;while(fscanf(f,"%d",&x)==1){if(x)k.push_back(x);else{add(k);k.clear();cnt++;}}
 printf("clauses %d (header %d) conflict before proof %d\n",cnt,m,bad);if(cnt!=m)return 2;
 f=fopen(v[2],"r");char t[32];bool d=false;int ln=0;k.clear();
 while(!bad&&fscanf(f,"%31s",t)==1){if(t[0]=='d'){d=true;continue;}x=atoi(t);if(x){if(abs(x)>n){puts("new variable");return 1;}k.push_back(x);continue;}
  if(!d){ln++;size_t s=trail.size();bool con=false;for(int l:k)if(!enq(-l)){con=true;break;}if(!con)con=!prop();undo(s);
   if(!con){printf("line %d NOT RUP\n",ln);return 1;}add(k);}
  d=false;k.clear();}
 puts(bad?"VERIFIED":"no conflict at end");printf("lemmas used %d\n",ln);return !bad;}
