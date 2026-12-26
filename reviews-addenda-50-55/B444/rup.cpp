// B444: forward RUP checker with watched literals. args: cnf proof. Units kept at level 0; every added clause must be RUP; needs the empty clause.
#include <bits/stdc++.h>
using namespace std; typedef vector<int> C; vector<C> D; vector<vector<int>> W; vector<signed char> val; vector<int> trail; size_t qh=0; bool contra=false;
inline int ix(int l){return l>0?2*l:-2*l+1;} inline int v(int l){return l>0?val[l]:-val[-l];}
void as(int l){val[abs(l)]=l>0?1:-1;trail.push_back(l);}
bool prop(){while(qh<trail.size()){int f=-trail[qh++];auto&w=W[ix(f)];size_t k=0;for(size_t i=0;i<w.size();i++){C&c=D[w[i]];if(c[0]==f)swap(c[0],c[1]);
 if(v(c[0])==1){w[k++]=w[i];continue;}bool mv=false;for(size_t j=2;j<c.size();j++)if(v(c[j])!=-1){swap(c[1],c[j]);W[ix(c[1])].push_back(w[i]);mv=true;break;}
 if(mv)continue;w[k++]=w[i];if(v(c[0])==-1){for(i++;i<w.size();i++)w[k++]=w[i];w.resize(k);return false;}as(c[0]);}w.resize(k);}return true;}
void add(C c){ // at level 0
 sort(c.begin(),c.end());c.erase(unique(c.begin(),c.end()),c.end());C a,b;for(int l:c)(v(l)==-1?b:a).push_back(l);size_t n=a.size();a.insert(a.end(),b.begin(),b.end());
 if(n==0){contra=true;return;} if(n==1&&v(a[0])!=1){as(a[0]);if(!prop()){contra=true;return;}}
 if(a.size()>1){D.push_back(a);W[ix(a[0])].push_back(D.size()-1);W[ix(a[1])].push_back(D.size()-1);}}
int main(int,char**g){ifstream f(g[1]);string s;int nv,nc;f>>s>>s>>nv>>nc;W.resize(2*nv+2);val.assign(nv+1,0);for(int i=0;i<nc;i++){C c;int l;while(f>>l&&l)c.push_back(l);if(!contra)add(c);}
 ifstream p(g[2]);string line;long n=0,del=0;while(!contra&&getline(p,line)){if(line.empty())continue;if(line[0]=='d'){del++;continue;}stringstream q(line);C c;int l;while(q>>l&&l)c.push_back(l);n++;
  size_t t=trail.size();bool ok=false;for(int x:c){if(v(x)==1){ok=true;break;}if(v(x)==0)as(-x);}if(!ok)ok=!prop();for(size_t i=t;i<trail.size();i++)val[abs(trail[i])]=0;trail.resize(t);qh=t;
  if(!ok){printf("NOT RUP: step %ld\n",n);return 1;}add(c);}
 printf("%s after %ld added clauses (deletions ignored: %ld)\n",contra?"VERIFIED UNSAT":"NO CONTRADICTION",n,del);return !contra;}
