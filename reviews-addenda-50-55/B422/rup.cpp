// forward RUP checker (deletions ignored => sound). usage: rup cnf proof ; needs empty clause derived by unit propagation
#include <bits/stdc++.h>
using namespace std; typedef vector<int> C; vector<C> cl; vector<vector<int>> w; vector<signed char> val; vector<int> tr; size_t qh=0; int N;
int ix(int l){return l>0?2*l:-2*l+1;} int V(int l){int v=val[abs(l)];return l>0?v:-v;} void as(int l){val[abs(l)]=l>0?1:-1;tr.push_back(l);}
bool prop(){while(qh<tr.size()){int f=-tr[qh++];auto&W=w[ix(f)];size_t j=0;for(size_t i=0;i<W.size();i++){int c=W[i];C&k=cl[c];if(k[0]==f)swap(k[0],k[1]);
 if(V(k[0])==1){W[j++]=c;continue;}bool m=0;for(size_t t=2;t<k.size();t++)if(V(k[t])!=-1){swap(k[1],k[t]);w[ix(k[1])].push_back(c);m=1;break;}
 if(m)continue;W[j++]=c;if(V(k[0])==-1){for(i++;i<W.size();i++)W[j++]=W[i];W.resize(j);return false;}as(k[0]);}W.resize(j);}return true;}
bool addc(C k){sort(k.begin(),k.end());k.erase(unique(k.begin(),k.end()),k.end());for(int l:k)if(binary_search(k.begin(),k.end(),-l))return true;
 stable_sort(k.begin(),k.end(),[](int a,int b){return V(a)>V(b);}); if(k.empty()||V(k[0])==-1)return false; if(k.size()==1){if(V(k[0])==0){as(k[0]);return prop();}return true;}
 cl.push_back(k);w[ix(k[0])].push_back(cl.size()-1);w[ix(k[1])].push_back(cl.size()-1);if(V(k[0])==0&&V(k[1])==-1){as(k[0]);return prop();}return true;}
int main(int a,char**v){ifstream f(v[1]);string s;int m;f>>s>>s>>N>>m;w.resize(2*N+2);val.assign(N+1,0);int l;C k;while(f>>l){if(l)k.push_back(l);else{if(!addc(k)){puts("VERIFIED(up)");return 0;}k.clear();}}
 ifstream g(v[2]);string L;long n=0;while(getline(g,L)){if(L.empty()||L[0]=='d')continue;istringstream q(L);k.clear();while(q>>l&&l){if(abs(l)>N){puts("BADVAR");return 1;}k.push_back(l);}
 size_t t0=tr.size();bool conf=false;for(int x:k){if(V(x)==1){conf=true;break;}if(V(x)==0)as(-x);}if(!conf)conf=!prop();while(tr.size()>t0){val[abs(tr.back())]=0;tr.pop_back();}qh=t0;
 if(!conf){printf("NOT RUP line %ld\n",n);return 1;}n++;if(k.empty()||!addc(k)){printf("VERIFIED %ld lemmas\n",n);return 0;}}puts("NO EMPTY CLAUSE");return 1;}
