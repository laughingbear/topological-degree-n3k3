// own forward RUP checker (deletions ignored)
#include <bits/stdc++.h>
using namespace std; vector<vector<int>> C; vector<vector<int>> W; vector<signed char> A; vector<int> T; size_t qh=0;
int ix(int l){return l>0?2*l:-2*l+1;} int v(int l){int a=A[abs(l)];return l>0?a:-a;}
void set1(int l){A[abs(l)]=l>0?1:-1;T.push_back(l);}
bool prop(){while(qh<T.size()){int f=-T[qh++];auto&w=W[ix(f)];size_t j=0;for(size_t i=0;i<w.size();i++){auto&c=C[w[i]];
 if(c[0]==f)swap(c[0],c[1]); if(v(c[0])>0){w[j++]=w[i];continue;} bool m=false;for(size_t k=2;k<c.size();k++)if(v(c[k])>=0){swap(c[1],c[k]);W[ix(c[1])].push_back(w[i]);m=true;break;}
 if(m)continue; int id=w[i]; w[j++]=id; if(v(c[0])<0){for(i++;i<w.size();i++)w[j++]=w[i];w.resize(j);return false;} set1(c[0]);} w.resize(j);}return true;}
bool add(vector<int> c){ // at level 0; returns false on conflict
 sort(c.begin(),c.end());c.erase(unique(c.begin(),c.end()),c.end());
 stable_sort(c.begin(),c.end(),[](int a,int b){return (v(a)>=0)>(v(b)>=0);});
 if(c.empty()||v(c[0])<0)return false; if(c.size()==1||v(c[1])<0){if(v(c[0])==0)set1(c[0]);if(c.size()==1)return prop();}
 C.push_back(c);W[ix(c[0])].push_back(C.size()-1);W[ix(c[1])].push_back(C.size()-1);return prop();}
int main(int n,char**a){ifstream f(a[1]);string s;int V,M;f>>s>>s>>V>>M;W.resize(2*V+2);A.assign(V+1,0);bool ok=true;for(int i=0;i<M&&ok;i++){vector<int>c;int x;while(f>>x&&x)c.push_back(x);ok=add(c);}
 if(!ok){puts("conflict in input already by propagation");return 0;}
 ifstream g(a[2]);long k=0;while(getline(g,s)){if(s.empty()||s[0]=='d')continue;istringstream is(s);vector<int>c;int x;while(is>>x&&x)c.push_back(x);
 size_t t0=T.size();bool conf=false;for(int l:c){if(v(l)>0){conf=true;break;}if(v(l)==0)set1(-l);} if(!conf)conf=!prop();
 while(T.size()>t0){A[abs(T.back())]=0;T.pop_back();}qh=t0; if(!conf){printf("line %ld FAILS\n",k);return 1;}k++; if(!add(c)){printf("VERIFIED: empty clause after %ld lemmas\n",k);return 0;}}
 puts("proof ended without empty clause");return 1;}
