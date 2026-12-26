// Independent check of the finite statement for a p x m grid: loops over all position orders of b and c,
// direct clauses, own CDCL solver. No library solver.
#include <bits/stdc++.h>
using namespace std; typedef vector<int> V;
struct CDCL{ // literals 2v, 2v+1(neg)
  int n; vector<V> cl; vector<vector<int>> w; vector<signed char> val; vector<int> lev,rea,tr,lim; vector<double> act; double inc=1; size_t qh=0; bool bad=false; vector<signed char> ph; vector<char> seen; long conf=0;
  CDCL(int n):n(n),w(2*n),val(2*n,0),lev(n,0),rea(n,-1),act(n,0),ph(n,0),seen(n,0){}
  bool enq(int l,int r){ if(val[l]==1) return true; if(val[l]==-1) return false; val[l]=1;val[l^1]=-1;lev[l>>1]=lim.size();rea[l>>1]=r;tr.push_back(l);return true;}
  void add(V c){ sort(c.begin(),c.end());c.erase(unique(c.begin(),c.end()),c.end());
    for(size_t i=0;i+1<c.size();i++) if(c[i+1]==(c[i]^1)) return;
    if(c.empty()){bad=true;return;} if(c.size()==1){ if(!enq(c[0],-1)) bad=true; return;}
    cl.push_back(c);w[c[0]].push_back(cl.size()-1);w[c[1]].push_back(cl.size()-1);}
  int prop(){ while(qh<tr.size()){ int f=tr[qh++]^1; auto&W=w[f]; size_t j=0;
      for(size_t i=0;i<W.size();i++){ int ci=W[i]; V&c=cl[ci]; if(c[0]==f) swap(c[0],c[1]);
        if(val[c[0]]==1){W[j++]=ci;continue;} bool mv=false;
        for(size_t k=2;k<c.size();k++) if(val[c[k]]!=-1){swap(c[1],c[k]);w[c[1]].push_back(ci);mv=true;break;}
        if(mv) continue; W[j++]=ci;
        if(!enq(c[0],ci)){ for(size_t k=i+1;k<W.size();k++) W[j++]=W[k]; W.resize(j); return ci; } }
      W.resize(j);} return -1;}
  void back(int L){ if((int)lim.size()<=L) return; for(int i=tr.size()-1;i>=lim[L];i--){int l=tr[i];val[l]=val[l^1]=0;ph[l>>1]=(l&1)?-1:1;} tr.resize(lim[L]);lim.resize(L);qh=tr.size();}
  void bump(int v){act[v]+=inc;if(act[v]>1e100){for(auto&a:act)a*=1e-100;inc*=1e-100;}}
  bool solve(){ if(bad) return false; long rl=100,cc=0;
    while(true){ int c=prop();
      if(c>=0){ conf++;cc++; if(lim.empty()) return false; V L(1);int cnt=0,p=-1,i=tr.size()-1,r=c;
        do{ for(int q:cl[r]) if(q!=p){int v=q>>1; if(!seen[v]&&lev[v]>0){seen[v]=1;bump(v); if(lev[v]==(int)lim.size())cnt++; else L.push_back(q);}}
          while(!seen[tr[i]>>1]) i--; p=tr[i];i--;seen[p>>1]=0;r=rea[p>>1];cnt--; }while(cnt>0);
        L[0]=p^1; for(int q:L) seen[q>>1]=0; int bl=0; for(size_t k=1;k<L.size();k++) if(lev[L[k]>>1]>bl){bl=lev[L[k]>>1];} 
        for(size_t k=1;k<L.size();k++) if(lev[L[k]>>1]==bl){swap(L[1],L[k]);break;}
        back(bl); if(L.size()==1){ if(!enq(L[0],-1)) return false; } else { cl.push_back(L);w[L[0]].push_back(cl.size()-1);w[L[1]].push_back(cl.size()-1);enq(L[0],cl.size()-1);} inc*=1.05; }
      else { if(cc>rl){cc=0;rl=rl*1.2;back(0);continue;}
        int b=-1; for(int v=0;v<n;v++) if(!val[2*v]&&(b<0||act[v]>act[b])) b=v; if(b<0) return true;
        lim.push_back(tr.size()); enq(ph[b]>0?2*b:2*b+1,-1);} } } };
