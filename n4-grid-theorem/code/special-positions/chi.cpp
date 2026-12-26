// free p x m grids with the groups in three 3-spaces through a common 2-space V=<e1,e2>, b class between a and c (role=0),
// or a between b and c (role=1): signs of 4x4 determinants, three-term relations, no crossing pair.
#include "cdcl.h"
int main(int ac,char**av){ int p=atoi(av[1]),m=atoi(av[2]),role=atoi(av[3]); int nogrid=ac>4?atoi(av[4]):0;
  // elements: 0,1 = e1,e2 ; then a (p+m-1), b (p), c (m)
  int na=p+m-1,N=2+na+p+m; auto g=[&](int x){return x<2?0:x<2+na?1:x<2+na+p?2:3;}; auto A=[&](int j,int k){return 2+j-k+m-1;};auto B=[&](int j){return 2+na+j;};auto C=[&](int k){return 2+na+p+k;};
  int ang[4]={0,0,1,2}; if(role==1){ang[1]=1;ang[2]=0;ang[3]=2;}
  map<array<int,4>,int> id; map<array<int,4>,int> kn; int nv=0;
  for(int a=0;a<N;a++)for(int b=a+1;b<N;b++)for(int c=b+1;c<N;c++)for(int d=c+1;d<N;d++){ array<int,4> q={a,b,c,d}; set<int> gs; for(int x:q) if(g(x)) gs.insert(g(x));
    if(gs.size()<=1) kn[q]=0; else if(b==1) kn[q]=(role==2 && g(c)==1 && g(d)==3)?-1:(ang[g(c)]<ang[g(d)])?1:-1; else id[q]=nv++; }
  // value: returns pair(known?,sign/lit)
  struct L{int k;int s;int l;}; // k=1 known s ; k=0 lit l (true = +)
  auto X=[&](array<int,4> q){ int s=1; for(int i=0;i<4;i++)for(int j=0;j<3-i;j++) if(q[j]>q[j+1]){swap(q[j],q[j+1]);s=-s;} auto it=kn.find(q); if(it!=kn.end()) return L{1,s*it->second,0}; int l=2*id[q]; return L{0,0,s>0?l:l^1};};
  CDCL S(nv); long nc=0;
  for(int x=0;x<N;x++)for(int y=x+1;y<N;y++){ vector<int> r; for(int z=0;z<N;z++) if(z!=x&&z!=y) r.push_back(z); int R=r.size();
    for(int a=0;a<R;a++)for(int b=a+1;b<R;b++)for(int c=b+1;c<R;c++)for(int d=c+1;d<R;d++){ int q[4]={r[a],r[b],r[c],r[d]};
      L t[6]={X({x,y,q[0],q[1]}),X({x,y,q[2],q[3]}),X({x,y,q[0],q[2]}),X({x,y,q[1],q[3]}),X({x,y,q[0],q[3]}),X({x,y,q[1],q[2]})};
      V un; for(auto&u:t) if(!u.k){int v=u.l>>1; if(find(un.begin(),un.end(),v)==un.end()) un.push_back(v);} int K=un.size();
      for(int M=0;M<(1<<K);M++){ int s[6]; for(int i=0;i<6;i++) if(t[i].k) s[i]=t[i].s; else { int v=t[i].l>>1; int ix=find(un.begin(),un.end(),v)-un.begin(); int val=(M>>ix&1)?1:-1; s[i]=(t[i].l&1)?-val:val; }
        int z[3]={s[0]*s[1],-s[2]*s[3],s[4]*s[5]}; bool pos=false,neg=false; for(int w:z){pos|=w>0;neg|=w<0;} if(pos==neg) continue; V cl; for(int i=0;i<K;i++) cl.push_back(2*un[i]+((M>>i&1)?1:0)); S.add(cl); nc++; } } }
  // relation of 5 vectors v0..v4: sum (-1)^i det(others) v_i = 0
  auto nocirc=[&](V v,V want){ // forbid coefficients having sign pattern want (0 = any) or its negative
    vector<L> co; for(int i=0;i<5;i++){ array<int,4> q; int c=0; for(int j=0;j<5;j++) if(j!=i) q[c++]=v[j]; L l=X(q); if(i&1){ if(l.k) l.s=-l.s; else l.l^=1;} co.push_back(l);} 
    for(int sg=1;sg>=-1;sg-=2){ V cl; bool taut=false; for(int i=0;i<5;i++) if(want[i]){ int w=want[i]*sg; if(co[i].k){ if(co[i].s!=w) taut=true; } else cl.push_back(w>0?co[i].l^1:co[i].l);} if(!taut) S.add(cl);} };
  if(!nogrid) for(int j=0;j<p;j++)for(int k=0;k<m;k++)for(int j2=0;j2<p;j2++)for(int k2=0;k2<m;k2++) if(make_pair(j,k)<make_pair(j2,k2)){ V T={A(j,k),B(j),C(k)},U={A(j2,k2),B(j2),C(k2)}; V sh; for(int x:T) if(count(U.begin(),U.end(),x)) sh.push_back(x);
      if(sh.size()==1){ V v={sh[0]},w={0}; for(int x:T) if(x!=sh[0]){v.push_back(x);w.push_back(1);} for(int x:U) if(x!=sh[0]){v.push_back(x);w.push_back(-1);} nocirc(v,w);} 
      else for(int o=0;o<6;o++){ V v,w; for(int i=0;i<3;i++) if(o!=i){v.push_back(T[i]);w.push_back(1);} for(int i=0;i<3;i++) if(o!=3+i){v.push_back(U[i]);w.push_back(-1);} nocirc(v,w);} }
  printf("vars %d clauses %ld\n",nv,(long)S.cl.size());fflush(stdout); bool r=S.solve(); printf("%dx%d role %d %s conflicts %ld\n",p,m,role,r?"SAT":"UNSAT",S.conf); }
