#include "core.h"
int main(int c,char**v){mt19937_64 g(atoi(v[1]));int N=atoi(v[2]);auto R=[&](int a,int b){return (ll)(a+(int)(g()%(b-a+1)));};
 long tot=0,circ=0,dis=0,cr=0,l1=0,l1bad=0,rev=0;long orddis=0;
 for(int it=0;it<N;it++){int mode=it%3; int L=(it/3)%2?5:20; Cfg C;
  for(int i=0;i<3;i++){C.t.push_back(R(1,L));C.b.push_back(mode==2?R(-L,L):R(1,L));C.c.push_back(mode==2?R(-L,L):R(1,L));}
  for(int i=0;i<3;i++){ll be,ga; if(mode==0){be=R(1,L);ga=R(1,L);}else{be=R(-L/2,L);ga=R(L/2+1,2*L);}C.be.push_back(be);C.ga.push_back(ga);}
  if(C.t[0]==C.t[1]||C.t[0]==C.t[2]||C.t[1]==C.t[2])continue;
  bool same=false;for(int i=0;i<3;i++)for(int j=0;j<i;j++)if((C.b[i]==C.b[j]&&C.be[i]==C.be[j])||(C.c[i]==C.c[j]&&C.ga[i]==C.ga[j]))same=true; if(same)continue;
  Mem T[3];bool ok=true;for(int i=0;i<3;i++)T[i]={(int)R(0,2),(int)R(0,2),(int)R(0,2)};
  for(int i=0;i<3;i++)for(int j=0;j<i;j++)if(nshare(T[i],T[j])>1)ok=false; if(!ok)continue;
  // pairs
  for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(i!=j){bool X=crossing(C,T[i],T[j]);vector<I>d;bool al=pair_sec1(C,T[i],T[j],&d); if(X==al)dis++; if(i<j)cr+=X;
   if(al){l1++; ll t1=C.t[T[i].t],t2=C.t[T[j].t]; 
     // verify d itself satisfies the rows, then Lemma 1
     vector<pair<Row,bool>> r;rows(C,T[i],T[j],r);for(auto&p:r){I s=0;for(int e=0;e<4;e++)s+=d[e]*p.first[e]; if(p.second?s!=0:s<=0){puts("d not allowed");return 1;}}
     bool bad=d[0]==0; if(t1<t2&&d[0]<=0)bad=true;if(t1>t2&&d[0]>=0)bad=true; if(t1==t2){int q=cmpm(C,T[i].j,T[i].k,t1,T[j].j,T[j].k,t1); if((d[0]>0)!=(q<0))bad=true;}
     if(mode==0&&d[0]>0&&!(d[2]>0&&d[3]>0))bad=true; l1bad+=bad;}}
  bool a=circle_def(C,T[0],T[1],T[2],true);bool b=circle_sec1(C,T[0],T[1],T[2]);bool r=circle_def(C,T[0],T[2],T[1],true);
  tot++;circ+=a;dis+=a!=b;rev+=a!=r;}
 printf("triples %ld circles %ld crossing pairs %ld | def vs sec1 disagreements %ld, reversed circle differs %ld | Lemma1 allowed d %ld bad %ld\n",tot,circ,cr,dis,rev,l1,l1bad);}
