#include "core.h"
// the three-member claim inside Theorem 5: t>0, M1, b_j<c_k t, b_j<c_k3 t3, b_j2<c_k2 t, c_k t<=b_j2, c_k3 t<=b_j2 ; pairwise free => circle?
int main(int c,char**v){mt19937_64 g(atoi(v[1]));long N=atol(v[2]);auto R=[&](ll a,ll b){return a+(ll)(g()%(unsigned long long)(b-a+1));};
 long hyp=0,free3=0,bad=0,eq=0,samek=0,neg=0,t2first=0,ctrl=0,ctrlno=0;
 for(long it=0;it<N;it++){int mode=it%3;Cfg C;ll t3=R(1,6),t=t3+R(1,8);C.t={t,t3};
  bool nm=(mode==2)&&(g()%2); ll ck3=nm?R(-6,20):R(1,20); ll ck,ck2; ck=ck3+R(-8,12); if(ck==ck3)continue; ck2=max(ck,ck3)+R(1,10); 
  ll bj2lo=max(ck,ck3)*t, bj2hi=ck2*t-1; ll bj2=g()%4==0?bj2lo:R(bj2lo,bj2hi); ll hi=min(ck*t,ck3*t3)-1; ll bj=g()%4==0?hi:hi-R(0,30); if(mode!=2&&bj<1)continue;
  ll g2=mode?R(-5,10):R(1,10); ll x=g2+R(0,8),y=g2+R(0,8); ll gk=ck<ck3?max(x,y):min(x,y),gk3=ck<ck3?min(x,y):max(x,y);
  bool control=it%5==0; if(control){swap(gk,gk3);gk-=R(1,3);gk3-=R(0,3);} // breaks M1
  ll lo=1-min(g2,min(gk,gk3)); auto be=[&](){return mode?R(lo,lo+15):R(max((ll)1,lo),max((ll)1,lo)+15);};
  C.b={bj,bj2};C.be={be(),be()};C.c={ck,ck2,ck3};C.ga={gk,g2,gk3};
  Mem T1={0,0,0},T2={0,1,1},T3={1,0,2}; hyp++;
  if(crossing(C,T1,T2)||crossing(C,T1,T3)||crossing(C,T2,T3))continue;
  bool ci=circle_def(C,T1,T2,T3,true);
  if(control){ctrl++;ctrlno+=!ci;continue;}
  free3++;if(!ci){bad++;} eq+=(bj2==bj2lo);neg+=ck3<0; int o=cmpm(C,1,1,t,0,0,t);t2first+=o<0;}
 printf("sampled %ld, pairwise free %ld (T2 before T1 in %ld, c_k3<0 in %ld, equality c*t=b_j2 in %ld): NOT circle %ld | control without M1: %ld of %ld not circles\n",hyp,free3,t2first,neg,eq,bad,ctrlno,ctrl);}
