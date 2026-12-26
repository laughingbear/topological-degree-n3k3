#include "core.h"
// lemmas J K J* K*: random cases meeting the hypotheses; also non-implied neighbours
int main(int c,char**v){mt19937_64 g(atoi(v[1]));long N=atol(v[2]);auto R=[&](int a,int b){return (ll)(a+(int)(g()%(b-a+1)));};
 const char*nm[4]={"J","K","J*","K*"};long hyp[4]={},bad[4]={},eqa[4]={},eqb[4]={},eqall[4]={},nocross[4]={};long miss[4][3]={},missNo[4][3]={};
 for(long it=0;it<N;it++){int mode=it%3;int L=(it/3)%2?4:15;Cfg C;
  for(int i=0;i<3;i++){C.t.push_back(R(1,L));C.b.push_back(mode==2?R(-L,L):R(1,L));C.c.push_back(mode==2?R(-L,L):R(1,L));}
  for(int i=0;i<3;i++){if(mode==0){C.be.push_back(R(1,L));C.ga.push_back(R(1,L));}else{C.be.push_back(R(-L/2,L));C.ga.push_back(R(L/2+1,2*L));}}
  if(C.t[0]==C.t[1])continue; ll t=C.t[0],t3=C.t[1];
  // T1=(0,0,0) T2=(0,1,1)
  if(C.b[0]==C.b[1]&&C.be[0]==C.be[1])continue; if(C.c[0]==C.c[1]&&C.ga[0]==C.ga[1])continue;
  Mem T1={0,0,0},T2={0,1,1};int o=cmpm(C,1,1,t,0,0,t); if(o==0)continue; if(o<0?crossing(C,T2,T1):crossing(C,T1,T2))continue;
  for(int rep=0;rep<60;rep++){ C.t[1]=R(1,L);C.b[2]=mode==2?R(-L,L):R(1,L);C.c[2]=mode==2?R(-L,L):R(1,L);C.be[2]=mode==0?R(1,L):R(-L/2,L);C.ga[2]=mode==0?R(1,L):R(L/2+1,2*L); t3=C.t[1]; if(t3==t)continue;
  for(int q=0;q<4;q++){bool star=q>=2; if(star?!(o>0&&t3>t):!(o<0&&t3<t))continue;
   bool shareJ=(q==0||q==3); int x=(int)R(1,2); // free index of T3: may coincide with T2's
   Mem T3=shareJ?Mem{1,0,x}:Mem{1,x,0};
   if(x==2){ if(shareJ){bool s=false;for(int i=0;i<2;i++)if(C.c[i]==C.c[2]&&C.ga[i]==C.ga[2])s=true;if(s)continue;}else{bool s=false;for(int i=0;i<2;i++)if(C.b[i]==C.b[2]&&C.be[i]==C.be[2])s=true;if(s)continue;}}
   int h[3];bool ea=false,eb=false;int j=0,k=0,j2=1,k2=1;
   if(q==0){int k3=x;h[0]=C.be[j]>C.be[j2];int a1=cmpm(C,j,k2,t3,j,k3,t3),a2=cmpm(C,j,k2,t,j,k3,t),b=cmpm(C,j,k3,t,j2,k3,t);h[1]=a1<=0&&a2<=0;h[2]=b<=0;ea=a1==0||a2==0;eb=b==0;}
   if(q==1){h[0]=C.ga[k]>C.ga[k2];int a=cmpm(C,j,k,t,j2,k,t),b1=cmpm(C,j,k2,t3,j,k,t3),b2=cmpm(C,j,k2,t,j,k,t);h[1]=a<=0;h[2]=b1<=0&&b2<=0;ea=a==0;eb=b1==0||b2==0;}
   if(q==2){int j3=x;h[0]=C.ga[k]>C.ga[k2];int a1=cmpm(C,j2,k,t,j3,k,t),a2=cmpm(C,j2,k,t3,j3,k,t3),b=cmpm(C,j3,k,t,j3,k2,t);h[1]=a1>=0&&a2>=0;h[2]=b>=0;ea=a1==0||a2==0;eb=b==0;}
   if(q==3){h[0]=C.be[j]>C.be[j2];int a=cmpm(C,j,k,t,j,k2,t),b1=cmpm(C,j2,k,t,j,k,t),b2=cmpm(C,j2,k,t3,j,k,t3);h[1]=a>=0;h[2]=b1>=0&&b2>=0;ea=a==0;eb=b1==0||b2==0;}
   int nh=h[0]+h[1]+h[2]; if(nh<2)continue; if(crossing(C,T1,T3)||crossing(C,T2,T3))continue;
   if(nh==2){  int w=!h[0]?0:!h[1]?1:2;miss[q][w]++; missNo[q][w]+=!circle_def(C,T1,T2,T3);continue;}
   hyp[q]++; eqa[q]+=ea;eqb[q]+=eb;eqall[q]+=ea&&eb; if(!crossing(C,T1,T2)&&!crossing(C,T1,T3)&&!crossing(C,T2,T3))nocross[q]++;
   if(!circle_def(C,T1,T2,T3,true)){bad[q]++; if(bad[q]<3)printf("COUNTEREXAMPLE %s\n",nm[q]);}
  }}}
 for(int q=0;q<4;q++)printf("%-2s hyp ok %ld (all 3 pairs free %ld, equality in a %ld, b %ld, both %ld) NOT circle: %ld | one hypothesis dropped -> not a circle: beta/gamma %ld/%ld, (a) %ld/%ld, (b) %ld/%ld\n",nm[q],hyp[q],nocross[q],eqa[q],eqb[q],eqall[q],bad[q],missNo[q][0],miss[q][0],missNo[q][1],miss[q][1],missNo[q][2],miss[q][2]);}
