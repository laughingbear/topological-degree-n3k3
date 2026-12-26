#include <bits/stdc++.h>
using namespace std; typedef double D; typedef array<D,3> V; mt19937_64 R; 
D U(D a,D b){return uniform_real_distribution<D>(a,b)(R);} D N(D s){return normal_distribution<D>(0,s)(R);}
struct C{vector<V>P,Q;vector<array<D,2>>X;};
struct E{char t;int a,b;};
bool walk(const C&c,D y0,int sg,vector<E>&ev){
  D best=1e300;int i=0,j=0,x=0;
  for(int k=0;k<(int)c.X.size();k++){D m=-1e300;int mi=0,mj=0;for(int a=0;a<(int)c.P.size();a++)for(int b=0;b<(int)c.Q.size();b++){auto&p=c.P[a];auto&q=c.Q[b];D t=c.X[k][0];D r=(c.X[k][1]-p[1]*y0-p[2]-t*(q[1]*y0+q[2]))/(p[0]+t*q[0]);if(r>m)m=r,mi=a,mj=b;}if(m<best)best=m,i=mi,j=mj,x=k;}
  D y=y0;
  for(int s=0;s<400;s++){auto&p=c.P[i];auto&q=c.Q[j];D t=c.X[x][0],A=p[0]+t*q[0],m=-(p[1]+t*q[1])/A,cc=(c.X[x][1]-p[2]-t*q[2])/A;
    D fm=p[0]*m+p[1],fc=p[0]*cc+p[2],gm=q[0]*m+q[1],gc=q[0]*cc+q[2];D b=1e300;char ty=0;int kk=0;
    auto tr=[&](D al,D be,char T,int k){if(al*sg<=1e-12)return;D Y=-be/al;D d=(Y-y)*sg;if(d<b)b=d,ty=T,kk=k;};
    for(int k=0;k<(int)c.P.size();k++)if(k!=i)tr(fm-c.P[k][0]*m-c.P[k][1],fc-c.P[k][0]*cc-c.P[k][2],'a',k);
    for(int k=0;k<(int)c.Q.size();k++)if(k!=j)tr(gm-c.Q[k][0]*m-c.Q[k][1],gc-c.Q[k][0]*cc-c.Q[k][2],'b',k);
    for(int k=0;k<(int)c.X.size();k++)if(k!=x)tr(fm+c.X[k][0]*gm,fc+c.X[k][0]*gc-c.X[k][1],'x',k);
    if(!ty)return true; if(b<1e-9)return false; y+=sg*b;
    if(ty=='a'){ev.push_back({'a',i,kk});i=kk;}else if(ty=='b'){ev.push_back({'b',j,kk});j=kk;}else x=kk;}
  return false;}
D score(const C&c){for(auto&p:c.P)if(p[0]<=.01||p[1]<=.01)return -1;for(auto&q:c.Q)if(q[0]<=.01||q[1]>=-.01)return -1;for(auto&x:c.X)if(x[0]<=1e-3||x[0]>1e3)return -1;
  vector<E>u,d;if(!walk(c,.0103,1,u)||!walk(c,.0103,-1,d))return -1;reverse(d.begin(),d.end());d.insert(d.end(),u.begin(),u.end());
  int n=c.P.size(),m=c.Q.size();D best=0;
  static int last[12][12][12][12],rn[12][12][12][12],ct[12][12][12][12];memset(last,0,sizeof last);memset(rn,0,sizeof rn);memset(ct,0,sizeof ct);
  for(auto&e:d){int a=min(e.a,e.b),b=max(e.a,e.b);if(e.t=='a'){for(int k=0;k<m;k++)for(int l=k+1;l<m;l++){ct[a][b][k][l]++;if(last[a][b][k][l]!=1)last[a][b][k][l]=1,rn[a][b][k][l]++;}}
    else for(int k=0;k<n;k++)for(int l=k+1;l<n;l++){ct[k][l][a][b]++;if(last[k][l][a][b]!=2)last[k][l][a][b]=2,rn[k][l][a][b]++;}}
  for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)for(int k=0;k<m;k++)for(int l=k+1;l<m;l++)best=max(best,rn[a][b][k][l]+.04*min(ct[a][b][k][l],15));
  return best+.0003*d.size();}
int main(int ac,char**av){int seed=atoi(av[1]);D T=atof(av[2]);R.seed(seed);auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<D>(chrono::steady_clock::now()-t0).count();};D top=0;long tot=0;map<int,int>h;
  while(el()<T){C c;int n=3+R()%6,m=3+R()%6,k=6+R()%20;for(int i=0;i<n;i++)c.P.push_back({3+N(.8),3+N(.8),N(.4)});for(int i=0;i<m;i++)c.Q.push_back({3+N(.8),-3+N(.8),N(.4)});
    for(int i=0;i<k;i++){D u=U(-6,6),sl=exp(u/8);c.X.push_back({1/sl,u+(-u-u*u/16)/sl});}
    D s=score(c);if(s<0)continue;int im=0;D temp=.03;
    for(int it=0;it-im<150000&&el()<T;it++){tot++;C e=c;int r=1+R()%3;while(r--){int w=R()%3;D sg=pow(10,U(-5,.2));
        if(w==2){auto&x=e.X[R()%k];if(R()%2){D u=U(-6,6),v=(x[1]-u)/x[0];x[0]*=exp(N(sg));x[1]=u+x[0]*v;}else x[1]+=N(sg);}
        else{auto&L=w?e.Q:e.P;V&z=L[R()%L.size()];if(R()%2){D a=N(sg),b=N(sg),v=N(1),y=N(1.5);z[0]+=a;z[1]+=b;z[2]-=a*v+b*y;}else z[R()%3]+=N(sg);}}
      D s2=score(e);if(s2>=s-(R()%50==0?.05:0)){if(s2>s+1e-9&&s2>s)im=(int(s2)>int(s))?it:im;c=e;s=s2;}
      if(s>top&&int(s)>=int(top)){bool pr=int(s)>int(top);top=s;if(pr){ofstream o("best"+to_string(seed)+".txt");o.precision(17);o<<n<<" "<<m<<" "<<k<<"\n";for(auto&p:c.P)o<<p[0]<<" "<<p[1]<<" "<<p[2]<<"\n";for(auto&p:c.Q)o<<p[0]<<" "<<p[1]<<" "<<p[2]<<"\n";for(auto&x:c.X)o<<x[0]<<" "<<x[1]<<"\n";o.close();cout<<seed<<" t"<<int(el())<<" score "<<s<<" size "<<n<<" "<<m<<" "<<k<<endl;}}}
    h[int(s)]++;}
  cout<<"END tries "<<tot<<" restarts by score:";for(auto&z:h)cout<<" "<<z.first<<":"<<z.second;cout<<endl;}
