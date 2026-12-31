// Independent full-target small-grid auditor: fraction-free determinantal
// condensation over Z[z]/z^2 at the generic rank, followed by lowest-order
// condensation. No input pivot, Smith list, coefficient, or pair of minors.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <optional>
#include <sstream>
#include <string>
#include <vector>
#include <omp.h>
using namespace std;
using Vec=array<int,81>;
using M9=array<array<int,9>,9>;
using J=long long;
struct D{int a=0,b=0;};
using K=array<array<D,81>,54>;
int ix(array<int,4> v){return ((v[0]*3+v[1])*3+v[2])*3+v[3];}
array<int,4> word(int t){return {t/27,(t/9)%3,(t/3)%3,t%3};}
int goal(array<int,4> v){return (v[0]+v[1])%3==v[2] && (v[0]+2*v[1])%3==v[3];}
// Build by columns and their prescribed free slot. Fully distinct from the row gather in the source.
array<K,4> LL;
void pencil(K &a,const Vec &R,int h,bool deriv=false){
 int axis[3],n=0;for(int j=0;j<4;j++)if(j!=h)axis[n++]=j;
 for(int f=0;f<3;f++)for(int v=0;v<3;v++)for(int u=0;u<3;u++)for(int w=0;w<3;w++){
  int col=27*f+9*v+3*u+w;
  for(int j=0;j<3;j++)for(int k=0;k<3;k++){
   array<int,4> x;x[h]=u;x[axis[f]]=w;x[axis[(f+1)%3]]=j;x[axis[(f+2)%3]]=k;
   int c=deriv?goal(x):R[ix(x)];if(!c)continue;
   x[axis[f]]=v;int row=9*x[axis[0]]+3*x[axis[1]]+x[axis[2]];
   if(f<2){auto &z=a[f*27+row][col];if(deriv)z.b=c;else z.a=c;}
   if(f>0){auto &z=a[(f-1)*27+row][col];if(deriv)z.b=-c;else z.a=-c;}
  }
 }
}
const int CAP=1<<24;
inline int exact(J x,int y){if(!y||x%y||llabs(x/y)>=CAP){cerr<<"nonexact or cap "<<x<<" "<<y<<"\n";abort();}return x/y;}
// With all stored coefficients <2^24, every J product or bound below is <4*2^48.
int lead(const Vec &v,int h,int preference){
 K X=LL[h];pencil(X,v,h);
 int old=1,oldb=0;bool second=false;
 for(int r=0;r<41;r++){
  int pi=-1,pj=-1,minv=CAP+1;
  for(int i=r;i<54 && minv!=1;i++)for(int j=r;j<81;j++){
   int va=abs(X[i][j].a);
   if(va&&va<minv){
    if(preference==0){int g=va;while(g%2==0)g/=2;while(g%3==0)g/=3;if(g!=1)continue;}
    pi=i;pj=j;minv=va;if(va==1)break;
   }
  }
  if(pi<0){
   if(preference==0){for(int i=r;i<54;i++)for(int j=r;j<81;j++)if(X[i][j].a)return 0;}
   if(second)return 0;
   second=true;
   for(int i=r;i<54;i++)for(int j=r;j<81;j++){X[i][j].a=X[i][j].b;X[i][j].b=0;}
   oldb=0;--r;continue;
  }
  if(pi!=r)swap(X[pi],X[r]);
  if(pj!=r)for(int i=r;i<54;i++)swap(X[i][pj],X[i][r]);
  const int p=X[r][r].a,pb=second?0:X[r][r].b;
  if(r==40)return abs(p);
  bool equal=(p==old && pb==oldb);
  // If pivot and previous are identical as dual numbers, an uncoupled row is unchanged.
  for(int i=r+1;i<54;i++){
   auto &out=X[i];int k=out[r].a, kb=second?0:out[r].b;
   if(!k&&!kb&&equal)continue;
   if(!k && equal){  // includes kb times pivot row's constant; dual-number projection
    for(int j=r+1;j<81;j++)if(X[r][j].a)
      out[j].b=exact(J(out[j].b)*old-J(kb)*X[r][j].a,old);
    continue;
   }
   for(int j=r+1;j<81;j++){
    int a=out[j].a,b=out[j].b,z=X[r][j].a,zb=second?0:X[r][j].b;
    int c=exact(J(p)*a-J(k)*z,old);
    out[j].a=c;
    if(!second)out[j].b=exact(J(p)*b+J(pb)*a-J(k)*zb-J(kb)*z-J(c)*oldb,old);
   }
  }
  old=p;oldb=pb;
 }
 return 0;
}
// Universal high gate only, using rank mod 101. Bounds on minor sizes
// for M and M^2 are below 101, so these equal the respective rational ranks.
int C[3][81];
void init(){
 for(int h=0;h<4;h++)pencil(LL[h],{},h,true);
 for(int k=0;k<3;k++){
  int b=k+1, a1=1+(k+1)%3, a2=1+(k+2)%3;
  for(int t=0;t<81;t++){auto w=word(t);int i=-1,j=-1;
   for(int a=0;a<9;a++){
    auto v=word(ix({a/3,a%3,(a/3+a%3)%3,(a/3+2*(a%3))%3}));
    if(v[0]==w[0]&&v[b]==w[b])i=a;
    if(v[a1]==w[a1]&&v[a2]==w[a2])j=a;
   }
   assert(i>=0&&j>=0);C[k][t]=9*i+j;
  }
 }
}
M9 cut(const Vec&v,int k){M9 m{};for(int i=0;i<81;i++)m[C[k][i]/9][C[k][i]%9]=v[i];return m;}
int rk(M9 m){
 int r=0;
 for(int j=0;j<9&&r<9;j++){
  int i=r;while(i<9&&!m[i][j])i++;if(i==9)continue;
  swap(m[r],m[i]);int p=m[r][j];
  for(i=r+1;i<9;i++)if(int z=m[i][j])
   for(int t=j;t<9;t++)m[i][t]=(m[i][t]*p-m[r][t]*z)%101;
  r++;
 }
 return r;
}
int pivmod(M9 m,int p,int q){
 for(auto &row:m)for(int&z:row)z=(z%q+q)%q;
 int r=0;
 while(r<9&&q>1){
  int i=-1,j=-1;
  for(int a=r;a<9&&i<0;a++)for(int b=r;b<9;b++)if(m[a][b]%p){i=a;j=b;break;}
  if(i<0){for(int a=r;a<9;a++)for(int b=r;b<9;b++){assert(m[a][b]%p==0);m[a][b]/=p;}q/=p;continue;}
  swap(m[i],m[r]);for(i=r;i<9;i++)swap(m[i][j],m[i][r]);int inv=1;while(inv*m[r][r]%q!=1)inv++;
  for(i=r+1;i<9;i++)for(j=r+1;j<9;j++)m[i][j]=(m[i][j]-m[i][r]*inv*m[r][j]%q+q)%q;
  r++;
 }
 return r;
}
bool basegate(const Vec&v){
 for(int k=0;k<3;k++){auto m=cut(v,k);int d=rk(m);if(d!=4&&d!=5)return false;M9 sq{};
  for(int i=0;i<9;i++)for(int j=0;j<9;j++)for(int a=0;a<9;a++)sq[i][j]+=m[i][a]*m[a][j];
  if(rk(sq)!=d-4)return false;
 }
 return true;
}
bool q6cuts(const Vec&v,int sign){for(int k=0;k<3;k++){auto m=cut(v,k);
 for(int i=0;i<9;i++)for(int j=0;j<9;j++)m[i][j]=sign*m[i][j]+6*(i==j);
 if(pivmod(m,2,4)>5||pivmod(m,3,9)>5)return false;
}return true;}
int main(int ac,char**av){
 init();string mode=ac>1?av[1]:"minors";int lim=ac>2?atoi(av[2]):0;
 if(mode=="gate"){
  string line;int n=0,p=0;while(getline(cin,line)){istringstream z(line);int w,i;z>>w;vector<int> ids;while(z>>i)ids.push_back(i);
   for(int mask=0;mask<1<<(int(ids.size())-1);mask++){
    Vec v{};for(int j=0;j<int(ids.size());j++)v[ids[j]]=(w==ids[j]?2:1)*(mask>>j&1?-1:1);
    n++;if(!basegate(v))continue;p++;
    cout<<0<<" ";for(int t:ids)cout<<t<<" "<<v[t]<<" ";cout<<"\n";
   }
  }cerr<<"signed high gate without a prime-divisor assumption: "<<n<<" -> "<<p<<"\n";return 0;
 }
 vector<Vec> data;string l;
 while(getline(cin,l)&&(lim==0||int(data.size())<lim)){
  istringstream z(l);int p,c,tag;z>>tag;Vec v{};while(z>>p>>c)v[p]=c;data.push_back(v);
 }
 vector<int> gs(data.size(),0), bad6(data.size(),0);
 #pragma omp parallel for schedule(dynamic,128)
 for(int i=0;i<(int)data.size();i++){
  int g=0;for(int choice=0;choice<2;choice++){
   for(int h=0;h<4;h++){int v=lead(data[i],h,choice);if(v)g=gcd(g,v);
    if(g&&g<=3)break;}
   int t=g;while(t&&t%2==0)t/=2;
   if(t==1||t==3)break;
  }
  gs[i]=g;
  if(g%6==0)bad6[i]=q6cuts(data[i],1)+q6cuts(data[i],-1);
 }
 map<int,int> hist;int unusual=0,q6=0;
 for(int i=0;i<(int)data.size();i++){
  int g=gs[i],t=g;while(t&&t%2==0)t/=2;hist[g]++;
  if(t!=1&&t!=3){unusual++;cout<<"gcd "<<g<<" ";}
  q6+=bad6[i];
  if(bad6[i])cout<<"Q6 candidates "<<bad6[i]<<" ";
  if((t!=1&&t!=3)||bad6[i]){for(int j=0;j<81;j++)if(data[i][j])cout<<j<<":"<<data[i][j]<<" ";cout<<"\n";}
 }
 cerr<<"rows "<<data.size()<<", uncovered by universal gcd cut "<<unusual<<", Q6 candidates after cuts "<<q6<<"\n";
 for(auto [g,k]:hist)cerr<<"gcd "<<g<<": "<<k<<"\n";
}
