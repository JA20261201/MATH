#include <bits/stdc++.h>
using namespace std;
using B=__uint128_t;
int pop(B v){return __builtin_popcountll((uint64_t)v)+__builtin_popcountll((uint64_t)(v>>64));}
int first(B v){return (uint64_t)v?__builtin_ctzll((uint64_t)v):64+__builtin_ctzll((uint64_t)(v>>64));}
B one(int i){return (B)1<<i;}
struct Hash{size_t operator()(B u)const noexcept{return (uint64_t)u*0x9e3779b97f4a7c15ull^((uint64_t)(u>>64)*0x85ebca77c2b2ae63ull);}};
using Set=unordered_set<B,Hash>; 
array<int,4> cell[81],word[9];int flat(array<int,4>z){return ((z[0]*3+z[1])*3+z[2])*3+z[3];}
vector<array<B,81>> perms;int coords[3][9][9],rlabel[3][81],clabel[3][81];
void init(){
 for(int n=0;n<81;n++)cell[n]={n/27,n/9%3,n/3%3,n%3};
 for(int i=0;i<9;i++){int a=i/3,b=i%3;word[i]={a,b,(a+b)%3,(a+2*b)%3};}
 for(int k=0;k<3;k++)for(int i=0;i<9;i++)for(int j=0;j<9;j++){
  auto z=word[j];z[0]=word[i][0];z[k+1]=word[i][k+1];int p=flat(z);coords[k][i][j]=p;rlabel[k][p]=i;clabel[k][p]=j;
 }
 for(int a=0;a<3;a++)for(int b=0;b<3;b++)for(int c=0;c<3;c++)for(int d=0;d<3;d++)if((a*d-b*c)%3)
 for(int g=0;g<3;g++)for(int h=0;h<3;h++){
  vector<array<int,4>> image;
  for(auto z:word){int x=(a*z[0]+b*z[1]+g)%3,y=(c*z[0]+d*z[1]+h)%3;image.push_back(word[3*x+y]);}
  array<int,4> src,mu,bias=image[0]; 
  for(int j=0;j<4;j++){src[j]=-1;for(int i=0;i<4;i++)for(int t:{1,2}){
   bool good=true;for(int p=0;p<9;p++)if((t*word[p][i]+bias[j])%3!=image[p][j])good=false;
   if(good)src[j]=i,mu[j]=t;
  }assert(src[j]!=-1);}
  array<B,81> perm;bool used[81]={};for(int p=0;p<81;p++){array<int,4> z{};for(int i=0;i<4;i++)z[i]=(mu[i]*cell[p][src[i]]+bias[i])%3;
   int k=flat(z);assert(!used[k]);used[k]=true;perm[p]=one(k);}
  perms.push_back(perm);
 }
 assert(perms.size()==432);
}
B canon(B x){B best=x;for(auto &p:perms){B y=0;for(B u=x;u;u&=u-1)y|=p[first(u)];best=min(best,y);}return best;}

using Matrix=array<array<int,9>,9>;
constexpr int p=32749;
int rk(Matrix a,int mod){int r=0;for(auto &row:a)for(int&v:row){v%=mod;if(v<0)v+=mod;}
 for(int j=0;j<9;j++){
  int i=r;while(i<9&&!a[i][j])i++;if(i==9)continue;swap(a[r],a[i]);int diag=a[r][j];
  for(i=r+1;i<9;i++)if(int u=a[i][j])for(int k=j+1;k<9;k++){int t=(diag*a[i][k]-u*a[r][k])%mod;a[i][k]=t<0?t+mod:t;}
  r++;
 }return r;
}
int main(){
 init();for(int d=2;d*d<=p;d++)assert(p%d);set<B> U;string l;
 while(getline(cin,l)){stringstream f(l);int n,h;f>>n;B a=0;while(f>>h)a|=one(h);assert(pop(a)==n);U.insert(canon(a));}
 long long ns=0,signs=0,high=0;map<pair<int,int>,int> hist;for(B a:U){
  vector<int> pos;for(B t=a;t;t&=t-1)pos.push_back(first(t));int n=pos.size();
  for(int w=-1;w<(n<=6?n:0);w++){++ns;
  for(int mask=0;mask<(1<<(n-1));mask++){signs++;
   array<Matrix,3> M{},sq{};
   for(int j=0;j<n;j++){int val=(mask>>j&1?-1:1)*(j==w?2:1);for(int k=0;k<3;k++)M[k][rlabel[k][pos[j]]][clabel[k][pos[j]]]=val;}
   bool ok=true;int tag=0;for(int k=0;k<3&&ok;k++){int d=rk(M[k],p);if(d!=4&&d!=5){ok=false;break;}
    for(int i=0;i<9;i++)for(int j=0;j<9;j++)for(int h=0;h<9;h++)sq[k][i][j]+=M[k][i][h]*M[k][h][j];
    if(rk(sq[k],p)!=d-4){ok=false;break;}
    tag+=(rk(M[k],2)!=d||rk(sq[k],2)!=d-4);
   }
   if(ok){++high;hist[{n,(w<0?1:2)}]++;cout<<tag<<" ";for(int j=0;j<n;j++)cout<<pos[j]<<" "<<(mask>>j&1?-1:1)*(j==w?2:1)<<" ";cout<<"\n";}
  }}
 }
 cerr<<"union supports "<<U.size()<<" legal weight markings "<<ns<<" signed representatives "<<signs<<" rational gate "<<high<<"\n";
 for(auto [k,v]:hist)cerr<<"size "<<k.first<<" max weight "<<k.second<<" high "<<v<<"\n";
}
