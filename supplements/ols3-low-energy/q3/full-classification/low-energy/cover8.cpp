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
 // Only the 72 monomial affine maps on (a,b) are used, not the 432 full symmetries.
 for(int sw=0;sw<2;sw++)for(int u:{1,2})for(int v:{1,2})for(int g=0;g<3;g++)for(int h=0;h<3;h++){
  vector<array<int,4>> image;
  for(auto z:word){int a=(u*z[sw]+g)%3,b=(v*z[1-sw]+h)%3;image.push_back(word[3*a+b]);}
  array<int,4> src,mu,bias=image[0]; 
  for(int j=0;j<4;j++){src[j]=-1;for(int i=0;i<4;i++)for(int t:{1,2}){
   bool good=true;for(int p=0;p<9;p++)if((t*word[p][i]+bias[j])%3!=image[p][j])good=false;
   if(good)src[j]=i,mu[j]=t;
  }assert(src[j]!=-1);}
  array<B,81> perm;bool used[81]={};for(int p=0;p<81;p++){array<int,4> z{};for(int i=0;i<4;i++)z[i]=(mu[i]*cell[p][src[i]]+bias[i])%3;
   int k=flat(z);assert(!used[k]);used[k]=true;perm[p]=one(k);}
  perms.push_back(perm);
 }
 assert(perms.size()==72);
}
B canon(B x){B best=x;for(auto &p:perms){B y=0;for(B u=x;u;u&=u-1)y|=p[first(u)];best=min(best,y);}return best;}
vector<B> arcs(int k){
 vector<B> a;for(int s=0;s<512;s++)if(__builtin_popcount(s)==4)
 for(int d=0;d<512;d++)if(!(s&d)&&__builtin_popcount(d)==4){
  int i[4],j[4],si=0,di=0;for(int h=0;h<9;h++){if(s>>h&1)i[si++]=h;if(d>>h&1)j[di++]=h;}
  do{B m=0;for(int h=0;h<4;h++)m|=one(coords[k][i[h]][j[h]]);a.push_back(m);}while(next_permutation(j,j+4));
 }
 assert(a.size()==15120);return a;
}
bool rectangular(B x){
 // A unique two-edge walk at (i,j) is a signed nonzero there modulo 3.
 // Two such walks whose cross-corner has no walk forbid square rank ≤1.
 for(int k=0;k<3;k++){
  unsigned adj[9]={},possible[9]{},forced[9]{},allcols=0;
  for(B t=x;t;t&=t-1){int p=first(t);adj[rlabel[k][p]]|=1u<<clabel[k][p];}
  for(int i=0;i<9;i++){unsigned twice=0,once=0;for(unsigned w=adj[i];w;w&=w-1){unsigned z=adj[__builtin_ctz(w)];twice|=once&z;once|=z;}
   possible[i]=once;forced[i]=once&~twice;allcols|=forced[i];}
  for(int i=0;i<9;i++)if(forced[i] && (allcols&~possible[i]))return false;
 }
 return true;
}
using Map=unordered_map<B,vector<B>,Hash>;Map by[4];Set complete,small,lefts;uint64_t raw0=0,top=0;
void put(B x){int sz=pop(x);assert(sz<=8);if(sz<8)small.insert(canon(x));else{++top;if(rectangular(x))complete.insert(canon(x));}}
void expand(B x,int j){
 if(rectangular(x)){complete.insert(canon(x));}
 if(pop(x)==8)return;
 for(int i=j;i<81;i++)if(!(x&one(i)))expand(x|one(i),i+1);
}
int main(){
 init();auto v=arcs(1),z=arcs(2);for(B x:arcs(0))lefts.insert(canon(x));Set seeds(z.begin(),z.end());
 for(B t:z)for(B s=t;s;s=(s-1)&t)if(pop(s)<4)by[pop(s)][s].push_back(t);
 cerr<<"first-cut arc-seed reps "<<lefts.size()<<", second/third seeds "<<v.size()<<" "<<z.size()<<endl;
 uint64_t n=0;for(B x:lefts){for(B y:v){B h=x|y;int k=pop(h)-4;
  if(k==4){for(B u=h;u;u=(u-1)&h)if(pop(u)==4&&seeds.count(u)){put(h);break;}}
  else if(k>0){for(B u=h;u;u=(u-1)&h)if(pop(u)==k){auto it=by[k].find(u);if(it!=by[k].end())for(B q:it->second)put(q|h);}}
  else for(B q:z)put(q|h);
 }if(++n%40==0)cerr<<"seed "<<n<<" small "<<small.size()<<" exact-eight "<<complete.size()<<endl;}
 array<int,9> su{};for(B q:small)su[pop(q)]++;cerr<<"union reps <8";for(int i=4;i<8;i++)cerr<<" "<<su[i];cerr<<", eight pairs/triples visited "<<top<<endl;
 for(B q:small)expand(q,0);
 array<int,9> counts{};map<int,Set> byE;for(B x:complete){int k=pop(x);counts[k]++;byE[k].insert(x);}
 for(auto [k,U]:byE)for(B x:U){cout<<k;for(B t=x;t;t&=t-1)cout<<" "<<first(t);cout<<"\n";}
 cerr<<"H72 supports";for(int i=4;i<=8;i++)cerr<<" "<<counts[i];cerr<<endl;
}
