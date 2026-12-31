#include <bits/stdc++.h>
#include <omp.h>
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
  // Forced nonzero square implies rational rank >=5; check structural matching >=5.
  if(allcols){
    int match[9];fill(match,match+9,-1);int n=0;
    auto aug=[&](auto &self,int i,unsigned &seen)->bool{
      for(unsigned c=adj[i]&~seen;c;c&=c-1){unsigned b=c&-c;if(seen&b)continue;seen|=b;int j=__builtin_ctz(b);
        if(match[j]<0||self(self,match[j],seen)){match[j]=i;return true;}
      }return false;
    };
    for(int i=0;i<9&&n<5;i++){unsigned seen=0;n+=aug(aug,i,seen);}if(n<5)return false;
  }
 }
 return true;
}

using Idx=unordered_map<B,vector<int>,Hash>;
struct Work{
 Set small,local;
 vector<B> cache;
 uint64_t raw=0,hits=0,firsts=0,unions=0;
 Work():cache(1<<17,0){}
 void test9(B a){
  ++raw;uint64_t key=(uint64_t)a+111111191ull*(uint64_t)(a>>64);
  key^=key>>35;key*=0x9e3779b97f4a7c15ull;auto &c=cache[(key>>29)&((1<<17)-1)];
  if(c==a){++hits;return;}c=a;
  if(rectangular(a)){local.insert(canon(a));}
 }
 void expose(B a){++unions;if(pop(a)==9)test9(a);else small.insert(a);}
 void extend(B a,int start){
  if(pop(a)==9){test9(a);return;}
  for(int i=start;i<81;i++)if(!(a&one(i)))extend(a|one(i),i+1);
 }
 void run(B x,const vector<B>&v,const vector<B>&z,const array<Idx,4>&idx){
  small.clear();int marks[15120]={},ticket=0;
  for(B y:v){int id=++ticket;B h=x|y;int need=pop(h)-5;
   if(need<=0){for(B q:z)expose(h|q);continue;}
   for(B s=h;s;s=(s-1)&h)if(pop(s)==need){
    auto it=idx[need].find(s);if(it==idx[need].end())continue;
    for(int t:it->second)if(marks[t]!=id){marks[t]=id;expose(h|z[t]);}
   }
  }
  for(B a:small)extend(a,0);
  ++firsts;
 }
};
int main(int argc,char**argv){
 init();auto v=arcs(1),z=arcs(2);set<B> L;for(B x:arcs(0))L.insert(canon(x));
 vector<B> lefts(L.begin(),L.end());array<Idx,4> idx;
 for(int i=0;i<(int)z.size();i++)for(B s=z[i];s;s=(s-1)&z[i])if(pop(s)<4)idx[pop(s)][s].push_back(i);
 int start=argc>1?atoi(argv[1]):0,end=argc>2?atoi(argv[2]):(int)lefts.size();assert(start>=0&&end<=(int)lefts.size()&&start<=end);
 Set all;uint64_t raw=0,hits=0,unions=0;int done=0;
 #pragma omp parallel
 {
  Work w;
  #pragma omp for schedule(dynamic,1)
  for(int j=start;j<end;j++){
   w.run(lefts[j],v,z,idx);
   #pragma omp critical(ctr)
   {done++;if(done%5==0){cerr<<"arc representatives finished "<<done<<" / "<<end-start<<"\n";}}
  }
  #pragma omp critical(sum)
  {all.insert(w.local.begin(),w.local.end());raw+=w.raw;hits+=w.hits;unions+=w.unions;}
 }
 for(B x:all){cout<<"9";for(B t=x;t;t&=t-1)cout<<" "<<first(t);cout<<"\n";}
 cerr<<"left reps "<<end-start<<" third unions "<<unions<<" nine support tests "<<raw<<" reused exact keys "<<hits<<" H72 survivors "<<all.size()<<"\n";
}
