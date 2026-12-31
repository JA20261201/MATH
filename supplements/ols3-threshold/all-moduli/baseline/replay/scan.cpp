// Independent support search: exhaustive canonical prefixes, no reliance
// on the disjoint-arcs lemma, cycle seeds or the prior support file.
#include "geometry.hpp"
#include <omp.h>
using Rows=array<int,9>;
// x is decreasing. In a bit-mask maximum every prefix is a maximum:
// if g enlarged a prefix, inserting g of the other cells would only
// enlarge the first entries of its sorted decreasing list.
bool canonical(const Cells &x,int n) {
 Bits s=0; for(int i=0;i<n;i++)s|=bit(x[i]);
 for(const auto &g:group) {
  Bits t=0;
  for(int i=0;i<n;i++){
    int p=g[x[i]];if(p>x[0]) return false;
    t|=bit(p);
  }
  if(t>s)return false;
 }
 return true;
}
bool four(const Rows &r,int i=0,int used=0,int need=4){
 if(need==0)return true;
 for(;i<=9-need;i++) if(!(used>>i&1)) {
   for(int u=r[i]&~(used|(1<<i));u;u&=u-1)
     if(four(r,i+1,used|(1<<i)|(u&-u),need-1))return true;
 }
 return false;
}
int binrank(Rows m,int lim=9){
 int r=0,piv[9]={};
 for(int a:m)while(a){
  int j=low(a);
  if(!piv[j]){piv[j]=a;if(++r>lim)return r;break;}
  a^=piv[j];
 }
 return r;
}
bool aug(int i,const Rows &m,int* prev,int& vis) {
 for(int v=m[i]&~vis;v;v&=v-1) {
  int j=low(v);if(vis>>j&1)continue;vis|=1<<j;
  if(prev[j]<0 || aug(prev[j],m,prev,vis)){prev[j]=i;return true;}
 }
 return false;
}
int structural(const Rows &m){
 int prev[9],r=0; fill(prev,prev+9,-1);
 for(int i=0;i<9;i++) {int vis=0;r+=aug(i,m,prev,vis);}
 return r;
}
// 0,1,2 or 3 (= at least 3)
inline int square(const Rows &m){
 int p=0,q=0;
 for(int a:m) if(a) {
  int b=0;
  do{b^=m[low(a)];a&=a-1;}while(a);
  if(!b||b==p||b==q||b==(p^q))continue;
  if(!p)p=b;else if(!q)q=b;else return 3;
 }
 return (p!=0)+(q!=0);
}
struct Output {
 long long count[10]={},hits[10]={},rec[10]={};
 string up,weak;
 void put(const Cells&x,int n,int w,bool previous){
  string &z=previous?up:weak;
  // Convert each maximum to the bit-mask minimum used in the archive.
  // Transport the weight-2 location by the very same permutation.
  Bits best=~Bits(0);int wt=-1;
  for(const auto &g:group){Bits t=0;for(int j=0;j<n;j++)t|=bit(g[x[j]]);
    if(t<best){best=t;wt=w<0?-1:g[x[w]];}}
  if(!previous){z+=to_string(wt)+" ";rec[n]++;}
  else hits[n]++;
  for(Bits m=best;m;m&=m-1)z+=to_string(lo(m))+" ";
  z+='\n';
 }
 void join(const Output &o){
   up+=o.up;weak+=o.weak;
   for(int i=0;i<=9;i++)count[i]+=o.count[i],hits[i]+=o.hits[i],rec[i]+=o.rec[i];
 }
};
template<int N>
inline void test(const Cells&x, Output &o){
 ++o.count[N];
 Rows m[3];int r[3];
 for(int k=0;k<3;k++){
  m[k]={};for(int i=0;i<N;i++){int u=C[k][x[i]];m[k][u/9]|=1<<(u%9);}
  r[k]=square(m[k]);
  if constexpr(N>6) if(r[k]>2)return;
 }
 bool needCanon=N>6;
 // Optional old-list comparison. A return inside this branch is only
 // allowed if the support itself is not canonical.
 if((N<=6||max({r[0],r[1],r[2]})<=1)&&four(m[0])&&four(m[1])&&four(m[2])){
   if(needCanon&&!canonical(x,N))return;
   needCanon=false;o.put(x,N,-1,true);
 }
 int nu[3];
 for(int k=0;k<3;k++){nu[k]=structural(m[k]); if(nu[k]<4)return;}
 for(int w=-1;w<(N<=6?N:0);w++){
  bool good=true;
  for(int k=0;k<3;k++){
   Rows u=m[k];
   if(w>=0){int e=C[k][x[w]];u[e/9]^=1<<(e%9);}
   int d=w>=0?square(u):r[k];
   if(d>2 || nu[k]<4+d || binrank(u,5)>5){good=false;break;}
  }
  if(good){if(needCanon&&!canonical(x,N))return;needCanon=false;o.put(x,N,w,false);}
 }
}
vector<Cells> seeds;
long long pars[7]={};
void prefix(Cells&x,int n,int top){
 if(n==6){seeds.push_back(x);return;}
 for(int i=0;i<top;i++){
   x[n]=i;
   if(canonical(x,n+1)){++pars[n+1];prefix(x,n+1,i);}
 }
}
int main(){
 init();Cells x={};prefix(x,0,81);
 for(int i=1;i<=6;i++)cerr<<"canonical "<<i<<" "<<pars[i]<<"\n";
 long long total=0;
 for(auto q:seeds){long long a=q[5];total+=a*(a-1)*(a-2)/6;}
 cerr<<"size9 traversal "<<total<<endl;
 assert(pars[6]==754509 && total==1273400906);
 Output res;
 // Include all smaller canonical supports by direct recursive search.
 for(int a=0;a<81;a++){x[0]=a;if(!canonical(x,1))continue;
  for(int b=0;b<a;b++){x[1]=b;if(!canonical(x,2))continue;
   for(int c=0;c<b;c++){x[2]=c;if(!canonical(x,3))continue;
    for(int d=0;d<c;d++){x[3]=d;if(!canonical(x,4))continue;test<4>(x,res);
     for(int e=0;e<d;e++){x[4]=e;if(canonical(x,5))test<5>(x,res);}
 }}}}
 #pragma omp parallel
 {
  Output out;
  #pragma omp for schedule(dynamic,100)
  for(int i=0;i<int(seeds.size());i++){
    Cells y=seeds[i];test<6>(y,out);
    for(int a=0;a<y[5];a++){
     y[6]=a;test<7>(y,out);
     for(int b=0;b<a;b++){
      y[7]=b;test<8>(y,out);
      for(int c=0;c<b;c++){y[8]=c;test<9>(y,out);}
     }
    }
  }
  #pragma omp critical
  res.join(out);
 }
 for(int i=4;i<=9;i++)cerr<<i<<": checked "<<res.count[i]<<"; upstream "<<res.hits[i]<<"; universal "<<res.rec[i]<<"\n";
 ofstream("up-supports.unsorted")<<res.up;
 ofstream("universal.unsorted")<<res.weak;
}

