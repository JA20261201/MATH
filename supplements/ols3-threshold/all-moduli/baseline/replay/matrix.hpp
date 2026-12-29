#pragma once
#include "geometry.hpp"
using Mat9=array<array<int,9>,9>;
using Kmat=array<array<int,81>,54>;
template<class M> struct Smith {
 M a;
 static constexpr int n=tuple_size<M>::value,m=tuple_size<typename M::value_type>::value;
 int counts[32]={},r=0;
 array<Bits,n> left{};
 array<Bits,m> right{};
 // Stop before pivots of valuation >= cutoff, retain entries to 'bits'.
 // left and right store rows and columns of the two change-of-basis
 // matrices modulo two. All pivots are decoupled in both directions.
 template<bool track=false> int reduce(int cutoff,int bits,int cap=999) {
  const unsigned mask=(1u<<bits)-1;
  for(auto &row:a)for(auto &v:row)v=unsigned(v)&mask;
  if constexpr(track){for(int i=0;i<n;i++)left[i]=bit(i);for(int i=0;i<m;i++)right[i]=bit(i);}
  int v=0;
  while(r<min(n,m)&&v<cutoff) {
   int i=r,j=r;
   for(;i<n;i++){
    for(j=r;j<m;j++)if(a[i][j]&(1<<v))break;
    if(j<m)break;
   }
   if(i==n){++v;continue;}
   if(r==cap)return cap+1;
   swap(a[i],a[r]);
   if(j!=r)for(int h=r;h<n;h++)swap(a[h][j],a[h][r]);
   if constexpr(track){swap(left[i],left[r]);swap(right[j],right[r]);}
   unsigned u=unsigned(a[r][r])>>v,inv=1;
   for(int h=1;h<bits;h*=2)inv*=2u-u*inv;
   for(int k=r;k<m;k++)a[r][k]=(inv*a[r][k])&mask;
   assert(a[r][r]==1<<v);
   for(i=r+1;i<n;i++)if(a[i][r]){
    unsigned f=unsigned(a[i][r])>>v;
    for(int k=r;k<m;k++)a[i][k]=(a[i][k]-f*a[r][k])&mask;
    if constexpr(track)if(f&1)left[i]^=left[r];
   }
   for(j=r+1;j<m;j++){
    if constexpr(track)if((a[r][j]>>v)&1)right[j]^=right[r];
    a[r][j]=0;
   }
   ++counts[v];++r;
  }
  return r;
 }
};
struct Eq {
 Bits piv[81]={};int rank=0;
 bool add(Bits t){
  while(t) {
   int j=lo(t);if(j==81)return false;
   if(!piv[j]){piv[j]=t;++rank;return true;}
   t^=piv[j];
  }
  return true;
 }
};
using Tensor=array<int,81>;
Mat9 cut(const Tensor &x,int k,int Q=0){
 Mat9 m={};for(int i=0;i<81;i++)m[C[k][i]/9][C[k][i]%9]=x[i];
 for(int i=0;i<9;i++)m[i][i]+=Q;
 return m;
}
// Saturated rank-five mod 2^(2q) implies a linear correction equation
// modulo 2^(2q+1) from the bottom block of each diagonalized cut.
bool liftCuts(const Tensor &x,int q,Eq &eq,int &sat) {
 for(int k=0;k<3;k++){
  Smith<Mat9> f{cut(x,k,1<<q)};
  int r=f.reduce<true>(2*q,2*q+1,5); if(r>5)return false;
  if(r<5)continue;
  ++sat;
  for(int i=5;i<9;i++)for(int j=5;j<9;j++){
   Bits t=(f.a[i][j]>>(2*q))?bit(81):0;
   for(int a=int(f.left[i]);a;a&=a-1)
    for(int b=int(f.right[j]);b;b&=b-1)
     t^=bit(reverseC[k][9*low(a)+low(b)]);
   if(!eq.add(t))return false;
  }
 }
 return true;
}
// Distinct indexing from the paper: group output by omitted slot, and
// every input by (free label, contracted pair labels). Use differences
// F_0-F_1, F_1-F_2, with F_i leaving observed slot i free.
Kmat pencil(const Tensor &x,int Q,int omitted) {
 Kmat A={};
 for(int p=0;p<81;p++)if(x[p]+Q*T[p]){
  auto y=val(p);int z[3],n=0;
  for(int h=0;h<4;h++)if(h!=omitted)z[n++]=y[h];
  int c=x[p]+Q*T[p];
  for(int h=0;h<3;h++)for(int j=0;j<3;j++){
   int l=z[h]; int col=27*h+trit(j,y[omitted],l);
   z[h]=j;int row=trit(z[0],z[1],z[2]);z[h]=l;
   if(h<2)A[27*h+row][col]+=c;
   if(h>0)A[27*(h-1)+row][col]-=c;
  }
 }
 return A;
}
void emit(ostream &o,const Tensor&x,int tag=0){
 o<<tag<<" ";for(int i=0;i<81;i++)if(x[i])o<<i<<" "<<x[i]<<" ";o<<"\n";
}
Tensor decode(string line,int &tag){
 istringstream s(line);s>>tag;Tensor x={};int p,t;
 while(s>>p>>t)x.at(p)=t;
 return x;
}

