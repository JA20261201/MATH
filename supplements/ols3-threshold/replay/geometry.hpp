// Coordinates and relabelings for the independent OLS3 audit.
// Every census position denotes the original (a,b,c,d), numbered 0..80.
#pragma once
#include <bits/stdc++.h>
using namespace std;
using Bits = __uint128_t;
using Cells = array<int,9>;
using Perm = array<int,81>;
int T[81], C[3][81], reverseC[3][81];
vector<Perm> group;
int idx(int a,int b,int c,int d) { return ((3*a+b)*3+c)*3+d; }
array<int,4> val(int h) { return {h/27,h/9%3,h/3%3,h%3}; }
int atom(int a,int b) { return idx(a,b,(a+b)%3,(a+2*b)%3); }
int trit(int a,int b,int c){return (a*3+b)*3+c;}
void init() {
 for(int a=0;a<3;++a) for(int b=0;b<3;++b) T[atom(a,b)]=1;
 for(int k=0;k<3;++k) {
  int cnt[81]={};
  for(int p=0;p<81;++p) {
   auto x=val(p);
   int i=-1,j=-1;
   for(int u=0;u<9;++u) {
    auto y=val(atom(u/3,u%3));
    if(y[0]==x[0] && y[1+k]==x[1+k]) i=u;
    if(y[1+(k+1)%3]==x[1+(k+1)%3] && y[1+(k+2)%3]==x[1+(k+2)%3]) j=u;
   }
   assert(i>=0 && j>=0 && (i==j)==bool(T[p]));
   C[k][p]=i*9+j; reverseC[k][9*i+j]=p; ++cnt[9*i+j];
  }
  for(int n:cnt)assert(n==1);
 }
 // Affine maps of the 9 points induce monomial actions on the four
 // projective linear forms a, b, a+b, a+2b, with translations.
 const int L[4][2]={{1,0},{0,1},{1,1},{1,2}};
 for(int m=0;m<81;++m) {
  auto [a,b,c,d]=val(m);
  if((a*d-b*c)%3==0)continue;
  for(int tr=0;tr<9;++tr) {
   auto t=val(atom(tr/3,tr%3));
   int src[4],mul[4];
   for(int h=0;h<4;++h) {
    int u=(a*L[h][0]+c*L[h][1])%3, v=(b*L[h][0]+d*L[h][1])%3;
    src[h]=-1;
    for(int j=0;j<4;++j)for(int f:{1,2})if((f*L[j][0])%3==u && (f*L[j][1])%3==v)
        src[h]=j,mul[h]=f;
    assert(src[h]>=0);
   }
   Perm g;
   for(int p=0;p<81;++p) {
    auto x=val(p); int z=0;
    for(int h=0;h<4;++h)z=3*z+(x[src[h]]*mul[h]+t[h])%3;
    assert(T[z]==T[p]);g[p]=z;
   }
   assert(set<int>(g.begin(),g.end()).size()==81);group.push_back(g);
  }
 }
 assert(set<Perm>(group.begin(),group.end()).size()==432 && group.size()==432);
}
inline Bits bit(int n){return Bits(1)<<n;}
inline int lo(Bits a){return uint64_t(a)?__builtin_ctzll(uint64_t(a)):64+__builtin_ctzll(uint64_t(a>>64));}
inline int pc(int a){return __builtin_popcount(a);}
inline int low(int a){return __builtin_ctz(a);}

