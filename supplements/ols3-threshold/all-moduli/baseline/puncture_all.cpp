// Independent lower check: no matching seeds; inspect all 4/5-subsets of the
// 48 coordinates with at most one zero. (The removed codeword is the origin.)
#include <array>
#include <cassert>
#include <cstdio>
#include <vector>
using V=std::array<int,4>;
std::array<V,9> atoms; std::vector<V> cells;
int edge[3][48], used[5]; long long bins[6][4]{};
void test(int n){
  ++bins[n][0];
  for(int j=0;j<3;++j){
    int rows[9]{}, piv[9]{}, rank=0;
    for(int h=0;h<n;h++){int e=edge[j][used[h]];rows[e/9]|=1<<(e%9);}
    for(int v:rows){
      int z=0;for(int k=0;k<9;k++)if((v>>k)&1)z^=rows[k];if(z)return;
      while(v){int h=31-__builtin_clz((unsigned)v);if(piv[h])v^=piv[h];else{piv[h]=v;++rank;break;}}
    }
    if(rank!=4)return;
    ++bins[n][j+1];
  }
}
void rec(int i,int n){
  if(n>=4)test(n);
  if(n==5)return;
  for(int h=i;h<(int)cells.size();h++){used[n]=h;rec(h+1,n+1);}
}
int main(){
  for(int i=0;i<9;i++){int u=i/3,v=i%3;atoms[i]={u,v,(u+v)%3,(u+2*v)%3};}
  for(int p=0;p<81;p++){V v{p/27,p/9%3,p/3%3,p%3};int z=0;for(int x:v)z+=!x;if(z<=1)cells.push_back(v);}
  assert(cells.size()==48);
  for(int j=0;j<3;j++)for(int h=0;h<48;h++){
    int k=j+1,l=1+(j+1)%3,m=1+(j+2)%3,r=-1,c=-1;
    for(int i=0;i<9;i++){const auto&v=cells[h];const auto&a=atoms[i];
      if(v[0]==a[0]&&v[k]==a[k])r=i;
      if(v[l]==a[l]&&v[m]==a[m])c=i;}
    assert(r>0&&c>0);edge[j][h]=9*r+c;
  }
  rec(0,0);
  for(int k:{4,5}){std::printf("%d:",k);for(long long v:bins[k])std::printf(" %lld",v);std::puts("");}
  assert(bins[4][0]==194580 && bins[5][0]==1712304);
  assert(bins[4][1]==456 && bins[4][2]==14 && bins[4][3]==0);
  assert(bins[5][1]==4608 && bins[5][2]==168 && bins[5][3]==0);
}
