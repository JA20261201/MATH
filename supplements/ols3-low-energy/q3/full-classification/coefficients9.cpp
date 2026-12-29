#include <bits/stdc++.h>
using namespace std;using U=uint64_t;using Tensor=array<int,81>;
struct Vec {U a=0,b=0;void times2(){swap(a,b);}void add(Vec q){U z=~(a|b),w=~(q.a|q.b);
 U f=(a&w)|(z&q.a)|(b&q.b),g=(b&w)|(z&q.b)|(a&q.a);a=f;b=g;}};
struct Span{Vec p[54]={};int d=0;
 void add(Vec v){while(v.a|v.b){int j=__builtin_ctzll(v.a|v.b);if(!((v.a>>j)&1))v.times2();
  if(!p[j].a){p[j]=v;++d;return;}Vec n=p[j];n.times2();v.add(n);}
 }};
using Col=array<unsigned char,54>;using Mat=array<Col,81>;
int span9(Mat A,int n,int m,int cap){
 // Work column-by-column in Z/9. Every processed dependent column minus
 // an integral combination of earlier columns is zero mod3; divide by 3,
 // then use its F3 residue together with all ordinary column residues.
 int L[54]={},ix[54]={},r=0; static const int inv[9]={0,1,5,0,7,2,0,4,8};
 Span s;for(int j=0;j<m;j++){Col &v=A[j];
  for(int a=0;a<r;a++){int h=ix[a],z=v[h];if(!z)continue;const Col&b=A[L[a]];
   for(int i=0;i<n;i++)v[i]=(v[i]+(9-z)*b[i])%9;}
  int k=0;while(k<n&&v[k]%3==0)k++;int div=1;
  if(k==n)div=3;else{int c=inv[v[k]];for(int i=0;i<n;i++)v[i]=(c*v[i])%9;L[r]=j;ix[r]=k;r++;}
  Vec b;for(int i=0;i<n;i++){int t=v[i]/div%3;if(t==1)b.a|=U(1)<<i;if(t==2)b.b|=U(1)<<i;}
  s.add(b);if(s.d>cap)return s.d;
 }
 return s.d;
}
int T[81],pairIndex[3][81],krow[4][3][3][81],kcol[4][3][3][81];array<int,4> grid[81];
void init(){
 for(int p=0;p<81;p++){
  auto y=grid[p]=array<int,4>{p/27,p/9%3,p/3%3,p%3};T[p]=(y[2]==(y[0]+y[1])%3 &&y[3]==(y[0]+2*y[1])%3);
  for(int k=0;k<3;k++){int a=y[0]*3+y[k+1],b=0;for(int j=1;j<4;j++)if(j!=1+k)b=3*b+y[j];pairIndex[k][p]=9*a+b;}
  for(int om=0;om<4;om++){
   vector<int> ax;for(int h=0;h<4;h++)if(h!=om)ax.push_back(h);
   for(int h=0;h<3;h++)for(int j=0;j<3;j++){
    int v[3];for(int k=0;k<3;k++)v[k]=k==h?j:y[ax[k]];
    krow[om][h][j][p]=9*v[0]+3*v[1]+v[2]; kcol[om][h][j][p]=27*h+9*y[om]+3*y[ax[h]]+j;
   }
  }
 }
}
Mat cut(const Tensor&y,int k){Mat M{};for(int i=0;i<81;i++){int u=pairIndex[k][i];M[u%9][u/9]=(y[i]+9)%9;}return M;}
Mat pen(const Tensor&y,int om){
 Mat M{};for(int i=0;i<81;i++)if(y[i])for(int h=0;h<3;h++)for(int j=0;j<3;j++){
  int r=krow[om][h][j][i],c=kcol[om][h][j][i],v=(y[i]+9)%9;
  if(h!=2)M[c][r]=h==0?v:(9-v)%9;
  if(h!=1)M[c][r+27]=h==0?v:(9-v)%9;
 }
 return M;
}
int main(){
 init();
 Tensor control{};for(int i=0;i<81;i++)control[i]=3*T[i];for(int k=0;k<3;k++)assert(span9(cut(control,k),9,9,9)==9);
 for(int p:{1,2,10,37}){control[p]++;}
 for(int p:{11,17,28,29,34}){control[p]--;}
 for(int k=0;k<3;k++)assert(span9(cut(control,k),9,9,5)<=5);
 for(int k=0;k<4;k++)assert(span9(pen(control,k),54,81,40)<=40);
 string line;uint64_t rows=0,sg=0,passed[7]{},freq[10]{};while(getline(cin,line)){
  stringstream ss(line);int n;ss>>n;vector<int> pos(n);for(int &k:pos)ss>>k;
  assert(n==6||n==9);rows++;
  for(int w=(n==6?0:-1);w<(n==6?n:0);w++)for(int mask=0;mask<1<<n;mask++){sg++;Tensor y{};
   for(int i=0;i<81;i++){y[i]=3*T[i];}
   for(int h=0;h<n;h++)y[pos[h]]+=(mask>>h&1?-1:1)*(w==h?2:1);
   int k=0;for(;k<3;k++){if(span9(cut(y,k),9,9,5)>5)break;passed[k]++;}
   if(k<3)continue;
   for(k=0;k<4;k++){if(span9(pen(y,k),54,81,40)>40)break;passed[k+3]++;}
   if(k<4)continue;
   freq[n+3*(w!=-1)]++;cout<<"0 ";for(int i=0;i<81;i++)if(y[i]!=3*T[i])cout<<i<<" "<<y[i]-3*T[i]<<" ";cout<<"\n";
  }
  if(rows%2000==0)cerr<<"rows "<<rows<<" signs "<<sg<<" final "<<passed[6]<<endl;
 }
 cerr<<"total "<<rows<<" sign assignments "<<sg<<" passes cut*3 pencil*4";for(auto a:passed)cerr<<" "<<a;cerr<<"\n";
 for(int i=0;i<=9;i++)if(freq[i])cerr<<"left E="<<i<<" "<<freq[i]<<"\n";
}
