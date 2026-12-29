// Self-contained three-precision exclusion. Input rows come from scan.cpp.
// Compile with assertions enabled. The optional seven-unit observation
// is recorded separately from the first-level rank-four exclusion.
#include "matrix.hpp"
// Exact small matrices. Bareiss with row pivoting, exact signed divisions.
int rank9(Mat9 m){
 int r=0,den=1;
 for(int j=0;j<9;j++){
  int i=r;while(i<9&&!m[i][j])++i;if(i==9)continue;
  swap(m[i],m[r]);int p=m[r][j];assert(abs(p)<36);
  for(int h=r+1;h<9;h++){
   for(int k=j+1;k<9;k++){
    int t=p*m[h][k]-m[r][k]*m[h][j];
    assert(t%den==0);m[h][k]=t/den;assert(abs(m[h][k])<36);
   }
   m[h][j]=0;
  }
  den=p;++r;
 }
 return r;
}
Mat9 square9(const Mat9 &m){
 Mat9 b={};
 for(int i=0;i<9;i++)for(int k=0;k<9;k++)if(m[i][k])
 for(int j=0;j<9;j++)b[i][j]+=m[i][k]*m[k][j];
 return b;
}

int tang(const Smith<Kmat> &f,const Kmat &t) {
 // Directly contract mod-two left and right nullspace bases.
 Bits cols[81]={};
 for(int j=f.r;j<81;j++)for(Bits c=f.right[j];c;c&=c-1)
 for(int k=0;k<54;k++)if(t[k][lo(c)]%2)cols[j]^=bit(k);
 Bits piv[81]={};int d=0;
 for(int i=f.r;i<54;i++){
  Bits x=0;
  for(int j=f.r;j<81;j++){
   Bits tmp=cols[j]&f.left[i];
   if(__builtin_parityll(uint64_t(tmp)))x|=bit(j);
  }
  while(x){int k=lo(x);if(!piv[k]){piv[k]=x;d++;break;}x^=piv[k];}
 }
 return d;
}

array<Kmat,3> target;
long long n1[4]={},n2[4]={},nh[4]={},checked=0,rows=0,rank4=0;
map<array<int,3>,int> lowprof;
int maxv=0,minproved=100;
void test(const Tensor &x,int energy,bool keepHigh){
 ++checked;
 // At Q=2 and Q=4, test the actual three matrices modulo Q^2.
 // At Q>=8, d-rank(M^2)=4 is the separate Schur-minor test.
 bool first=true,second=true,high=keepHigh;
 array<int,3> rk={};
 for(int k=0;k<3&&(first||second||high);k++){
  if(first){
   Smith<Mat9> f{cut(x,k,2)};
   rk[k]=f.reduce(2,2,5); first=rk[k]<=5;
  }
  if(second){
   Smith<Mat9> f{cut(x,k,4)};
   second=f.reduce(4,4,5)<=5;
  }
  if(high){
   auto m=cut(x,k);int d=rank9(m);
   high=d>=4&&d<=5&&d-rank9(square9(m))==4;
  }
 }
 if(first){
   sort(rk.begin(),rk.end());++lowprof[rk];rank4+=rk[2]<=4;
 }
 // The optional q=1 pencil calculation below covers energy at most 7.
 first=first&&(energy<=7);
 n1[0]+=first;n2[0]+=second;nh[0]+=high;
 for(int k=0;k<3&&(first||second||high);k++){
   if(first){
    Smith<Kmat> f{pencil(x,2,k)};
    first=f.reduce(2,2,40)<=40;
   }
   if(second){
    Smith<Kmat> f{pencil(x,4,k)};
    second=f.reduce(4,4,40)<=40;
   }
   if(high){
    // 2^30 exceeds the absolute value of every minor of K(R).
    // Track both nullspaces modulo 2, including nonunit pivot steps.
    Smith<Kmat> f{pencil(x,0,k)};
    int s=f.reduce<true>(30,30);
    int v=0;for(int j=0;j<30;j++)if(f.counts[j])v=j;
    maxv=max(v,maxv);
    int t=tang(f,target[k]);
    high=v>=3 || s+t<=40;
    if(!high)minproved=min(minproved,s+t);
   }
   n1[k+1]+=first;n2[k+1]+=second;nh[k+1]+=high;
 }
}
int main(){
 init();for(int k=0;k<3;k++)target[k]=pencil({},1,k);
 string line;
 while(getline(cin,line)){
  ++rows;istringstream in(line);int w,u,n=0;Cells pos={};
  if(!(in>>w))return 1;
  while(in>>u){assert(u>=0&&u<81&&n<9&&(!n||pos[n-1]<u));pos[n++]=u;}
  int energy=n+3*(w!=-1);
  assert(energy<=9&&n>=4&&(w==-1||find(pos.begin(),pos.begin()+n,w)!=pos.begin()+n));
  for(int z=0;z<(1<<n);z++){
   Tensor x={};
   for(int i=0;i<n;i++)x[pos[i]]=(z>>i&1?-1:1)*(pos[i]==w?2:1);
   test(x,energy,x[pos[n-1]]>0);
  }
 }
 cout<<"weighted support records "<<rows<<", signed inputs "<<checked<<"\n";
 for(auto [p,n]:lowprof)cout<<"Q2 sorted cut pivots "<<p[0]<<" "<<p[1]<<" "<<p[2]<<" count "<<n<<"\n";
 cout<<"Q2 rank-four candidates "<<rank4<<"\n";
 cout<<"Q2 energy <=7, after cuts and successive pencils";
 for(auto v:n1)cout<<" "<<v;
 cout<<"\nQ4 after cuts and successive pencils";
 for(auto v:n2)cout<<" "<<v;
 cout<<"\nQ>=8 after cuts and successive pencils";
 for(auto v:nh)cout<<" "<<v;
 cout<<"\nQ>=8 max Smith valuation "<<maxv<<", minimum excluding bound "<<minproved<<"\n";
 assert(rows==9157 && checked==1460192 && rank4==0);
 assert(n1[0]==7184 && n1[1]==0);
 assert(n2[0]==95872 && n2[1]==464 && n2[2]==16 && n2[3]==0);
 assert(nh[0]==201588 && nh[1]==704 && nh[2]==16 && nh[3]==0);
 assert(maxv<=2 && minproved>40);
 return rank4||n2[3]||nh[3];
}

